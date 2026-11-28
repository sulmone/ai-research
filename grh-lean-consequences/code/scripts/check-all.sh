#!/usr/bin/env bash
# Clean replay of every check in CHECKS.md, from the package root. Writes logs to checks/.
# Every step must pass; the script stops at the first failure (set -e, no masked commands).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p checks
# the bridge test hooks must never leak into a normal replay
unset BRIDGE_AXIOMS BRIDGE_CHECK_MODULES

LEAN_SCAN='\bsorry\b|\badmit\b|native_decide|skipKernelTC|set_option[^\n]*(kernel|debug)|^\s*((private|protected|noncomputable)\s+)*axiom\b|implemented_by|@\[extern|ofReduceBool|\bunsafe\b'

echo "== forbidden-token scan: this package"
if grep -rn -E "$LEAN_SCAN" --include=*.lean \
    GrhConsequences GrhConsequences.lean bridge/GrhBridge bridge/GrhBridge.lean scripts bridge/scripts \
    | grep -v 'no `native_decide`'; then
  echo "FAIL: forbidden token found"; exit 1
fi
echo "none"

echo "== core: clean build"
rm -rf .lake bridge/.lake
{ time { lake exe cache get && lake build; } ; } > checks/core-build.log 2>&1
grep -E 'Build completed' checks/core-build.log
lake env lean scripts/Axioms.lean > checks/core-axioms.txt 2>&1
python3 -I scripts/check_axioms.py scripts/Axioms.lean checks/core-axioms.txt

echo "== core: Lean kernel replay of every module (leanchecker, 4 in parallel)"
find GrhConsequences -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort > checks/core-modules.txt
xargs -a checks/core-modules.txt -P 4 -I{} sh -c 'lake env leanchecker {} > /dev/null 2>&1 && echo "{} rc=0" || echo "{} FAILED"' \
  | sort > checks/core-leanchecker.txt
if grep -q FAILED checks/core-leanchecker.txt; then echo "FAIL: leanchecker"; exit 1; fi
test "$(grep -c 'rc=0' checks/core-leanchecker.txt)" = "$(wc -l < checks/core-modules.txt)"
echo "modules replayed: $(grep -c 'rc=0' checks/core-leanchecker.txt) of $(wc -l < checks/core-modules.txt)"

echo "== bridge: fetch"
{ time scripts/bridge-build.sh fetch ; } > checks/bridge-fetch.log 2>&1
grep 'fetch OK' checks/bridge-fetch.log

echo "== forbidden-token scan: third-party trees (report)"
P=.lake/packages
for t in GRH/grh-compact SubexponentialDeterministicFactoring; do
  grep -rn -E "$LEAN_SCAN" --include=*.lean --exclude-dir=.lake "$P/$t" > "checks/scan-${t%%/*}.txt" || true
  echo "$t: $(wc -l < "checks/scan-${t%%/*}.txt") matching lines (see checks/scan-${t%%/*}.txt)"
done

echo "== bridge: sandboxed build"
{ time scripts/bridge-build.sh build ; } > checks/bridge-build.log 2>&1  # nonzero on any failure
grep -E 'Build completed' checks/bridge-build.log
# the full, unfiltered axiom output written inside the sandbox
cp bridge/.lake/bridge-axioms.txt checks/bridge-axioms.txt
python3 -I scripts/check_axioms.py bridge/scripts/Axioms.lean checks/bridge-axioms.txt
for m in GrhBridge.Statement GrhBridge.PrimRoot GrhBridge.Miller; do
  grep -qx "leanchecker $m rc=0" checks/bridge-build.log || { echo "FAIL: no leanchecker success for $m"; exit 1; }
done
echo "bridge modules replayed by leanchecker: GrhBridge.Statement, GrhBridge.PrimRoot, GrhBridge.Miller"

echo "== numerics"
( cd scripts/numerics && time uv run --no-project --with numpy==2.5.5 --with sympy==1.14.0 python -I check_bach_lemma21.py ) > checks/numerics-bach21.out 2>&1
( cd scripts/numerics && time python3 -I check_miller_bach.py 2000000 30000 ) > checks/numerics-miller.out 2>&1
diff <(grep '^max' checks/numerics-bach21.out) <(grep '^max' scripts/numerics/check_bach_lemma21.recorded.out)
echo "bach21 matches recorded"
diff <(grep '^part' checks/numerics-miller.out) <(grep '^part' scripts/numerics/check_miller_bach.recorded.out)
echo "miller matches recorded"
echo "== bridge: negative tests"
scripts/bridge-negative-tests.sh > checks/negative-tests.out 2>&1
cat checks/negative-tests.out
echo "ALL CHECKS PASSED"
# shorten absolute paths in the logs (check-all.out is written by the caller and left alone)
for f in checks/*.log checks/*.txt checks/*.out; do
  [ "$f" = checks/check-all.out ] || sed -i -e "s|$PWD|<pkg>|g" -e "s|$HOME|~|g" "$f"
done
