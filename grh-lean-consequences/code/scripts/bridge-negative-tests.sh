#!/usr/bin/env bash
# Negative tests for scripts/bridge-build.sh. Each injected failure must give a nonzero exit AND
# the intended diagnostics; any other outcome, or a failed grep/cp/python step, fails the test.
# Run after a successful `scripts/bridge-build.sh build` (the build itself is then cached).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p checks

expect_fail() {  # name, then env assignments
  local name=$1; shift
  local rc=0
  env "$@" scripts/bridge-build.sh build > "checks/negative-$name.log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ]; then echo "FAIL ($name): bridge-build.sh exited 0"; exit 1; fi
  echo "$name: bridge-build.sh exit $rc (nonzero, as required)"
}

# 1. An axiom command that prints all eleven valid records, then fails on an unknown constant.
expect_fail axioms BRIDGE_AXIOMS=../scripts/negative/AxiomsBroken.lean
cp bridge/.lake/bridge-axioms.txt checks/negative-axioms-output.txt
grep -q '^FAIL: axiom command (../scripts/negative/AxiomsBroken.lean)$' checks/negative-axioms.log
python3 -I - checks/negative-axioms-output.txt bridge/scripts/Axioms.lean <<'PY'
import re, sys
out = open(sys.argv[1]).read()
names = [l.split(None, 2)[2].strip() for l in open(sys.argv[2]) if l.startswith("#print axioms ")]
assert len(names) == 11, len(names)
pos = []
for n in names:
    m = re.search(r"^'" + re.escape(n) + r"' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]", out, re.M)
    assert m, "missing record " + n
    pos.append(m.start())
assert pos == sorted(pos), "records out of order"
e = out.find("Unknown constant `GrhBridge.noSuchDeclaration`")
assert e > pos[-1], "named axiom error missing or not after the eleven records"
print("axioms: all 11 records, in order, then the named error (as required)")
PY
if python3 -I scripts/check_axioms.py bridge/scripts/Axioms.lean checks/negative-axioms-output.txt > checks/negative-check-axioms.txt; then
  echo "FAIL: check_axioms.py accepted the broken output"; exit 1
fi
grep -q 'FAIL suspicious line: .*Unknown constant' checks/negative-check-axioms.txt
echo "check_axioms.py: rejects the broken output, naming the error line (as required)"

# 2. A leanchecker job that fails (a module that does not exist), between two that pass.
expect_fail checker "BRIDGE_CHECK_MODULES=GrhBridge.Statement GrhBridge.NoSuchModule GrhBridge.Miller"
grep -qx 'leanchecker GrhBridge.Statement rc=0' checks/negative-checker.log
grep -qx 'leanchecker GrhBridge.Miller rc=0' checks/negative-checker.log
grep -qx 'FAIL: leanchecker GrhBridge.NoSuchModule' checks/negative-checker.log
echo "checker: the missing module fails and both named neighbours pass (as required)"
echo "NEGATIVE TESTS PASSED"
