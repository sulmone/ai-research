#!/bin/bash
# Wire-level test of Lemma 4.3: build the gadget network N(S, R) bit by bit, contract it exactly, and
# compare Contract(N(S, R)) with the brute-force count X_R.  Then compare with the recorded run.
# Usage: bash code/wire_test/run.sh [--extended]      (from the project root, or from any directory)
#   default:     all 132 configurations, and the sub-gadget check for p = 5, 7, 11, 13.
#                About 1.5 minutes with 8 worker processes (WIRE_WORKERS, default min(8, CPU count)).
#   --extended:  also the sub-gadget check for p = 17..31, the 2680 whole-network cross-checks,
#                the negative controls and the size table (about 30 more minutes, one core).
# Exit status: 0 only if every run passes and every comparison with recorded/ matches.
set -uo pipefail
cd "$(dirname "$0")"
rm -rf out __pycache__ && mkdir -p out
W=${WIRE_WORKERS:-$(( $(env -u OMP_NUM_THREADS -u OMP_THREAD_LIMIT nproc) < 8 ? $(env -u OMP_NUM_THREADS -u OMP_THREAD_LIMIT nproc) : 8 ))}   # GNU nproc honours OMP_NUM_THREADS
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
PY=(uv run --no-project --python 3.14.0 --with numpy==2.5.5 python3 -I)
FAILED=()
strip_t() { sed -E 's/ [0-9]+(\.[0-9]+)?s$//; s/, [0-9]+s$//' "$1"; }
same() {   # same <fresh> <recorded>: equal after removing timing suffixes
  if diff -q <(strip_t "out/$1") <(strip_t "recorded/$2") > /dev/null; then echo "   identical   $1 (timings removed)";
  else echo "   MISMATCH    $1"; FAILED+=("cmp:$1"); fi
}
step() {   # step <name> <output file> <args...>
  local name=$1 outf=$2; shift 2; local t0=$SECONDS
  if "${PY[@]}" "$@" > "out/$outf" 2>&1; then echo "== $name: exit 0 ($((SECONDS - t0)) s)";
  else echo "== $name: FAILED"; tail -5 "out/$outf" | sed 's/^/   | /'; FAILED+=("$name"); fi
}
step "main configurations ($W workers)"  run_main.log   run_configs.py "$W" all
step "extra configurations ($W workers)" run_extra.log  run_configs.py "$W" extra
step "comparison with recorded/results.jsonl" compare.log compare.py
tail -2 out/compare.log | sed 's/^/   /'
"${PY[@]}" summarize.py results.jsonl > out/summary_all.md 2>&1
"${PY[@]}" summarize.py results.jsonl curves 2>&1 | sed -n '/^| p | curve | group | #E/,$p' > out/summary_curves.md
# rows with equal sort keys appear in completion order, so the per-configuration table is compared as a set of lines
if diff -q <(sort out/summary_all.md) <(sort recorded/summary_all.md) > /dev/null; then echo "   identical   summary_all.md (as a set of lines)";
else echo "   MISMATCH    summary_all.md"; FAILED+=("cmp:summary_all.md"); fi
same summary_curves.md summary_curves.md
step "sub-gadget check p=5"       test_gadgets_v2_5.txt       test_gadgets.py 5
step "sub-gadget check p=7,11,13" test_gadgets_v2_7_11_13.txt test_gadgets.py 7 11 13
same test_gadgets_v2_5.txt test_gadgets_v2_5.txt
same test_gadgets_v2_7_11_13.txt test_gadgets_v2_7_11_13.txt
if [ "${1:-}" = "--extended" ]; then
  step "sub-gadget check p=17..31"  test_gadgets_v2_17_31.txt test_gadgets.py 17 19 23 29 31
  same test_gadgets_v2_17_31.txt test_gadgets_v2_17_31.txt
  step "whole-network cross-check (small)" monolithic_small.txt monolithic.py 300
  step "whole-network cross-check (large)" monolithic_large.txt monolithic.py 40 large
  same monolithic_small.txt monolithic_small.txt
  same monolithic_large.txt monolithic_large.txt
  step "negative controls" mutants.txt mutants.py
  same mutants.txt mutants.txt
  step "size table" scaling.txt scaling.py
  same scaling.txt scaling.txt
fi
find . -name __pycache__ -prune -exec rm -rf {} +
if [ ${#FAILED[@]} -eq 0 ]; then echo "WIRE TEST: ALL PASS; ALL COMPARISONS MATCH"; exit 0;
else echo "WIRE TEST FAILURES: ${FAILED[*]}"; exit 1; fi
