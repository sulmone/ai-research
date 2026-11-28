#!/bin/bash
# Re-run every finite check from a fresh state, then compare the outputs with the archived ones.
# Usage: bash code/run_all.sh   (from the project root; it also works from any directory)
# Exit status: 0 only if every check prints PASS (exits 0) AND every comparison matches.
# Needs uv; it fetches the pinned Python, numpy and cypari2 into a throwaway environment.
# The wire-level test (code/wire_test/run.sh) uses WIRE_WORKERS worker processes, default min(8, CPU count).
# The Lean proofs of Section 7 are built separately: bash code/lean/build.sh (downloads Mathlib).
set -uo pipefail
cd "$(dirname "$0")"
rm -rf out __pycache__ && mkdir -p out
PY=(uv run --no-project --python 3.14.0 --with numpy==2.5.5 --with cypari2==2.2.9 python3 -I)
FAILED=()

run() {   # run <name> <script> [args...]
  local name=$1; shift
  echo "== $name"
  local t0=$SECONDS
  if "${PY[@]}" "$@" > "out/$name.log" 2>&1; then
    echo "   exit 0 ($((SECONDS - t0)) s): $(grep -h 'CHECK' "out/$name.log" | tail -1)"
  else
    echo "   FAILED (nonzero exit); last lines:"; tail -5 "out/$name.log" | sed 's/^/   | /'
    FAILED+=("$name")
  fi
}

run d_parity          d_parity.py
run e_cofactor_bezout e_cofactor_bezout.py
run f_free_word       f_free_word.py
run g_point_recovery  g_point_recovery.py
run toy_stage2        toy_stage2.py 0
run filter_check      filter_check.py
run ed25519_check     ed25519_check.py
run summand_criterion summand_criterion.py
run constants_check   constants_check.py

echo "== wire_test: Lemma 4.3 at wire level (code/wire_test/run.sh; about 1.5 minutes with 8 workers)"
t0=$SECONDS
if bash wire_test/run.sh > out/wire_test.log 2>&1; then
  echo "   exit 0 ($((SECONDS - t0)) s): $(grep -h 'CHECK wire_test' wire_test/out/compare.log | tail -1)"
else
  echo "   FAILED; last lines:"; tail -5 out/wire_test.log | sed 's/^/   | /'
  FAILED+=("wire_test")
fi

echo "== comparison with code/recorded/ (earlier, independent runs of the same computations)"
cmp_table() {   # byte-identical tables
  if cmp -s "out/$1" "recorded/$2"; then echo "   identical   $1"; else echo "   MISMATCH    $1"; FAILED+=("cmp:$1"); fi
}
cmp_table d_curves_all.tsv      d_curves_all.tsv
cmp_table d_descent_table.tsv   d_descent_table.tsv
cmp_table d_parity_table.tsv    d_parity_table.tsv
cmp_table e_bezout_table.tsv    e_bezout_table.tsv
cmp_table f_free_word_table.tsv f_free_word_table.tsv     # range-restricted variant (old format)
cmp_table g_least_nonresidue.csv g_least_nonresidue.csv
cmp_table g_summary.txt         g_summary.txt
# toy_stage2: the recorded log equals the new log minus the added final CHECK line
if diff -q <(grep -v '^CHECK toy_stage2' out/toy_stage2.log) recorded/toy_out_rev.txt > /dev/null; then
  echo "   identical   toy_stage2.log (apart from the added CHECK line)"
else echo "   MISMATCH    toy_stage2.log"; FAILED+=("cmp:toy_stage2.log"); fi
echo "   no archive  f_free_word_modular_table.tsv, summand_criterion.log, constants_check.log (new in this release;"
echo "               their key numbers are asserted inside the scripts, see CHECKS.md)"

if [ ${#FAILED[@]} -eq 0 ]; then
  echo "ALL CHECKS PASS; ALL COMPARISONS MATCH"
  exit 0
else
  echo "FAILURES: ${FAILED[*]}"
  exit 1
fi
