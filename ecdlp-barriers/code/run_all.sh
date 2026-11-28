#!/usr/bin/env bash
# Re-run every computation of the note from a fresh state, then compare with the recorded outputs.
# Usage: bash code/run_all.sh   (from the package root)
# Fresh outputs go to code/<group>/out/, timings to code/<group>/out/TIMES.txt.
# The three groups run in parallel; each group is serial (3 cores). Wall time about 9 minutes
# (the parity group dominates; the last full run took about 9 minutes).
# Exit status: nonzero if any command fails or any output differs from code/<group>/recorded/.
# Requirements: python3 (stdlib only) for modes/ and most of parity/; uv (https://github.com/astral-sh/uv)
# fetches the pinned versions of cypari2, python-flint and numpy.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PY="python3 -I -B"
UVPARI="uv run --no-project --with cypari2==2.2.9 python -I -B"
UVFLINT="uv run --no-project --with python-flint==0.9.0 --with numpy==2.5.5 python -I -B"

t() {  # t <outdir> <label> <command...>: run, record wall time and exit status, return the status
  local out="$1" label="$2"; shift 2
  local s e rc
  s=$(date +%s.%N)
  "$@"; rc=$?
  e=$(date +%s.%N)
  printf '%s rc=%s wall=%.1fs\n' "$label" "$rc" "$(echo "$e - $s" | bc)" >> "$out/TIMES.txt"
  if [ "$rc" -ne 0 ]; then echo "FAILED: $label (exit $rc)" >&2; fi
  return "$rc"
}

modes() {
  local fail=0
  cd "$ROOT/code/modes" && rm -rf out __pycache__ && mkdir out || return 1
  t out smith_a6_u5        sh -c "$PY smith_profile.py 6 5      > out/smith_a6_u5.txt 2>&1" || fail=1
  t out smith_a7_u6        sh -c "$PY smith_profile.py 7 6      > out/smith_a7_u6.txt 2>&1" || fail=1
  t out smith_a7_u6_merged sh -c "$PY smith_profile.py 7 6 64   > out/smith_a7_u6_merged.txt 2>&1" || fail=1
  t out padded_check       sh -c "$PY padded_check.py           > out/padded_check.txt 2>&1" || fail=1
  t out subset_bound_check sh -c "$PY subset_bound_check.py     > out/subset_bound_check.txt 2>&1" || fail=1
  t out tuple_counts       sh -c "$PY tuple_counts.py           > out/tuple_counts.txt 2>&1" || fail=1
  return $fail
}

parity() {
  local fail=0
  cd "$ROOT/code/parity" && rm -rf out __pycache__ && mkdir out || return 1
  t out latticeA_out1 sh -c "$UVPARI hermite_lattice.py 2 2 3 2 2 4 3 2 2 3 3 2 3 2 3 3 3 3 3 3 4 > out/latticeA_out1.txt 2>&1" || fail=1
  t out latticeA_out2 sh -c "$UVPARI hermite_lattice.py 2 2 2 3 3 2 3 3 4 4 2 2 4 3 2 4 4 2 4 4 3 4 4 4 > out/latticeA_out2.txt 2>&1" || fail=1
  t out netB_out      sh -c "$PY net_test.py         > out/netB_out.txt 2>&1" || fail=1
  t out extraC_out    sh -c "$PY extra_tests.py      > out/extraC_out.txt 2>&1" || fail=1
  t out lemma_check   sh -c "$PY lemma_check.py      > out/lemma_check_out.txt 2>&1" || fail=1
  t out netlattice1   sh -c "$UVPARI net_lattice.py 0 1 2 3 4    > out/netlattice_out1.txt 2>&1" || fail=1
  t out netlattice2   sh -c "$UVPARI net_lattice.py 5 6 7 8 9 10 > out/netlattice_out2.txt 2>&1" || fail=1
  t out netindex      sh -c "$UVPARI net_index.py    > out/netindex_out.txt 2>&1" || fail=1
  t out netmember     sh -c "$UVPARI net_member.py   > out/netmember_out.txt 2>&1" || fail=1
  return $fail
}

partial_sums() {
  local fail=0
  cd "$ROOT/code/partial_sums" && rm -rf out __pycache__ && mkdir out || return 1
  t out validate  sh -c "$PY validate.py .                          > out/validate_out.txt 2>&1" || fail=1
  t out measure   sh -c "$UVFLINT measure.py . out/measure.json     > out/measure_out.txt 2>&1" || fail=1
  t out s3_robl   sh -c "$UVFLINT s3_robl.py . out/s3_robl.json     > out/s3_robl_out.txt 2>&1" || fail=1
  t out scaling   sh -c "$PY scaling.py . out/scaling.json          > out/scaling_out.txt 2>&1" || fail=1
  t out expander  sh -c "$UVFLINT expander.py out/expander.json     > out/expander_out.txt 2>&1" || fail=1
  t out prop5     sh -c "$PY prop5_check.py .                       > out/prop5_check.txt 2>&1" || fail=1
  t out prop5st   sh -c "$PY prop5_states.py .                      > out/prop5_states.txt 2>&1" || fail=1
  t out table     sh -c "$PY table.py out                           > out/tables.md 2>&1" || fail=1
  return $fail
}

modes & P1=$!
parity & P2=$!
partial_sums & P3=$!
status=0
wait $P1 || { echo "group modes FAILED" >&2; status=1; }
wait $P2 || { echo "group parity FAILED" >&2; status=1; }
wait $P3 || { echo "group partial_sums FAILED" >&2; status=1; }
find "$ROOT/code" -name __pycache__ -prune -exec rm -rf {} +
echo "== comparing fresh outputs with recorded outputs"
python3 -I -B "$ROOT/code/compare.py" "$ROOT/code" || status=1
if [ "$status" -eq 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECKS FAILED" >&2; fi
exit $status
