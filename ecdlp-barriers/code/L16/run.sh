#!/bin/bash
# L = 16 computations for the parity section (version 3.2): exhaustive fully pinned packets, and the
# membership certificate for the column module of all 2^16 states.  Then compare with recorded/.
# Usage: bash code/L16/run.sh       (from the package root, or from any directory)
# Needs: uv (fetches numpy 2.5.5), PARI/GP 2.15 as `gp` in PATH, about 4 minutes with 8 cores
# (L16_JOBS, default min(8, CPU count)) and a few GB of memory per GP process.
# Exit status: 0 only if every step exits 0, the asserted numbers hold, and every output equals the
# recorded one after removing timing values and PARI stack-size messages.
set -uo pipefail
cd "$(dirname "$0")"
rm -rf out __pycache__ && mkdir -p out/chunks out/drivers
J=${L16_JOBS:-$(( $(env -u OMP_NUM_THREADS -u OMP_THREAD_LIMIT nproc) < 8 ? $(env -u OMP_NUM_THREADS -u OMP_THREAD_LIMIT nproc) : 8 ))}   # GNU nproc honours OMP_NUM_THREADS
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
PY=(uv run --no-project --with numpy==2.5.5 python3 -I -B)
GPC=(gp -q -D breakloop=0 -D parisizemax=12000000000 -D nbthreads=1)
GPM=(gp -q -D breakloop=0 -D parisizemax=60000000000 -D nbthreads=1 -D threadsizemax=8000000000)
FAILED=()
step() {   # step <name> <command...>
  local name=$1; shift; local t0=$SECONDS
  if "$@"; then echo "== $name: exit 0 ($((SECONDS - t0)) s)"; else echo "== $name: FAILED"; FAILED+=("$name"); fi
}
norm() { grep -v 'Warning: increasing stack size' "$1" | sed -E 's/; [0-9]+ ms//; s/; time [0-9]+ ms//'; }
same() {
  if diff -q <(norm "out/$1") <(norm "recorded/$1") > /dev/null; then echo "   identical   $1";
  else echo "   MISMATCH    $1"; FAILED+=("cmp:$1"); fi
}

# 1. Exhaustive fully pinned packets at L = 4, 8, 16 (exact integer arithmetic), dual certificate, level profiles.
for a in 2 3 4; do
  step "pinned_exhaustive a=$a" sh -c "cd out && ${PY[*]} ../pinned_exhaustive.py $a $J > pinned_exh_a$a.txt 2>&1"
  step "dual_check a=$a"        sh -c "cd out && ${PY[*]} ../dual_check.py $a > dual_check_a$a.txt 2>&1"
done
step "level_profiles" sh -c "cd out && ${PY[*]} ../level_profiles.py > level_profiles.txt 2>&1"

# 2. Membership at L = 16: 16 chunk HNFs (all 2^16 column states), merge and certify, negative control.
for k in $(seq 0 15); do
  kk=$(printf '%02d' "$k")
  printf 'read("colchunk.gp");\nchunkhnf(4, 256, %d, 16, "out/chunks/H_a4_E256_k%s.gp");\n\\q\n' "$k" "$kk" > "out/drivers/chunk_k$kk.gp"
done
step "16 chunk HNFs ($J at a time)" sh -c "ls out/drivers/chunk_k*.gp | xargs -P $J -I{} sh -c '${GPC[*]} {} < /dev/null > {}.log 2>&1'"
cat out/drivers/chunk_k*.gp.log | grep -h '^chunk' > out/chunks.txt
(cd out/chunks && sha256sum H_a4_E256_k*.gp) > out/chunks.sha256
step "merge and certify" sh -c "${GPM[*]} run_merge_a4.gp < /dev/null > out/colmerge_a4.txt 2>&1"
step "negative control"  sh -c "${GPM[*]} colcontrol.gp < /dev/null > out/colcontrol_a4.txt 2>&1"
step "L = 8 replication" sh -c "${GPC[*]} run_a3.gp < /dev/null > out/colmember_a3.txt 2>&1"

# 3. Asserted lines, then comparison with recorded/.
grep -q 'v2 det at E1=192: 7442, at E2=256: 7442 -> CERTIFIED' out/colmerge_a4.txt || FAILED+=("assert:certified")
[ "$(grep -c 'tapered witness IN module' out/colmerge_a4.txt)" -eq 8 ] || FAILED+=("assert:witnesses")
[ "$(grep -c 'NOT in module (x) Z_(2): 0;' out/colmerge_a4.txt)" -eq 2 ] || FAILED+=("assert:monomials")
grep -q 'negative control g: NOT in' out/colcontrol_a4.txt || FAILED+=("assert:negative-control")
for f in pinned_exh_a2.txt pinned_exh_a3.txt pinned_exh_a4.txt dual_check_a2.txt dual_check_a3.txt dual_check_a4.txt \
         level_profiles.txt chunks.txt chunks.sha256 colmerge_a4.txt colcontrol_a4.txt colmember_a3.txt; do
  same "$f"
done
rm -f out/chunks/H_*.gp out/*.npz; rm -rf out/drivers __pycache__   # 20 MB of HNFs; their hashes are in out/chunks.sha256
if [ ${#FAILED[@]} -eq 0 ]; then echo "L16: ALL CHECKS PASSED"; exit 0; else echo "L16 FAILURES: ${FAILED[*]}" >&2; exit 1; fi
