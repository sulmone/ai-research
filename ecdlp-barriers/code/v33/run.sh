#!/usr/bin/env bash
# Reproduce one result at a time. Run with assertions enabled.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
export PYTHONOPTIMIZE=0 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
py=${PYTHON:-python3}
case "${1:-}" in
    witnesses)
        exec "$py" "$src/witnesses/check.py"
        ;;
    endpoints|membership)
        scratch=$(mktemp -d "${TMPDIR:-/tmp}/packet-v33.XXXXXXXX")
        trap 'rm -rf -- "$scratch"' EXIT
        cd "$scratch"
        ;;
    *)
        echo "usage: bash code/v33/run.sh witnesses|endpoints|membership" >&2
        exit 2
        ;;
esac
case "$1" in
    endpoints)
        gcc -std=c11 -O3 -march=native -fopenmp -Wall -Wextra -Werror "$src/endpoints/scan.c" -o scan
        "$py" "$src/endpoints/coefficients.py" 32
        ./scan 32 endpoints full > scan.log
        "$py" "$src/endpoints/check.py" scan.log
        ;;
    membership)
        cp -R "$src/membership/certificate" certificate
        sh certificate/assemble.sh
        "$py" "$src/membership/basis_inputs.py"
        "$py" "$src/membership/evaluate.py" --test
        "$py" -u "$src/membership/verify_vectors.py" certificate
        ;;
esac
