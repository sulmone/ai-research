#!/bin/bash
# Check Replay.lean (the space replay's key inequalities) and compare with lean.log.
# Set NOTES_TOOLCHAIN (Lean 4.35.0) and NOTES_PACKAGES (prebuilt checkouts, mathlib 56a00585),
# the same environment as the restricted notes. Set memory and CPU limits outside this script.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tc=${NOTES_TOOLCHAIN:?Set NOTES_TOOLCHAIN to the Lean 4.35.0 installation}
pkgs=${NOTES_PACKAGES:?Set NOTES_PACKAGES to the prebuilt package checkouts}
test "$(git --no-optional-locks -C "$pkgs/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
LEAN_PATH=$(printf '%s:' "$pkgs"/*/.lake/build/lib/lean)
export LEAN_PATH LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp)
trap 'rm -f -- "$out"' EXIT
(cd "$src" && "$tc/bin/lean" -j1 Replay.lean) > "$out"
cmp "$out" "$src/lean.log"
echo "Replay.lean matched lean.log"
