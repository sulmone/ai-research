#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
# Set LEAN_TOOLCHAIN_DIR (Lean 4.33.1) and MATHLIB_PACKAGES (prebuilt checkouts, mathlib 0df444a).
tc=${LEAN_TOOLCHAIN_DIR:?Set LEAN_TOOLCHAIN_DIR to the Lean 4.33.1 installation}
deps=${MATHLIB_PACKAGES:?Set MATHLIB_PACKAGES to the prebuilt package checkouts}
test "$(git --no-optional-locks -C "$deps/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
mkdir -p "$src/out"
args=(--unshare-all --die-with-parent --new-session --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp --ro-bind "$tc" /tc --ro-bind "$src" /src --bind "$src/out" /out)
lookup=/out
for lib in "$deps"/*/.lake/build/lib/lean; do
  pkg=${lib%/.lake/build/lib/lean}
  dst=/deps/${pkg##*/}
  args+=(--ro-bind "$lib" "$dst")
  lookup="$lookup:$dst"
done
# Set memory and CPU limits outside this script.
exec bwrap "${args[@]}" --setenv PATH /tc/bin:/usr/bin:/bin --setenv LEAN_PATH "$lookup" --setenv LEAN_NUM_THREADS 1 --setenv OMP_NUM_THREADS 1 --chdir /src /bin/bash -ec '
timeout 120 lean --trust=1 -j1 -o /out/Bilinear.olean Bilinear.lean
timeout 120 leanchecker Bilinear
echo "leanchecker accepted Bilinear"'
