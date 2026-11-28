#!/usr/bin/env bash
# Reproduce the three parts on Linux with the pinned dependency caches.
set -euo pipefail
project=$(cd -- "$(dirname -- "$0")/.." && pwd)
cd "$project"
sha256sum --quiet --check SHA256SUMS
mode=${1:-all}
case "$mode" in
    all|papers|notes|counting) ;;
    *) echo 'usage: code/verify.sh [all|papers|notes|counting]' >&2; exit 2 ;;
esac

box=(unshare -Urn -- bwrap --unshare-all --share-net --die-with-parent --new-session --clearenv
     --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64
     --ro-bind /etc/ld.so.cache /etc/ld.so.cache --ro-bind /etc/alternatives /etc/alternatives
     --ro-bind /etc/texmf /etc/texmf --ro-bind /var/lib/texmf /var/lib/texmf
     --proc /proc --dev /dev --tmpfs /tmp --dir /tmp/user --chdir /tmp --setenv HOME /tmp/user
     --setenv LC_ALL C --setenv PATH /usr/bin:/bin --setenv OMP_NUM_THREADS 1
     --ro-bind "$project" /project)
if [[ $mode == all || $mode == papers ]]; then
    "${box[@]}" /project/paper/verify.sh
    "${box[@]}" /project/notes/replay.sh finite
    "${box[@]}" /project/notes/replay.sh papers
fi
if [[ $mode == all || $mode == notes ]]; then
    : "${NOTES_TOOLCHAIN:?Set NOTES_TOOLCHAIN to the Lean 4.35.0 installation}"
    : "${NOTES_PACKAGES:?Set NOTES_PACKAGES to the prebuilt Mathlib package checkouts}"
    test "$(git --no-optional-locks -C "$NOTES_PACKAGES/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
    libs=()
    for lib in "$NOTES_PACKAGES"/*/.lake/build/lib/lean; do
        pkg=${lib%/.lake/build/lib/lean}
        dst=/libs/${pkg##*/}
        box+=(--ro-bind "$(realpath "$lib")" "$dst")
        libs+=("$dst")
    done
    leanpath=$(IFS=:; echo "${libs[*]}")
    "${box[@]}" --ro-bind "$(realpath "$NOTES_TOOLCHAIN")" /tc --setenv PATH /tc/bin:/usr/bin:/bin \
        --setenv LEAN_PATH "$leanpath" /project/notes/replay.sh lean
fi
if [[ $mode == all || $mode == counting ]]; then
    # This driver creates its own network namespace and mounts its own toolchain.
    bash code/counting/replay.sh
fi
