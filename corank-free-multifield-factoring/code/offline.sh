#!/usr/bin/env bash
# Air-gapped offline Lean 4.35.0 single-thread replay under Bubblewrap (--unshare-all, no network).
# Set LEAN_OFFLINE_INPUTS to a directory containing:
#   $LEAN_OFFLINE_INPUTS/toolchain/bin/lean  (Lean v4.35.0)
#   $LEAN_OFFLINE_INPUTS/libdeps/{mathlib,batteries,Qq,aesop,proofwidgets,plausible,LeanSearchClient,importGraph}
set -euo pipefail
umask 077
ulimit -c 0
cd -- "$(dirname -- "$0")"

if [[ $# -eq 0 ]]; then
  set -- \
    CoppersmithConstants.lean \
    TenScreenSchedule.lean \
    NonMaximalSwitch.lean \
    CorankFreeConstant.lean \
    RelaxedAuxiliaryTree.lean \
    MultiFieldRationalLadder.lean \
    CorankFreeOptimalityAudit.lean \
    UpperTriangularPigeonhole.lean \
    CoppersmithUnaryPeeling.lean
fi

ext="${LEAN_OFFLINE_INPUTS:?Set LEAN_OFFLINE_INPUTS to your pre-staged Lean 4.35.0 + Mathlib bundle}"
lib=(mathlib batteries Qq aesop proofwidgets plausible LeanSearchClient importGraph)

args=(/usr/bin/bwrap --unshare-all --new-session --clearenv
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp
  --ro-bind "$ext/toolchain" /tc)

paths=/tmp/src:/tmp/src/deps
for i in "${lib[@]}"; do
  args+=(--ro-bind "$ext/libdeps/$i" "/libdeps/$i")
  paths="$paths:/libdeps/$i"
done

for src; do
  [[ $src =~ ^[A-Za-z][A-Za-z0-9_]*\.lean$ ]] && test -f "lean/$src" || exit 82
done

args+=(--setenv PATH /tc/bin:/usr/bin:/bin --setenv HOME /tmp --setenv TMPDIR /tmp
  --setenv LEAN_PATH "$paths" --setenv LEAN_NUM_THREADS 1 --setenv OMP_NUM_THREADS 1
  --chdir /tmp /bin/bash --noprofile --norc -euc '
    test "$(readlink /proc/self/ns/net)" != "$0"
    echo "Offline replay (isolated network namespace)"
    mkdir /tmp/src
    cd /tmp/src
    /usr/bin/tar --no-same-owner --no-same-permissions -xf -
    for src in "$@"; do
      [[ $src =~ ^[A-Za-z][A-Za-z0-9_]*\.lean$ ]]
      sha256sum "$src"
      /usr/bin/time -f "elapsed=%e peak_RSS_KiB=%M status=%x" /tc/bin/lean -j1 -o "${src%.lean}.olean" "$src"
      sha256sum "${src%.lean}.olean"
    done
  ' "$(readlink /proc/self/ns/net)" "$@")

tar -C lean --exclude='*.log' -cf - . | "${args[@]}" 2>&1 | cat
