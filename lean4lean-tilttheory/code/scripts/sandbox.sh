#!/bin/bash
# Run a command inside a bwrap sandbox for an untrusted Lean project. No network.
# The project source is read-only. Only its .lake directory (and, on main, the TauCeti package,
# which is built from source) are writable. Mathlib and its dependencies come read-only from a
# trusted wrapper project (see wrapper/lakefile.toml), so no code from the project runs outside.
#
# Environment (all required unless marked):
#   TOOLCHAIN  Lean toolchain dir, e.g. ~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1
#   REPO       project checkout (mounted read-only)
#   LAKE_DIR   writable directory used as REPO/.lake
#   PACKAGES   trusted packages dir (the wrapper project's .lake/packages), mounted read-only
#   TAUCETI    (optional) writable TauCeti checkout, mounted as .lake/packages/TauCeti
#   SBX_HOME   writable directory used as $HOME inside the sandbox
#   LEAN_NUM_THREADS (optional, default 32)
# usage: sandbox.sh [--rw-extra DIR] [--ro-extra DIR] -- cmd args...
set -euo pipefail
: "${TOOLCHAIN:?}" "${REPO:?}" "${LAKE_DIR:?}" "${PACKAGES:?}" "${SBX_HOME:?}"
DEST=/work/rh
EXTRA=()
while [ "${1:-}" != "--" ]; do
  case $1 in
    --rw-extra) EXTRA+=(--bind "$2" "$2"); shift 2;;
    --ro-extra) EXTRA+=(--ro-bind "$2" "$2"); shift 2;;
    *) echo "bad arg $1"; exit 2;;
  esac
done
shift
[ -n "${TAUCETI:-}" ] && EXTRA+=(--bind "$TAUCETI" "$DEST/.lake/packages/TauCeti")
exec bwrap \
  --unshare-net --unshare-pid --unshare-ipc --unshare-uts --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin --symlink usr/sbin /sbin \
  --ro-bind /etc/alternatives /etc/alternatives --ro-bind /etc/ld.so.cache /etc/ld.so.cache \
  --proc /proc --dev /dev --tmpfs /tmp \
  --ro-bind "$TOOLCHAIN" "$TOOLCHAIN" \
  --ro-bind "$REPO" $DEST \
  --bind "$LAKE_DIR" $DEST/.lake \
  --ro-bind "$PACKAGES" $DEST/.lake/packages \
  --bind "$SBX_HOME" /sbx-home \
  "${EXTRA[@]}" \
  --clearenv --setenv HOME /sbx-home --setenv PATH "$TOOLCHAIN/bin:/usr/bin:/bin" \
  --setenv LEAN_NUM_THREADS "${LEAN_NUM_THREADS:-32}" \
  --chdir $DEST \
  "$@"
