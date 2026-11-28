#!/usr/bin/env bash
# Build the bridge (bridge/) against grh-lean and Rudich-Rousseau.
#
# Step 1 (network, no third-party Lean code is compiled or run): fetch the pinned
#   dependencies and the Mathlib build cache. Lake only reads the dependencies'
#   lakefile.toml (data) at this step.
# Step 2 (no network, bwrap): build. All sources, Mathlib and the toolchain are mounted
#   read-only; only four build directories are writable (see below).
#
# Usage: scripts/bridge-build.sh [fetch|build|all]   (default: all)
# Needs: elan, git, bubblewrap (bwrap). About 25 min and ~24 GB RAM on 32 cores.
set -euo pipefail
PKG=$(cd "$(dirname "$0")/.." && pwd)
B=$PKG/bridge
P=$PKG/.lake/packages
MODE=${1:-all}
THREADS=${THREADS:-12}

if [[ $MODE == fetch || $MODE == all ]]; then
  (cd "$PKG" && lake exe cache get)
  (cd "$B" && lake exe cache get)
  # verify the pinned commits of the two third-party trees
  test "$(git -C "$P/GRH" rev-parse HEAD)" = 72fead102f663d5c7a407964a13dc0cf9d977207
  test "$(git -C "$P/SubexponentialDeterministicFactoring" rev-parse HEAD)" = c91cc3f4947caca8977e81a5d14244f73b5ae2b1
  echo "fetch OK: grh-lean 72fead1, Rudich-Rousseau c91cc3f"
fi

if [[ $MODE == build || $MODE == all ]]; then
  TC=$(cd "$B" && dirname "$(dirname "$(elan which lean)")")
  DEF_MODS="GrhBridge.Statement GrhBridge.PrimRoot GrhBridge.Miller"
  if [[ "${BRIDGE_AXIOMS:-scripts/Axioms.lean}" != scripts/Axioms.lean || "${BRIDGE_CHECK_MODULES:-$DEF_MODS}" != "$DEF_MODS" ]]; then
    echo "WARNING: test hook set (BRIDGE_AXIOMS='${BRIDGE_AXIOMS:-}', BRIDGE_CHECK_MODULES='${BRIDGE_CHECK_MODULES:-}'): this is a test run, not a normal build" >&2
  fi
  mkdir -p "$P/GRH/grh-compact/.lake" "$P/SubexponentialDeterministicFactoring/.lake" \
    "$PKG/.lake/build" "$B/.lake"
  # Everything is read-only except four build directories: the core library's, the bridge's,
  # and the two third-party trees' own .lake directories. Mathlib comes prebuilt from its cache.
  bwrap --unshare-all --die-with-parent --new-session \
    --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home \
    --ro-bind "$TC" "$TC" \
    --ro-bind "$PKG" "$PKG" \
    --bind "$PKG/.lake/build" "$PKG/.lake/build" \
    --bind "$B/.lake" "$B/.lake" \
    --ro-bind "$P/GRH" "$P/GRH" \
    --bind "$P/GRH/grh-compact/.lake" "$P/GRH/grh-compact/.lake" \
    --ro-bind "$P/SubexponentialDeterministicFactoring" "$P/SubexponentialDeterministicFactoring" \
    --bind "$P/SubexponentialDeterministicFactoring/.lake" "$P/SubexponentialDeterministicFactoring/.lake" \
    --setenv HOME /tmp --setenv PATH "$TC/bin:/usr/bin" --setenv LEAN_NUM_THREADS "$THREADS" \
    --chdir "$B" \
    --setenv BRIDGE_AXIOMS "${BRIDGE_AXIOMS:-scripts/Axioms.lean}" \
    --setenv BRIDGE_CHECK_MODULES "${BRIDGE_CHECK_MODULES:-GrhBridge.Statement GrhBridge.PrimRoot GrhBridge.Miller}" \
    bash "$PKG/scripts/bridge-inner.sh" "$B"
fi
