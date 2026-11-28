#!/bin/bash
# Copy of the script that made the records in results/repro/ (host paths replaced by variables;
# the sandbox mount point, /sbx here, had another name).
# Sandbox (no network) over a built riemann-hypothesis main tree, all of it READ-ONLY.
# Only $REPRO_BASE/work is writable (mounted at /sbx). usage: sbx.sh CMD...
M=${RH_BUILD:?set RH_BUILD: built riemann-hypothesis main tree with rh/, lake/, wrap/, tauceti/}
W=$REPRO_BASE/work
TC=${TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1}
exec bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin --symlink usr/sbin /sbin \
  --ro-bind /etc/alternatives /etc/alternatives --ro-bind /etc/ld.so.cache /etc/ld.so.cache \
  --proc /proc --dev /dev --tmpfs /tmp \
  --ro-bind $TC $TC \
  --ro-bind $M/rh /work/rh --ro-bind $M/lake /work/rh/.lake \
  --ro-bind $M/wrap/.lake/packages /work/rh/.lake/packages \
  --ro-bind $M/tauceti /work/rh/.lake/packages/TauCeti \
  --bind $W /sbx --tmpfs /home/sbx \
  --setenv HOME /home/sbx --setenv PATH $TC/bin:/usr/bin:/bin \
  --setenv LEAN_NUM_THREADS "${LEAN_NUM_THREADS:-8}" --unsetenv SSH_AUTH_SOCK \
  --chdir /work/rh "$@"
