#!/bin/bash
# usage: lean4lean-capped.sh LOGFILE EXPORT.ndjson MEMMAX_GB TIMEOUT_S
# Runs the toolchain's bundled lean4lean on an export as `lake comparator` does
# (`lean4lean --import <export>`), plus --verbose for per-declaration progress.
# Memory: systemd user scope with MemoryMax and no swap. Time: timeout. Peak: /usr/bin/time -v max RSS.
# The checker runs in bwrap with all namespaces unshared (no network), the export read-only.
# Writes LOGFILE (timestamped output), LOGFILE.meta (summary), LOGFILE.mem (cgroup memory every 30 s).
# Needs: TOOLCHAIN (as in sandbox.sh). Optional: CPUS (taskset list, default 0-31).
: "${TOOLCHAIN:?}"
# The stack limit of the caller passes on to the checker (systemd-run --scope). Our runs used the
# default 8 MB, except one whole-export rerun with `ulimit -s unlimited` (same result).
LOG=$1; EXP=$(realpath "$2"); MEM=$3; TO=$4
UNIT=l4l-$(basename "$LOG" | tr -c 'A-Za-z0-9\n' '-')-$$
echo "start $(date '+%F %T') export=$(basename "$EXP") size=$(stat -c %s "$EXP") memmax=${MEM}G timeout=${TO}s stack_kb=${LEAN_STACK_SIZE_KB:-default} flags=${LEAN4LEAN_FLAGS:-none}" > "$LOG.meta"
( sleep 5; while systemctl --user is-active -q $UNIT.scope; do
    echo "$(date +%T) $(systemctl --user show -p MemoryCurrent --value $UNIT.scope)" >> "$LOG.mem"; sleep 30; done ) &
systemd-run --user --scope --unit=$UNIT -p MemoryMax=${MEM}G -p MemorySwapMax=0 -- \
  taskset -c "${CPUS:-0-31}" bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp \
  --ro-bind "$TOOLCHAIN" "$TOOLCHAIN" --ro-bind "$EXP" /tmp/export.ndjson --chdir /tmp \
  --setenv LEAN_ABORT_ON_PANIC 1 ${LEAN_STACK_SIZE_KB:+--setenv LEAN_STACK_SIZE_KB $LEAN_STACK_SIZE_KB} \
  /usr/bin/timeout "$TO" /usr/bin/time -v "$TOOLCHAIN/bin/lean4lean" --verbose ${LEAN4LEAN_FLAGS:-} --import /tmp/export.ndjson 2>&1 | \
  perl -MTime::HiRes=time -ne 'BEGIN{$|=1} printf "%.3f %s", time, $_' > "$LOG"
rc=${PIPESTATUS[0]}
echo "end $(date '+%F %T') rc=$rc" >> "$LOG.meta"
grep -E 'checked [0-9]+ declarations|Maximum resident|Elapsed \(wall|Exit status|Command terminated' "$LOG" >> "$LOG.meta"
exit $rc
