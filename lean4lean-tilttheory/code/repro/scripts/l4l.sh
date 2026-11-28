#!/bin/bash
# Copy of the script that made the records in results/repro/ (host paths replaced by variables;
# the sandbox mount point, /sbx here, had another name).
# usage: l4l.sh NAME EXPORT [MEM_GB [TIMEOUT_S]]   lean4lean --verbose --import EXPORT (bundled with Lean v4.37.0-rc1,
# byte-identical to v4.35.0's), in bwrap without network, under run.sh (cgroup cap, THP off, cores 64-95).
# Extra lean4lean flags: env LEAN4LEAN_FLAGS. Thread stack: env LEAN_STACK_SIZE_KB.
L=${REPRO_BASE:?set REPRO_BASE: folder with scripts/, logs/ and work/}
NAME=$1; EXP=$(readlink -f $2); MEM=${3:-16}; TO=${4:-3600}
TC=${TC:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1}
TC36=${TC36:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
BIN=${LEAN4LEAN_BIN:-$TC/bin/lean4lean}   # LEAN4LEAN_BIN: another lean4lean binary (used only for the record l4l-reproA-head)
BIN=$(readlink -f $BIN)
echo "export=$EXP size=$(stat -c %s $EXP) sha256=$(sha256sum $EXP | cut -c1-16) bin=$BIN flags=${LEAN4LEAN_FLAGS:-none} stack_kb=${LEAN_STACK_SIZE_KB:-default}" > $L/logs/l4l-$NAME.info
exec $L/scripts/run.sh l4l-$NAME $MEM $TO bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
  --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp \
  --ro-bind $TC $TC --ro-bind $TC36 $TC36 --ro-bind $(dirname $BIN) $(dirname $BIN) --ro-bind $EXP /tmp/export.ndjson --chdir /tmp \
  --setenv LEAN_ABORT_ON_PANIC 1 --setenv PATH $TC36/bin:/usr/bin ${LEAN_STACK_SIZE_KB:+--setenv LEAN_STACK_SIZE_KB $LEAN_STACK_SIZE_KB} \
  $BIN --verbose ${LEAN4LEAN_FLAGS:-} --import /tmp/export.ndjson
