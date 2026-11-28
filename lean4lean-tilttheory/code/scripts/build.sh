#!/bin/bash
# usage: build.sh LOGFILE [lake targets...]   lake build inside the sandbox (same environment as sandbox.sh)
HERE=$(cd "$(dirname "$0")" && pwd)
LOG=$1; shift
echo "start $(date '+%F %T')" > "$LOG.time"
"$HERE/sandbox.sh" -- bash -c "ulimit -s unlimited; ulimit -n 65536; exec /usr/bin/time -v lake build $*" > "$LOG" 2>&1
rc=$?; echo "end $(date '+%F %T') rc=$rc" >> "$LOG.time"; exit $rc
