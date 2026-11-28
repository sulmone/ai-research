#!/bin/bash
# Copy of the script that made the records in results/repro/ (host paths replaced by variables;
# the sandbox mount point, /sbx here, had another name).
# usage: run.sh NAME MEM_GB TIMEOUT_S CMD...   Runs CMD in a cgroup scope (MemoryMax, no swap), THP off,
# cores 64-95. Log: logs/NAME.log; meta (peak memory, time, rc): logs/NAME.meta; memory samples: logs/NAME.mem
L=${REPRO_BASE:?set REPRO_BASE: folder with scripts/, logs/ and work/}
NAME=$1; MEM=$2; TO=$3; shift 3
LOG=$L/logs/$NAME.log; UNIT=l4l-$NAME-$$
echo "start $(date '+%F %T') mem=${MEM}G timeout=${TO}s cmd=$*" > $L/logs/$NAME.meta
( sleep 3; while systemctl --user is-active -q $UNIT.scope; do echo "$(date +%T) $(systemctl --user show -p MemoryCurrent --value $UNIT.scope)" >> $L/logs/$NAME.mem; sleep 15; done ) &
T0=$(date +%s.%N)
systemd-run --user --quiet --scope --unit=$UNIT -p MemoryMax=${MEM}G -p MemorySwapMax=0 -- \
  bash -c 'python3 -I '$L'/scripts/nothp.py taskset -c 64-95 /usr/bin/timeout '$TO' /usr/bin/time -v "$@"; rc=$?; echo "cgroup memory.peak $(cat /sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak)"; exit $rc' _ "$@" > $LOG 2>&1
rc=$?
T1=$(date +%s.%N)
echo "end $(date '+%F %T') rc=$rc wall=$(echo "$T1 - $T0" | bc)s" >> $L/logs/$NAME.meta
grep -E 'cgroup memory.peak|Maximum resident|Elapsed \(wall|Exit status|Command terminated' $LOG >> $L/logs/$NAME.meta
exit $rc
