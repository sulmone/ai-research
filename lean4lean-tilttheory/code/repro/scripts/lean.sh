#!/bin/bash
# Copy of the script that made the records in results/repro/ (host paths replaced by variables;
# the sandbox mount point, /sbx here, had another name).
# usage: lean.sh NAME MOD   compile work/src/MOD.lean to work/out/MOD.olean inside the sandbox (8 threads, 16 GiB)
L=${REPRO_BASE:?set REPRO_BASE: folder with scripts/, logs/ and work/}
NAME=$1; MOD=$2
exec $L/scripts/run.sh $NAME 16 3600 $L/scripts/sbx.sh bash -c "export LEAN_PATH=\$(lake env printenv LEAN_PATH):/sbx/out; cd /sbx/src; lean -j8 --root=. -o /sbx/out/$MOD.olean $MOD.lean $EXTRA"
