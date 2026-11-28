#!/bin/bash
# Copy of the script that made the records in results/repro/ (host paths replaced by variables;
# the sandbox mount point, /sbx here, had another name).
# usage: export.sh NAME MOD DECL...  -> work/exports/NAME.ndjson (leanexport inside the sandbox, 16 GiB)
L=${REPRO_BASE:?set REPRO_BASE: folder with scripts/, logs/ and work/}
NAME=$1; MOD=$2; shift 2
$L/scripts/run.sh export-$NAME 16 3600 $L/scripts/sbx.sh bash -c "export LEAN_PATH=\$(lake env printenv LEAN_PATH):/sbx/out; leanexport $MOD -- $* > /sbx/exports/$NAME.ndjson"
rc=$?; ls -la $L/work/exports/$NAME.ndjson; exit $rc
