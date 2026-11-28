#!/usr/bin/env bash
# Runs INSIDE the bridge sandbox; called by bridge-build.sh with the bridge directory as $1.
# Every failure gives a nonzero exit: an exhausted build retry, a failed axiom command, or any
# failed leanchecker job (each job's status is checked separately).
# Test hooks (used only by the negative tests in CHECKS.md):
#   BRIDGE_AXIOMS          the axiom script to run (default scripts/Axioms.lean)
#   BRIDGE_CHECK_MODULES   the modules to replay with leanchecker
set -euo pipefail
ulimit -s unlimited
cd "$1"
AX=${BRIDGE_AXIOMS:-scripts/Axioms.lean}
MODS=${BRIDGE_CHECK_MODULES:-"GrhBridge.Statement GrhBridge.PrimRoot GrhBridge.Miller"}

# grh-lean has a few modules that crash Lean transiently (exit 139) under heavy load;
# a rerun rebuilds only the failed modules.
ok=0
for i in 1 2 3; do
  if lake build GrhBridge; then ok=1; break; fi
  echo "lake build failed (attempt $i)"
done
if [ "$ok" != 1 ]; then echo "FAIL: lake build failed 3 times"; exit 1; fi

# the full axiom output is kept in .lake/bridge-axioms.txt and printed
if lake env lean "$AX" > .lake/bridge-axioms.txt 2>&1; then
  cat .lake/bridge-axioms.txt
else
  cat .lake/bridge-axioms.txt
  echo "FAIL: axiom command ($AX)"
  exit 1
fi

pids=(); names=()
for m in $MODS; do
  lake env leanchecker "$m" & pids+=("$!"); names+=("$m")
done
fail=0
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then
    echo "leanchecker ${names[$i]} rc=0"
  else
    echo "FAIL: leanchecker ${names[$i]}"; fail=1
  fi
done
exit "$fail"
