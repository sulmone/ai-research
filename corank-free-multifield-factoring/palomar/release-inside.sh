#!/bin/bash
# Invoke inside a currently authorized network-off Lean scope.
set -euo pipefail
[[ $# == 4 ]] || exit 2
bundle=$(cd -- "$(dirname -- "$0")" && pwd)
out=$(realpath -m -- "$1")
challenge_deps=$2
solution_deps=$3
export WAVE3G_QB_PACKAGES
WAVE3G_QB_PACKAGES=$(realpath -e -- "$4")
test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

mkdir -- "$out"
mkdir -- "$out/challenge" "$out/solution"
cd -- "$out"

# The standalone statement has its intended placeholder warning.
LEAN_PATH="$challenge_deps" lean -j 1 -R "$bundle" \
  -o "$out/challenge/Challenge.olean" "$bundle/Challenge.lean" > challenge.log 2>&1
# Build the proof using the project object path.
export LEAN_PATH="$out/solution:$solution_deps"
lean -j 1 -R "$bundle" -DwarningAsError=true \
  -o "$out/solution/Solution.olean" "$bundle/Solution.lean" > solution.log 2>&1

shape_status=0
LEAN_PATH="$out/challenge:$out/solution:$solution_deps:$challenge_deps" \
  lean -j 1 --run "$bundle/PalomarShapeAudit.lean" "$out/shape-audit.json" \
  > shape-audit.log 2>&1 || shape_status=$?
checker_status=0
leanchecker Solution > leanchecker.log 2>&1 || checker_status=$?
audit_status=0
lean -j 1 --run "$bundle/ReleaseAudit.lean" CANDIDATE Solution OneNorm.completeFactorisation \
  "$out/proof-audit.json" > proof-audit.log 2>&1 || audit_status=$?
[[ -s proof-audit.json ]] || exit 1

[[ -s shape-audit.json ]] && jq -e '.shape_matches == true' shape-audit.json >/dev/null || shape_status=1
jq --argjson shape_exit "$shape_status" --argjson leanchecker_exit "$checker_status" \
  --argjson audit_exit "$audit_status" '
  . + {$shape_exit, $leanchecker_exit, $audit_exit,
    strict_environment_passed: (
      .challenge_definitionally_equal and .target_type_matches and .target_is_theorem and
      .target_owned_by_module and .target_axioms_passed and .no_non_toolchain_axioms_declared and
      .project_theorems_three_axioms_only and .apache_arcs_only and
      $leanchecker_exit == 0 and $audit_exit == 0)}
  | . + {release_ready: (.mode == "CANDIDATE" and .strict_environment_passed and $shape_exit == 0)}
' proof-audit.json > release-audit.json.tmp
sync -d release-audit.json.tmp
mv -T release-audit.json.tmp release-audit.json
jq -e '.strict_environment_passed and .release_ready' release-audit.json >/dev/null
