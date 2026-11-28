#!/bin/bash
# Clean build of the Section 7 Lean proofs, then the axiom report.
# Usage: bash code/lean/build.sh      (from the project root, or from any directory)
# Needs elan (https://github.com/leanprover/elan); it installs Lean v4.35.0 from lean-toolchain.
# Lake clones Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and `lake exe cache get` downloads its
# prebuilt files (several GB on the first run). The proofs themselves compile in about a minute.
# Exit status: 0 only if the build succeeds, the sources contain no sorry/admit/axiom/native_decide,
# every theorem depends only on propext, Classical.choice and Quot.sound, and the axiom report
# (axioms.out) equals the recorded one (axioms.txt).
set -euo pipefail
cd "$(dirname "$0")"
rm -rf .lake
if grep -n -E '\b(sorry|admit|native_decide)\b|^axiom ' Section7/GroupTheory.lean; then
  echo "FORBIDDEN TOKEN FOUND"; exit 1; fi
lake exe cache get
lake build
lake env lean Axioms.lean | tee axioms.out
n=$(grep -c "depends on axioms" axioms.out)
bad=$(grep "depends on axioms" axioms.out | grep -v -E "axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" || true)
if [ -n "$bad" ] || [ "$n" -ne 30 ]; then echo "AXIOM CHECK FAILED ($n lines)"; echo "$bad"; exit 1; fi
if ! cmp -s axioms.out axioms.txt; then echo "AXIOM REPORT DIFFERS FROM THE RECORDED axioms.txt"; exit 1; fi
echo "LEAN: BUILD OK; $n theorems, standard axioms only; axiom report identical to axioms.txt"
