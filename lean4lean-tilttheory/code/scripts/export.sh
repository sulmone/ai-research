#!/bin/bash
# usage: export.sh OUT.ndjson MODULE DECL...   leanexport inside the sandbox (same environment as sandbox.sh)
# Targeted export of one declaration and all its dependencies:
#   export.sh out/before.ndjson Lib.PadicComparison.Primitive.PeriodCoefficients New.Variety.tiltTheory
# Solution export, as `lake comparator` makes it:
#   export.sh out/full.ndjson Main Quot Quot.mk Quot.lift Quot.ind riemannHypothesis riemannZeta_eq_zero_re \
#     LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive \
#     propext Quot.sound Classical.choice
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(realpath -m "$1"); shift; MOD=$1; shift
mkdir -p "$(dirname "$OUT")"
"$HERE/sandbox.sh" --rw-extra "$(dirname "$OUT")" -- \
  bash -c "ulimit -s unlimited; /usr/bin/time -v lake env leanexport $MOD -- $* > $OUT" > "$OUT.export.log" 2>&1
rc=$?; ls -la "$OUT"; exit $rc
