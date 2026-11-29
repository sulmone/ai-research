#!/bin/sh
# Replay the finite checks of the bilinear paper and compare each output byte for byte.
# Requires Python 3.10 or later and PARI/GP (gp) on PATH. With --pdf it also rebuilds
# both PDFs from paper/bilinear.tex with zero warnings and compares their extracted
# text with the staged PDFs (needs latexmk, pdfLaTeX, Poppler).
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp -R "$here/reviewer" "$here/audits" "$work/"
cd "$work"
export OMP_NUM_THREADS=1 LC_ALL=C
failed=0
run() { # script expected
    if python3 -IB "$1" > "$work/out.txt" 2> "$work/err.txt" && cmp -s "$work/out.txt" "$2"; then
        echo "MATCH $1 $2"
    else
        echo "FAIL  $1 $2" >&2; cat "$work/err.txt" >&2; failed=1
    fi
}
run reviewer/orthogonality.py            reviewer/EXPECTED-FIELD.txt
run reviewer/digits.py                   reviewer/EXPECTED-DIGITS.txt
run reviewer/multiplier.py               reviewer/EXPECTED-MULTIPLIER.txt
run reviewer/moment.py                   reviewer/EXPECTED-MOMENT.txt
run reviewer/literal/graph.py            reviewer/literal/EXPECTED-GRAPH.txt
run reviewer/literal/verify.py           reviewer/literal/EXPECTED.txt
run reviewer/literal/driver.py           reviewer/literal/EXPECTED-DRIVER.txt
run reviewer/follow-up/extension_check.py reviewer/follow-up/EXPECTED-EXTENSION.txt
run audits/filter/audit.py               audits/filter/EXPECTED-audit.txt
run audits/followup/check_f9.py          audits/followup/EXPECTED-check_f9.txt
run audits/gir/check.py                  audits/gir/EXPECTED-check.txt
run audits/gir/check_space.py            audits/gir/EXPECTED-check_space.txt
run audits/space-uniform/check_space.py  audits/space-uniform/EXPECTED-check_space.txt
run audits/ecdlp/check_chunks.py         audits/ecdlp/EXPECTED-check_chunks.txt
if [ "${1:-}" = --pdf ]; then
    paper="$here/../../paper"
    if sh "$paper/build-bilinear.sh" "$work/pdf" > "$work/build.txt" 2>&1; then
        for job in bilinear; do
            pdftotext -layout "$paper/$job.pdf" "$work/staged.txt"
            pdftotext -layout "$work/pdf/$job.pdf" "$work/rebuilt.txt"
            if cmp -s "$work/staged.txt" "$work/rebuilt.txt"; then
                echo "MATCH rebuilt $job.pdf text, no LaTeX warnings"
            else
                echo "FAIL  $job.pdf text differs" >&2; failed=1
            fi
        done
    else
        cat "$work/build.txt" >&2; echo "FAIL  PDF build" >&2; failed=1
    fi
fi
[ "$failed" -eq 0 ] && echo "All bilinear checks matched." || { echo "Some checks failed." >&2; exit 1; }
