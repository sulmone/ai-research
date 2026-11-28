#!/bin/sh
set -eu
paper_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"

for script in check schedule guard-check polyspace; do
    python3 -IB "$paper_dir/checks/$script.py" > "$script.log"
    cmp "$script.log" "$paper_dir/checks/$script.log"
    echo "Matched $script.log"
done

checks="$paper_dir/../code/one-sixth"
for script in check incidence kernel; do
    python3 -IB "$checks/$script.py" > "$script.log"
    cmp "$script.log" "$checks/$script.log"
    echo "Matched one-sixth/$script.log"
done

for manuscript in paper one-sixth; do
    cp "$paper_dir/$manuscript.tex" .
    latexmk -norc -pdf -no-shell-escape -halt-on-error -interaction=batchmode "$manuscript.tex" > latexmk.log 2>&1 || {
        cat latexmk.log >&2
        exit 1
    }
    if grep -E 'LaTeX Warning|Overfull|Undefined control sequence' "$manuscript.log"; then
        exit 1
    fi
    pdftotext -layout "$paper_dir/$manuscript.pdf" staged.txt
    pdftotext -layout "$manuscript.pdf" rebuilt.txt
    cmp staged.txt rebuilt.txt
    echo "Matched rebuilt $manuscript.pdf text"
done
