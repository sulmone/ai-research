#!/bin/sh
# Build paper/bilinear.pdf.
# Usage: paper/build-bilinear.sh [output-directory]   (default: a temporary directory)
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
out=${1:-$(mktemp -d)}
mkdir -p "$out"; cd "$out"
cp "$src/bilinear.tex" .
latexmk -norc -pdf -no-shell-escape -halt-on-error -interaction=batchmode bilinear.tex > latexmk-main.log 2>&1 || { cat latexmk-main.log >&2; exit 1; }
for job in bilinear; do
    if grep -E 'Warning|Overfull|Underfull|Undefined control sequence|undefined' "$job.log"; then
        echo "Warnings in $job.log" >&2; exit 1
    fi
done
echo "Built $out/bilinear.pdf"
