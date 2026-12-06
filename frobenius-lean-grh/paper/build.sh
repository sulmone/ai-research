#!/usr/bin/env bash
# Build the paper three times into paper/build and print the warnings of the last run.
set -u
cd "$(dirname "$0")"
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex > build/run$i.out 2>&1
  echo "run $i exit $?"
done
echo "--- warnings in build/main.log (last run) ---"
grep -n -E "Warning|Overfull|Underfull|Undefined|undefined|multiply|Missing|^!" build/main.log | head -n 80
echo "--- pages ---"
grep -E "Output written" build/main.log
