#!/usr/bin/env bash
set -euo pipefail

if (( $# > 1 )); then
  echo "Usage: $0 [KeyBreak-PDF]" >&2
  exit 2
fi
if (( $# == 1 )); then
  digest=$(sha256sum < "$1")
  [[ ${digest%% *} == 2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9 ]] || {
    echo "KeyBreak PDF digest mismatch" >&2
    exit 1
  }
  echo "KeyBreak PDF digest matched"
fi

cd -- "$(dirname -- "$0")/.."
sha256sum --quiet -c SHA256SUMS
work=$(mktemp -d)
echo "Reproduction logs: $work"
for script in code/checks/*.py; do
  log=${script##*/}
  log=${log%.py}.log
  python3 -I "$script" > "$work/$log"
  cmp "$work/$log" "code/checks/$log"
done
code/checks/check.sh > "$work/kernel.log" 2>&1
cmp "$work/kernel.log" code/checks/kernel.log

for title in paper supplement-two-widths; do
  cp "paper/$title.tex" "$work/"
  (cd "$work" && latexmk -norc -pdf -no-shell-escape -halt-on-error -interaction=batchmode "$title.tex" > "$title.latexmk.log" 2>&1)
  pdftotext -layout "paper/$title.pdf" "$work/$title.shipped.txt"
  pdftotext -layout "$work/$title.pdf" "$work/$title.rebuilt.txt"
  cmp "$work/$title.shipped.txt" "$work/$title.rebuilt.txt"
  if grep -E 'LaTeX Warning|Overfull|Undefined control sequence' "$work/$title.log"; then
    exit 1
  fi
done
echo "Nine arithmetic logs, the Lean kernel log and the text of both rebuilt PDFs matched."
