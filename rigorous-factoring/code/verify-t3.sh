#!/usr/bin/env bash
# Check the release 2.0 (T3) files:
#   1. the frozen files against frozen/SHA256SUMS;
#   2. each frozen ledger and the frozen checker, run with python3 -I,
#      against the output recorded by its independent audit;
#   3. the T3 paper, rebuilt from TeX, against the shipped PDF's text.
# Pass --no-pdf to skip step 3.
set -euo pipefail

pdf=1
case "${1:-}" in
  --no-pdf) pdf=0 ;;
  "") ;;
  *) echo "Usage: $0 [--no-pdf]" >&2; exit 2 ;;
esac

cd -- "$(dirname -- "$0")/.."
root=$PWD
(cd frozen && sha256sum --quiet -c SHA256SUMS)
echo "frozen/SHA256SUMS: all $(wc -l < frozen/SHA256SUMS) files matched"

work=$(mktemp -d)
echo "Reproduction outputs: $work"

# name  frozen source  entry point ("-" runs the whole script)
runs=(
  "ledger-r09     ledger-c2.15463.py     -"
  "check-sol-r09  check-sol-c2.15463.py  -"
  "ledger-r11     ledger-r11.py          -"
  "ledger-r12     ledger-r12.py          -"
  "ledger-r13     ledger-r13.py          -"
  "ledger-r14     ledger-r14.py          -"
  "ledger-r15     ledger-r15.py          -"
  "ledger-r16     ledger-r16.py          -"
  "ledger-r17     ledger-r17.py          -"
  "ledger-r18     ledger-r18.py          -"
  "ledger-r19     ledger-r19.py          -"
  "ledger-r20     ledger-r20.py          -"
  "ledger-r21     ledger-r21.py          round_twenty_one"
  "ledger-r22     ledger-r22.py          round_twenty_two"
  "ledger-r23     ledger-r23.py          round_twenty_three"
  # The r44 files are cumulative. Six entry points reproduce the outputs that
  # the r41-r44 audits recorded from their own snapshots.
  "check-sol-r41  check-sol-r44.py       verify_round_forty_one"
  "ledger-r42     ledger-r44.py          round_forty_two"
  "check-sol-r42  check-sol-r44.py       verify_round_forty_two"
  "ledger-r43     ledger-r44.py          round_forty_three"
  "ledger-r44     ledger-r44.py          round_forty_four"
  "check-sol-r44  check-sol-r44.py       verify_round_forty_four"
)
for spec in "${runs[@]}"; do
  read -r name source entry <<< "$spec"
  # Run from an empty directory so that no local module can shadow the standard library.
  if [[ $entry == - ]]; then
    (cd "$work" && python3 -I "$root/frozen/$source") > "$work/$name.out"
  else
    (cd "$work" && python3 -I -c 'import runpy, sys; runpy.run_path(sys.argv[1])[sys.argv[2]]()' \
      "$root/frozen/$source" "$entry") > "$work/$name.out"
  fi
  cmp "$work/$name.out" "code/checks-t3/$name.out"
  label=$source
  [[ $entry == - ]] || label="$source:$entry"
  echo "$name: $label output matched ($(wc -c < "$work/$name.out") bytes)"
done

if (( pdf )); then
  mkdir "$work/paper-t3"
  cp -r paper-t3/. "$work/paper-t3/"
  rm "$work/paper-t3/paper.pdf"
  (cd "$work/paper-t3" && latexmk -norc -pdf -no-shell-escape -halt-on-error -interaction=batchmode paper.tex > latexmk.log 2>&1)
  pdftotext -layout paper-t3/paper.pdf "$work/paper.shipped.txt"
  pdftotext -layout "$work/paper-t3/paper.pdf" "$work/paper.rebuilt.txt"
  cmp "$work/paper.shipped.txt" "$work/paper.rebuilt.txt"
  if grep -E 'LaTeX Warning|Overfull|Undefined control sequence' "$work/paper-t3/paper.log"; then
    exit 1
  fi
  echo "paper-t3: rebuilt PDF text matched the shipped PDF"
fi
echo "Frozen digests, 17 ledger outputs and 4 checker outputs matched."
