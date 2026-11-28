#!/bin/sh
# Build paper.pdf from paper.tex (needs pdflatex, bibtex and latexmk).
# The figure figures/barriers.pdf is generated from figures/barriers.d2 with d2
# (https://d2lang.com) when it is missing; the SVG next to it is the same rendering.
set -e
cd "$(dirname "$0")"
if [ ! -f figures/barriers.pdf ]; then
  if command -v d2 >/dev/null 2>&1; then
    (cd figures && d2 barriers.d2 barriers.pdf)
  else
    echo "figures/barriers.pdf is missing and d2 is not on PATH" >&2
    exit 1
  fi
fi
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
