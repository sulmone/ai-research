#!/bin/sh
# Build paper.pdf from paper.tex and refs.bib (needs pdflatex, bibtex and latexmk).
# Usage: sh paper/build.sh   (from the project root, or from any directory)
set -e
cd "$(dirname "$0")"
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
