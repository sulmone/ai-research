#!/usr/bin/env bash
# Execute inside a clean working directory. Supply pinned Lean artifacts for lean checks.
set -euo pipefail
notes=$(cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LC_ALL=C LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
finite() {
  local dir=$1 script=$2 expected=$3
  mkdir -p "$scratch/$dir"
  (
    cd "$scratch/$dir"
    cp "$notes/$dir/"*.py .
    python3 -B "$script" > actual.log
    cmp actual.log "$notes/$dir/$expected"
    if [[ $dir == isolation && $script == check.py ]]; then cmp directions-101.tsv "$notes/$dir/directions-101.tsv"; fi
  )
  echo "$dir/$expected matched"
}
papers() {
  local dir source run
  for entry in 'runs note' 'projection interface' 'barriers barriers' 'isolation note'; do
    read -r dir source <<<"$entry"
    mkdir -p "$scratch/$dir"
    cp "$notes/$dir/$source.tex" "$scratch/$dir/"
    (
      cd "$scratch/$dir"
      export SOURCE_DATE_EPOCH=1795824000 FORCE_SOURCE_DATE=1 TZ=UTC
      for run in 1 2; do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error "$source.tex" > "build-$run.log" || { cat "build-$run.log" >&2; exit 1; }
      done
      pdftotext "$source.pdf" actual.txt
      pdftotext "$notes/$dir/$source.pdf" expected.txt
      cmp expected.txt actual.txt
    )
    echo "$dir/$source.pdf text matched"
  done
}
lean_notes() {
  # LEAN_PATH must include the pinned prebuilt Mathlib and dependency object libraries.
  local dir module
  lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
  for entry in 'runs RunBounds' 'projection RootCertificate' 'barriers TwoHoles'; do
    read -r dir module <<< "$entry"
    mkdir -p "$scratch/$dir"
    (
      cd "$scratch/$dir"
      cp "$notes/$dir/$module.lean" .
      export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
      if ! lean -j1 --root=. -o "$module.olean" "$module.lean" > actual.log 2>&1; then
        cat actual.log >&2
        exit 1
      fi
      if ! leanchecker -v "$module" >> actual.log 2>&1; then
        cat actual.log >&2
        exit 1
      fi
      diff -u "$notes/$dir/lean.log" actual.log
    )
    echo "$dir/$module.lean axioms and kernel replay matched"
  done
}
case "${1:-all}" in
  finite|all)
    finite runs check.py checks.log
    finite projection check.py checks.log
    finite barriers checks.py exact-checks.txt
    finite barriers moments.py moment-checks.txt
    finite isolation check.py check.log
    finite isolation pin_depth.py pin-depth.log ;;
  lean|papers) ;;
  *) echo "usage: replay.sh [finite|papers|lean|all]" >&2; exit 2 ;;
esac
if [[ ${1:-all} == papers || ${1:-all} == all ]]; then papers; fi
if [[ ${1:-all} == lean || ${1:-all} == all ]]; then lean_notes; fi
