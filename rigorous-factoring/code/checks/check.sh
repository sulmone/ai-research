#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
obj=$(mktemp -d)
trap 'rm -rf -- "$obj"' EXIT
cd "$src"
export LEAN_PATH="$obj"
export LEAN_NUM_THREADS=1
lean -j1 -M 1300 --root=. -o "$obj/Admission.olean" Admission.lean
leanchecker Admission
