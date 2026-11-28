#!/usr/bin/env bash
# Reconstruct pinned sources, then check an existing cache or build it in a new directory.
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
mode=${1:-}
if (( $# > 1 )) || [[ -n $mode && $mode != --pilot ]]; then
    echo 'usage: dependencies.sh [--pilot]' >&2
    exit 2
fi
: "${FORMALPEDIA_CHECKOUT:?Path to the pinned offline Formalpedia checkout}"
: "${DEPENDENCY_OUTPUT:?New output directory}"
: "${LEAN_TOOLCHAIN_DIR:?Path to Lean 4.33.1}"
: "${MATHLIB_PACKAGES:?Path to prebuilt packages}"
out=$(realpath -m "$DEPENDENCY_OUTPUT")
mkdir "$out"
source ./sandbox.sh
make_box
"${box[@]}" --ro-bind "$base" /recipe --ro-bind "$(realpath "$FORMALPEDIA_CHECKOUT")" /upstream \
        --bind "$out" /build python3 -IB /recipe/prepare.py /upstream /build/src
if [[ -z $mode && -n ${FORMALPEDIA_OBJECTS:-} ]]; then
    (cd "$FORMALPEDIA_OBJECTS" && sha256sum --quiet -c "$base/pins/dependencies.sha256")
    echo 'Matched 785 cached dependency objects.'
    exit
fi

mkdir "$out"/{objects,new,logs}
box+=(--ro-bind "$out/src" /src --ro-bind "$out/objects" /store
      --setenv LEAN_PATH "/store:$mathpath" --chdir /src)
if [[ $mode == --pilot ]]; then
    # Includes an accepted theorem as well as definitions.
    head -n 6 pins/dependency-order.txt > "$out/order"
else
    cp pins/dependency-order.txt "$out/order"
fi
while read -r module; do
    file=${module//./\/}
    name=${file##*/}
    "${box[@]}" --bind "$out/new" /new lean --trust=1 -j1 --root=/src \
          -o "/new/$name.olean" "$file.lean" > "$out/logs/$module.log" 2>&1 || { cat "$out/logs/$module.log" >&2; exit 1; }
    test -s "$out/new/$name.olean"
    mkdir -p "$out/objects/$(dirname "$file")"
    mv "$out/new/$name".* "$out/objects/$(dirname "$file")/"
    expected=$(awk -v path="$file.olean" '$2 == path {print $1}' pins/dependencies.sha256)
    actual=$(sha256sum "$out/objects/$file.olean")
    [[ ${actual%% *} = "$expected" ]] || { echo "dependency object mismatch: $module" >&2; exit 1; }
done < "$out/order"
echo "Compiled and matched $(wc -l < "$out/order") dependency objects."
