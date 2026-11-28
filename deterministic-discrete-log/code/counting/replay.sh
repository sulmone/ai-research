#!/usr/bin/env bash
# Rebuild the release modules from source, then compare the compiler and kernel output.
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
: "${LEAN_TOOLCHAIN_DIR:?Path to the Lean 4.33.1 toolchain}"
: "${MATHLIB_PACKAGES:?Path to the compiled package checkouts listed in pins/lake-manifest.json}"
: "${FORMALPEDIA_OBJECTS:?Path to the reconstructed dependencies; see README.md}"
: "${REPLAY_OUTPUT:?New output directory for this run}"
out=$(realpath -m "$REPLAY_OUTPUT")
mkdir "$out"
mkdir -p "$out"/{objects,new,logs}
cp -R src "$out/src"
# Use only exact pinned inputs; the external cache may include unrelated modules.
(cd "$FORMALPEDIA_OBJECTS" && sha256sum --quiet -c "$base/pins/dependencies.sha256")
source ./sandbox.sh
make_box
# Lean selects a directory for an entire top-level namespace. Put the pinned
# dependencies and the fresh theorem in the same visible Theorems directory.
mkdir -p "$out/objects"/{Definitions,Theorems}
while read -r _ file; do
    ln -s "/external/$file" "$out/objects/$file"
done < pins/dependencies.sha256
lookup=/objects:$mathpath
box+=(--ro-bind "$out/src" /src --ro-bind "$out/objects" /objects
      --ro-bind "$(realpath "$FORMALPEDIA_OBJECTS")/Definitions" /external/Definitions
      --ro-bind "$(realpath "$FORMALPEDIA_OBJECTS")/Theorems" /external/Theorems
      --setenv LEAN_PATH "$lookup" --chdir /src)
while read -r module; do
    file=${module//./\/}
    mkdir -p "$out/new/$(dirname "$file")"
    "${box[@]}" --bind "$out/new" /new lean --trust=1 -j1 --root=/src \
        -o "/new/$file.olean" "$file.lean" > "$out/logs/$module.compile" 2>&1 || { cat "$out/logs/$module.compile" >&2; exit 1; }
    test -s "$out/new/$file.olean"
    mkdir -p "$out/objects/$(dirname "$file")"
    mv "$out/new/$file".* "$out/objects/$(dirname "$file")/"
    "${box[@]}" leanchecker -v "$module" > "$out/logs/$module.kernel" 2>&1
    grep -Fx "replaying $module" "$out/logs/$module.kernel"
    if grep -E 'warning:|sorryAx' "$out/logs/$module.compile"; then exit 1; fi
    cmp "$out/logs/$module.compile" "logs/expected/$module.compile"
    cmp "$out/logs/$module.kernel" "logs/expected/$module.kernel"
done < modules.txt
