#!/bin/sh
# Rebuild the two certificate files that are stored in parts of at most 4,500,000 bytes
# (hnf.rows.gz and vector_residues.npy), then check each against its SHA-256 in manifest.json.
# Safe to run more than once: a file that already has the recorded digest is left alone.
# usage: sh assemble.sh        (from any directory; it works in its own directory)
# Exit 0 only if both files exist with the digests recorded in manifest.json.
set -eu
dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd -- "$dir"

digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | cut -d' ' -f1
    else
        shasum -a 256 "$1" | cut -d' ' -f1
    fi
}

expected() {
    # the value of "NAME": "HEX" in manifest.json
    sed -n "s/^[[:space:]]*\"$1\": \"\([0-9a-f]\{64\}\)\".*/\1/p" manifest.json
}

for name in hnf.rows.gz vector_residues.npy; do
    want=$(expected "$name")
    if [ -z "$want" ]; then
        echo "assemble.sh: no digest for $name in manifest.json" >&2
        exit 1
    fi
    if [ -f "$name" ] && [ "$(digest "$name")" = "$want" ]; then
        echo "$name: present, digest matches manifest.json"
        continue
    fi
    set -- "$name".part-[0-9][0-9]
    if [ ! -f "$1" ]; then
        echo "assemble.sh: no parts found for $name" >&2
        exit 1
    fi
    tmp="$name.assemble.$$"
    trap 'rm -f -- "$tmp"' EXIT INT TERM
    # the shell expands part-00, part-01, ... in sorted order
    cat -- "$@" > "$tmp"
    got=$(digest "$tmp")
    if [ "$got" != "$want" ]; then
        rm -f -- "$tmp"
        echo "assemble.sh: $name from $# parts has SHA-256 $got, manifest.json records $want" >&2
        exit 1
    fi
    mv -f -- "$tmp" "$name"
    trap - EXIT INT TERM
    echo "$name: rebuilt from $# parts, digest matches manifest.json"
done
