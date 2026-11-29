#!/bin/sh
# Rebuild guards.tsv from guards.tsv.gz and check both against their SHA-256 in manifest.json.
# (Same convention as ecdlp-barriers/code/v33/membership/certificate/assemble.sh.)
# Safe to run more than once: a guards.tsv that already has the recorded digest is left alone.
# usage: sh assemble.sh        (from any directory; it works in its own directory)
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

want_gz=$(expected guards.tsv.gz)
want=$(expected guards.tsv)
if [ -z "$want_gz" ] || [ -z "$want" ]; then
    echo "assemble.sh: missing digest in manifest.json" >&2
    exit 1
fi
if [ -f guards.tsv ] && [ "$(digest guards.tsv)" = "$want" ]; then
    echo "guards.tsv: present, digest matches manifest.json"
    exit 0
fi
got=$(digest guards.tsv.gz)
if [ "$got" != "$want_gz" ]; then
    echo "assemble.sh: guards.tsv.gz has SHA-256 $got, manifest.json records $want_gz" >&2
    exit 1
fi
tmp="guards.tsv.assemble.$$"
trap 'rm -f -- "$tmp"' EXIT INT TERM
gzip -dc guards.tsv.gz > "$tmp"
got=$(digest "$tmp")
if [ "$got" != "$want" ]; then
    echo "assemble.sh: guards.tsv from guards.tsv.gz has SHA-256 $got, manifest.json records $want" >&2
    exit 1
fi
mv -f -- "$tmp" guards.tsv
trap - EXIT INT TERM
echo "guards.tsv: rebuilt from guards.tsv.gz, digest matches manifest.json"
