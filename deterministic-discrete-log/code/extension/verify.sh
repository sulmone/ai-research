#!/bin/sh
# Replay the extension-field wire tests and compare each output byte for byte.
# Usage: code/extension/verify.sh [all|exhaustive|literal]   (default: all)
# Needs Python 3.10 or later. The literal mode also needs Bubblewrap (bwrap)
# and libseccomp.so.2, and the published graph module
# code/bilinear/reviewer/literal/graph.py (override with GRAPH=/path/graph.py).
# Typical run time on one core: about 25 s (exhaustive) and 10 s (literal).
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
mode=${1:-all}
graph=${GRAPH:-$here/../bilinear/reviewer/literal/graph.py}
graph_sha=033335eb43e563f856490d06b6d353c13df66730e2977cd9d0d3313193bd3cc3
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here/wire_test.py" "$here/literal_test.py" "$work/"
export OMP_NUM_THREADS=1 LC_ALL=C
failed=0

exhaustive() {
    if (cd "$work" && python3 -IB wire_test.py > exhaustive.txt 2> err.txt) &&
       cmp -s "$work/exhaustive.txt" "$here/EXPECTED-exhaustive.txt"; then
        echo "MATCH wire_test.py EXPECTED-exhaustive.txt"
    else
        echo "FAIL  wire_test.py EXPECTED-exhaustive.txt" >&2; cat "$work/err.txt" >&2; failed=1; return
    fi
    # Columns from the right: pairs orbit_reps members wrapped positive_zero.
    totals=$(awk 'NR > 1 { f++; pairs += $(NF-4); mem += $(NF-2); wrap += $(NF-1); zero += $NF }
                  END { printf "%d %d %d %d %d", f, pairs, mem, wrap, zero }' "$work/exhaustive.txt")
    set -- $totals
    echo "      fields=$1 unit_pairs=$2 members=$3 wrapped_queries=$4 positive_zero_queries=$5"
    if [ "$1 $2 $3 $4 $5" = "16 6292076 2757676 171455 9158" ]; then
        echo "MATCH summary counts (16 fields, 6,292,076 unit pairs)"
    else
        echo "FAIL  summary counts" >&2; failed=1
    fi
}

literal() {
    if ! command -v bwrap > /dev/null 2>&1; then
        echo "FAIL  literal mode needs bwrap" >&2; failed=1; return
    fi
    if ! [ -f "$graph" ] || [ "$(sha256sum "$graph" | cut -d' ' -f1)" != "$graph_sha" ]; then
        echo "FAIL  graph module missing or hash differs: $graph" >&2; failed=1; return
    fi
    # literal_test.py expects /graph.py and /wire_test.py at the root of a
    # read-only sandbox, and itself denies new sockets with seccomp.
    if bwrap --die-with-parent --new-session --unshare-net \
           --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
           --ro-bind "$graph" /graph.py \
           --ro-bind "$work/literal_test.py" /literal_test.py \
           --ro-bind "$work/wire_test.py" /wire_test.py \
           --clearenv --setenv LC_ALL C --setenv OMP_NUM_THREADS 1 \
           /usr/bin/python3 -IB /literal_test.py > "$work/literal.txt" 2> "$work/err.txt" &&
       cmp -s "$work/literal.txt" "$here/EXPECTED-literal.txt"; then
        echo "MATCH literal_test.py EXPECTED-literal.txt"
    else
        echo "FAIL  literal_test.py EXPECTED-literal.txt" >&2; cat "$work/err.txt" >&2; failed=1
    fi
}

case "$mode" in
    all) exhaustive; literal ;;
    exhaustive) exhaustive ;;
    literal) literal ;;
    *) echo "usage: $0 [all|exhaustive|literal]" >&2; exit 2 ;;
esac
[ "$failed" -eq 0 ] && echo "All extension checks matched." || { echo "Some checks failed." >&2; exit 1; }
