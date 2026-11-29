#!/bin/bash
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1
frozen=$(realpath ../../../publish/release-1.1/frozen)
ulimit -v 6291456
names=(fifteen sixteen seventeen eighteen nineteen twenty)
for i in "${!names[@]}"; do
    round=$((15 + i))
    taskset -c 74-75 unshare -Urn -- bwrap --die-with-parent --unshare-all --share-net --new-session \
        --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
        --dev /dev --proc /proc --tmpfs /tmp --chdir /tmp \
        --ro-bind "$frozen/ledger-r$round.py" /source.py --clearenv --setenv PATH /usr/bin \
        --setenv OMP_NUM_THREADS 1 python3 -IB -c \
        'import runpy,sys; runpy.run_path("/source.py")[sys.argv[1]]()' "round_${names[$i]}" >/dev/null
    echo "r$round passed"
done
