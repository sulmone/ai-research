# Shared setup for the offline compiler and named kernel checks.
make_box() {
    local tc pkg rev lib
    tc=$(realpath "$LEAN_TOOLCHAIN_DIR")
    box=(unshare -Urn -- bwrap --unshare-all --share-net --die-with-parent --new-session --clearenv
         --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64
         --ro-bind /etc/ld.so.cache /etc/ld.so.cache --proc /proc --dev /dev --tmpfs /tmp
         --ro-bind "$tc" /tc --setenv PATH /tc/bin:/usr/bin:/bin
         --setenv LEAN_NUM_THREADS 1 --setenv OMP_NUM_THREADS 1)
    "${box[@]}" lean --version | grep -F '4.33.1' | grep -F '819816b2e0a3'
    mathpath=''
    while read -r pkg rev; do
        test "$(git --no-optional-locks -C "$MATHLIB_PACKAGES/$pkg" rev-parse HEAD)" = "$rev"
        lib="$MATHLIB_PACKAGES/$pkg/.lake/build/lib/lean"
        if [[ -d $lib ]]; then
            box+=(--ro-bind "$(realpath "$lib")" "/libs/$pkg")
            mathpath="${mathpath:+$mathpath:}/libs/$pkg"
        fi
    done < <(python3 -IB -c 'import json; print("\n".join(p["name"]+" "+p["rev"] for p in json.load(open("pins/lake-manifest.json"))["packages"]))')
    echo '35ab1ec9b0fad25ed6f1f267d045812c90505d81472bcaafb6b93d0e05938ff7  Mathlib.olean' | (cd "$MATHLIB_PACKAGES/mathlib/.lake/build/lib/lean" && sha256sum --quiet -c -)
}
