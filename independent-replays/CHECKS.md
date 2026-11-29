# Checking the replays

## Verify the published records

Run from the directory containing this file. Python 3.11 or later and GNU coreutils suffice. This checks file integrity and recalculates the recorded coverage. Lean execution is a separate step.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -IB tools/check_records.py
```

The provenance table gives digests and extraction notes for 16 selected input records. During packaging, the record checker rejected a failed bridge row. The DetDLP linker rejected an incorrect input digest when it read the public source. The record checker also rejected failed, duplicated or missing Xu rows and a false stock pass for the Frobenius module. [Record provenance](records/provenance.tsv) · [Negative controls](records/release-negative.log)

The maintainers report that the packaging checks used one CPU, a 6 GiB cap, zero swap and offline Lean. The smoke log lists the accepted targets. [Smoke log](records/release-smoke.log)

| Release check | Result |
|---|---|
| Compile and stock-check each of the three shipped Lean utilities from clean source copies. Run `#print axioms main` separately. | All three passed and printed the usual three axioms. These are inspection programs. [Log](records/tools.log) |
| Verify all 5,510 Dedekind and 3,214 Xu source hashes. Rebuild the Dedekind solution wrapper and one Xu module. | Their named checks passed. The fresh Dedekind wrapper matched the original object SHA-256, `a30a262651921b32503ec9fd91be660b4e0941989c97179368267f9da42cb636`. [Smoke tests](records/release-smoke.log) · [Source pins](records/pins.tsv) |
| Print both Dedekind endpoint axiom lists and repeat all eleven declaration comparisons. Run the visibility driver on all three original exceptions. | The lists, comparisons and local declaration counts matched. The shipped comparison reads the declaration tables of three objects. [Comparison](records/dedekind/release-comparison.log) · [Driver log](records/dedekind/visible-replay.log) |
| Exercise the Xu comparator locally with a matching conditional fixture and a deliberately changed set. | It accepted the first type and rejected the changed set. The actual Xu target comparison and its axioms come from the second machine. [Local controls](records/release-smoke.log) · [Actual target](records/xu/endpoints.log) |
| Check all 786 public proof inputs and 30 public templates against archived responses for their pinned URLs. Regenerate the project and rebuild the root using existing compiled imports. | All input and linked source hashes matched. The rebuilt root reproduced object SHA-256 `f25d237676f40d3b2d155b299657b51916b6c7f65117f3b2301f8ff7e4a141de`. Its named kernel check passed. [Linkage](records/detdlp/linkage.jsonl) · [Smoke tests](records/release-smoke.log) |
| Compile 30 fresh assignments of the proved constants to the public template types. | All 30 match the original expression/conversion classification, including conversion for Theorem 1.1. [Fresh results](records/detdlp/release-comparisons.log) · [Original results](records/detdlp/comparisons.tsv) |
| Compare the GPL source snapshot and package A with their manifests. Reconcile 270 checker rows with both object lists and 120 axiom rows with the environment audit. | All 320 source files and 36 package-A files matched. All checker names and axiom sets reconciled. [Source hashes](records/bridge/sources.sha256) · [Package A](records/bridge/package-a.sha256) · [Comparison](records/bridge/comparison.tsv) |

## Run Lean offline

Use Linux, Bash, Git, util-linux, Bubblewrap, a pinned Lean toolchain and prebuilt packages. The launcher requires permission to create user and network namespaces. The systemd launcher also requires a working user manager with memory-controller delegation. The tables identify the upstream commits, Lean versions, executable digests and Mathlib umbrella-object digests used for comparison. Each pinned Mathlib checkout’s `lake-manifest.json` identifies its own dependencies. Supply their compiled libraries under Mathlib’s `.lake/packages` or as siblings of the Mathlib checkout. [Git pins](records/pins.tsv) · [Toolchains](records/toolchains.tsv)

Fetch the listed source checkouts and caches before starting the offline steps. Check out the full revisions in the pin table. Use a fresh workspace for each run. The public driver never invokes Lake or compiles a missing Mathlib module. It verifies the Mathlib Git revision, the reported Lean version and each selected project source digest before compilation. During a module build, the driver mounts sources, libraries and earlier objects read-only. The compiler writes to private temporary storage and its output directory. [Driver](tools/replay.py)

In the commands below, set `P` to this package’s absolute path. Set `TC` to the toolchain directory and `ML` to the prebuilt Mathlib checkout for the selected project. Set `SRC` to the source directory described below. Choose an unused directory name for `OBJ`. Set `CPU` to one available logical CPU and `LIMIT` to your available memory budget, for example `6G` for focused checks. A full stock replay can need much more. Run one replay at a time.

Compare the following SHA-256 values with the row for your project. The Mathlib digest covers the umbrella object. [Toolchain digests](records/toolchains.tsv)

```bash
sha256sum "$TC/bin/lean" "$TC/bin/leanchecker" "$ML/.lake/build/lib/lean/Mathlib.olean"
```

This Bash function sets a cgroup limit with no swap. The original release checks used an enclosing capped scope with the same limits.

```bash
P=$(pwd -P)
bounded() {
  systemd-run --user --scope --quiet --collect \
    -p MemoryMax="$LIMIT" -p MemorySwapMax=0 \
    taskset -c "$CPU" env OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1 "$@"
}
replay() {
  bounded python3 -IB "$P/tools/replay.py" "$PROJECT" "$@" \
    --toolchain "$TC" --mathlib "$ML" --objects "$OBJ"
}
```

If an enclosing job already enforces the chosen memory cap and zero swap, use this definition of `bounded` in the same shell.

```bash
bounded() {
  taskset -c "$CPU" env OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1 "$@"
}
```

`build` requires a new object directory and processes the source manifest in dependency order. `kernel` checks one named module per process. Its default target list follows each report. With `--module NAME`, it checks only that entry. `inspect` compares the endpoints. Commands exit nonzero on an error. To retry a stock check, keep the complete object directory and run `kernel` with the module name and adequate memory. Preserve stdout, stderr and the exit status for each run. [Driver](tools/replay.py)

### Cureton–Thorner

Use the DedekindZetaZeroFree checkout as `SRC`. Keep its vendored class-field theory directory in place. Select Lean 4.36.0 and Mathlib `fc4f59e5`. The manifest includes the independent challenge as a separate root. [Source hashes](records/dedekind/sources.jsonl)

```bash
PROJECT=dedekind
replay build --sources "$SRC"
replay inspect
replay kernel --module DedekindZetaSolution
replay visible --module ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius
replay kernel
```

The last command requests stock coverage of all 5,510 modules. For a bounded comparison on existing objects, set `OBJ` to their directory and start with `inspect`. A fresh single-module rebuild can use `build --module NAME --sources "$SRC" --imports "$PREREQUISITES"` with a new `OBJ`. To stock-check the rebuilt module, make its new object parts and all its prerequisites visible together under `OBJ`. Disclose the existing imports when reporting that result. [Resource limits observed](records/dedekind/REPORT.md)

### Xu

Use Lean 4.34.1 and Mathlib `d13f23b7`. Create one directory per pinned source under `SRC`. Use the package names in the pin table. Name Xu’s checkout `artin-xu`. Expose the `lean` subdirectory of the OpenAI checkout as `OAI`. For example, a directory symlink works. Keep all source checkouts clean before applying the following compatibility patches. Use the pinned OpenAI files without modification. [Pins](records/pins.tsv) · [Patch hashes](records/xu/patches.sha256)

```bash
(cd "$SRC/OAI/patches" && sha256sum --quiet -c "$P/records/xu/patches.sha256")
for name in ClassFieldTheory PrimeNumberTheoremAnd AINTLIB rellich-kondrachov; do
  git -C "$SRC/$name" apply "$SRC/OAI/patches/$name-lean4341.patch" || exit 1
done
PROJECT=xu
replay build --sources "$SRC"
replay inspect
replay kernel
```

The kernel default selects exactly the 1,684 rows belonging to `ArtinPrimitiveRoots`. The checker receives a unique basename for each selected set of object parts. Prefix matches cannot add a child module. Compare positive results to the build and stock records separately. [Build ledger](records/xu/compile.tsv) · [Stock-check ledger](records/xu/kernel.tsv)

### DetDLP

Use Lean 4.33.1 and Mathlib `0df444a3`. Set `FORMALPEDIA` to the pinned upstream checkout. A sparse checkout need only contain the `upstream` paths in the linkage manifest and template table. `SRC` must be new. The linking tool verifies original and reconstructed bytes. Each two-integer entry copies a half-open byte range from that module’s public source. Strings supply linkage edits. An omitted parts list means an unchanged file. [Linkage manifest](records/detdlp/linkage.jsonl) · [Template hashes](records/detdlp/templates.tsv) · [Linker](tools/link_detdlp.py)

```bash
bounded python3 -IB "$P/tools/link_detdlp.py" "$FORMALPEDIA" "$SRC"
PROJECT=detdlp
replay build --sources "$SRC"
replay kernel
replay inspect --sources "$SRC"
```

The 30 new comparison fixtures are downstream consumers. Each introduces a local reference axiom to name the public type. Lean assigns the proved constant itself to that type and reports whether the expressions matched before conversion. No proof module imports the fixtures. Their source layout differs from the historical fixtures, whose digests are preserved separately. [Original fixtures](records/detdlp/comparisons.tsv) · [Release comparisons](records/detdlp/release-comparisons.log)

### GRH bridge

The bridge proof code and its build scripts belong to a separate GPL project. This release includes its historical checker results and hashes for 320 bridge-repository files and 36 package-A files. The procedure below requires a local copy of those historical inputs. For the published GPL revision, use the release-revision check after it. Set `GPL` to the bridge repository root and `PACKAGE_A` to a writable copy of the package-A code directory. Use absolute paths. [Historical source manifest](records/bridge/sources.sha256) · [Package-A manifest](records/bridge/package-a.sha256) · [GPL repository](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge)

```bash
(cd "$GPL" && sha256sum --quiet -c "$P/records/bridge/sources.sha256") || exit 1
(cd "$PACKAGE_A" && sha256sum --quiet -c "$P/records/bridge/package-a.sha256") || exit 1
```

A later documentation edit removed directory prefixes from ten diagnostic lines in the bridge’s `CHECKS.md`. That file alone differed among the 320 entries when the maintainers compared the staging copy with the replay manifest. [Documentation digests](records/bridge/documentation-change.tsv)

#### Release revision (published GPL tree)

The historical replay above needs the exact replay inputs. The published GPL revision differs from them in documentation only, and in the package-A pin. This separate check verifies a checkout of the published revision against the unchanged historical manifest plus a named delta. Five documentation files have new digests: the GPL root `README.md`, and the bridge's `README.md`, `CHECKS.md`, `DEFENSE-R2.md` and `AUTHORS.md`. The two Lake files, `code/lakefile.toml` and `code/lake-manifest.json`, must contain no `PACKAGE_A_COMMIT` placeholder, and must match their historical digests after the published package-A commit is replaced by that placeholder. Every other entry must be byte-identical. Set `A_COMMIT` to the full commit in the published `code/lakefile.toml`; omit it for an unpinned working copy. [Release delta](records/bridge/release-delta.tsv) · [Checker](tools/check_bridge_release.py)

```bash
A_COMMIT=$(sed -n '/^name = "grh_lean_consequences"$/,/^subDir/ s/^rev = "\([0-9a-f]\{40\}\)"$/\1/p' "$GPL/grh-lean-bach-bridge/code/lakefile.toml")
python3 -IB "$P/tools/check_bridge_release.py" "$GPL" $A_COMMIT || exit 1
(cd "$PACKAGE_A" && sha256sum --quiet -c "$P/records/bridge/package-a.sha256") || exit 1
```

This check binds the published sources to the replayed ones. It does not repeat the Lean replay. To replay the published revision itself, run the bridge's own release gate (`scripts/release-gate.sh`), which fetches the pinned package A. The historical recipe below stays the record of what the two machines replayed.

After both historical manifests pass, copy the bridge directory to a temporary directory outside every Git worktree. Set `REPLAY_TMP` to its writable parent outside every Git worktree. Install Elan and Lean 4.35.0 before entering the offline environment. Put Elan on `PATH`.

```bash
BRIDGE_WORK=$(mktemp -d -p "$REPLAY_TMP") || exit 1
cp -a "$GPL/grh-lean-bach-bridge" "$BRIDGE_WORK/bridge" || exit 1
cd "$BRIDGE_WORK/bridge" || exit 1
python3 -IB scripts/use-local-package-a.py "$PWD/code" "$PACKAGE_A" || exit 1
bash scripts/check-package-a.sh "$PACKAGE_A" || exit 1
```

Place the pinned grh-lean and Rudich–Rousseau checkouts in the copy’s `code/.lake/packages` as `GRH` and `SubexponentialDeterministicFactoring`. Set `MATHLIB_PKGS` to the directory holding the prebuilt Mathlib family at the manifest revisions. Set `GRH_LAKE` to the prebuilt `grh-compact/.lake` directory. Use absolute paths for both. Choose a memory cap adequate for the largest historical stock check, which reached 81.5 GiB RSS. [Dependency pins](records/pins.tsv) · [Module timings and RSS](records/bridge/kernel.tsv)

```bash
bounded env CHECKERS=1 THREADS=1 MATHLIB_PKGS="$MATHLIB_PKGS" GRH_LAKE="$GRH_LAKE" \
  GRH_LAKE_DIGEST=58072010cf6d59c908f0611709eaca6f54ebb193122e4036d09660473dfae51a \
  bash scripts/sbx-build.sh build || exit 1
cmp code/.lake/checks/axioms.txt "$P/records/bridge/axioms.log"
```

The original second-machine run used a disconnected network namespace and Landlock. The GPL build script uses Bubblewrap and needs permission for its network setup. Compare the accepted module names and printed axiom records. Three bridge object hashes differed between the original successful runs. [Cross-machine comparison](records/bridge/comparison.tsv)
