# Minimal reproducers

Two small Lean files that import only Mathlib. They were run on 2026-11-27 (CST, UTC−6) with Lean
v4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (the pins of `code/wrapper/`).
Each run has a record in `results/repro/` (one `.meta` per run: command, start, end, exit code,
GNU `time` output and the cgroup `memory.peak`; `.mem`: cgroup memory every 15 s; `.log`: output;
`.info`: the export and binary given to lean4lean). Digests: `results/repro/tool-hashes.txt`
(binaries), `results/repro/exports.sha256` (exports), `results/repro/sources.sha256` (the `.lean`
files). The record names are the run names; `l4l-ReproB-s409600-` ends in `-` because its
`recDepth` setting was empty.

| file | what it is |
|---|---|
| `ReproA.lean` | adds `reproA` (two different `Fact p.Prime` proofs) and the control `reproA_same` (one proof) with `addDecl` |
| `ReproA1.lean` | `ReproA.lean` without its last line: only `reproA` |
| `ReproA0.lean` | `ReproA.lean` without its second-to-last line: only `reproA_same` |
| `ReproB.lean` | a `module` file: one `grind` proof over `ℝ` with the numeral `1e6` |
| `ReproBnm.lean` | the same theorem without `module`/`public` |
| `scripts/` | copies of the run scripts that made the records (host paths replaced by variables) |

`ReproBnm.lean` differs from the file that was run only in its comment (lines 5 to 7).

**Re-run after packaging.** On 2026-11-27 from 19:38 (CST), 11 commands were run again on the
shipped files with `scripts/run.sh`, outside the sandbox, with Mathlib and its pinned dependencies
(built at the pin above) plus the local output folder on `LEAN_PATH`: `lean` on all five files,
`leanchecker` on `ReproA1` and `ReproB`, the three exports, and lean4lean on `ReproB` (records
`results/repro/rerun-*`). Each had the same outcome as its original, and the three exports are
byte-identical to the measured ones (`results/repro/rerun-exports-check.txt`). Not re-run:
lean4lean on `reproA` and on `reproA_same`, and `leanchecker ReproA0`.

## What the records show

The main runs (the other records are variants with the same outcome, listed by name in
`results/repro/`):

| run (record in `results/repro/`) | outcome | time | peak memory |
|---|---|---|---|
| `lean-ReproA`: `lean -o ReproA.olean ReproA.lean` | exit 0 | 7.4 s | 2.88 GB |
| `export-reproA`: `leanexport ReproA -- reproA` | written; its size, 205,851,057 B, is in `l4l-reproA.info` | 8.3 s | |
| `l4l-reproA`: `lean4lean --verbose --import reproA.ndjson`, cap 16 GiB | killed by the kernel OOM killer at the 16 GiB cap, no verdict | 6 min 51 s | last sample 17.04 GB |
| `l4l-reproA_same`: the same for `reproA_same` | exit 0, "checked 34271 declarations" | 1 min 14 s | 1.55 GB |
| `leanchecker-ReproA1`: `leanchecker ReproA1` (only `reproA`) | exit 0 | 2.2 s | 0.20 GB |
| `leanchecker-ReproA0`: `leanchecker ReproA0` (only `reproA_same`) | exit 0 | 1.9 s | 0.15 GB |
| `lean-ReproB`: `lean -o ReproB.olean ReproB.lean` | exit 0 | 0.8 s | |
| `lean-ReproBnm`: `lean ReproBnm.lean` | exit 1, `ReproBnm.lean:8:71: error: (kernel) deep recursion detected` | 1.1 s | |
| `lean-ReproBnm-tstack`: the same with `--tstack=400000` | the same error | 0.9 s | |
| `leanchecker-ReproB`: `leanchecker ReproB` | exit 1, "while replaying declaration '_private.ReproB.0.reproB._proof_1_1': (kernel) deep recursion detected" | 1 min 3 s | 9.09 GB |
| `chk-ReproB-409600`: the same with `ulimit -s unlimited` and `LEAN_STACK_SIZE_KB=409600` | the same error | 21 s | 3.81 GB |
| `chk-ReproB-4G`: the same with `LEAN_STACK_SIZE_KB=4194304` | killed by the kernel OOM killer at the 16 GiB cap, no verdict | 1 min 18 s | kernel: `anon-rss:16690396kB` at the kill; systemd: "13.0G memory peak" |
| `export-ReproB`: `leanexport ReproB -- reproB` | written; its size, 32,775,908 B, is in `l4l-ReproB.info` | 3.8 s | |
| `l4l-ReproB`: `lean4lean --verbose --import ReproB.ndjson` | exit 1, "at _private.ReproB.0.reproB._proof_1_1: (kernel) deep recursion detected" | 6.5 s | 0.32 GB |
| `l4l-ReproB-s409600-`: the same with `LEAN_STACK_SIZE_KB=409600` | the same error | 5.3 s | 0.31 GB |
| `l4l-ReproB-s409600-1000000`: also `--config:recDepth=1000000` | exit 134, "Stack overflow detected. Aborting." | 15 s | 3.27 GB |
| `l4l-reproA-head`: a local diagnostic executable, reported as built from lean4lean `master` 23fd0341 with a trace patch (binary and patch not shipped), on `reproA` | killed by the kernel OOM killer at the 16 GiB cap, no verdict | 7 min 25 s | last sample 16.94 GB |

Units and measurement: GB = 10^9 bytes, GiB = 2^30 bytes. Times are GNU `time`'s elapsed time, or
start to end for a killed run. Peak memory is the cgroup's `memory.peak` (bytes). GNU `time`'s
maximum RSS in these records is that of the sandbox wrapper, not of Lean, so it is not used. The three
OOM kills are recorded by systemd and by the kernel (`constraint=CONSTRAINT_MEMCG`, "Memory cgroup
out of memory: Killed process …"); these lines are quoted in the `.meta` of each run. All runs
had a 16 GiB cap (systemd `MemoryMax`, no swap; `mem=16G` in each `.meta`). `scripts/run.sh` also
ran every command with THP off (`nothp.py`) on 32 cores (`taskset -c 64-95`); these two settings
are not written into the `.meta`. `export-reproA` was made twice (18:58 and 19:05; both exports
have the digest in `exports.sha256`, and the prefix in `l4l-reproA.info`, written at 18:58, is the
same); its `.meta` is the second run's, and its `.mem` has one sample of each.

The same failure on the repository itself (`main` 8c828eda, unchanged, built in the same sandbox):
`leanchecker New.Determinant.Chain.Moduli` rejects
`_private.New.Determinant.Chain.Moduli.0.New.Data.quotientPair._proof_8` with the same message
(`leanchecker-moduli`, 1 min 9 s, 13.06 GB; again with `ulimit -s unlimited` and
`LEAN_STACK_SIZE_KB=400000`: `leanchecker-moduli-stack`, 22 s, 3.71 GB; with 409600:
`chk-Moduli-409600`, 25 s, 5.49 GB). The first line of `leanchecker-moduli.log` comes from a
`leanchecker --help` call in the same command (it is not a help text) and is not part of the
result. The option strings in the `leanchecker` binary are `--from-export`, `--verbose`, `--silent`
and `--fresh`; none sets a recursion limit or a stack size.

## How the records were made

In a sandbox without network (`scripts/sbx.sh`) over a built tree of the repository's `main`
8c828eda (the original runs). Its Lake environment provides Mathlib at the pin above. The reproducers import only
Mathlib. `scripts/run.sh` runs each command in a systemd scope with the cap and writes the `.meta`
and `.mem` files; `scripts/l4l.sh` runs the toolchain's bundled lean4lean in `bwrap`;
`scripts/lean.sh` and `scripts/export.sh` compile and export inside the sandbox. `scripts/l4l.sh`
also mounts the v4.36.0 toolchain and puts it on `PATH`; that was for a diagnostic lean4lean build,
used only by `l4l-reproA-head`. The other lean4lean records call the v4.37.0-rc1 binary by its full
path (see `bin=` in each `.info`). The exact command
of each run is the `cmd=` field of its `.meta`. Host paths in the records are replaced by
placeholders (`<elan>`, `<exports>`, `<scripts>`, `<sbx-out>`, `<sbx-src>`, `<sbx-tmp>`, `<scope>`).

## Commands (standalone)

The same steps with only the trusted Mathlib wrapper. We did not run this recipe as written (with
`lake exe cache get` and `lake env`); the re-run above did the same steps with Mathlib's built
files on `LEAN_PATH`, except lean4lean on `reproA` and on `reproA_same`.

```bash
PKG=$PWD; W=$PWD/work-repro; mkdir -p $W/out      # from the project folder
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1; export PATH=$TC/bin:$PATH
mkdir $W/wrap && cp $PKG/code/wrapper/lakefile.toml $PKG/code/wrapper/lean-toolchain \
  $PKG/code/wrapper/lake-manifest.json $W/wrap/ && (cd $W/wrap && lake exe cache get)
export LEAN_PATH=$(cd $W/wrap && lake env printenv LEAN_PATH):$W/out
cp $PKG/code/repro/*.lean $W/ && cd $W

# ReproB: build versus replay
lean -o out/ReproB.olean ReproB.lean            # expected: exit 0
lean ReproBnm.lean                              # expected: exit 1, 8:71 (kernel) deep recursion detected
leanchecker ReproB                              # expected: exit 1, ... '_private.ReproB.0.reproB._proof_1_1':
                                                #   (kernel) deep recursion detected
leanexport ReproB -- reproB > out/ReproB.ndjson
lean4lean --verbose --import out/ReproB.ndjson  # expected: exit 1, the same declaration and message

# ReproA: lean4lean memory (use a 16 GiB cap to reproduce the measured condition)
lean -o out/ReproA.olean ReproA.lean            # expected: exit 0
lean -o out/ReproA1.olean ReproA1.lean && leanchecker ReproA1     # expected: exit 0, seconds
leanexport ReproA -- reproA > out/reproA.ndjson
leanexport ReproA -- reproA_same > out/reproA_same.ndjson
systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 -- \
  lean4lean --verbose --import out/reproA.ndjson        # expected: killed at the cap, no verdict
lean4lean --verbose --import out/reproA_same.ndjson     # expected: exit 0, "checked 34271 declarations"
(cd out && sha256sum --check $PKG/results/repro/exports.sha256)
```

The export digests in `results/repro/exports.sha256` are those of the measured exports; the
re-run outside the sandbox gave the same digests.
