# Build the r10–r23 ledger certificates

This folder holds the Lean source of the exact rational certificates for rounds 10–23, with the recorded outputs. Build artifacts are not included. [Result](RESULT.md) · [Read a certificate](README.md) · [Open proofs](SORRIES.md)

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` ([lakefile.toml](lakefile.toml)) |

`lake update` resolves Mathlib's own dependencies from Mathlib's manifest at that commit (batteries `66e46918`, aesop `4a174c49`, Qq `dce0ad79`, proofwidgets `df72b022`, plausible `dfa4f381`, importGraph `a41f0e9a`, LeanSearchClient `d6b4c7be`, Cli `c24fe607`).

## Steps

Run these commands from this folder. They need network access the first time. `Round10.lean` imports the r09 `Ledger` module, which has the same name as this folder's `Ledger.lean`. So it is checked in the r09 package [../lean-ledger/](../lean-ledger/). Build that package first, as in its [BUILD.md](../lean-ledger/BUILD.md).

```sh
(cd ../lean-ledger && lake update mathlib && lake exe cache get && lake build)
lake update
lake exe cache get
lake build
mkdir -p axioms
(cd ../lean-ledger && lake env lean ../lean-ledgers-r10-r23/Round10.lean) > axioms/Round10.log
while read -r m; do [ "$m" = Round10 ] || lake env lean "$m.lean" > "axioms/$m.log"; done < modules.txt
while read -r m; do python3 -IB axiom_check.py "$m"; done < modules.txt
while read -r m; do cat "axioms/$m.log"; done < modules.txt | cmp - AXIOMS.txt
```

`lake build` checks the 69 modules other than `Round10`. Each module ends with `#print axioms` lines. The loops write them to `axioms/`. `axiom_check.py` rejects any report that is incomplete or lists an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The last line compares the reports with the recorded [AXIOMS.txt](AXIOMS.txt).

## Changes from the recorded tree

The recorded build compiled the 70 modules one at a time with `lean -o`, under a host launcher with a memory cap and no network. It compiled `Round10` against a byte-identical copy of the r09 sources (`prior09/`), which this copy omits in favour of `../lean-ledger/`. This copy adds `lakefile.toml` and omits the launchers (`check.sh`, `check-prior.sh`, `replay.sh`) and the build directory. `axiom_check.py` reads `axioms/` instead of `build/`. In the generator scripts the default project root is `..` instead of an absolute path. `SOURCES.sha256` lists paths relative to this folder; eleven lines that pinned files of the unpublished working copy of the r41–r44 project were dropped. The Lean sources and recorded outputs are unchanged.

## Clean-room test

On 29 November 2026 this folder (with a copy of `../lean-ledger/`) was copied into a fresh empty directory and built with the steps above, with only the elan toolchain on the path. `lake update` cloned Mathlib and its dependencies from GitHub at the pinned commits. `lake exe cache get` found every Mathlib build file in the local Mathlib cache, so nothing was downloaded; no Mathlib module was compiled (Lake compiled only the small cache tool). The r09 package built and its axiom report matched its AXIOMS.txt. The 69 modules built (`Build completed successfully`). All 70 axiom logs, including Round10 checked in the r09 package, passed `axiom_check.py` and matched AXIOMS.txt byte for byte (7,724 reports). The whole run took 15 minutes 52 seconds on 8 cores; most of it is the second elaboration of every module that writes the axiom logs.
