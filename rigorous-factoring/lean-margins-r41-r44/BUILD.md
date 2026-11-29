# Build the r41–r44 margin certificates

This folder holds the Lean source of the four finite coefficient ledgers of rounds 41–44 and their exclusion covers, with the recorded outputs. Build artifacts are not included. [Result](RESULT.md) · [Read the certificate](README.md) · [Open proofs](SORRIES.md)

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` ([lakefile.toml](lakefile.toml)) |

`lake update` resolves Mathlib's own dependencies from Mathlib's manifest at that commit (batteries `66e46918`, aesop `4a174c49`, Qq `dce0ad79`, proofwidgets `df72b022`, plausible `dfa4f381`, importGraph `a41f0e9a`, LeanSearchClient `d6b4c7be`, Cli `c24fe607`).

## Steps

Run these commands from this folder. They need network access the first time.

```sh
lake update
lake exe cache get
lake build
mkdir -p axioms
while read -r m; do lake env lean "$m.lean" > "axioms/$m.log"; done < modules.txt
while read -r m; do python3 -IB axiom_check.py "$m"; done < modules.txt
while read -r m; do cat "axioms/$m.log"; done < modules.txt | cmp - AXIOMS.txt
```

`lake build` checks all eleven modules. Each module ends with `#print axioms` lines. The loop writes them to `axioms/`. `axiom_check.py` rejects any report that is incomplete or lists an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The last line compares the reports with the recorded [AXIOMS.txt](AXIOMS.txt).

## Changes from the recorded tree

The recorded build compiled the modules one at a time with `lean -o`, under a host launcher with a memory cap and no network. This copy adds `lakefile.toml` and `modules.txt` and omits the launchers (`check.sh`, `replay.sh`) and the build directory. `axiom_check.py` reads `axioms/` instead of `build/`. In the generator scripts the default project root is `..` instead of an absolute path. `SOURCES.sha256` lists paths relative to this folder. The Lean sources and recorded outputs are unchanged.

## Clean-room test

On 29 November 2026 this folder was copied into a fresh empty directory and built with the steps above, with only the elan toolchain on the path. `lake update` cloned Mathlib and its dependencies from GitHub at the pinned commits. `lake exe cache get` found every Mathlib build file in the local Mathlib cache, so nothing was downloaded; no Mathlib module was compiled (Lake compiled only the small cache tool). All eleven modules built (`Build completed successfully`), all 2,489 axiom reports passed `axiom_check.py`, and the reports matched AXIOMS.txt byte for byte. The whole run took 4 minutes 36 seconds on 16 cores.
