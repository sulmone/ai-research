# Build the r09 fine-grid certificate

This folder holds the Lean source of the r09 ledger certificate and its recorded output. Build artifacts are not included.

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` |

## Steps

Run these commands from this folder. They need network access the first time.

```sh
lake update mathlib
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean Eval.lean
```

`lake build` checks the main theorem and all margin proofs. `Axioms.lean` prints the axioms of the main declarations. The first line must read:

```text
'Ledger.fineLedger' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full expected output is [AXIOMS.txt](AXIOMS.txt). `Eval.lean` prints every row, margin and gap as an exact fraction. The recorded values are in [values.tsv](values.tsv).

## Recorded result

The recorded build was a clean build of the five local modules against prebuilt Mathlib at the pinned commit. It ran offline in a sandbox with four threads and a 24 GiB memory cap. It passed. Lean proved that all \(2^{44}\) private screens attain the exact r09 maximum 21546302153/10^10 and that every other row is strictly lower. Lean proved all 78 listed margins positive. [Result](RESULT.md) · [Margins](MARGINS.md)

The row comparison in [DIFF.md](DIFF.md) compared the Lean values with the frozen `ledger-c2.15463.py` (entry `fine_elliptic_witness`) and the frozen `check-sol-c2.15463.py` (entry `verify_round_nine`). All 16 printed ledger labels matched exactly. The comparison ran in a host sandbox and its launcher is not published. The frozen scripts are in [../frozen/](../frozen/). `code/verify-t3.sh` replays them against the audits' recorded output.

## Changes from the recorded tree

The recorded build linked prebuilt Mathlib into the library path with a host launcher, so its `lakefile.toml` had no `require`. This copy adds the Mathlib `require` at the pinned commit and omits the host launcher, the Lake manifest and the comparison script. The Lean sources and recorded outputs are unchanged. This public build recipe has not itself been run.
