# Build the estimate (6) project

This folder holds a Lean proof of estimate (6) of §8.1, by the route of Appendix A, from three named premises: RH, the Weil explicit formula and a unit-window zero count. It has no `sorry`. [Result](RESULT.md) · [Premises](SORRIES.md)

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` ([lakefile.toml](lakefile.toml)) |

`lake update` resolves Mathlib's own dependencies from Mathlib's manifest at that commit (batteries `66e46918`, aesop `4a174c49`, Qq `dce0ad79`, proofwidgets `df72b022`, plausible `dfa4f381`, importGraph `a41f0e9a`, LeanSearchClient `d6b4c7be`, Cli `c24fe607`).

## Steps

Run these commands from this folder. They need network access the first time. The project imports `Step2.Hypotheses` from [../lean-step2/](../lean-step2/) (for the exact type of the r09 H01), which imports [../lean-ledger/](../lean-ledger/). The r44 H01 is restated in R44H01.lean.

```sh
lake update
lake exe cache get
lake build
lake env lean Six.lean | cmp - AXIOMS.txt
```

The axiom report must match [AXIOMS.txt](AXIOMS.txt). Every reported declaration, including `Six.appendixA`, `Six.theoremSix`, `Six.h01_of_rh` and `Six.h01_r44_of_rh`, lists only `propext`, `Classical.choice` and `Quot.sound`. The premises are arguments of these theorems, not axioms.

## Changes from the working copies

This folder merges four working copies (see [RESULT.md](RESULT.md)). Our unpublished copy also contains a port of about 770 lines of Levent Alpöge's Lean development, which proves the zero-window count. That archive has no licence. This public copy omits the port and the proof that used it, and takes the zero-window count and the explicit formula as premises instead. The build launcher, logs and working notes are omitted.

## Clean-room test

On 29 November 2026 (after R44H01.lean was added) this folder (with copies of `../lean-step2/` and `../lean-ledger/`) was copied into a fresh empty directory and built with the steps above, with only the elan toolchain on the path. `lake update` cloned Mathlib and its dependencies from GitHub at the pinned commits. `lake exe cache get` found every Mathlib build file in the local Mathlib cache, so nothing was downloaded; no Mathlib module was compiled (Lake compiled only the small cache tool). The build passed, and `lake env lean Six.lean` matched AXIOMS.txt byte for byte. The whole run took 1 minute 37 seconds on 8 cores.
