# Build the r09 step-2 interface (phase B)

This folder holds the Lean interface for the r09 reduction. It states the main theorem with the analytic lemmas H01–H11 as hypotheses. Correctness and termination on every tape are proved without hypotheses. In phase B five of the seven phase-A `sorry`s were closed; `epoch_split` and `epoch_cost` remain, so the expected-cost statement is not yet proved. [Phase B status](PHASE-B.md) · [Open proofs](SORRIES.md) · [Hypotheses](HYPOTHESES.md) · [Design](DESIGN.md) · [Phase A record](PHASE-A.md)

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` ([lakefile.toml](lakefile.toml)) |

`lake update` resolves Mathlib's own dependencies from Mathlib's manifest at that commit (batteries `66e46918`, aesop `4a174c49`, Qq `dce0ad79`, proofwidgets `df72b022`, plausible `dfa4f381`, importGraph `a41f0e9a`, LeanSearchClient `d6b4c7be`, Cli `c24fe607`).

## Steps

Run these commands from this folder. They need network access the first time. The project imports `Ledger` from [../lean-ledger/](../lean-ledger/).

```sh
lake update
lake exe cache get
lake build
lake env lean Axioms.lean | cmp - AXIOMS.txt
```

The axiom report must match [AXIOMS.txt](AXIOMS.txt). `main_r09`, `main_r09_multitape`, `epoch_split` and `epoch_cost` list `sorryAx`. Every other reported declaration lists only `propext`, `Classical.choice` and `Quot.sound`.

## Changes from the recorded tree

The recorded build linked prebuilt Mathlib and the step-1 `Ledger` oleans with a host launcher, so its `lakefile.toml` had no `require`. This copy adds the two `require` entries and omits the launcher and the Lake manifest. Three comments or links that named the unpublished working log now name PHASE-B.md (one comment in `Step2/Hypotheses.lean`, one line each in DESIGN.md and HYPOTHESES.md). FIDELITY.md no longer names the local tool. The other Lean sources and the recorded axiom output are unchanged.

## Clean-room test

On 29 November 2026 this folder (with a copy of `../lean-ledger/`) was copied into a fresh empty directory and built with the steps above, with only the elan toolchain on the path. `lake update` cloned Mathlib and its dependencies from GitHub at the pinned commits. `lake exe cache get` found every Mathlib build file in the local Mathlib cache, so nothing was downloaded; no Mathlib module was compiled (Lake compiled only the small cache tool). The build passed, and `lake env lean Axioms.lean` matched AXIOMS.txt byte for byte. The whole run took 2 minutes 31 seconds on 8 cores.
