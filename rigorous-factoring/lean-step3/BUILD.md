# Build the r44 step-3 interface (phase A)

This folder holds the Lean interface for the r44 headline reduction. It states the main theorem with thirteen named hypotheses (H01–H09, H11–H14) and a multitape refinement hypothesis. Correctness and termination on every tape are proved without hypotheses. Every r44 ledger row is at most the r44 coefficient, from the kernel-checked [../lean-margins-r41-r44/](../lean-margins-r41-r44/). Every epoch exit is a proper divisor (`fastEpoch_exit_proper`). The folder has eight open lemmas, six of which feed `main_r44`, so the expected-cost statement is not yet proved. [Phase A status](PHASE-A.md) · [Open proofs](SORRIES.md) · [Hypotheses](HYPOTHESES.md) · [Design](DESIGN.md)

## Pins

| Component | Version |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` ([lean-toolchain](lean-toolchain)) |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | commit `56a005855ea17e0b0958f73ec801ae140b0a1679` ([lakefile.toml](lakefile.toml)) |

`lake update` resolves Mathlib's own dependencies from Mathlib's manifest at that commit (batteries `66e46918`, aesop `4a174c49`, Qq `dce0ad79`, proofwidgets `df72b022`, plausible `dfa4f381`, importGraph `a41f0e9a`, LeanSearchClient `d6b4c7be`, Cli `c24fe607`).

## Steps

Run these commands from this folder. They need network access the first time. The project imports `Ledger` and `Round44` from [../lean-margins-r41-r44/](../lean-margins-r41-r44/).

```sh
lake update
lake exe cache get
lake build
lake env lean Axioms.lean | cmp - AXIOMS.txt
```

The axiom report must match [AXIOMS.txt](AXIOMS.txt). `main_r44`, `main_r44_multitape`, `epoch_cost` and `rootFibre_draw` list `sorryAx`; `fastEpoch_exit_proper` and `fastEpoch_not_one` do not. Every other reported declaration lists only standard axioms.

## Changes from the recorded tree

The recorded build linked prebuilt Mathlib and two built oleans of the r41–r44 project with a host launcher, so its `lakefile.toml` had no `require`. This copy adds the two `require` entries and omits the launcher, the Lake manifest and the raw outputs of the statement check. PHASE-A.md now points to this file for the build. FIDELITY.md no longer names the local tool. Release 2.1.0 also changes `Step3/Program.lean` (the exit filter `properExit`), `Step3/Hypotheses.lean` (H03′, H05, H09, H14 count only proper splits), `Step3/Main.lean` (two new theorems), `Step3/Vacuity.lean` (the H14 predicate) and `Axioms.lean`; see HYPOTHESES.md, "Amendment".

## Clean-room test

On 29 November 2026 (after the release-review fix to the factor exits) this folder (with a copy of `../lean-margins-r41-r44/`) was copied into a fresh empty directory and built with the steps above, with only the elan toolchain on the path. `lake update` cloned Mathlib and its dependencies from GitHub at the pinned commits. `lake exe cache get` found every Mathlib build file in the local Mathlib cache, so nothing was downloaded; no Mathlib module was compiled (Lake compiled only the small cache tool). The build passed, and `lake env lean Axioms.lean` matched AXIOMS.txt byte for byte. The whole run took 1 minute 9 seconds on 8 cores.
