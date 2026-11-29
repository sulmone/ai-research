# Build the r09 step-2 interface

This folder holds the Lean interface for the r09 reduction, phase A. It states the main theorem with the analytic lemmas H01–H11 as hypotheses. Correctness and termination on every tape are proved without hypotheses. Seven phase-B lemmas are still `sorry`, so the expected-cost statement is not yet proved. [Status](PHASE-A.md) · [Hypotheses](HYPOTHESES.md) · [Design](DESIGN.md)

## Pins

The pins are those of [../lean-ledger/BUILD.md](../lean-ledger/BUILD.md): Lean `v4.35.0` and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The project imports `Ledger` from `../lean-ledger`.

## Steps

Run these commands from this folder. They need network access the first time.

```sh
lake update
lake exe cache get
lake build
lake env lean Axioms.lean
```

The axiom report must match [AXIOMS.txt](AXIOMS.txt). `main_r09` and `main_r09_multitape` list `sorryAx`. Every other reported declaration lists only `propext`, `Classical.choice` and `Quot.sound`.

## Changes from the recorded tree

The recorded build linked prebuilt Mathlib and the step-1 `Ledger` oleans with a host launcher. Its `lakefile.toml` had no `require`. This copy adds the two `require` entries and omits the launcher and the Lake manifest. The Lean sources and the recorded axiom output are unchanged. This public build recipe has not been run.
