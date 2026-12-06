-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/A_LocalizationIdeal.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.A_LocalizationIdeal -> TauCeti.Compat.A_LocalizationIdeal
/- Compatibility shim for Mathlib 16edf57de79: `Ideal.localized'_eq_map` lives in
   `Mathlib.RingTheory.LocalProperties.Basic` at this pin, so this module only re-exports it. -/
module

public import Mathlib.RingTheory.LocalProperties.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

-- `Ideal.localized'_eq_map` is in `Mathlib.RingTheory.LocalProperties.Basic` at our pin;
-- this module just makes sure it is imported.
