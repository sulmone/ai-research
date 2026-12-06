-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/B_ValuationDiscrete.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.B_ValuationDiscrete -> TauCeti.Compat.B_ValuationDiscrete
/- Compat for the TauCeti port (RamanujanPetersson): bridges between
   `v.valueGroup` (newer Mathlib spelling) and `(MonoidWithZeroHom.ofClass v).valueGroup`
   (spelling in Mathlib `16edf57de79`), for instance search. -/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Valuation

variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)

instance instNontrivialValueGroupOfClass [Nontrivial v.valueGroup] :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass v)) :=
  ‹Nontrivial v.valueGroup›

end Valuation
