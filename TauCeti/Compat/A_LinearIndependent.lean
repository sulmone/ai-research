-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/A_LinearIndependent.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.A_LinearIndependent -> TauCeti.Compat.A_LinearIndependent
/- Compatibility lemma for Mathlib 16edf57de79, copied (with minor adaptation) from newer Mathlib
   (`Mathlib/LinearAlgebra/LinearIndependent/Basic.lean`), Apache-2.0.
   Copyright (c) Mathlib contributors. -/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Scaling a linearly independent family with right-regular scalars preserves
linear independence. -/
theorem LinearIndependent.smul_of_isRightRegular {v : ι → M} (hv : LinearIndependent R v)
    {w : ι → R} (hw : ∀ i, IsRightRegular (w i)) : LinearIndependent R (w • v) := by
  rw [linearIndependent_iff''ₛ] at hv ⊢
  intro s g₁ g₂ hgs hsum i
  apply hw i
  refine hv s (fun i ↦ g₁ i • w i) (fun i ↦ g₂ i • w i) (fun i hi ↦ ?_) ?_ i
  · simp_rw [hgs i hi]
  · simpa only [smul_eq_mul, mul_smul, Pi.smul_apply'] using hsum


