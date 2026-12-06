-- export: internal
-- licence: Apache-2.0
-- source: https://github.com/AxiomMath/LeanEval-solutions/tree/0d9be0a3aaad5d3c5479e7ea883224f9e040e07c/stacks/LeanEval/RamanujanPetersson/TauCeti/Compat/B_FractionalIdeal.lean (commit 0d9be0a3aaad5d3c5479e7ea883224f9e040e07c); copied 2026-12-02 into lean-lib, module LeanEval.RamanujanPetersson.TauCeti.Compat.B_FractionalIdeal -> TauCeti.Compat.B_FractionalIdeal
/- Compat lemmas for the TauCeti port (RamanujanPetersson): replacements for
   the bundled `FractionalIdeal.spanSingleton : P →*₀ FractionalIdeal S P` of newer Mathlib, where
   Mathlib `16edf57de79` has a plain function. -/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

@[expose] public section

namespace FractionalIdeal

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]

theorem isUnit_spanSingleton {x : P} (hx : IsUnit x) : IsUnit (spanSingleton S x) := by
  obtain ⟨u, rfl⟩ := hx
  refine isUnit_iff_exists_inv.mpr ⟨spanSingleton S ((u⁻¹ : Pˣ) : P), ?_⟩
  rw [spanSingleton_mul_spanSingleton, Units.mul_inv, spanSingleton_one]

instance [Nontrivial P] : NeZero (1 : FractionalIdeal S P) :=
  ⟨fun h ↦ by
    have h1 : (1 : P) ∈ (1 : FractionalIdeal S P) := (mem_one_iff S).mpr ⟨1, map_one _⟩
    rw [h, mem_zero_iff] at h1
    exact one_ne_zero h1⟩

end FractionalIdeal
