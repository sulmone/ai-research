/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalTenBandErasureSumCm
public import ReachedTenArrayCleanCm

@[expose] public section

/-! Charge the union of actual Main address and counting exceptions
and the normalized child erasure on the same finite field law. -/
noncomputable section
namespace CofinalMainUnionMaskPriceCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (harmonicBudget scarce)
open ReachedTenMaskDebitCm (normalizedLoss)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 7200000

def together {N : ℕ} {Ω : Type*} (A B : Ω→Mask N) : Ω→Mask N :=
  fun z i p=>A z i p ∨ B z i p

theorem adds {N : ℕ} {Ω : Type*} (L : Law Ω) (A B : Ω→Mask N) :
    harmonicBudget L (together A B) ≤ harmonicBudget L A + harmonicBudget L B := by
  unfold harmonicBudget
  simp only [←sum_add_distrib]
  refine sum_le_sum (fun i _=>sum_le_sum (fun p _=>?_))
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  unfold Law.prob
  rw [←L.mean_add]
  apply L.mono
  intro z _
  by_cases a : A z i p <;> by_cases b : B z i p <;> simp [together,a,b]

theorem erased {N : ℕ} {Ω : Type*} (L : Law Ω) (erasure geometry countTail : Ω→Mask N)
    (lost : Ω→Bin N→ℕ→ℕ) (τ : Bin N→ℕ→ℝ) (threshold : ℝ) (positive : 0<threshold)
    (τpos : ∀ i p,p∈Wave3GPrivateTenReachedErasure.band i → 0<τ i p)
    (paid : ∀ z∈L.support,∀ i p,p∈Wave3GPrivateTenReachedErasure.band i →
      erasure z i p → threshold*τ i p ≤ lost z i p) :
    harmonicBudget L (together geometry (together countTail erasure)) ≤
      harmonicBudget L geometry+harmonicBudget L countTail+threshold⁻¹*L.mean (normalizedLoss lost τ) := by
  have limit := ReachedTenMaskDebitCm.harmonic_charge L erasure lost τ threshold positive τpos paid
  calc
    _ ≤ harmonicBudget L geometry+harmonicBudget L (together countTail erasure) := adds L _ _
    _ ≤ harmonicBudget L geometry+(harmonicBudget L countTail+threshold⁻¹*L.mean (normalizedLoss lost τ)) :=
      add_le_add (le_refl _) ((adds L countTail erasure).trans (add_le_add (le_refl _) limit))
    _ = _ := (add_assoc _ _ _).symm

end CofinalMainUnionMaskPriceCm

#print axioms CofinalMainUnionMaskPriceCm.adds
#print axioms CofinalMainUnionMaskPriceCm.erased
