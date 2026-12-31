/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenReachedErasure

@[expose] public section

/-! Charge each reached masked prime at its actual normalized loss. -/
noncomputable section
namespace ReachedTenMaskDebitCm

open Finset FiniteExpectation FifthIncoming
open MainRoutedRational (lowEdge)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (band harmonicLoss harmonicBudget budget_identity)
open scoped Classical BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def normalizedLoss {N : ℕ} {Ω : Type*} (lost : Ω→Bin N→ℕ→ℕ)
    (reference : Bin N→ℕ→ℝ) (z : Ω) : ℝ :=
  ∑ i : Bin N,∑ p∈band i,(lost z i p:ℝ)/(((band i).card:ℝ)*reference i p)

private theorem card_bound {N : ℕ} {i : Bin N} {p : ℕ} (member : p∈band i) :
    (band i).card≤p := by
  let edge := lowEdge i.2.val
  have count : (sourcePrimes edge).card≤edge := by
    unfold sourcePrimes
    have bound := card_filter_le (Ioc edge (2*edge)) Nat.Prime
    rw [Nat.card_Ioc] at bound
    omega
  exact count.trans (sourcePrimeData member).2.1.le

theorem harmonic_charge {N : ℕ} {Ω : Type*} (P : Law Ω) (mask : Ω→Mask N)
    (lost : Ω→Bin N→ℕ→ℕ) (reference : Bin N→ℕ→ℝ) (threshold : ℝ) (positive : 0<threshold)
    (weights : ∀ i p,p∈band i → 0<reference i p)
    (covered : ∀ z∈P.support,∀ i p,p∈band i → mask z i p → threshold*reference i p ≤ lost z i p) :
    harmonicBudget P mask≤threshold⁻¹*P.mean (normalizedLoss lost reference) := by
  rw [←budget_identity,←P.mean_scale]
  apply P.mono
  intro z alive
  unfold harmonicLoss normalizedLoss
  rw [mul_sum]
  refine sum_le_sum (fun i _=>?_ )
  rw [mul_sum]
  refine sum_le_sum (fun p member=>?_ )
  by_cases marked : mask z i p
  · rw [ite_eq_left marked]
    have count : (0:ℝ)<(band i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨p,member⟩)
    have less : ((band i).card:ℝ)≤p := Nat.cast_le.mpr (card_bound member)
    have refPos := weights i p member
    have exactMass : (threshold*(1/((band i).card:ℝ)))*(((band i).card:ℝ)*reference i p)=
        threshold*reference i p := by field_simp
    have charge := (le_div_iff₀ (mul_pos count refPos)).mpr
      (exactMass.trans_le (covered z alive i p member marked))
    have scaled := mul_le_mul_of_nonneg_left charge (inv_nonneg.mpr positive.le)
    rw [←mul_assoc,inv_mul_cancel₀ positive.ne',one_mul] at scaled
    exact (one_div_le_one_div_of_le count less).trans scaled
  · rw [ite_eq_right marked]
    have refPos := weights i p member
    positivity

end ReachedTenMaskDebitCm

#print axioms ReachedTenMaskDebitCm.harmonic_charge
