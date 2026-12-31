/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureWeightedCm

@[expose] public section

/-! Debit the actual measured clean-mask count. A proper factor makes
the row-count test irrelevant and contributes zero to the loss budget. -/
noncomputable section
namespace WideReachedErasureRetentionCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateCompletionMaskCm (Certificate)
open WideReachedErasureWeightedCm (debt misses counts)
open ReachedProductMeanDraft (avg)
open scoped Classical

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

def marginal {Ω : Type} [Fintype Ω] (cs : Ω→List Certificate) (factor : Ω→Prop) (p : ℕ) :=
  avg (fun b : Ω=>if factor b then 0 else (misses (cs b) p:ℝ))

theorem avg_cost {Ω : Type} [Fintype Ω] (cs : Ω→List Certificate) (factor : Ω→Prop) (ks : List ℕ) :
    avg (fun b : Ω=>if factor b then 0 else (debt (cs b) ks:ℝ)) =
      (ks.map (marginal cs factor)).sum := by
  induction ks with
  | nil => simp [debt,avg]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    unfold marginal avg
    have each (b : Ω) :
        (if factor b then 0 else (debt (cs b) (p::ps):ℝ)) =
          (if factor b then 0 else (misses (cs b) p:ℝ)) +
          (if factor b then 0 else (debt (cs b) ps:ℝ)) := by
      split <;> simp_all [debt]
    simp_rw [each]
    rw [Finset.sum_add_distrib,add_div]

theorem below {N : ℕ} {Ω : Type} [Fintype Ω] (main : List (Record N)) (lo hi want margin : ℕ)
    (cs : Ω→List Certificate) (factor : Ω→Prop) (positive : 0 < margin)
    (surplus : want+margin≤(MainOutcomeBitsCm.flags main).count true) :
    avg (fun b : Ω=>
      if (SuccessfulDescendantMaskCm.mask main (cs b) lo hi).count true < want ∧
        ¬factor b then (1:ℝ) else 0) ≤
      (((requests lo hi main).flatten.map (marginal cs factor)).sum)/margin := by
  let qs := (requests lo hi main).flatten
  rw [show ((requests lo hi main).flatten.map (marginal cs factor)).sum=
    avg (fun b : Ω=>if factor b then 0 else (debt (cs b) qs:ℝ)) from (avg_cost cs factor qs).symm]
  have pointwise (b : Ω) :
      (if (SuccessfulDescendantMaskCm.mask main (cs b) lo hi).count true < want ∧
        ¬factor b then (1:ℝ) else 0)*(margin:ℝ)≤
      (if factor b then 0 else (debt (cs b) qs:ℝ)) := by
    split
    · rename_i bad
      have bridge := counts main (cs b) lo hi
      have large : margin≤debt (cs b) qs := by
        unfold qs
        omega
      simpa only [one_mul,ite_eq_right bad.2] using (Nat.cast_le.mpr large)
    · rw [zero_mul]
      split <;> positivity
  apply (le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr
  unfold avg
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun b _=>pointwise b)) (Nat.cast_nonneg _)

end WideReachedErasureRetentionCm

#print axioms WideReachedErasureRetentionCm.below
