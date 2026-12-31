/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GFixedPrefix

@[expose] public section

/-! Charge the union of all target misses on the physical fresh-pool
reader. All targets may use the same sampled field sequence. -/
noncomputable section
namespace FreshAuxFairDebitCm

open BitTape Filter Real IntegerInputScales
open FairStoppedSuffix.Reader
open scoped Classical

set_option maxRecDepth 24000
set_option maxHeartbeats 4100000

private theorem mono {A : Type} (r : FairStoppedSuffix.Reader A) (f g : A → ℝ)
    (bound : ∀ x, f x ≤ g x) : r.mean f ≤ r.mean g := by
  induction r with
  | done a => exact bound a
  | draw _ _ left right =>
    exact div_le_div_of_nonneg_right (add_le_add left right) (by norm_num)

private theorem sum {A Q : Type} (r : FairStoppedSuffix.Reader A) (qs : Finset Q) (f : Q → A → ℝ) :
    r.mean (fun x => ∑ q ∈ qs, f q x) = ∑ q ∈ qs, r.mean (f q) := by
  induction qs using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert q s new ih =>
    simp only [Finset.sum_insert new, mean_add, ih]

theorem finite_union {A Q : Type} (r : FairStoppedSuffix.Reader A) (qs : Finset Q) (miss : Q → A → Prop) :
    r.mean (fun xs => if ∃ q ∈ qs, miss q xs then (1:ℝ) else 0) ≤
      ∑ q ∈ qs, r.mean (fun xs => if miss q xs then (1:ℝ) else 0) := by
  rw [←sum r qs (fun q xs => if miss q xs then 1 else 0)]
  apply mono
  intro xs
  by_cases found : ∃ q ∈ qs, miss q xs
  · obtain ⟨q, eligible, bad⟩ := found
    rw [ite_eq_left ⟨q,eligible,bad⟩]
    have term : (if miss q xs then (1:ℝ) else 0) = 1 := ite_eq_left bad
    calc
      (1:ℝ) = (if miss q xs then 1 else 0) := term.symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => if miss i xs then (1:ℝ) else 0)
        (fun i _ => by split <;> norm_num) eligible
  · rw [ite_eq_right found]
    exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)

theorem reached {A Q : Type} (r : FairStoppedSuffix.Reader A) (cap : ℕ)
    (depth : r.depth ≤ cap) (targets : Finset Q) (miss : Q → A → Prop)
    (perTarget : ∀ q ∈ targets, r.mean (fun xs => if miss q xs then (1:ℝ) else 0) ≤ loss) :
    BitZFair.law.real (Wave3GFixedPrefix.event cap r (fun xs => decide (∃ q ∈ targets, miss q xs))) ≤
      (targets.card : ℝ)*loss := by
  rw [Wave3GFixedPrefix.fixed_probability cap r _ depth]
  simp only [decide_eq_true_eq]
  apply (finite_union r targets miss).trans
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum perTarget

end FreshAuxFairDebitCm

#print axioms FreshAuxFairDebitCm.reached
