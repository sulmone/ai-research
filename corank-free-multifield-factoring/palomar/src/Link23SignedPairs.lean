/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23AsymptoticClosure

@[expose] public section

namespace Link23SignedPairs

open Finset FiniteExpectation OriginalFieldLaw
open scoped Classical

/-- Disintegrate the same finite coefficient law by the actual outer
coordinate. Empty and zero-mass fibers contribute zero. -/
theorem finite_coordinate_disintegration {Ω A : Type*} [DecidableEq A]
    (p : Law Ω) (coord : Ω → A) (f : Ω → ℝ) :
    p.mean f =
      ∑ a ∈ p.support.image coord,
        p.prob (fun x => coord x = a) * (conditioned p (fun x => coord x = a)).mean f := by
  classical
  let image := p.support.image coord
  let fAt (a : A) := keep (fun x => coord x = a) f
  calc
    _ = p.mean (fun x => ∑ a ∈ image, fAt a x) := by
      apply p.congr
      intro x hx
      symm
      rw [Finset.sum_eq_single (coord x)]
      · simp [fAt, keep]
      · intro a _ ha
        simp [fAt, keep, Ne.symm ha]
      · exact fun h => False.elim (h (Finset.mem_image_of_mem coord hx))
    _ = ∑ a ∈ image, p.mean (fAt a) := p.mean_sum image fAt
    _ = _ := Finset.sum_congr rfl (fun a _ => (conditionalIntegral p
      (fun x => coord x = a) f).symm)

/-- Signed two-point residuals need a bound only on each retained
conditional outer fiber. The exceptional price is weighted by the
outer residual, so it can be small even on a correlated coefficient law. -/
theorem signed_far_pair {Ω A : Type*} [DecidableEq A] (p : Law Ω)
    (coord : Ω → A) (outer : A → ℝ) (inner : Ω → ℝ) (good : A → Prop)
    {ε mass badMass tail : ℝ}
    (hε : 0 ≤ ε) (hTail : 0 ≤ tail)
    (hOuter : (∑ a ∈ p.support.image coord, p.prob (fun x => coord x = a) * |outer a|) ≤ mass)
    (hBad : (∑ a ∈ (p.support.image coord).filter (fun a => ¬ good a),
      p.prob (fun x => coord x = a) * |outer a|) ≤ badMass)
    (hGood : ∀ a ∈ p.support.image coord, good a →
      |(conditioned p (fun x => coord x = a)).mean inner| ≤ ε)
    (hExceptional : ∀ a ∈ p.support.image coord, ¬good a →
      |(conditioned p (fun x => coord x = a)).mean inner| ≤ tail) :
    |p.mean (fun x => outer (coord x) * inner x)| ≤ ε * mass + tail * badMass := by
  classical
  let space := p.support.image coord
  let fiber (a : A) := fun x => coord x = a
  let weight (a : A) := p.prob (fiber a)
  let response (a : A) := (conditioned p (fiber a)).mean inner
  have hWeight (a : A) : 0 ≤ weight a := by
    unfold weight Law.prob
    exact p.mean_nonneg (fun x _ => by split <;> norm_num)
  have disintegrate : p.mean (fun x => outer (coord x) * inner x) =
      ∑ a ∈ space, weight a * (outer a * response a) := by
    rw [finite_coordinate_disintegration p coord]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = p.mean (keep (fiber a) (fun x => outer (coord x) * inner x)) :=
        conditionalIntegral p (fiber a) _
      _ = p.mean (keep (fiber a) (fun x => outer a * inner x)) := by
        apply p.congr
        intro x _
        by_cases hx : coord x = a <;> simp [fiber, hx, keep]
      _ = weight a * (conditioned p (fiber a)).mean (fun x => outer a * inner x) :=
        (conditionalIntegral p (fiber a) _).symm
      _ = _ := congrArg (fun z => weight a * z) ((conditioned p (fiber a)).mean_scale _ _)
  rw [disintegrate]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have absTerm (a : A) : |weight a * (outer a * response a)| =
      weight a * (|outer a| * |response a|) := by simp only [abs_mul, abs_of_nonneg (hWeight a)]
  simp_rw [absTerm]
  calc
    _ ≤ ∑ a ∈ space, (ε * (weight a * |outer a|) +
        tail * (if ¬good a then weight a * |outer a| else 0)) := by
      apply Finset.sum_le_sum
      intro a ha
      have hw : 0 ≤ weight a * |outer a| := mul_nonneg (hWeight a) (abs_nonneg _)
      by_cases hg : good a
      · simp only [hg, not_true_eq_false, ite_false, mul_zero, add_zero]
        have h := mul_le_mul_of_nonneg_right (hGood a ha hg) hw
        simpa only [mul_assoc, mul_left_comm, mul_comm] using h
      · simp only [hg, not_false_eq_true, ite_true]
        have h := mul_le_mul_of_nonneg_right (hExceptional a ha hg) hw
        have hp := mul_nonneg hε hw
        nlinarith only [h, hp,
          show weight a * (|outer a| * |response a|) =
            |response a| * (weight a * |outer a|) by ring]
    _ = ε * (∑ a ∈ space, weight a * |outer a|) +
        tail * (∑ a ∈ space.filter (fun a => ¬good a), weight a * |outer a|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hOuter hε)
      (mul_le_mul_of_nonneg_left hBad hTail)

/-- A rectangle with nearly uniform residue weights has small
correlation against a product with zero uniform mean on one axis.
The error is relative to both absolute signed masses. -/
theorem rectangular_signed_mass {A B : Type*} [Fintype A] [Fintype B]
    (w : A → B → ℝ) (f : A → ℝ) (g : B → ℝ) {ref error : ℝ}
    (hWeight : ∀ a b, |w a b - ref| ≤ error)
    (hCancel : (∑ b : B, g b) = 0) :
    |∑ a : A, ∑ b : B, w a b * (f a * g b)| ≤
      error * (∑ a : A, |f a|) * (∑ b : B, |g b|) := by
  have constant (a : A) : (∑ b : B, ref * (f a * g b)) = 0 := by
    simp only [← mul_assoc, ← Finset.mul_sum, hCancel, mul_zero]
  have subtract (a : A) :
      (∑ b : B, w a b * (f a * g b)) = ∑ b : B, (w a b - ref) * (f a * g b) := by
    simp only [sub_mul, Finset.sum_sub_distrib, constant, sub_zero]
  simp_rw [subtract]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a : A, ∑ b : B, error * (|f a| * |g b|) := by
      apply Finset.sum_le_sum
      intro a _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hWeight a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by simp only [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

end Link23SignedPairs

#print axioms Link23SignedPairs.finite_coordinate_disintegration
#print axioms Link23SignedPairs.signed_far_pair
#print axioms Link23SignedPairs.rectangular_signed_mass
