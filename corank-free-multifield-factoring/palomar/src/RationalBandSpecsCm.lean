/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RationalPeelingPlanCm
public import ScaleBandJobCm

public section

/-! Serialize the positive rational ladder coefficients as natural
numerators and denominators for the physical band compiler. -/
noncomputable section
namespace RationalBandSpecsCm

open Coppersmith CoppersmithUnaryPeeling
open RationalPeelingPlanCm (Step)
open ScaleBandJobCm (Spec Coefficient)

private theorem natural_fraction (q : ℚ) (nonneg : 0 ≤ q) :
    (q.num.toNat : ℚ)/q.den = q := by
  have d : (0:ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have h : (q.num:ℚ) = q*q.den := (div_eq_iff d.ne').mp (Rat.num_div_den q)
  have p : (0:ℚ) ≤ q.num := h.symm ▸ mul_nonneg nonneg d.le
  have n : 0 ≤ q.num := by exact_mod_cast p
  rw [←Int.cast_natCast, Int.toNat_of_nonneg n, Rat.num_div_den]

def encode (q : ℚ) (nonneg : 0 ≤ q) (bound : q ≤ 3) : Coefficient :=
  ⟨q.num.toNat, q.den, q.den_pos, by
    have le : (q.num.toNat:ℚ)/q.den ≤ 3 := (natural_fraction q nonneg).trans_le bound
    have d : (0:ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
    exact_mod_cast (div_le_iff₀ d).mp le⟩

@[expose] def value (x : Coefficient) : ℚ := (x.numerator:ℚ)/x.denominator

theorem value_encode (q : ℚ) (nonneg : 0 ≤ q) (bound : q ≤ 3) :
    value (encode q nonneg bound) = q :=
  natural_fraction q nonneg

@[expose] def carries (B A : ℚ) (s : Step) (p : Spec) : Prop :=
  value p.targetLower = s.lower ∧ value p.targetUpper = s.upper ∧
  value p.sourceSpan = (s.upper+B)/2 ∧ value p.bulkSpan = B ∧
  value p.rational = s.lower ∧ value p.algebraicLower = A ∧ value p.algebraicUpper = s.anchor ∧
  value p.base = B ∧ p.fast = false

theorem one {B A : ℚ} {margin : ℝ} {s : Step}
    (Bpos : 0 ≤ B) (Bcap : B ≤ 1) (Apos : 0 ≤ A) (Acap : A ≤ 1)
    (marginPos : 0 < margin) (hiCap : (s.upper:ℝ) ≤ 103/100)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s.real) :
    ∃ p : Spec, carries B A s p := by
  obtain ⟨lo, adjacent, base, anchor, upper, _⟩ := valid
  dsimp only [Step.real] at lo adjacent anchor upper
  have lo0 : 0 ≤ s.lower := by exact_mod_cast lo.le
  have hi0 : 0 ≤ s.upper := by exact_mod_cast (lo.trans adjacent).le
  have lo3 : s.lower ≤ 3 := by
    have h : (s.lower:ℝ) ≤ 3 := by linarith only [adjacent, hiCap]
    exact_mod_cast h
  have hi3 : s.upper ≤ 3 := by
    have h : (s.upper:ℝ) ≤ 3 := by linarith only [hiCap]
    exact_mod_cast h
  have a0 : 0 ≤ s.anchor := by
    have h : (0:ℝ) ≤ s.anchor := by linarith only [base, anchor, marginPos]
    exact_mod_cast h
  have a3 : s.anchor ≤ 3 := by
    have b : (B:ℝ) ≤ 1 := by exact_mod_cast Bcap
    have h : (s.anchor:ℝ) ≤ 3 := by linarith only [b, upper, marginPos]
    exact_mod_cast h
  let lower := encode s.lower lo0 lo3
  let upper := encode s.upper hi0 hi3
  let src := encode ((s.upper+B)/2) (by positivity) (by linarith only [hi3,Bcap])
  let bulk := encode B Bpos (Bcap.trans (by norm_num))
  let alg := encode A Apos (Acap.trans (by norm_num))
  let anchor := encode s.anchor a0 a3
  refine ⟨⟨lower,upper,src,bulk,lower,alg,anchor,bulk,false⟩, ?_⟩
  simp [carries, lower, upper, src, bulk, alg, anchor, value_encode]

theorem schedule {B A : ℚ} {m lo hi : ℝ} {xs : List Step}
    (Bpos : 0 ≤ B) (Bcap : B ≤ 1) (Apos : 0 ≤ A) (Acap : A ≤ 1)
    (mp : 0 < m) (high : hi ≤ 103/100)
    (valid : PeelingChainValidAt B kappa_u eta_copp m (xs.map Step.real) lo hi) :
    ∃ ps : List Spec, List.Forall₂ (carries B A) xs ps := by
  induction xs generalizing lo with
  | nil => exact ⟨[], .nil⟩
  | cons x tail ih =>
    obtain ⟨same, good, rest⟩ := valid
    have stop {lo hi : ℝ} (ys : List PeelingStepR)
        (chain : PeelingChainValidAt B kappa_u eta_copp m ys lo hi) : lo ≤ hi := by
      induction ys generalizing lo with
      | nil => exact le_of_eq chain
      | cons y ys run =>
        obtain ⟨start, localValid, more⟩ := chain
        exact (start.symm.trans_le localValid.2.1.le).trans (run more)
    have fits := (stop (tail.map Step.real) rest).trans high
    obtain ⟨p, pFits⟩ := one Bpos Bcap Apos Acap mp fits good
    obtain ⟨ps, ordered⟩ := ih rest
    exact ⟨p::ps, .cons pFits ordered⟩

end RationalBandSpecsCm

#print axioms RationalBandSpecsCm.schedule
