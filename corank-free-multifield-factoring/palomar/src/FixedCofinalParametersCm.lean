/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalAuxInputCm
public import RationalBandSpecsCm
public import Wave3GAuxFieldAmplification

public section

/-! Encode fixed rates and descending band order. The decoder uses the
original N to compute all per-input cutoffs. -/
noncomputable section
namespace FixedCofinalParametersCm

open BitTape BitXCode
open Coppersmith CoppersmithUnaryPeeling
open ScaleBandJobCm (Coefficient Spec)

set_option maxRecDepth 29000
set_option maxHeartbeats 5100000

structure Parameters where
  base : Coefficient
  slack : Coefficient
  auxiliaryCount : Coefficient
  algebraic : Coefficient
  descending : List Spec
  baseBound : base.numerator ≤ base.denominator
  slackBound : slack.numerator ≤ slack.denominator

theorem raw_bound (p : Parameters) :
    p.base.numerator*p.slack.denominator*4620 + 3680*p.base.denominator*p.slack.denominator +
      p.slack.numerator*p.base.denominator*1155 ≤ 3 * (p.base.denominator*p.slack.denominator*4620) := by
  have base := Nat.mul_le_mul_right 4620 (Nat.mul_le_mul_right p.slack.denominator p.baseBound)
  have slack := Nat.mul_le_mul_right 1155 (Nat.mul_le_mul_right p.base.denominator p.slackBound)
  have nonneg : 0 ≤ (p.base.denominator : ℤ)*p.slack.denominator := by positivity
  nlinarith only [base, slack]

@[expose] def privateQuery (p : Parameters) (N : ℕ) (positive : 0 < N) : PrivateArrayQuotaMountCm.Query :=
  ⟨N, p.base.numerator, p.base.denominator, p.slack.numerator, p.slack.denominator,
    positive, p.base.positive, p.slack.positive, p.base.bounded, raw_bound p⟩

@[expose] def query (p : Parameters) (N : ℕ) (positive : 0 < N) : CofinalAuxInputCm.Plan :=
  ⟨privateQuery p N positive, .nil, p.auxiliaryCount, p.algebraic, p.descending⟩

@[expose] def plan (p : Parameters) : T := PlannedCompactSetupCm.schedulePlan ((query p 1 (by decide)).main)

theorem literal (p : Parameters) (N : ℕ) (positive : 0 < N) :
    PlannedCompactSetupCm.schedulePlan ((query p N positive).main) = plan p := by rfl

theorem entry_index (p : Parameters) (N : ℕ) (positive : 0 < N) (padding : ℕ) :
    PlannedCompactSetupCm.index ((query p N positive).main) padding =
      EnumeratedScheduleCm.index (plan p) padding := by rfl

private theorem at_most_one {q : ℚ} (nonneg : 0 ≤ q) (bound : q ≤ 1) :
    (RationalBandSpecsCm.encode q nonneg (bound.trans (by norm_num))).numerator ≤
      (RationalBandSpecsCm.encode q nonneg (bound.trans (by norm_num))).denominator := by
  let x := RationalBandSpecsCm.encode q nonneg (bound.trans (by norm_num))
  have eq : RationalBandSpecsCm.value x = q := RationalBandSpecsCm.value_encode _ _ _
  have d : 0 < (x.denominator:ℚ) := Nat.cast_pos.mpr x.positive
  have le := (div_le_iff₀ d).mp (show RationalBandSpecsCm.value x ≤ 1 from eq.trans_le bound)
  rw [one_mul] at le
  exact_mod_cast le

private theorem snoc_pairs {A B : Type} {rel : A → B → Prop}
    {xs : List A} {ys : List B} {a : A} {b : B}
    (observed : List.Forall₂ rel xs ys) (last : rel a b) :
    List.Forall₂ rel (xs ++ [a]) (ys ++ [b]) := by
  induction observed with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

private theorem reverse_pairs {A B : Type} {rel : A → B → Prop} {xs : List A} {ys : List B}
    (same : List.Forall₂ rel xs ys) : List.Forall₂ rel xs.reverse ys.reverse := by
  induction same with
  | nil => exact .nil
  | cons head tail ih =>
    simp only [List.reverse_cons]
    exact snoc_pairs ih head

theorem exists_plan (slack : ℝ) (positive : 0 < slack) :
    ∃ (p : Parameters) (B η A : ℚ) (margin : ℝ) (xs : List RationalPeelingPlanCm.Step),
      b_copp < (B:ℝ) ∧ 2*(B:ℝ) < C_m+slack/4 ∧ (B:ℝ) ≤ 24/25 ∧ 0 < margin ∧
      PeelingChainValidAt B kappa_u eta_copp margin (xs.map RationalPeelingPlanCm.Step.real) B (103/100) ∧
      RationalBandSpecsCm.value p.base = B ∧ RationalBandSpecsCm.value p.auxiliaryCount = η ∧
      RationalBandSpecsCm.value p.algebraic = A ∧
      eta_copp-3*margin/8 < (η:ℝ) ∧ (η:ℝ) < eta_copp-margin/4 ∧
      B-eta_copp < (A:ℝ) ∧ (A:ℝ)+(η:ℝ) < B-margin/8 ∧
      List.Forall₂ (RationalBandSpecsCm.carries B A) xs.reverse p.descending := by
  obtain ⟨B, margin, xs, lo, budget, cap, mp, nonempty, chain⟩ :=
    RationalPeelingPlanCm.schedule slack positive
  have marginLo : margin ≤ eta_copp := by
    rcases xs with (_ | ⟨step, tail⟩)
    · exact (nonempty rfl).elim
    · obtain ⟨_, valid, _⟩ := chain
      obtain ⟨_, _, _, al, ah, _⟩ := valid
      linarith only [al,ah,mp]
  obtain ⟨η,A,ηp,Ap,eLo,eHi,aLo,aHi,surplus⟩ := Wave3GAuxFieldAmplification.cutoffs lo mp marginLo
  have B0 : 0 ≤ B := by exact_mod_cast (show 0 ≤ (B:ℝ) by linarith only [lo,b_copp_pos])
  have B1 : B ≤ 1 := by exact_mod_cast (show (B:ℝ)≤1 by linarith only [cap])
  have A0 : 0 ≤ A := by exact_mod_cast Ap.le
  have A1 : A ≤ 1 := by exact_mod_cast (show (A:ℝ)≤1 by linarith only [aHi,cap,marginLo,mp])
  have η0 : 0 ≤ η := by exact_mod_cast ηp.le
  have η1 : η ≤ 1 := by
    have e : eta_copp + a_copp = b_copp := eta_add_a
    exact_mod_cast (show (η:ℝ)≤1 by linarith only [e,eHi,mp,b_copp_bounds.2,a_copp_pos])
  obtain ⟨ps, paired⟩ := RationalBandSpecsCm.schedule B0 B1 A0 A1 mp le_rfl chain
  obtain ⟨ζ, zp, zs⟩ := exists_rat_btwn
    (show (0:ℝ) < min 1 (slack/16) from lt_min zero_lt_one (by positivity))
  have ζ0 : 0 ≤ ζ := by exact_mod_cast zp.le
  have ζ1 : ζ ≤ 1 := by exact_mod_cast (zs.le.trans (min_le_left _ _))
  let p : Parameters :=
    ⟨RationalBandSpecsCm.encode B B0 (B1.trans (by norm_num)),
     RationalBandSpecsCm.encode ζ ζ0 (ζ1.trans (by norm_num)),
     RationalBandSpecsCm.encode η η0 (η1.trans (by norm_num)),
     RationalBandSpecsCm.encode A A0 (A1.trans (by norm_num)), ps.reverse,
     at_most_one B0 B1, at_most_one ζ0 ζ1⟩
  exact ⟨p,B,η,A,margin,xs,lo,budget,cap,mp,chain,RationalBandSpecsCm.value_encode B B0 (B1.trans (by norm_num)),
    RationalBandSpecsCm.value_encode η η0 (η1.trans (by norm_num)),
    RationalBandSpecsCm.value_encode A A0 (A1.trans (by norm_num)),
    eLo,eHi,aLo,surplus,reverse_pairs paired⟩

end FixedCofinalParametersCm

#print axioms FixedCofinalParametersCm.exists_plan
