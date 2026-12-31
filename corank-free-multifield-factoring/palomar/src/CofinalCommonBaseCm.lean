/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FixedCofinalParametersCm

@[expose] public section

/-! Keep the narrow analytic windows at their selected rates. Give
the common physical base a strict margin over their lowest endpoint. -/
noncomputable section
namespace CofinalCommonBaseCm

open BitXCode Filter Real Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales (alphabet alphabetScale)
open FifthOwnRationalPopulation (timeTop)
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (value encode carries)
open ScaleBandJobCm (Coefficient Spec)
open scoped Topology

set_option maxRecDepth 25000
set_option maxHeartbeats 4200000

def widened (base : Coefficient) (s : Spec) : Spec := {s with base := base}

def carriesWithBase (B A : ℚ) (base : Coefficient) (step : RationalPeelingPlanCm.Step) (s : Spec) : Prop :=
  ∃ old, carries B A step old ∧ s = widened base old

def query (p : Parameters) (N : ℕ) (positive : 0 < N) : CofinalAuxInputCm.Plan :=
  { FixedCofinalParametersCm.query p N positive with
    mainWidth := .pair (num p.base.numerator) (.pair (num p.base.denominator) .nil) }

def plan (p : Parameters) : T := PlannedCompactSetupCm.schedulePlan ((query p 1 (by decide)).main)

theorem literal (p : Parameters) (N : ℕ) (positive : 0 < N) :
    PlannedCompactSetupCm.schedulePlan ((query p N positive).main) = plan p := by rfl

theorem base_covers {B B' : ℚ} (positive : 0 < (B : ℝ)) (more : (B : ℝ) < B') :
    ∀ᶠ N : ℕ in atTop, alphabet kappa_u B N ≤ LatePrivateCutoffs.units B' N := by
  let between := ((B:ℝ)+(B':ℝ))/2
  have lower : (B:ℝ) < between := by dsimp only [between]; linarith only [more]
  have upper : between < (B':ℝ) := by dsimp only [between]; linarith only [more]
  filter_upwards [(alphabetScale kappa_u B kappa_u_pos positive).eventually (Iio_mem_nhds lower),
    (LatePrivateCutoffs.units_limit (positive.trans more)).eventually (Ioi_mem_nhds upper),
    timeTop.eventually_gt_atTop 0] with N narrow common t
  have narrowPos : 0 < (alphabet kappa_u B N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have commonPos : 0 < (LatePrivateCutoffs.units B' N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have compared := ((div_lt_iff₀ t).mp narrow).trans ((lt_div_iff₀ t).mp common)
  exact Nat.cast_le.mp ((log_lt_log_iff narrowPos commonPos).mp compared).le

theorem exists_plan (slack : ℝ) (positive : 0 < slack) :
    ∃ (p : Parameters) (B B' η A : ℚ) (margin : ℝ) (xs : List RationalPeelingPlanCm.Step),
      b_copp < (B:ℝ) ∧ (B:ℝ) < B' ∧ 2*(B':ℝ) < C_m+slack/4 ∧ (B':ℝ) ≤ 24/25 ∧
      0 < margin ∧ PeelingChainValidAt B kappa_u eta_copp margin (xs.map RationalPeelingPlanCm.Step.real) B (103/100) ∧
      value p.base = B' ∧ value p.auxiliaryCount = η ∧ value p.algebraic = A ∧
      eta_copp-3*margin/8 < (η:ℝ) ∧ (η:ℝ) < eta_copp-margin/4 ∧
      B-eta_copp < (A:ℝ) ∧ (A:ℝ)+(η:ℝ) < B-margin/8 ∧
      List.Forall₂ (carriesWithBase B A p.base) xs.reverse p.descending ∧
      (∀ᶠ N : ℕ in atTop, alphabet kappa_u B N ≤ LatePrivateCutoffs.units B' N) := by
  let tight := min slack (1/1000:ℝ)
  have tightPos : 0 < tight := lt_min positive (by norm_num)
  obtain ⟨p, B, η, A, margin, xs, lo, price, _, mp, chain, _, eta, alg, etaLo, etaHi, algLo, algHi, specs⟩ :=
    FixedCofinalParametersCm.exists_plan tight tightPos
  have cm : C_m = 2*b_copp := by unfold b_copp; ring
  have bound : (B:ℝ) < min ((C_m+slack/4)/2) (24/25) := by
    apply lt_min
    · linarith only [price,min_le_left slack (1/1000:ℝ)]
    · linarith only [price,min_le_right slack (1/1000:ℝ), cm,b_copp_bounds.2]
  obtain ⟨B', more, less⟩ := exists_rat_btwn bound
  have B'pos := (b_copp_pos.trans lo).trans more
  have B'upper : (B':ℝ) ≤ 24/25 := less.le.trans (min_le_right _ _)
  have b0 : 0 ≤ B' := by exact_mod_cast B'pos.le
  have b1 : B' ≤ 1 := by exact_mod_cast B'upper.trans (by norm_num : (24/25:ℝ)≤1)
  let base := encode B' b0 (b1.trans (by norm_num))
  have vbase : value base = B' := RationalBandSpecsCm.value_encode _ _ _
  have bounded : base.numerator ≤ base.denominator := by
    have d : 0 < (base.denominator:ℚ) := Nat.cast_pos.mpr base.positive
    have h := (div_le_iff₀ d).mp (show value base ≤ 1 from vbase.trans_le b1)
    rw [one_mul] at h
    exact_mod_cast h
  let final : Parameters := {p with base := base, descending := p.descending.map (widened base), baseBound := bounded}
  have carried : List.Forall₂ (carriesWithBase B A base) xs.reverse final.descending := by
    change List.Forall₂ (carriesWithBase B A base) xs.reverse (p.descending.map (widened base))
    generalize hx : xs.reverse = as at specs ⊢
    generalize hy : p.descending = bs at specs ⊢
    clear hx hy
    induction specs with
    | nil => exact .nil
    | @cons step spec steps wire head rest ih => exact .cons ⟨spec,head,rfl⟩ ih
  have within : 2*(B':ℝ) < C_m+slack/4 := by
    linarith only [less.trans_le (min_le_left _ _)]
  exact ⟨final,B,B',η,A,margin,xs,lo,more,within,B'upper,mp,chain,vbase,eta,alg,
    etaLo,etaHi,algLo,algHi,carried,base_covers (b_copp_pos.trans lo) more⟩

end CofinalCommonBaseCm

#print axioms CofinalCommonBaseCm.exists_plan
