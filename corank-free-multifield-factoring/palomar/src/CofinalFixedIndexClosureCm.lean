/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedClosureCm
public import BitYBackendRate
public import Batteries.Tactic.OpenPrivate
import all BitYBackendRate
import all CompiledBatchCm

@[expose] public section

/-! Close the retry argument at an executable index for each slack. -/
noncomputable section
namespace CofinalFixedIndexClosureCm

open BitTape BitYBackend Filter Real IntegerInputScales Coppersmith
open private primeTest from CompiledBatchCm

set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

theorem fits {X : ℕ→Type} (k : ℕ) {a : ℝ} {work : Cost X}
    (rate : Rate a work) (room : a < (BitYCutoffCm.coefficient k : ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ x : X N,work N x≤BitYCutoffCm.f k N := by
  let gap := ((BitYCutoffCm.coefficient k : ℝ)-a)/2
  have positive : 0<gap := half_pos (sub_pos.mpr room)
  have inside : a+gap < (BitYCutoffCm.coefficient k : ℝ) := by
    dsimp only [gap]
    linarith
  filter_upwards [rate.bound gap positive,
    BitYCutoff.lower (BitYCutoffCm.f_pos k) (BitYCutoffCm.f_limit k) inside] with N actual available
  intro x
  exact_mod_cast (actual x).trans available

def Wins (B : CompiledBatchCm.Batch) (slack : ℝ) (k : ℕ) : Prop :=
  ∃ weight : ℝ,0<weight ∧ ∀ᶠ N : ℕ in atTop,
    NativeLiteralPrimeTest.test N=false →
      weight*exp (-(slack/2)*H N)≤B.engine.chance N k

theorem challenge (B : CompiledBatchCm.Batch) (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    (paid : ∀ slack : ℝ,0<slack → ∃ k : ℕ,0<k ∧
      (BitYCutoffCm.coefficient k : ℝ)<C_m+slack/4 ∧ Wins B slack k) : ChallengeShapeAudit.CoppersmithGoal := by
  let P := B.engine
  have primality := primeTest rh grh
  apply OneNorm.coppersmith_statement_matches_challenge_shape.mp
  obtain ⟨d,clock⟩ := B.retry_clock rh grh
  apply OneNorm.coppersmith_of_scheduled_success (NodeCm.block P) (PanelCm.probability P)
    (fun N large=>PanelCm.positive P large (primality N)) d clock
  intro slack positive
  obtain ⟨k,kpos,budget,weight,wt,trials⟩ := paid slack positive
  have same : 2*b_copp=C_m := by unfold b_copp;ring
  rw [←same] at budget
  have rate := PanelRetryClosureCm.eventual_gate_floor P k positive wt budget trials
  refine ⟨min 1 (weight/2),lt_min zero_lt_one (by positivity),?_⟩
  filter_upwards [rate,eventually_gt_atTop (0:ℕ),eventually_ge_atTop (2^k : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h pos enough scale
  have mass : exp (-(C_m+slack)*H N)≤1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg Coppersmith.C_m_pos.le positive.le)) scale)
  cases primal : NativeLiteralPrimeTest.test N with
  | true =>
    rw [PanelCm.prob_prime P pos primal]
    have bound := mul_le_mul_of_nonneg_right (min_le_left 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le
    rw [one_mul] at bound
    exact bound.trans mass
  | false =>
    have inside : k<Panel.count N := (Nat.lt_size.mpr enough).trans (Nat.lt_size_self _)
    have floor := h primal
    rw [same] at floor
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le).trans floor).trans
      (PanelCm.selected P pos primal kpos inside)

end CofinalFixedIndexClosureCm

#print axioms CofinalFixedIndexClosureCm.fits
#print axioms CofinalFixedIndexClosureCm.challenge
