/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConstantBatch
import all Wave3GConstantBatch

@[expose] public section

noncomputable section
namespace Wave3GRestrictedDebit

open BitTape Filter Real MeasureTheory IntegerInputScales
open BatchFailureCoverageCm BatchStageTraceCm Coppersmith
open scoped Topology

/-- Restrict the debit to the same good event used for the lower
probability. The whole batch includes the resulting successes. -/
theorem restricted_floor {I : Type*} (targets : Finset I)
    (failed : I → Set BitZFair.Bits) (good success : Set BitZFair.Bits) (save : ℝ)
    (measurableSuccess : MeasurableSet success)
    (covers : successᶜ ⊆ ⋃ i ∈ targets, failed i)
    (debit : (∑ i ∈ targets, BitZFair.law.real (good ∩ failed i)) ≤ (1-save)*BitZFair.law.real good) :
    save*BitZFair.law.real good ≤ BitZFair.law.real success := by
  have h : good \ success ⊆ ⋃ i ∈ targets, good ∩ failed i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (covers hx.2)
    obtain ⟨hi,miss⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi, hx.1, miss⟩⟩
  have miss := (measureReal_mono h (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le targets _).trans debit)
  have sum := measureReal_inter_add_sdiff (μ:=BitZFair.law) (s:=good) measurableSuccess
  have goodHit := measureReal_mono (μ:=BitZFair.law) (Set.inter_subset_right (s:=good) (t:=success))
    (measure_ne_top _ _)
  rw [sub_mul,one_mul] at miss
  linarith only [miss, sum, goodHit]

/-- Choose the schedule after the requested exponent tolerance. A
small good-genus mass loss is paid once, before admission.
The paid tags need only leave a fixed positive saving. -/
theorem challenge_of_restricted_batches {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (save : ℝ) (savePos : 0<save)
    (paid : ∀ slack : ℝ, 0 < slack →
      ∃ k : ℕ, 0 < k ∧ (BitYCutoffCm.coefficient k : ℝ) < 2*b_copp+slack/4 ∧
      ∃ (good : ℕ→Set BitZFair.Bits) (weight : ℝ), 0 < weight ∧
      ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
        weight * exp (-(slack/2)*H N) ≤ BitZFair.law.real (good N) ∧
        (∑ phase : Phase, BitZFair.law.real (good N ∩ D.failed N k phase)) ≤
          (1-save)*BitZFair.law.real (good N)) :
    ChallengeShapeAudit.CoppersmithGoal := by
  let P := D.batch.engine
  have allZero := PaperTheorem.allCharacters rh grh
  have primality : ∀ N, NativeLiteralPrimeTest.test N = true ↔ N.Prime :=
    NativeLiteralPrimeTest.correct rh
      (BitGenusDirichletGRHImport.ofDirichletLFunction (PaperTheorem.rightOfHalf allZero) allZero)
  apply OneNorm.coppersmith_statement_matches_challenge_shape.mp
  obtain ⟨d, clock⟩ := NodeCm.cost P primality
  apply OneNorm.coppersmith_of_scheduled_success (NodeCm.block P) (PanelCm.probability P)
    (fun N large => PanelCm.positive P large (primality N)) d clock
  intro slack positive
  obtain ⟨k,kpos,budget,good,weight,wt,price⟩ := paid slack positive
  have trials : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (save*weight)*exp (-(slack/2)*H N) ≤ P.chance N k := by
    filter_upwards [price, eventually_gt_atTop (0:ℕ)] with N p incumbent composite
    obtain ⟨floor, debit⟩ := p composite
    have mass := restricted_floor Finset.univ (D.failed N k) (good N)
      {w | (D.out N k w).isSome = true} save (D.measurable_success N k)
      (D.failure_coverage N k incumbent) debit
    change _ ≤ BitZFair.law.real {w | (D.out N k w).isSome = true}
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left floor savePos.le).trans mass
  have rate := PanelRetryClosureCm.eventual_gate_floor P k positive (mul_pos savePos wt) budget trials
  refine ⟨min 1 ((save*weight)/2), lt_min zero_lt_one (by positivity), ?_⟩
  filter_upwards [rate, eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (2^k : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h pos enough scale
  have mass : exp (-(C_m+slack)*H N) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [Coppersmith.C_m_pos, positive]) scale)
  cases primal : NativeLiteralPrimeTest.test N with
  | true =>
    rw [PanelCm.prob_prime P pos primal]
    have le := mul_le_mul_of_nonneg_right (min_le_left 1 ((save*weight)/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le
    rw [one_mul] at le
    exact le.trans mass
  | false =>
    have inside : k < Panel.count N := (Nat.lt_size.mpr enough).trans (Nat.lt_size_self _)
    have floor := h primal
    have same : 2*b_copp = C_m := by unfold b_copp; ring
    rw [same] at floor
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 ((save*weight)/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le).trans floor).trans
      (PanelCm.selected P pos primal kpos inside)

open private total_price from Wave3GConstantBatch

/-- Pay one reconstruction trial and four tenth-unit debits on
the same reached good event used for the scheduled lower floor. -/
theorem challenge_of_single_switch {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (paid : ∀ slack : ℝ, 0 < slack →
      ∃ k : ℕ, 0 < k ∧ (BitYCutoffCm.coefficient k : ℝ) < 2*b_copp+slack/4 ∧
      ∃ (good : ℕ→Set BitZFair.Bits) (weight : ℝ), 0 < weight ∧
      ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
        weight * exp (-(slack/2)*H N) ≤ BitZFair.law.real (good N) ∧
        ∀ phase : Phase, BitZFair.law.real (good N ∩ D.failed N k phase) ≤
          Wave3GConstantBatch.phasePrice phase * BitZFair.law.real (good N)) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply challenge_of_restricted_batches D rh grh (1/25) (by norm_num)
  intro slack slackPos
  obtain ⟨k,kpos,clock,good,weight,wp,law⟩ := paid slack slackPos
  refine ⟨k,kpos,clock,good,weight,wp,?_⟩
  filter_upwards [law] with N price
  intro composite
  obtain ⟨floor,each⟩ := price composite
  refine ⟨floor,(Finset.sum_le_sum (fun phase _ => each phase)).trans_eq ?_⟩
  rw [←Finset.sum_mul, total_price]
  norm_num

end Wave3GRestrictedDebit

#print axioms Wave3GRestrictedDebit.restricted_floor
#print axioms Wave3GRestrictedDebit.challenge_of_restricted_batches

#print axioms Wave3GRestrictedDebit.challenge_of_single_switch
