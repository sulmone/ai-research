/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3FPhaseLedger
import all BatchFailureCoverageCm

@[expose] public section

noncomputable section
namespace Wave3GConstantBatch

open Filter BitTape BatchFailureCoverageCm BatchStageTraceCm MeasureTheory
open IntegerInputScales

def phasePrice : Phase → ℝ
  | .reconstruction => 14/25
  | _ => 1/10

private theorem total_price : (∑ phase : Phase, phasePrice phase) = 24/25 := by
  have cases : (Finset.univ : Finset Phase) =
      {.setup, .cascade, .auxiliary, .sparse, .reconstruction} := by decide
  rw [cases]
  norm_num [phasePrice]

/-- The retry panel needs a positive batch floor. A single CRT trial
is enough when its miss debit and the other four prices leave this
fixed reserve. -/
theorem batch_success {Aux : Type} [Fintype Aux] [DecidableEq Aux] (D : Driver Aux)
    (prices : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      ∀ phase : Phase, BitZFair.law.real (D.failed N k phase) ≤ phasePrice phase) :
    PanelRetryClosureCm.BatchSuccess D.batch.engine := by
  apply prices.mono
  intro k paid η hη
  refine ⟨1/25, by norm_num, ?_⟩
  filter_upwards [paid, eventually_gt_atTop (0 : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N bounded positive H0
  intro composite
  have sum : (∑ phase : Phase, BitZFair.law.real (D.failed N k phase)) ≤ 24/25 :=
    (Finset.sum_le_sum (fun phase _ => bounded composite phase)).trans_eq total_price
  have floor := Wave3DBatchLaws.fair_batch_probability_floor Finset.univ (D.failed N k)
    {w | (D.out N k w).isSome = true} (24/25) (D.measurable_success N k)
    (D.failure_coverage N k positive) sum
  have expo : Real.exp (-η*H N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) H0)
  change _ ≤ BitZFair.law.real {w | (D.out N k w).isSome = true}
  calc
    _ ≤ (1/25 : ℝ) := mul_le_of_le_one_right (by norm_num) expo
    _ ≤ _ := by linarith only [floor]

theorem challenge_of_single_switch {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (prices : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      ∀ phase : Phase, BitZFair.law.real (D.failed N k phase) ≤ phasePrice phase) :
    ChallengeShapeAudit.CoppersmithGoal :=
  D.batch.challenge_of_success rh grh (batch_success D prices)

end Wave3GConstantBatch

#print axioms Wave3GConstantBatch.batch_success
#print axioms Wave3GConstantBatch.challenge_of_single_switch
