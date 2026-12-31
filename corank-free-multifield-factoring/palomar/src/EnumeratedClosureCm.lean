/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedScheduleCm
public import Wave3GRestrictedDebit

@[expose] public section

/-! Pick a late index for a fixed numerical schedule, then charge the
same good-genus event and five reached failure debits. -/
noncomputable section
namespace EnumeratedClosureCm

open BitTape BitXCode Filter Real IntegerInputScales Coppersmith
open BatchFailureCoverageCm (Driver)
open BatchStageTraceCm (Phase)

theorem index_tendsto (plan : T) :
    Tendsto (EnumeratedScheduleCm.index plan) atTop atTop := by
  apply tendsto_atTop.2
  intro low
  exact (eventually_ge_atTop low).mono (fun pad h => h.trans (EnumeratedScheduleCm.padded plan pad))

theorem late {P : ℕ → Prop} (plan : T) (slack : ℝ) (pos : 0 < slack)
    (paid : ∀ᶠ padding : ℕ in atTop, P (EnumeratedScheduleCm.index plan padding)) :
    ∃ k : ℕ, 0 < k ∧ (BitYCutoffCm.coefficient k : ℝ) < 2*b_copp + slack/4 ∧ P k := by
  have coefficient := (index_tendsto plan).eventually
    (BitYCutoffCm.coefficient_eventually (slack/4) (by positivity))
  have positive := (index_tendsto plan).eventually (eventually_gt_atTop (0 : ℕ))
  obtain ⟨pad, ⟨debits, budget⟩, started⟩ := ((paid.and coefficient).and positive).exists
  have equality : 2 * b_copp = C_m := by unfold b_copp; ring
  exact ⟨_, started, by rwa [equality], debits⟩

def prices {Aux : Type} (D : Driver Aux) (slack : ℝ) (k : ℕ) : Prop :=
  ∃ (good : ℕ → Set BitZFair.Bits) (weight : ℝ), 0 < weight ∧
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      weight * exp (-(slack/2)*H N) ≤ BitZFair.law.real (good N) ∧
      ∀ phase : Phase, BitZFair.law.real (good N ∩ D.failed N k phase) ≤
        Wave3GConstantBatch.phasePrice phase * BitZFair.law.real (good N)

theorem challenge {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (paid : ∀ slack : ℝ, 0 < slack → ∃ plan : T, ∀ᶠ padding : ℕ in atTop,
      prices D slack (EnumeratedScheduleCm.index plan padding)) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply Wave3GRestrictedDebit.challenge_of_single_switch D rh grh
  intro slack pos
  obtain ⟨plan, reached⟩ := paid slack pos
  exact late plan slack pos reached

end EnumeratedClosureCm

#print axioms EnumeratedClosureCm.challenge
