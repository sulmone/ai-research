/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BatchFailureCoverageCm
public import Wave3EFairBatch

@[expose] public section

namespace Wave3FPhaseLedger

open BatchFailureCoverageCm BatchStageTraceCm Filter

/-- Prices attached to the actual terminal tags of the paid driver
suffice for the Coppersmith challenge. The covering events live on
the driver's own fair stream. -/
theorem challenge_of_phase_prices {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (priced : ℕ → ℕ → Phase → Set BitZFair.Bits)
    (charges : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      ∀ phase, D.failed N k phase ⊆ priced N k phase ∧ BitZFair.law.real (priced N k phase) ≤ 1/10) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply D.challenge_of_failure_sum rh grh
  apply charges.mono
  intro k current
  filter_upwards [current] with N ledger composite
  exact Wave3EFairBatch.terminal_failure_sum (by decide : Fintype.card Phase = 5)
    (D.failed N k) (priced N k) (fun phase => (ledger composite phase).1)
    (fun phase => (ledger composite phase).2)

end Wave3FPhaseLedger

#print axioms Wave3FPhaseLedger.challenge_of_phase_prices
