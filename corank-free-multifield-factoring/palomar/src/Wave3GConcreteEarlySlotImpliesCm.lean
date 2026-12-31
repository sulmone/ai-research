/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealPrivatePrefixCm
public import ReachedNarrowCRTPrivatePrefixCm

@[expose] public section

/-! Early-slot factor extraction for `CofinalIdealPrivatePrefixCm.screens`. -/
noncomputable section
namespace Wave3GConcreteEarlySlotImpliesCm

open BitTape
open KalaiClassLaw (Reduced)
open CofinalIdealPrivatePrefixCm (screens)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1200000

/-- If `screens` reads an `.early true` slot, then some draw in the family is a
factor endpoint. -/
theorem screens_early_exists_factor
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (seed : Reduced N) :
    ∀ (n : ℕ) (draws : Fin n → Reduced N) (init : CofinalPrivateHistoryPlanCm.History)
      (bits after : List Bool),
      (screens rh cg seed draws init).read bits = some (.early true, after) →
        ∃ i : Fin n, ∃ d : ℕ,
          BitTape.Private.Endpoint.result seed (draws i) = .factor d := by
  intro n
  induction n with
  | zero =>
      intro draws init bits after h
      exfalso
      -- `screens` at `n = 0` is `.done (.complete init)`, whose read is never `.early true`.
      simp [screens, FairStoppedSuffix.Reader.read] at h
  | succ n ih =>
      intro draws init bits after h
      -- Case split on the first draw's endpoint result.
      cases hr : BitTape.Private.Endpoint.result seed (draws 0) with
      | factor d =>
          exact ⟨0, d, hr⟩
      | accepted x =>
          by_cases ha : 0 < x.endpoint.a
          · -- Positive endpoint: `screens` binds the numeric screen and recurses.
            have hrec := h
            simp only [screens, hr, dite_eq_left ha, FairStoppedSuffix.Reader.execute_bind] at hrec
            cases hsc : (NumericPrivatePlanLawCm.screen rh cg (N := N) x ha).read bits with
            | none =>
                rw [hsc] at hrec
                cases hrec
            | some p =>
                rcases p with ⟨rep, tail⟩
                rw [hsc] at hrec
                obtain ⟨i, d, hi⟩ := ih (fun j => draws j.succ) (init.record x rep) tail after hrec
                exact ⟨i.succ, d, hi⟩
          · -- Non-positive endpoint: `screens` returns `.done (.early false)`, contradiction.
            exfalso
            simp [screens, hr, dite_eq_right ha, FairStoppedSuffix.Reader.read] at h

end Wave3GConcreteEarlySlotImpliesCm

#print axioms Wave3GConcreteEarlySlotImpliesCm.screens_early_exists_factor
