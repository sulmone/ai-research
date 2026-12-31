/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidHistoryCm
public import CofinalWideFirstEarlyFactorCm
public import CofinalScheduleBudgetSplitCm
public import CofinalFixedIndexClosureCm
public import NumericPrivateActualPrefixRateCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivatePaidTraceCm

@[expose] public section

/-! Separate the exact paid collector from the outer private cost on
both branches, then fit their combined rates in the private half. -/
noncomputable section
namespace CofinalPrivateHalfRateCm

open BitTape BitXCode Filter BitYBackend
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query raw)
open ScheduledPrivateTraceCm (Visit)
open NumericPrivatePaidTraceCm (amount)
open ScheduledNativeClockCm (cutoff gen)
open CofinalScheduleBudgetSplitCm (reserve)

set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

def collect (q : Query) {I : Reduced q.N} (bill : List (Visit I × ℕ)) : ℕ :=
  amount (raw q) (NumericPrivatePaidHistoryCm.context q) NumericPrivatePaidHistoryCm.caps bill

def completedCost (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I : Reduced q.N) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  CofinalNativePrivateLandingCm.prefixFee (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff)
    (NumericPrivatePaidHistoryCm.completedPrice q knobs probe rest padding limit I visits bill)

def earlyCost (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I J : Reduced q.N) (d : ℕ) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  CofinalWideFirstEarlyFactorCm.winningWork q.N d
    (NumericPrivatePaidHistoryCm.earlyPrice q knobs probe rest padding limit cutoff I J d visits bill)

theorem completed_split (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I : Reduced q.N) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) :
    completedCost q knobs probe rest padding limit cutoff I visits bill =
      completedCost q knobs probe rest padding limit cutoff I visits [] + collect q bill := by
  have zero : collect q ([] : List (Visit I × ℕ)) = 0 := rfl
  change collect q ([] : List (Visit I × ℕ)) = 0 at zero
  unfold completedCost CofinalNativePrivateLandingCm.prefixFee NumericPrivatePaidHistoryCm.completedPrice
    NumericPrivatePaidHistoryCm.acquisitionPrice NumericPrivatePaidEntryCm.price
  unfold collect at zero ⊢
  rw [zero]
  dsimp only
  omega

theorem early_split (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I J : Reduced q.N) (d : ℕ) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) :
    earlyCost q knobs probe rest padding limit cutoff I J d visits bill =
      earlyCost q knobs probe rest padding limit cutoff I J d visits [] + 2*collect q bill := by
  have zero : collect q ([] : List (Visit I × ℕ)) = 0 := rfl
  unfold earlyCost CofinalWideFirstEarlyFactorCm.winningWork CofinalWideFirstEarlyFactorCm.candidateWork
    NumericPrivatePaidHistoryCm.earlyPrice NumericPrivatePaidHistoryCm.acquisitionPrice
    NumericPrivatePaidHistoryCm.earlyCollectorPrice NumericPrivatePaidEntryCm.price
  rw [CompactCandidateGuardBillCm.bill_unfold,CompactCandidateGuardBillCm.bill_unfold]
  unfold collect at zero ⊢
  rw [zero]
  dsimp only
  omega

private theorem half_fits {X : ℕ → Type} {a : ℝ} {work : Cost X} (k : ℕ)
    (rate : Rate a work) (room : a < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ x, work N x ≤ reserve k N := by
  have twice := CofinalFixedIndexClosureCm.fits (gen k) ((Rate.c 2).left rate) room
  filter_upwards [twice] with N bounds
  intro x
  have charged : 2*work N x ≤ cutoff k N := bounds x
  unfold reserve
  omega

/-- Only the two outer rate bounds remain after the measured collector
bill was priced by the actual guarded prefix and its exact visit counts. -/
theorem half_with_rates {X Y : ℕ → Type} {a b c : ℝ}
    {normalOuter : Cost X} {earlyOuter : Cost Y} {normalCollector : Cost X} {earlyCollector : Cost Y}
    (k : ℕ) (normalRate : Rate a normalOuter) (earlyRate : Rate b earlyOuter)
    (normalVisits : Rate c normalCollector) (earlyVisits : Rate c earlyCollector)
    (normalRoom : a < (BitYCutoffCm.coefficient (gen k) : ℝ))
    (earlyRoom : b < (BitYCutoffCm.coefficient (gen k) : ℝ))
    (visitRoom : c < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (∀ x, normalOuter N x+normalCollector N x ≤ reserve k N) ∧
      (∀ y, earlyOuter N y+2*earlyCollector N y ≤ reserve k N) := by
  have normal := half_fits k
    ((normalRate.widen (le_max_left _ _)).add (normalVisits.widen (le_max_right _ _)))
    (max_lt normalRoom visitRoom)
  have early := half_fits k
    ((earlyRate.widen (le_max_left _ _)).add
      (((Rate.c 2).left earlyVisits).widen (le_max_right _ _)))
    (max_lt earlyRoom visitRoom)
  exact normal.and early

end CofinalPrivateHalfRateCm

#print axioms CofinalPrivateHalfRateCm.completed_split
#print axioms CofinalPrivateHalfRateCm.early_split
#print axioms CofinalPrivateHalfRateCm.half_with_rates
