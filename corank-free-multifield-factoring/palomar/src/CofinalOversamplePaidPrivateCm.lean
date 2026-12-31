/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateOversamplePaidHistoryCm
public import FixedCofinalParametersCm
public import CofinalScheduleBudgetSplitCm
public import CofinalPrivateParityNormalizeCm
public import CofinalOversampleEarlyFactorCm
public import CofinalHistoryWinningLandingCm

@[expose] public section

/-! Replay each credited history branch of the oversampled private entry
using its measured private bill on the selected scheduled index and cutoff. -/
noncomputable section
namespace CofinalOversamplePaidPrivateCm

open BitTape BitXCode BitYBackend Filter
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open NumericPrivatePaidTraceCm (ScreenPaid)
open CofinalPrivateQuotaHistoryJoinCm (visitsCount bounded_accepted)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalPrivateParityNormalizeCm (normalized bill_width)
open Wave3GPrivateTenCenteredVisit (capVisits)
open MainPrivateCounterReserve (debit)
open CofinalBoundedPrivatePlanCm (mark)
open ScheduledNativeClockCm (generator cutoff gen packedIndex generator_index)
open CofinalScheduleBudgetSplitCm (reserve publicBudget)
open NumericPrivateOversamplePaidHistoryCm (fitsQuery result completedCost)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8200000
set_option synthInstance.maxSize 165000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def finish (narrow trim : Draw.Block CofinalWinningDriverCm.Tape) (q : PrivateOversamplePortsCm.Fits)
    (k budget : ℕ) (knobs probe rest : T) (I : Reduced q.val.N) (history : History) :=
  let source := CofinalHistoryWinningLandingCm.source generator q.val k
  let output := result q knobs probe rest source I history
  CofinalPublicWinningTailCm.finish (CofinalOversampledWideFirstCoreCm.checked narrow trim)
    (CofinalOversampledWideFirstCoreCm.landing narrow trim source output) budget

theorem replay (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (parameters : FixedCofinalParametersCm.Parameters) (positive : 0 < u * v)
    (k padding : ℕ) (knobs probe rest : T)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd (u * v)) (large : 4 ≤ u * v)
    (installed : BitYSlotControl.Installed) :
    let q := fitsQuery parameters (u * v) positive
    let B := PrivateArrayQuotaMountCm.B q.val
    let ζ := PrivateArrayQuotaMountCm.slack q.val
    let rawCount := Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ
    let budget := publicBudget k (u * v)
    let source := CofinalHistoryWinningLandingCm.source generator q.val k
    let land := finish narrow trim q k budget knobs probe rest
    ∀ {bits : List Bool},
      k = EnumeratedScheduleCm.index (PlannedPrivateEntryCm.plan q.val knobs probe rest) padding →
      NumericPrivateExtractionCm.inputBits rh grh (u * v) rawCount ≤ bits.length →
      (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh rawCount (u * v))
        (CofinalBoundedPrivatePlanCm.plan (u := u) (v := v) B ζ rh grh land) bits).1 = true →
      (∀ (I : Reduced (u * v)) (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        visits.length = rawCount → NumericPrivateExtractionCm.Fixed visits →
        (∀ i, visitsCount visits i ≤ capVisits (u * v) B ζ i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill, e.1.parityWidth ≤ 2 * (u * v).size) →
        (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
        completedCost q knobs probe rest padding (cutoff k (u * v)) (cutoff k (u * v)) I visits bill
          ≤ reserve k (u * v)) →
      (∀ (I J : Reduced (u * v)) (d : ℕ) (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        BitXHeap.Safe (u * v) d → BitTape.Private.Endpoint.result I J = .factor d →
        visits.length < rawCount → NumericPrivateExtractionCm.Fixed visits →
        (∀ i, visitsCount visits i + debit (mark (u := u) (v := v) I i J) ≤ capVisits (u * v) B ζ i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill, e.1.parityWidth ≤ 2 * (u * v).size) →
        (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
        CofinalWideFirstEarlyFactorCm.winningWork (u * v) d
          (NumericPrivatePaidHistoryCm.earlyPrice q.val knobs probe rest padding
            (cutoff k (u * v)) (cutoff k (u * v)) I J d visits bill) ≤ reserve k (u * v)) →
      CofinalClockedTransportCm.Replay generator
        (CofinalOversampledWideFirstCoreCm.checked narrow trim) (u * v) k bits := by
  intro q B ζ rawCount budget source land bits literal room won completedHalf factorHalf
  let cursor := NumericPrivateDrawCm.cursor rh grh rawCount (u * v)
  let tree := CofinalBoundedPrivatePlanCm.plan (u := u) (v := v) B ζ rh grh land
  have actualWord : AdaptiveClassTape.execute cursor tree bits = (true, (AdaptiveClassTape.execute cursor tree bits).2) :=
    Prod.ext won rfl
  obtain ⟨I, afterShared, shared, margin, paid⟩ := bounded_accepted (u := u) (v := v) B ζ rh grh large land room actualWord
  have horizon : PrivateArrayQuotaMountCm.raw q.val = rawCount := PrivateArrayQuotaMountCm.raw_eq q.val
  have sharedAtQuery : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q.val) q.val.N bits =
      (some I, afterShared) := by
    rw [horizon]
    exact shared
  have selected : CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding
      (cutoff k (u * v)) (cutoff k (u * v)) = source := by
    unfold CofinalPrivateHistoryReceiptCm.source source CofinalHistoryWinningLandingCm.source
      CofinalClockedBoundedCm.input
    rw [generator_index, packedIndex, ← literal]
    rfl
  cases paid with
  | completed original after count fixed trace read quota =>
    let visits := original.map normalized
    have fixed' := CofinalPrivateParityNormalizeCm.fixed original fixed
    have trace' := CofinalPrivateParityNormalizeCm.trace trace
    have len : visits.length = rawCount := by simpa only [visits, List.length_map] using count
    have read' : (land I (empty.after visits)).read after =
        some (true, (AdaptiveClassTape.execute cursor tree bits).2) := by
      rw [CofinalPrivateParityNormalizeCm.history]
      exact read
    have quota' i : visitsCount visits i ≤ capVisits (u * v) B ζ i := by
      rw [CofinalPrivateParityNormalizeCm.quota]
      exact quota i
    have complete : visits.length = PrivateArrayQuotaMountCm.raw q.val := len.trans horizon.symm
    have same : NumericFullPrivateTraceCm.Trace rh grh (PrivateArrayQuotaMountCm.raw q.val) I
        PrivatePlanInputCm.caps visits afterShared after := by
      rw [horizon]
      exact trace'
    obtain ⟨used, bill, split, order, charges, ran⟩ :=
      NumericPrivateOversamplePaidHistoryCm.completed q knobs probe rest padding
        (cutoff k (u * v)) (cutoff k (u * v)) rh grh odd installed I visits complete fixed' margin sharedAtQuery same
    change ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding
        (cutoff k (u * v)) (cutoff k (u * v))))
      (result q knobs probe rest
        (CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding (cutoff k (u * v)) (cutoff k (u * v)))
        I (empty.after visits)) used _ at ran
    rw [selected] at ran
    have pref := CofinalOversampledWideFirstCoreCm.raw_reached narrow trim ran
    have time := completedHalf I visits bill len fixed' quota' order (bill_width original bill order) charges
    have time' : CofinalNativePrivateLandingCm.prefixFee source
        (NumericPrivateOversamplePaidHistoryCm.completedPrice q knobs probe rest padding
          (cutoff k (u * v)) I visits bill) ≤ reserve k (u * v) := by
      unfold completedCost at time
      rwa [selected] at time
    exact CofinalPublicWinningTailCm.replay generator
      (CofinalOversampledWideFirstCoreCm.checked narrow trim) (u * v) k positive
      (CofinalOversampledWideFirstCoreCm.landing narrow trim source
        (result q knobs probe rest source I (empty.after visits)))
      pref split time' (CofinalScheduleBudgetSplitCm.paid k (u * v)).le read'
  | factor original beforeFactor count fixed trace J d drawn reply safe tailMargin quota =>
    let visits := original.map normalized
    have fixed' := CofinalPrivateParityNormalizeCm.fixed original fixed
    have trace' := CofinalPrivateParityNormalizeCm.trace trace
    have len : visits.length < rawCount := by simpa only [visits, List.length_map] using count
    have quota' i : visitsCount visits i + debit (mark (u := u) (v := v) I i J) ≤ capVisits (u * v) B ζ i := by
      rw [CofinalPrivateParityNormalizeCm.quota]
      exact quota i
    have properPrefix : visits.length < PrivateArrayQuotaMountCm.raw q.val := by
      rw [horizon]
      exact len
    have same : NumericFullPrivateTraceCm.Trace rh grh (PrivateArrayQuotaMountCm.raw q.val) I
        PrivatePlanInputCm.caps visits afterShared beforeFactor := by
      rw [horizon]
      exact trace'
    have factorAtQuery : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q.val) q.val.N beforeFactor =
        (some J, (AdaptiveClassTape.execute cursor tree bits).2) := by
      rw [horizon]
      exact drawn
    obtain ⟨used, bill, out, split, order, charges, prelude, off, returns⟩ :=
      NumericPrivateOversamplePaidHistoryCm.factor q.val knobs probe rest padding
        (cutoff k (u * v)) (cutoff k (u * v)) rh grh odd installed I J visits properPrefix fixed' d reply safe
        margin sharedAtQuery same tailMargin factorAtQuery
    change CofinalOversampleEarlyFactorCm.preludeBlock.Exec
      (CofinalWideFirstEarlyFactorCm.preludeInput (CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding
        (cutoff k (u * v)) (cutoff k (u * v)))) out used _ at prelude
    rw [selected] at prelude
    have time := factorHalf I J d visits bill safe reply len fixed' quota' order (bill_width original bill order) charges
    have fit : reserve k (u * v) ≤ cutoff k (u * v) := Nat.div_le_self _ _
    exact CofinalOversampleEarlyFactorCm.replay narrow trim generator (u * v) k d safe split prelude off returns
      (time.trans fit)

end CofinalOversamplePaidPrivateCm

#print axioms CofinalOversamplePaidPrivateCm.replay
