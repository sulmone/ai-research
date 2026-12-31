/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidHistoryCm
public import FixedCofinalParametersCm
public import CofinalScheduleBudgetSplitCm
public import CofinalPrivateParityNormalizeCm
public import CofinalWideFirstEarlyFactorCm
public import CofinalHistoryWinningLandingCm
import all CofinalWideFirstCoreCm
import all CofinalClockedGuardCm
import all CompactCheckedEpilogueCm

public section

/-! Replay each credited history branch using its measured private bill
on the original scheduled index and exact split binary cutoff. -/
noncomputable section
namespace CofinalWideFirstPaidPrivateCm

open BitTape BitXCode BitYBackend Filter
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open NumericPrivatePaidTraceCm (ScreenPaid)
open CofinalPrivateQuotaHistoryJoinCm (visitsCount bounded_accepted)
open CofinalPrivateHistoryPlanCm (empty)
open CofinalPrivateParityNormalizeCm (normalized bill_width)
open Wave3GPrivateTenCenteredVisit (capVisits)
open MainPrivateCounterReserve (debit)
open CofinalBoundedPrivatePlanCm (mark)
open ScheduledNativeClockCm (generator cutoff gen packedIndex generator_index)
open CofinalScheduleBudgetSplitCm (reserve publicBudget)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 162000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

@[expose] def finish (narrow : Draw.Block CofinalWinningDriverCm.Tape) (q : PrivateArrayQuotaMountCm.Query)
    (k budget : ℕ) (knobs probe rest : T) (I : Reduced q.N) (history : CofinalPrivateHistoryPlanCm.History) :=
  let source := CofinalHistoryWinningLandingCm.source generator q k
  let output := CofinalHistoryWinningLandingCm.result generator q k knobs probe rest I history
  CofinalPublicWinningTailCm.finish (CofinalWideFirstCoreCm.checked narrow)
    (CofinalWideFirstCoreCm.landing narrow source output) budget

theorem replay (narrow : Draw.Block CofinalWinningDriverCm.Tape) (parameters : FixedCofinalParametersCm.Parameters) (positive : 0 < u*v)
    (k padding : ℕ) (knobs probe rest : T)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd (u*v)) (large : 4 ≤ u*v)
    (installed : BitYSlotControl.Installed) :
    let q := FixedCofinalParametersCm.privateQuery parameters (u*v) positive
    let B := PrivateArrayQuotaMountCm.B q
    let ζ := PrivateArrayQuotaMountCm.slack q
    let rawCount := Wave3GPrivateTenCenteredVisit.raw (u*v) B ζ
    let budget := publicBudget k (u*v)
    let source := CofinalHistoryWinningLandingCm.source generator q k
    let land := finish narrow q k budget knobs probe rest
    ∀ {bits : List Bool},
      k = EnumeratedScheduleCm.index (PlannedPrivateEntryCm.plan q knobs probe rest) padding →
      NumericPrivateExtractionCm.inputBits rh grh (u*v) rawCount ≤ bits.length →
      (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh rawCount (u*v))
        (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh land) bits).1 = true →
      (∀ (I : Reduced (u*v)) (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        visits.length = rawCount → NumericPrivateExtractionCm.Fixed visits →
        (∀ i, visitsCount visits i ≤ capVisits (u*v) B ζ i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill,e.1.parityWidth ≤ 2*(u*v).size) →
        (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
        CofinalNativePrivateLandingCm.prefixFee source
          (NumericPrivatePaidHistoryCm.completedPrice q knobs probe rest padding (cutoff k (u*v)) I visits bill)
          ≤ reserve k (u*v)) →
      (∀ (I J : Reduced (u*v)) (d : ℕ) (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        BitXHeap.Safe (u*v) d → BitTape.Private.Endpoint.result I J = .factor d →
        visits.length < rawCount → NumericPrivateExtractionCm.Fixed visits →
        (∀ i, visitsCount visits i+debit (mark (u:=u) (v:=v) I i J) ≤ capVisits (u*v) B ζ i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill,e.1.parityWidth ≤ 2*(u*v).size) →
        (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
        CofinalWideFirstEarlyFactorCm.winningWork (u*v) d
          (NumericPrivatePaidHistoryCm.earlyPrice q knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v))
            I J d visits bill) ≤ reserve k (u*v)) →
      CofinalClockedTransportCm.Replay generator (CofinalWideFirstCoreCm.checked narrow) (u*v) k bits := by
  intro q B ζ rawCount budget source land bits literal room won completedHalf factorHalf
  let cursor := NumericPrivateDrawCm.cursor rh grh rawCount (u*v)
  let tree := CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh land
  have actualWord : AdaptiveClassTape.execute cursor tree bits = (true,(AdaptiveClassTape.execute cursor tree bits).2) :=
    Prod.ext won rfl
  obtain ⟨I,afterShared,shared,margin,paid⟩ := bounded_accepted (u:=u) (v:=v) B ζ rh grh large land room actualWord
  have horizon : PrivateArrayQuotaMountCm.raw q = rawCount := PrivateArrayQuotaMountCm.raw_eq q
  have sharedAtQuery : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q) q.N bits =
      (some I,afterShared) := by
    rw [horizon]
    exact shared
  have selected : CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) =
      source := by
    unfold CofinalPrivateHistoryReceiptCm.source source CofinalHistoryWinningLandingCm.source
      CofinalClockedBoundedCm.input
    rw [generator_index,packedIndex,← literal]
    rfl
  cases paid with
  | completed original after count fixed trace read quota =>
    let visits := original.map normalized
    have fixed' := CofinalPrivateParityNormalizeCm.fixed original fixed
    have trace' := CofinalPrivateParityNormalizeCm.trace trace
    have len : visits.length = rawCount := by simpa only [visits,List.length_map] using count
    have read' : (land I (empty.after visits)).read after = some (true,(AdaptiveClassTape.execute cursor tree bits).2) := by
      rw [CofinalPrivateParityNormalizeCm.history]
      exact read
    have quota' i : visitsCount visits i ≤ capVisits (u*v) B ζ i := by
      rw [CofinalPrivateParityNormalizeCm.quota]
      exact quota i
    have complete : visits.length = PrivateArrayQuotaMountCm.raw q := len.trans horizon.symm
    have same : NumericFullPrivateTraceCm.Trace rh grh (PrivateArrayQuotaMountCm.raw q) I
        PrivatePlanInputCm.caps visits afterShared after := by
      rw [horizon]
      exact trace'
    obtain ⟨used,bill,split,order,charges,ran⟩ := NumericPrivatePaidHistoryCm.completed q knobs probe rest padding
      (cutoff k (u*v)) (cutoff k (u*v)) rh grh odd installed I visits complete fixed' margin sharedAtQuery same
    change PlannedPrivateEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding
        (cutoff k (u*v)) (cutoff k (u*v))))
      (CofinalPrivateHistoryTraceCm.result q knobs probe rest
        (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)))
        I (empty.after visits)) used _ at ran
    rw [selected] at ran
    have pref := CofinalWideFirstCoreCm.raw_reached narrow ran
    have time := completedHalf I visits bill len fixed' quota' order (bill_width original bill order) charges
    exact CofinalPublicWinningTailCm.replay generator (CofinalWideFirstCoreCm.checked narrow) (u*v) k positive
      (CofinalWideFirstCoreCm.landing narrow source
        (CofinalPrivateHistoryTraceCm.result q knobs probe rest source I (empty.after visits)))
      pref split time (CofinalScheduleBudgetSplitCm.paid k (u*v)).le read'
  | factor original beforeFactor count fixed trace J d drawn reply safe tailMargin quota =>
    let visits := original.map normalized
    have fixed' := CofinalPrivateParityNormalizeCm.fixed original fixed
    have trace' := CofinalPrivateParityNormalizeCm.trace trace
    have len : visits.length < rawCount := by simpa only [visits,List.length_map] using count
    have quota' i : visitsCount visits i + debit (mark (u:=u) (v:=v) I i J) ≤ capVisits (u*v) B ζ i := by
      rw [CofinalPrivateParityNormalizeCm.quota]
      exact quota i
    have properPrefix : visits.length < PrivateArrayQuotaMountCm.raw q := by
      rw [horizon]
      exact len
    have same : NumericFullPrivateTraceCm.Trace rh grh (PrivateArrayQuotaMountCm.raw q) I
        PrivatePlanInputCm.caps visits afterShared beforeFactor := by
      rw [horizon]
      exact trace'
    have factorAtQuery : NumericPrivateDrawCm.cursor rh grh (PrivateArrayQuotaMountCm.raw q) q.N beforeFactor =
        (some J,(AdaptiveClassTape.execute cursor tree bits).2) := by
      rw [horizon]
      exact drawn
    obtain ⟨used,bill,out,split,order,charges,prelude,off,returns⟩ :=
      NumericPrivatePaidHistoryCm.factor RetimedMainPlannedSetupCm.block q knobs probe rest padding
        (cutoff k (u*v)) (cutoff k (u*v)) rh grh odd installed I J visits properPrefix fixed' d reply safe
        margin sharedAtQuery same tailMargin factorAtQuery
    change (CofinalGroupedAndWideCm.block RetimedMainPlannedSetupCm.block).Exec
      (CofinalWideFirstEarlyFactorCm.preludeInput (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding
        (cutoff k (u*v)) (cutoff k (u*v)))) out used _ at prelude
    rw [selected] at prelude
    have time := factorHalf I J d visits bill safe reply len fixed' quota' order (bill_width original bill order) charges
    have fit : reserve k (u*v) ≤ cutoff k (u*v) := Nat.div_le_self _ _
    exact CofinalWideFirstEarlyFactorCm.replay narrow generator (u*v) k d safe split prelude off returns (time.trans fit)

end CofinalWideFirstPaidPrivateCm

#print axioms CofinalWideFirstPaidPrivateCm.replay
