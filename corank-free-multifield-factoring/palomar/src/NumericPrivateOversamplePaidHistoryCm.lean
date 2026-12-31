/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledPrivateOversampleEntryCm
public import CofinalOversampleEarlyFactorCm
public import CofinalActualPrivateHalfBoundsCm
public import NumericPrivateCompletedOuterRateCm
public import RetimedMainFloorSharpRateCm
public import Batteries.Tactic.OpenPrivate
public import PrivateAcquisitionCm
import all PrivateAcquisitionCm
public import NumericPrivateEntryCm
import all NumericPrivateEntryCm
public import NumericPrivateOuterRateCm
import all NumericPrivateOuterRateCm
public import PrivateQuotaPortsCm
import all PrivateQuotaPortsCm
public import PrivateOversamplePortsCm
import all PrivateOversamplePortsCm
import all NumericPrivateOversampleEntryCm
import all CofinalMainSignedSchedulerCm
import all PrivateArchiveCapMountCm
import all PrivateBootPreparationCm
import all PrivateSharedBootCm
import all PrivateThenSetupCm
import all NumericPrivatePaidTraceCm

public section

/-! Physical witnesses and private half-budget bounds for both private
history outcomes of `ScheduledPrivateOversampleEntryCm.block`. -/
noncomputable section
namespace NumericPrivateOversamplePaidHistoryCm

open BitTape BitXCode BitYBackend Filter Real IntegerInputScales
open KalaiClassLaw (Reduced)
open CofinalPrivateHistoryPlanCm (History empty)
open PrivateArrayQuotaMountCm (Query raw target)
open PrivateOversamplePortsCm (Fits numerator denominator ceiling stage_price prepare_price trim_price)
open NumericPrivateExtractionCm (Fixed)
open NumericFullPrivateTraceCm (Trace)
open NumericPrivatePaidTraceCm (ScreenPaid amount)
open ScheduledPrivateTraceCm (Visit)
open MainPrivateScreenScan (zeroCounts)
open FixedCofinalParametersCm (Parameters privateQuery)
open ScheduledNativeClockCm (gen cutoff)
open CofinalScheduleBudgetSplitCm (reserve)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalPrivateQuotaHistoryJoinCm (visitsCount)
open Wave3GPrivateTenCenteredVisit (rawRate capVisits)
open NumericPrivatePaidHistoryCm (caps context model acquisitionPrice earlyCollectorPrice earlyPrice pendingFrames)
open private calcFrames from PrivateAcquisitionCm
open private station acquire cap idle from NumericPrivateEntryCm
open private pairBillSmall tokenSmall numSmall pairWidthSmall queryWidthSmall
  rawSmall targetSmall querySmall nSmall savedSmall from NumericPrivateOuterRateCm
open private extract from PrivateQuotaPortsCm
open private fast packed from PrivateOversamplePortsCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8600000

theorem query_fits (p : Parameters) (N : ℕ) (positive : 0 < N) :
    numerator (privateQuery p N positive) ≤ 3 * denominator (privateQuery p N positive) := by
  unfold numerator denominator privateQuery
  dsimp only
  have b := Nat.mul_le_mul_right p.slack.denominator p.baseBound
  have s := Nat.mul_le_mul_right p.base.denominator p.slackBound
  nlinarith only [b, s]

@[expose] def fitsQuery (p : Parameters) (N : ℕ) (positive : 0 < N) : Fits :=
  ⟨privateQuery p N positive, query_fits p N positive⟩

@[expose] def result (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.val.N) (history : History) : Store PlannedPrivateEntryCm.Tape Cell :=
  NumericPrivateOversampleEntryCm.output q knobs probe rest publicState I history.last history.rows

@[expose] def oversampleAfterPrice (q : Fits) (knobs probe rest : T) (rows : List TenScreenPrivateParityCm.Row) : ℕ :=
  ((TreeIO.tape (PrivateArrayQuotaMountCm.output q.val)).length + 2 + 1 +
    NumericPrivateOversampleEntryCm.queryPrice q.val knobs probe rest) + 1 + stage_price q rows + 2

@[expose] def completedPrice (q : Fits) (knobs probe rest : T) (padding limit : ℕ)
    (I : Reduced q.val.N) (vs : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  NumericPrivatePaidEntryCm.price q.val knobs probe rest padding limit
    (acquisitionPrice q.val I (amount (raw q.val) (context q.val) caps bill + 1))
    (oversampleAfterPrice q knobs probe rest (empty.after vs).rows)

def cutStage : Draw.Block NumericPrivateEntryCm.Tape :=
  Draw.Block.choose NumericPrivateEntryCm.completed NumericPrivateOversampleEntryCm.finish.draw idle

theorem literal (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    {archived : Store NumericFullPrivateAcquisitionCm.Tape Cell} {coins : List Bool} {acquisition paid : ℕ}
    (actual : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (raw q) (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps)
      archived coins acquisition)
    (out : Store NumericPrivateEntryCm.Tape Cell)
    (cut : cutStage.Exec
      (NumericPrivatePaidEntryCm.current q knobs probe rest
        (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff) archived)
      out [] paid) :
    ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff))
      out coins (NumericPrivatePaidEntryCm.price q knobs probe rest padding limit acquisition paid) := by
  let p := PlannedPrivateEntryCm.plan q knobs probe rest
  let input := CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff
  let target := NumericPrivateEntryCm.start q knobs probe rest input
  have decoder := NumericPrivatePlanBillCm.Decode.prepare_exec q.N p padding limit cutoff target
    (fun _ => rfl) rfl rfl rfl
  let initial := NumericPrivatePlanMountCm.literal q knobs probe rest
  let prepared := NumericPrivateEntryCm.bank (PrivateStationMountCm.bank initial input) (fun _ => [])
  have installed := NumericPrivateStationBillCm.install q.N initial input rfl rfl rfl rfl rfl
  have boot := station.subrun installed (m := target) (s := prepared)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have loaded := NumericPrivatePlanBillCm.reached q knobs probe rest actual
  have slot := acquire.drawRun loaded (m := prepared) (s := NumericPrivatePaidEntryCm.current q knobs probe rest input archived)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have entry : NumericPrivateOversampleEntryCm.block.Exec target out coins
      ((NumericPrivateStationBillCm.price q.N + 1 + (NumericPrivatePlanBillCm.readyPrice q knobs probe rest + 1 +
        acquisition)) + 1 + paid) := by
    simpa only [NumericPrivateOversampleEntryCm.block, cutStage, List.nil_append, List.append_nil] using
      (boot.draw.seq slot).seq cut
  simpa only [ScheduledPrivateOversampleEntryCm.block, NumericPrivatePaidEntryCm.price, p, target, input,
    OriginalScheduledPrivateCm.starts_blank, List.nil_append] using decoder.draw.seq entry

theorem completed_cut (q : Fits) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.val.N) (history : History) :
    cutStage.Exec (NumericPrivatePaidEntryCm.current q.val knobs probe rest publicState
      (NumericPrivatePaidEntryCm.archive q.val I history))
      (result q knobs probe rest publicState I history) []
      (oversampleAfterPrice q knobs probe rest history.rows) := by
  let rows := history.rows
  let stored := NumericPrivatePaidEntryCm.archive q.val I history
  let common := TreeIO.tape (PrivatePlanInputCm.saved q.val knobs probe rest)
  let emptyExtra : Store PrivateArchiveCapMountCm.Extra Cell := fun _ => []
  let current := NumericPrivateOversampleEntryCm.archiveBank stored common publicState emptyExtra
  let final := result q knobs probe rest publicState I history
  let queryTape := TreeIO.tape (PrivateOversamplePortsCm.input q)
  let loadedArchive := PrivateArchiveCapMountCm.live stored queryTape (stored PrivateArchiveCapMountCm.ledger)
  let loaded := NumericPrivateOversampleEntryCm.archiveBank loadedArchive common publicState emptyExtra
  have reload := NumericPrivateOversampleEntryCm.reload_exec current q.val knobs probe rest rfl rfl rfl
  have loadedEq : NumericPrivateOversampleEntryCm.withNumerical current
      (TreeIO.tape (PrivateArrayQuotaMountCm.input q.val)) = loaded := by
    dsimp only [current, loaded, loadedArchive, queryTape, PrivateOversamplePortsCm.input]
    funext i
    rcases i with (((a | kept) | stack) | extra)
    · by_cases atNumeric : a = PrivateArchiveCapMountCm.numerical
      · subst a; simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
          NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank, PrivatePlanMountCm.bank,
          PrivateStationMountCm.bank, PrivateArchiveCapMountCm.live]
      · by_cases atLedger : a = PrivateArchiveCapMountCm.ledger
        · simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
            NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank, PrivatePlanMountCm.bank,
            PrivateStationMountCm.bank, PrivateArchiveCapMountCm.live, atLedger]
        · simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
            NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank, PrivatePlanMountCm.bank,
            PrivateStationMountCm.bank, PrivateArchiveCapMountCm.live, atNumeric, atLedger]
    · cases kept <;> simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
        NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank, PrivatePlanMountCm.bank,
        PrivateStationMountCm.bank]
    · simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
        NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank, PrivatePlanMountCm.bank,
        PrivateStationMountCm.bank]
    · simp [NumericPrivateOversampleEntryCm.withNumerical, NumericPrivateOversampleEntryCm.numericalPort,
        NumericPrivateOversampleEntryCm.archiveBank, NumericPrivateEntryCm.bank]
  rw [loadedEq] at reload
  have asked : loadedArchive PrivateArchiveCapMountCm.numerical = queryTape := rfl
  have stores : loadedArchive PrivateArchiveCapMountCm.ledger = (PrivateArchiveCapCm.stream rows).reverse := by
    change (ChronologicalPrivateSlotCm.privateStream rows).reverse = _
    simp [ChronologicalPrivateSlotCm.privateStream, PrivateArchiveCapCm.stream,
      PrivateArchiveCapCm.encode, BitTape.Packing.batch, List.flatMap_map]
  have trimmed := PrivateOversamplePortsCm.staged loadedArchive q rows asked stores
  have merge : PrivateArchiveCapMountCm.live loadedArchive (TreeIO.tape (PrivateOversamplePortsCm.quotas q))
      (PrivateArchiveCapCm.stream (rows.take (ceiling q.val))).reverse =
      PrivateArchiveCapMountCm.live stored (TreeIO.tape (PrivateOversamplePortsCm.quotas q))
        (PrivateArchiveCapCm.stream (rows.take (ceiling q.val))).reverse := by
    funext i
    by_cases numeric : i = PrivateArchiveCapMountCm.numerical
    · simp [PrivateArchiveCapMountCm.live, numeric]
    · by_cases onLedger : i = PrivateArchiveCapMountCm.ledger
      · simp [loadedArchive, PrivateArchiveCapMountCm.live, onLedger]
      · simp [loadedArchive, PrivateArchiveCapMountCm.live, onLedger, numeric]
  dsimp only at trimmed
  rw [merge] at trimmed
  have finishCap := cap.subrun trimmed (m := loaded) (s := final)
    (by rintro (_ | i); rfl; cases i <;> rfl) (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (((_ | b) | _) | _) h
      · cases h
      · cases b <;> rfl
      · rfl
      · cases h)
  have yes : NumericPrivateEntryCm.completed (peek current) = true := by
    rcases history with ⟨_, last⟩
    cases last <;> rfl
  have kept := Draw.Block.choose_yes (D := idle) (cond := NumericPrivateEntryCm.completed) yes (reload.seq finishCap).draw
  have numLen : (current NumericPrivateOversampleEntryCm.numericalPort).length =
      (TreeIO.tape (PrivateArrayQuotaMountCm.output q.val)).length := rfl
  change cutStage.Exec current final [] (oversampleAfterPrice q knobs probe rest rows)
  simpa only [cutStage, NumericPrivateOversampleEntryCm.finish, oversampleAfterPrice,
    NumericPrivateOversampleEntryCm.reload_price, numLen] using kept

theorem early_cut (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.N) (d : ℕ) (rows : List TenScreenPrivateParityCm.Row) :
    let found := NumericFullPrivateAcquisitionCm.found q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps
      I d rows
    cutStage.Exec (NumericPrivatePaidEntryCm.current q knobs probe rest publicState found)
      (NumericPrivateEarlyFactorCm.state q knobs probe rest I d rows publicState) [] 3 := by
  intro found
  let final := NumericPrivateEarlyFactorCm.state q knobs probe rest I d rows publicState
  have off : NumericPrivateEntryCm.completed (peek final) = false := rfl
  have stay : idle.Exec final final [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := NumericPrivateOversampleEntryCm.finish.draw)
    (cond := NumericPrivateEntryCm.completed) off stay

theorem completed (q : Fits) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.val.N)
    (installed : BitYSlotControl.Installed) (I : Reduced q.val.N) (vs : List (Visit I))
    (length : vs.length = raw q.val) (fixed : Fixed vs)
    {bits afterShared afterPrivate : List Bool}
    (margin : BitXUncut.margin q.val.N ≤ afterShared.length)
    (shared : NumericPrivateDrawCm.cursor rh grh (raw q.val) q.val.N bits = (some I, afterShared))
    (trace : Trace rh grh (raw q.val) I caps vs afterShared afterPrivate) :
    let source := CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding limit cutoff
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)), bits = used ++ afterPrivate ∧
      bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      ScheduledPrivateOversampleEntryCm.block.Exec (OriginalScheduledPrivateCm.blank source)
        (result q knobs probe rest source I (empty.after vs)) used
        (completedPrice q knobs probe rest padding limit I vs bill) := by
  intro source
  let ctx := context q.val
  obtain ⟨first, split, drawn⟩ := NumericPrivatePaidAcquisitionCm.shared_draw rh grh odd ctx caps margin shared
  obtain ⟨later, bill, suffix, order, paid, collected⟩ := NumericPrivatePaidTraceCm.accepted rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) trace empty
  rw [calcFrames q.val ctx caps I vs length fixed] at collected
  have acquired := NumericPrivatePaidAcquisitionCm.resumed q.val (raw q.val) ctx caps I drawn _ rfl collected
  have capped := completed_cut q knobs probe rest source I (empty.after vs)
  have ran := literal q.val knobs probe rest padding limit cutoff acquired _ capped
  exact ⟨first ++ later, bill, by rw [split, suffix, List.append_assoc], order, paid,
    by simpa only [completedPrice, acquisitionPrice, model, ctx] using ran⟩

theorem factor (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (I J : Reduced q.N) (vs : List (Visit I))
    (length : vs.length < raw q) (fixed : Fixed vs) (d : ℕ)
    (hit : BitTape.Private.Endpoint.result I J = .factor d) (safe : BitXHeap.Safe q.N d)
    {bits afterShared beforeFactor tail : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (shared : NumericPrivateDrawCm.cursor rh grh (raw q) q.N bits = (some I, afterShared))
    (trace : Trace rh grh (raw q) I caps vs afterShared beforeFactor)
    (lastMargin : BitXUncut.margin q.N ≤ tail.length)
    (last : NumericPrivateDrawCm.cursor rh grh (raw q) q.N beforeFactor = (some J, tail)) :
    let source := CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)) (out : Store CofinalGroupedAndWideCm.Tape Cell),
      bits = used ++ tail ∧ bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      CofinalOversampleEarlyFactorCm.preludeBlock.Exec
        (CofinalPrivateEarlyPreludeCm.preludeBank
          (CofinalPrivateEarlyPreludeCm.privateBank (OriginalScheduledPrivateCm.blank source)))
        out used (earlyPrice q knobs probe rest padding limit cutoff I J d vs bill) ∧
      CofinalGroupedAndWideCm.admitted (peek out) = false ∧
      ∀ i, out (CofinalPrivateEarlyPreludeCm.compactAt i) = Compact.output q.N (some d) i := by
  intro source
  let ctx := context q
  let restFrames := pendingFrames q I vs.length
  have frames : PrivateBootArrayCm.framesFor (model q I) (raw q) =
      ScheduledPrivateTraceCm.jobs ctx caps vs ++
        (ScheduledPrivateTraceCm.rawFrame (ScheduledPrivateTraceCm.rawTree I ctx caps 0 0 zeroCounts) ++ restFrames) :=
    ScheduledPrivateConstantFramesCm.factor_frames ctx caps zeroCounts vs (raw q) fixed length
  have eligible : zeroCounts.rows < caps.rows := by decide
  obtain ⟨first, split, drawn⟩ := NumericPrivatePaidAcquisitionCm.shared_draw rh grh odd ctx caps margin shared
  obtain ⟨later, bill, suffix, order, paid, collected⟩ := NumericPrivatePaidFactorCm.reached rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) trace empty J 0 0 zeroCounts eligible d hit restFrames lastMargin last
  rw [← frames] at collected
  have acquired := NumericPrivatePaidAcquisitionCm.resumed q (raw q) ctx caps I drawn _ rfl collected
  have historyRows : (empty.after vs).rows = NumericFullPrivateTraceCm.rows vs := by
    rw [CofinalPrivateHistoryPlanCm.after_rows]
    exact List.nil_append _
  rw [historyRows] at acquired
  have cut := early_cut q knobs probe rest source I d (NumericFullPrivateTraceCm.rows vs)
  have ran := literal q knobs probe rest padding limit cutoff acquired _ cut
  let k := NumericPrivatePlanBillCm.Decode.packedIndex (PlannedPrivateEntryCm.plan q knobs probe rest) padding limit
  obtain ⟨entry, output⟩ := CofinalOversampleEarlyFactorCm.private_stop q knobs probe rest I d safe
    (NumericFullPrivateTraceCm.rows vs) k cutoff ran
  obtain ⟨prelude, off, returns⟩ := CofinalOversampleEarlyFactorCm.prelude_stop entry output
  exact ⟨first ++ later, bill, _, by rw [split, suffix, List.append_assoc], order, paid,
    by simpa only [earlyPrice, acquisitionPrice, earlyCollectorPrice, ctx, restFrames, model, k, source,
      CofinalPrivateHistoryReceiptCm.source, NumericPrivatePlanBillCm.Decode.packedIndex] using prelude,
    off, returns⟩

@[expose] def completedCost (q : Fits) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I : Reduced q.val.N) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  CofinalNativePrivateLandingCm.prefixFee
    (CofinalPrivateHistoryReceiptCm.source q.val knobs probe rest padding limit cutoff)
    (completedPrice q knobs probe rest padding limit I visits bill)

theorem completed_split (q : Fits) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I : Reduced q.val.N) (visits : List (Visit I)) (bill : List (Visit I × ℕ)) :
    completedCost q knobs probe rest padding limit cutoff I visits bill =
      completedCost q knobs probe rest padding limit cutoff I visits [] + CofinalPrivateHalfRateCm.collect q.val bill := by
  have zero : CofinalPrivateHalfRateCm.collect q.val ([] : List (Visit I × ℕ)) = 0 := rfl
  unfold completedCost CofinalNativePrivateLandingCm.prefixFee completedPrice
    acquisitionPrice NumericPrivatePaidEntryCm.price
  unfold CofinalPrivateHalfRateCm.collect at zero ⊢
  rw [zero]
  dsimp only
  omega

abbrev OversampleData :=
  {d : NumericPrivateOuterRateCm.Data // numerator d.q ≤ 3 * denominator d.q}

@[expose] def OversampleData.qFits (d : OversampleData) : Fits := ⟨d.val.q, d.property⟩

@[expose] def OversampleData.weight (d : OversampleData) : ℕ :=
  d.val.base + (ceiling d.val.q).size + (TreeIO.tape (PrivateArrayQuotaMountCm.output d.val.q)).length

private theorem extra_small :
    BitYFeasible.Small OversampleData.weight
      (fun d => (TreeIO.tape (PrivateArrayQuotaMountCm.output d.val.q)).length + 3 +
        NumericPrivateOversampleEntryCm.queryPrice d.val.q d.val.knobs d.val.probe d.val.rest +
        prepare_price d.qFits + 12) := by
  let w := OversampleData.weight
  have lift {f : NumericPrivateOuterRateCm.Data → ℕ} (h : BitYFeasible.Small NumericPrivateOuterRateCm.Data.base f) :
      BitYFeasible.Small w (fun d => f d.val) := by
    obtain ⟨e, b⟩ := h
    exact ⟨e, fun d => (b d.val).trans (Nat.pow_le_pow_left (by unfold w OversampleData.weight; omega) e)⟩
  have ceilBits : BitYFeasible.Small w (fun d => (ceiling d.val.q).size) :=
    BitYFeasible.Small.scale.mono (fun d => by unfold w OversampleData.weight; omega)
  have outWidth : BitYFeasible.Small w (fun d => (TreeIO.tape (PrivateArrayQuotaMountCm.output d.val.q)).length) :=
    BitYFeasible.Small.scale.mono (fun d => by unfold w OversampleData.weight; omega)
  have retainedBits : BitYFeasible.Small w (fun d => (PrivateQuotaPortsCm.retained d.val.q).size) :=
    (lift targetSmall).mono (fun d => Nat.size_le_size (Nat.div_le_self _ _))
  have qVisits : BitYFeasible.Small w (fun d => NumericPrivateOversampleEntryCm.queryVisits d.val.q d.val.knobs d.val.probe d.val.rest) :=
    (((BitYFeasible.Small.const 40).mul ((lift savedSmall).add (lift queryWidthSmall))).add (.const 100))
  have qPrice : BitYFeasible.Small w (fun d => NumericPrivateOversampleEntryCm.queryPrice d.val.q d.val.knobs d.val.probe d.val.rest) :=
    pairBillSmall (k := fun _ => 0) (b := fun _ => 0) NumericPrivateOversampleEntryCm.queryCode
      (tokenSmall (lift savedSmall)) (.const 0) qVisits (tokenSmall (lift queryWidthSmall)) (.const 0)
  have quotasWidth : BitYFeasible.Small w (fun d => TreeIO.width (PrivateOversamplePortsCm.quotas d.qFits)) :=
    pairWidthSmall (numSmall ceilBits) (numSmall retainedBits)
  have prepFee : BitYFeasible.Small w (fun d => (PrivateOversamplePortsCm.room d.qFits + 2) ^ BitYSeed.exp fast + 2) :=
    (((lift querySmall).add (.const 2)).pow (BitYSeed.exp fast)).add (.const 2)
  have prepEncode : BitYFeasible.Small w (fun d => TreeIO.bill packed (PrivateOversamplePortsCm.input d.qFits)
      (PrivateOversamplePortsCm.quotas d.qFits) false
      ((PrivateOversamplePortsCm.room d.qFits + 2) ^ BitYSeed.exp fast + 2)) :=
    TreeIO.small (b := fun _ => false) packed (lift queryWidthSmall) quotasWidth prepFee
  have prepDecode : BitYFeasible.Small w (fun d => Pair.cost (TreeIO.token (PrivateOversamplePortsCm.quotas d.qFits)) 0
      (BitZGate.fuel extract (TreeIO.token (PrivateOversamplePortsCm.quotas d.qFits)) 0
        (40 * TreeIO.width (PrivateOversamplePortsCm.quotas d.qFits) + 15))
      (ceiling d.val.q) (PrivateQuotaPortsCm.retained d.val.q)) :=
    pairBillSmall (k := fun _ => 0) extract (tokenSmall quotasWidth) (.const 0)
      (((BitYFeasible.Small.const 40).mul quotasWidth).add (.const 15)) ceilBits retainedBits
  have prepPrice : BitYFeasible.Small w (fun d => prepare_price d.qFits) :=
    (((BitYFeasible.Small.const 2).add prepEncode).add (.const 1)).add prepDecode
  exact ((((outWidth.add (.const 3)).add qPrice).add prepPrice).add (.const 12))

theorem completed_empty_bound (d : OversampleData) (I : Reduced d.val.q.N) (visits : List (Visit I))
    (length : visits.length ≤ raw d.val.q) :
    completedCost d.qFits d.val.knobs d.val.probe d.val.rest d.val.padding d.val.limit d.val.limit I visits [] ≤
      NumericPrivateCompletedOuterRateCm.cost ⟨d.val, I, visits, length⟩ +
        ((TreeIO.tape (PrivateArrayQuotaMountCm.output d.val.q)).length + 3 +
          NumericPrivateOversampleEntryCm.queryPrice d.val.q d.val.knobs d.val.probe d.val.rest +
          prepare_price d.qFits + 12) +
        Expand.price (ceiling d.val.q).size (ceiling d.val.q) +
        2 * (raw d.val.q * NumericPrivateOuterRateCm.recordBound d.val.q.N) := by
  let rows := (empty.after visits).rows
  have rowsEq : rows = NumericFullPrivateTraceCm.rows visits := by
    simpa only [rows, CofinalPrivateHistoryPlanCm.empty, List.nil_append] using
      CofinalPrivateHistoryPlanCm.after_rows empty visits
  have archiveLen : (PrivateArchiveCapCm.stream rows).length ≤
      raw d.val.q * NumericPrivateOuterRateCm.recordBound d.val.q.N := by
    rw [rowsEq]
    exact (NumericPrivateOuterRateCm.archive_length d.val.q.positive visits).trans
      (Nat.mul_le_mul_right _ length)
  have takeLe := NumericPrivateArchiveBillCm.take_length rows (ceiling d.val.q)
  unfold completedCost CofinalNativePrivateLandingCm.prefixFee CofinalPrivateHistoryReceiptCm.source
    completedPrice oversampleAfterPrice stage_price trim_price
    NumericPrivateCompletedOuterRateCm.cost NumericPrivatePaidHistoryCm.completedPrice
    NumericPrivatePaidEntryCm.price
  dsimp only [OversampleData.qFits, rows] at archiveLen takeLe ⊢
  simp only [Compact.source, Compact.setup, Compact.bin_len]
  omega

private theorem recordBound_rate {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => 2 * NumericPrivateOuterRateCm.recordBound N) := by
  let b := Rate.bits (X := X)
  have h1 : Rate (X := X) 0 (fun N _ => 12 * N.size + 44) := ((Rate.c 12).left b).add (Rate.c 44)
  have h2a : Rate (X := X) 0 (fun N _ => (8 * N.size + 4) * N.size) := by
    have m := (((Rate.c 8).left b).add (Rate.c 4)).mul b
    rwa [zero_add] at m
  have h2 : Rate (X := X) 0 (fun N _ => (8 * N.size + 4) * N.size + 1) := h2a.add (Rate.c 1)
  have h3a : Rate (X := X) 0 (fun N _ => (N.size + 1) * (4 * (2 * N.size + 2) + 2)) := by
    have m := (b.add (Rate.c 1)).mul (((Rate.c 4).left (((Rate.c 2).left b).add (Rate.c 2))).add (Rate.c 2))
    rwa [zero_add] at m
  have h3 : Rate (X := X) 0 (fun N _ => 1 + (N.size + 1) * (4 * (2 * N.size + 2) + 2)) := (Rate.c 1).add h3a
  exact (Rate.c 2).left (((h1.add h2).add h3).add (Rate.c 7))

theorem budgets (p : Parameters) (knobs probe rest : T) (k padding : ℕ)
    (base : (19/20 : ℝ) ≤ B p) (zp : (0 : ℝ) < ζ p) (small : (ζ p : ℝ) ≤ 1/4000)
    (room : 2 * (B p : ℝ) < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)],
      u * v = N → ∀ (pos : 0 < u * v) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      {I : Reduced (u * v)} (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        visits.length ≤ Wave3GPrivateTenCenteredVisit.raw (u * v) (B p) (ζ p) → Fixed visits →
        (∀ i, visitsCount visits i ≤ capVisits (u * v) (B p) (ζ p) i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill, e.1.parityWidth ≤ 2 * (u * v).size) →
        (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
        let q := fitsQuery p (u * v) pos
        let f := cutoff k (u * v)
        completedCost q knobs probe rest padding f f I visits bill ≤ reserve k (u * v) ∧
          ∀ J d, BitXHeap.Safe (u * v) d → BitTape.Private.Endpoint.result I J = .factor d →
          CofinalWideFirstEarlyFactorCm.winningWork (u * v) d
            (earlyPrice q.val knobs probe rest padding f f I J d visits bill) ≤ reserve k (u * v) := by
  have bp : (0 : ℝ) < B p := (by norm_num : (0 : ℝ) < 19/20).trans_le base
  have rawPos : (0 : ℝ) < rawRate (B p) (ζ p) := by unfold rawRate; push_cast; linarith only [bp, zp]
  have ceilPos : (0 : ℝ) < ((B p + ζ p / 2 : ℚ) : ℝ) := by push_cast; linarith only [bp, zp]
  have ceilWider : ((B p + ζ p / 2 : ℚ) : ℝ) ≤ (rawRate (B p) (ζ p) : ℝ) := by
    unfold rawRate; push_cast; linarith only [base, small]
  let mkOuter (N : ℕ) (c : CofinalPrivateSizeRatesCm.Completed p N) : OversampleData :=
    ⟨CofinalPrivateSizeRatesCm.data p knobs probe rest k padding N c.positive, query_fits p N c.positive⟩
  have baseRate := CofinalPrivateSizeRatesCm.completed_rate p knobs probe rest k padding bp zp
  have widthRate := CofinalPrivateSizeRatesCm.width_rate (X := CofinalPrivateSizeRatesCm.Completed p)
    p knobs probe rest k padding (fun _ c => c.positive) bp rawPos
  have rawR := CofinalPrivateSizeRatesCm.raw_rate (X := CofinalPrivateSizeRatesCm.Completed p)
    p (fun _ c => c.positive) rawPos
  have targetR := CofinalPrivateSizeRatesCm.target_rate (X := CofinalPrivateSizeRatesCm.Completed p)
    p (fun _ c => c.positive) bp
  have ceilR : Rate (X := CofinalPrivateSizeRatesCm.Completed p) ((B p + ζ p / 2 : ℚ) : ℝ)
      (fun N c => ceiling (mkOuter N c).val.q) := by
    apply (RetimedMainFloorSharpRateCm.units_rate (X := CofinalPrivateSizeRatesCm.Completed p) ceilPos).mono
    exact Eventually.of_forall fun N c => by
      rw [PrivateOversamplePortsCm.ceiling_eq]
      exact le_rfl
  have outLenR : Rate (X := CofinalPrivateSizeRatesCm.Completed p) 0
      (fun N c => (TreeIO.tape (PrivateArrayQuotaMountCm.output (mkOuter N c).val.q)).length) := by
    have w0 : Rate (X := CofinalPrivateSizeRatesCm.Completed p) 0
        (fun N c => 4 * ((4 * (raw (mkOuter N c).val.q).size + 1) + (4 * (target (mkOuter N c).val.q).size + 1) + 2)) :=
      (Rate.c 4).left (((((Rate.c 4).left rawR.size).add (Rate.c 1)).add
        (((Rate.c 4).left targetR.size).add (Rate.c 1))).add (Rate.c 2))
    exact w0.mono (Eventually.of_forall fun N c => by
      have hr := Genus.width_num (raw (mkOuter N c).val.q)
      have ht := Genus.width_num (target (mkOuter N c).val.q)
      have hp := TreeIO.pair_width (num (raw (mkOuter N c).val.q)) (num (target (mkOuter N c).val.q))
      rw [TreeIO.tape_len]
      unfold PrivateArrayQuotaMountCm.output
      omega)
  have weightRate : Rate (X := CofinalPrivateSizeRatesCm.Completed p) 0
      (fun N c => (mkOuter N c).weight) :=
    (widthRate.add ceilR.size).add outLenR
  have extraRate : Rate (X := CofinalPrivateSizeRatesCm.Completed p) 0
      (fun N c => (TreeIO.tape (PrivateArrayQuotaMountCm.output (mkOuter N c).val.q)).length + 3 +
        NumericPrivateOversampleEntryCm.queryPrice (mkOuter N c).val.q knobs probe rest +
        prepare_price (mkOuter N c).qFits + 12) := by
    obtain ⟨e, b⟩ := extra_small
    exact ((weightRate.add (Rate.c 2)).pow e).mono (Eventually.of_forall fun N c => b (mkOuter N c))
  have expRate : Rate (X := CofinalPrivateSizeRatesCm.Completed p) (rawRate (B p) (ζ p) : ℝ)
      (fun N c => Expand.price (ceiling (mkOuter N c).val.q).size (ceiling (mkOuter N c).val.q)) := by
    have lin : Rate (X := CofinalPrivateSizeRatesCm.Completed p) (rawRate (B p) (ζ p) : ℝ)
        (fun N c => 5 * ((ceiling (mkOuter N c).val.q).size + ceiling (mkOuter N c).val.q + 1)) :=
      (Rate.c 5).left (((ceilR.size.widen rawPos.le).add (ceilR.widen ceilWider)).add ((Rate.c 1).widen rawPos.le))
    exact lin.mono (Eventually.of_forall fun N c => by unfold Expand.price; exact le_rfl)
  have recRate : Rate (X := CofinalPrivateSizeRatesCm.Completed p) (rawRate (B p) (ζ p) : ℝ)
      (fun N c => 2 * (raw (mkOuter N c).val.q * NumericPrivateOuterRateCm.recordBound N)) := by
    exact ((recordBound_rate (X := CofinalPrivateSizeRatesCm.Completed p)).left rawR).mono
      (Eventually.of_forall fun N c => by
        change 2 * (raw (privateQuery p N c.positive) * NumericPrivateOuterRateCm.recordBound N) ≤
          2 * NumericPrivateOuterRateCm.recordBound N * raw (privateQuery p N c.positive)
        linarith)
  have fullCompletedRate : Rate (X := CofinalPrivateSizeRatesCm.Completed p) (rawRate (B p) (ζ p) : ℝ)
      (fun N c => completedCost (mkOuter N c).qFits knobs probe rest padding (cutoff k N) (cutoff k N)
        c.seed c.visits []) :=
    ((((baseRate.add (extraRate.widen rawPos.le)).add expRate).add recRate)).mono
      (Eventually.of_forall fun N c => completed_empty_bound (mkOuter N c) c.seed c.visits c.length)
  have gap : (rawRate (B p) (ζ p) : ℝ) + 1/100 < 2 * (B p : ℝ) := by
    unfold rawRate; push_cast; linarith only [base, small]
  have finalGap : 2 * (B p : ℝ) - 1/8000 < (BitYCutoffCm.coefficient (gen k) : ℝ) := by linarith only [room]
  let cMax := max ((rawRate (B p) (ζ p) : ℝ) + 1/100) (2 * (B p : ℝ) - 1/8000)
  have cStrict : cMax < (BitYCutoffCm.coefficient (gen k) : ℝ) := max_lt (gap.trans room) finalGap
  let dGap := ((BitYCutoffCm.coefficient (gen k) : ℝ) - cMax) / 2
  have dPos : 0 < dGap := half_pos (sub_pos.mpr cStrict)
  filter_upwards [fullCompletedRate.bound (1/100) (by norm_num),
    NumericPrivateActualPrefixRateCm.prefix_rate base zp small,
    CofinalActualPrivateHalfBoundsCm.budgets p knobs probe rest k padding base zp small room,
    BitYCutoff.lower (BitYCutoffCm.f_pos (gen k)) (BitYCutoffCm.f_limit (gen k))
      (show cMax + dGap < (BitYCutoffCm.coefficient (gen k) : ℝ) by dsimp [dGap]; linarith only [cStrict]),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 6 / dGap),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0]
    with N outerBound prefixBound oldBudgets clock roomLog H0
  intro u v _ _ same pos rh grh I visits bill length fixed counts order widths charges q f
  subst N
  refine ⟨?_, ?_⟩
  · have hsplit := completed_split q knobs probe rest padding f f I visits bill
    change completedCost q knobs probe rest padding f f I visits bill ≤ reserve k (u * v)
    rw [hsplit]
    let c : CofinalPrivateSizeRatesCm.Completed p (u * v) :=
      ⟨pos, I, visits, by rw [PrivateArrayQuotaMountCm.raw_eq]; exact length⟩
    have nBound : (completedCost q knobs probe rest padding f f I visits [] : ℝ) ≤
        exp (((rawRate (B p) (ζ p) : ℝ) + 1/100) * H (u * v)) := outerBound c
    let norm := fun t : Fin bill.length => NumericPrivateVisitNormCm.norm (u := u) (v := v) I (bill.get t).1.draw
    have size : bill.length = visits.length := by rw [← order, List.length_map]
    have exactFixed : Fixed (bill.map Prod.fst) := by rw [order]; exact fixed
    have billCounts := CofinalPrivateQuotaHistoryJoinCm.bill_counts visits bill order
      (capVisits (u * v) (B p) (ζ p)) counts
    have billed := prefixBound rh grh bill (size.trans_le length) norm
      (fun t => NumericPrivateVisitNormCm.visit (u := u) (v := v) (bill.get t).1)
      exactFixed widths charges billCounts
    have amountLe : CofinalPrivateHalfRateCm.collect q.val bill ≤
        amount (Wave3GPrivateTenCenteredVisit.raw (u * v) (B p) (ζ p))
          (PrivatePlanInputCm.context (Wave3GPrivateTenCenteredVisit.raw (u * v) (B p) (ζ p)))
          PrivatePlanInputCm.caps bill + 1 := by
      unfold CofinalPrivateHalfRateCm.collect context
      dsimp only [q, fitsQuery]
      rw [PrivateArrayQuotaMountCm.raw_eq]
      exact Nat.le_add_right _ 1
    have mBound : (CofinalPrivateHalfRateCm.collect q.val bill : ℝ) ≤
        exp ((2 * (B p : ℝ) - 1/8000) * H (u * v)) :=
      (Nat.cast_le.mpr amountLe).trans billed
    have nr : (completedCost q knobs probe rest padding f f I visits [] : ℝ) ≤ exp (cMax * H (u * v)) :=
      nBound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_max_left ((rawRate (B p) (ζ p) : ℝ) + 1/100) (2 * (B p : ℝ) - 1/8000)) H0))
    have mr : (CofinalPrivateHalfRateCm.collect q.val bill : ℝ) ≤ exp (cMax * H (u * v)) :=
      mBound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_max_right ((rawRate (B p) (ζ p) : ℝ) + 1/100) (2 * (B p : ℝ) - 1/8000)) H0))
    have factor6 : 6 * exp (cMax * H (u * v)) ≤ exp ((cMax + dGap) * H (u * v)) := by
      have h := (div_le_iff₀ dPos).mp roomLog
      rw [← exp_log (by norm_num : (0 : ℝ) < 6), ← exp_add, exp_le_exp, add_mul]
      linarith only [h]
    have paid2 : 2 * (completedCost q knobs probe rest padding f f I visits [] +
        CofinalPrivateHalfRateCm.collect q.val bill) ≤ cutoff k (u * v) := by
      have clock' : exp ((cMax + dGap) * H (u * v)) ≤ (cutoff k (u * v) : ℝ) := clock
      exact_mod_cast (show (2 : ℝ) * ((completedCost q knobs probe rest padding f f I visits [] : ℝ) +
        (CofinalPrivateHalfRateCm.collect q.val bill : ℝ)) ≤ (cutoff k (u * v) : ℝ) by
        linarith only [nr, mr, factor6.trans clock'])
    unfold reserve
    omega
  · intro J d safe hit
    exact (oldBudgets u v rfl pos rh grh visits bill length fixed counts order widths charges).2 J d safe hit

end NumericPrivateOversamplePaidHistoryCm

#print axioms NumericPrivateOversamplePaidHistoryCm.completed
#print axioms NumericPrivateOversamplePaidHistoryCm.factor
#print axioms NumericPrivateOversamplePaidHistoryCm.budgets
