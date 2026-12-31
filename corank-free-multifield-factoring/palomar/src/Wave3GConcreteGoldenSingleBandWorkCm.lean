/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenSingleBandWorkStepCm
public import BulkMarkedBatchRateCm
public import BitTapeLookupPrice
public import BitTapePackDemandOrder
public import BitTapePackBefore
public import BitTapeSupplyBlock
public import Batteries.Tactic.OpenPrivate
import all BitTapeLookupPrice
import all BitTapePackDemandOrder
import all BitTapePackBefore
import all BitTapeSupplyBlock
public import CascadeTerminalWireCm
import all CascadeTerminalWireCm
public import NarrowBulkJoinInputCm
import all NarrowBulkJoinInputCm
public import NarrowOddTargetRowsCm
import all NarrowOddTargetRowsCm
public import Wave3GConcreteGoldenOddNarrowBandExecCm
import all Wave3GConcreteGoldenOddNarrowBandExecCm
public import Wave3GConcreteGoldenNarrowPlanBridgeCm
import all Wave3GConcreteGoldenNarrowPlanBridgeCm
public import CorrectedRuntimeBandQueueCm
import all Wave3GConcreteGoldenSingleBandWorkStepCm
import all BulkMarkedReportBatchCm
import all NarrowSourceTicketBatchCm
import all NarrowOddCertificateCommitCm
import all NarrowFieldPacketRequestsCm
import all BandLowerDependenciesCm

public section

/-! Deterministic coin-independent work caps, bounded single-band Odd-Narrow execution
(`singleBand_exec_of_shifted_bundle_bounded`), single-band `Rate` (`singleBandWorkCap_rate`),
and multi-band `OddNarrowTotalWorkCap` / `buildTwoPass_of_guardedAdaptiveRead_bounded` closing
Stage 3 Odd-Narrow work-rate bounds for `Wave3GConcreteGoldenMasterCloseCm`. -/

noncomputable section
namespace Wave3GConcreteGoldenSingleBandWorkCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.TreeIO (tape width word)
open FairStoppedSuffix (Reader)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open AcceptedFieldArchiveCm (accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BandShellRequestsCm (Request labels)
open BandArchiveRationalParityCm (Archive)
open CappedPrivateDescendantDemandCm (Record)
open PrivateCompletionMaskCm (Certificate)
open CorrectedPrivateSurveyCm (Public)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open CorrectedRuntimeBandQueueCm (Job)
open CompactSourceTemplateCm (Window entry)
open LaterBandTargetLatchCm (latch missed)
open NarrowFieldPacketRequestsCm (Kind)
open NarrowAddressRunsCm (joined)
open NarrowOrderedGroupReaderCm (Plan)
open NarrowGroupedStripTranscriptCm (scheduledCap)
open NarrowReadyGroupedPlanCm (span parent)
open Wave3GConcreteGoldenOddNarrowLossCm
  (sourceWindowsReader singleBandShellReader singleBandShellReader_read_iff
   commitQueue_missed_eq_latch_missed)
open NarrowOddHistoryCallbackCm (shiftedBook shiftBookFee)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenSingleBandWorkBaseCm
open Wave3GConcreteGoldenSingleBandWorkStepCm
open Wave3GConcreteGoldenNarrowPlanBridgeCm
open private zerosFast from CascadeTerminalWireCm
open private copyFee from NarrowBulkJoinInputCm
open private emitter from NarrowOddTargetRowsCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 180000

local instance : DecidableEq NarrowOddHistoryCallbackCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowHistoryDensePortsCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowHistoryDensePortsCm.History := Classical.decEq _

/-! ### Section 1. Tape-Length Helpers & Deterministic `SingleBandWorkParams` -/

private theorem bitTape_input_len_le (w b : ℕ) (xs : List BitTape.Row)
    (hFit : ∀ x ∈ xs, x.2.length ≤ b) :
    (BitTape.input w xs).length ≤ xs.length * (w + b + 3) := by
  induction xs with
  | nil => simp [BitTape.input, BitTape.block]
  | cons hd tl ih =>
    have h1 := hFit hd List.mem_cons_self
    have h2 := ih (fun y hy => hFit y (List.mem_cons_of_mem _ hy))
    simp only [BitTape.input, BitTape.block, List.flatMap_cons, List.length_append,
      BitTape.length_stage, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

private theorem bitTape_output_len_le (w b : ℕ) (xs : List BitTape.Row)
    (hFit : ∀ x ∈ xs, x.2.length ≤ b) :
    (BitTape.output w xs).length ≤ xs.length * (w + b + 3) := by
  induction xs with
  | nil => simp [BitTape.output, BitTape.block]
  | cons hd tl ih =>
    have h1 := hFit hd List.mem_cons_self
    have h2 := ih (fun y hy => hFit y (List.mem_cons_of_mem _ hy))
    simp only [BitTape.output, BitTape.block, List.flatMap_cons, List.length_append,
      BitTape.length_stage, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

private theorem length_low (k w : ℕ) : (BitTape.low k w).length = w := by
  have go : ∀ d r, (BitTape.digits k d r).length = r := by
    intro d r; induction r generalizing d with
    | zero => rfl
    | succ r ih => simp [BitTape.digits, ih]
  exact go 0 w

private theorem lookup_requests_len_le (w : ℕ) (ts : List ℕ) :
    (Lookup.requests w ts.zipIdx).length ≤ ts.length * (2 * w + 3) := by
  have h1 := bitTape_input_len_le w w (Sparse.payloads (fun t => low t w) ts.zipIdx) (by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact (length_low p.2 w).le)
  have hLen : (Sparse.payloads (fun t => low t w) ts.zipIdx).length = ts.length := by
    simp [Sparse.payloads]
  rw [hLen] at h1
  simpa only [Lookup.requests, show w + w + 3 = 2 * w + 3 by omega] using h1

private theorem targetFences_len_le (w : ℕ) (ts : List ℕ) :
    (NarrowBandTargetDenseMountCm.targetFences w ts).length ≤ ts.length * (w + 3) := by
  have h1 := bitTape_output_len_le w 0 (NarrowBandTargetDenseCm.fences 0 (ts.map (fun _ => none))) (by
    have go : ∀ (i : ℕ) (xs : List (Option T)), ∀ r ∈ NarrowBandTargetDenseCm.fences i xs, r.2.length ≤ 0 := by
      intro i xs
      induction xs generalizing i with
      | nil => intro _ h; cases h
      | cons _ tl ih =>
        intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · exact le_rfl
        · exact ih (i + 1) r htl
    exact go 0 _)
  have hLen : ∀ (i : ℕ) (xs : List (Option T)), (NarrowBandTargetDenseCm.fences i xs).length = xs.length := by
    intro i xs; induction xs generalizing i with
    | nil => rfl
    | cons _ tl ih => simp [NarrowBandTargetDenseCm.fences, ih (i + 1)]
  rw [hLen, List.length_map] at h1
  simpa only [NarrowBandTargetDenseMountCm.targetFences, Nat.add_zero] using h1

private theorem tickets_plain_len_le (w : ℕ) (ids : List ℕ) :
    (Tickets.plain w ids).length ≤ ids.length * (w + 4) := by
  induction ids with
  | nil => simp [Tickets.plain]
  | cons i tl ih =>
    simp only [Tickets.plain, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul] at ih ⊢
    have hMask : (ScaleRun.maskRow (low i w)).length ≤ w + 4 := by
      unfold ScaleRun.maskRow
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil,
        BitTape.bits, length_low]
      omega
    omega

private theorem flatMap_len_le {α β : Type*} (f : α → List β) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Coin-independent scalar envelope for a single Odd-Narrow band callback execution. -/
structure SingleBandWorkParams where
  N : ℕ
  lo : ℕ
  hi : ℕ
  headerW : ℕ
  bandW : ℕ
  winW : ℕ
  bulkWinW : ℕ
  bookW : ℕ
  Lsrc : ℕ
  Csrc : ℕ
  rawSrc : ℕ
  maxSrcFields : ℕ
  srcGroupsCap : ℕ
  srcJsLenCap : ℕ
  srcJsRowFeeCap : ℕ
  srcJsFrameCap : ℕ
  srcWalkPriceCap : ℕ
  Lev : ℕ
  Cev : ℕ
  rawEv : ℕ
  maxEvFields : ℕ
  evGroupsCap : ℕ
  evJsLenCap : ℕ
  evJsRowFeeCap : ℕ
  evJsFrameCap : ℕ
  evWalkPriceCap : ℕ
  Lod : ℕ
  Cod : ℕ
  rawOd : ℕ
  maxOdFields : ℕ
  odGroupsCap : ℕ
  odJsLenCap : ℕ
  odJsRowFeeCap : ℕ
  odJsFrameCap : ℕ
  odWalkPriceCap : ℕ
  ordRowsLen : ℕ
  ordCount : ℕ
  ordRowW : ℕ
  ordM : ℕ
  tasksCap : ℕ
  prepWorkCap : ℕ
  wTargetCap : ℕ
  itemsPerSlotCap : ℕ
  frameWCap : ℕ
  surveyOneFeeCap : ℕ

/-- Derived archive-tree room `A` across source, evenBulk, and oddBulk passes. -/
@[expose] def SingleBandWorkParams.archiveRoom (P : SingleBandWorkParams) : ℕ :=
  max (decodedArchiveRoom P.N P.Lsrc)
    (max (decodedArchiveRoom P.N P.Lev) (decodedArchiveRoom P.N P.Lod))

/-- Deterministic closed-form upper bound on the work of `(NarrowOddHistoryCallbackCm.fixed true).Exec`. -/
def singleBandWorkCap (P : SingleBandWorkParams) : ℕ :=
  let A := P.archiveRoom
  let wNum := NarrowHistoryWidthMountCm.width P.N
  let srcCap := scheduledCap P.N .source
  let bulkCap := scheduledCap P.N .evenBulk
  let srcReqsCap := P.tasksCap * P.maxSrcFields * srcCap
  let ordReqsCap := (P.maxOdFields + P.maxEvFields) * bulkCap
  let srcPassCap := fieldShellPassCap P.N P.lo P.hi false srcCap P.Lsrc P.Csrc P.rawSrc
    P.srcGroupsCap P.maxSrcFields P.srcJsLenCap P.srcJsRowFeeCap P.srcJsFrameCap
    P.ordRowsLen P.ordCount P.ordRowW P.ordM P.srcWalkPriceCap
  let evPassCap := fieldShellPassCap P.N P.lo P.hi true bulkCap P.Lev P.Cev P.rawEv
    P.evGroupsCap P.maxEvFields P.evJsLenCap P.evJsRowFeeCap P.evJsFrameCap
    P.ordRowsLen P.ordCount P.ordRowW P.ordM P.evWalkPriceCap
  let odPassCap := fieldShellPassCap P.N P.lo P.hi true bulkCap P.Lod P.Cod P.rawOd
    P.odGroupsCap P.maxOdFields P.odJsLenCap P.odJsRowFeeCap P.odJsFrameCap
    P.ordRowsLen P.ordCount P.ordRowW P.ordM P.odWalkPriceCap
  let srcLapCap := shellWindowNextCap P.winW srcCap
    ((P.maxSrcFields * srcCap) * (shellFrameRoomCap (decodedArchiveRoom P.N P.Lsrc) P.lo.size P.hi.size + 1))
    srcPassCap
  let evLapCap := shellWindowNextCap P.bulkWinW bulkCap
    ((P.maxEvFields * bulkCap) * (shellFrameRoomCap (decodedArchiveRoom P.N P.Lev) P.lo.size P.hi.size + 1))
    evPassCap
  let odLapCap := shellWindowNextCap P.bulkWinW bulkCap
    ((P.maxOdFields * bulkCap) * (shellFrameRoomCap (decodedArchiveRoom P.N P.Lod) P.lo.size P.hi.size + 1))
    odPassCap
  let srcBlockCap := P.tasksCap * (srcLapCap + 2) + 1
  let srcRowsCap := srcReqsCap * (shellInputWidthCap A P.lo.size P.hi.size + 1)
  let shellWorkCap := bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap srcBlockCap evLapCap odLapCap
  let MOrdT := srcTicketItemRoomCap A P.lo.size P.hi.size wNum
  let srcLabelsCap := srcReqsCap * A
  let ordEntriesCap := ordReqsCap * A
  let ticketWorkCap :=
    NarrowBulkJoinInputCm.contextFee wNum + 1 +
      (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
        Tickets.price wNum srcLabelsCap) + 1 +
      (srcLabelsCap * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6)
  let prefixWorkCap := producerPrefixCap P.N P.headerW P.bandW P.prepWorkCap
    (P.tasksCap * (P.winW + 1)) shellWorkCap ticketWorkCap
  let bOrd := markedWitnessByteRoomCap A wNum
  let MOrd := ordEmitItemRoomCap A P.lo.size P.hi.size wNum
  let UOrd := sourceFencesItemRoomCap A P.lo.size P.hi.size wNum
  let d₁Cap :=
    (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
        (wNum * (3 * (ordEntriesCap * (wNum + bOrd + 3)) + 3) + 1 + 1 +
          50 * (srcLabelsCap + ordEntriesCap + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
      Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
      (srcReqsCap * (sourceLapEnvelopeRoomCap A P.lo.size P.hi.size wNum + 2) + 1))
  let d₂Cap :=
    3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
      (P.tasksCap * (P.wTargetCap + 3) + 1)
  let certW := certRecordRoomCap A wNum
  let MDense := denseRowRoomCap A wNum P.wTargetCap
  let d₃Cap :=
    ((((srcReqsCap * (certW + 1)) + 1 + 1 +
        NarrowOddTargetRowsCm.price MDense srcReqsCap) + 1 +
      (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
        50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
      (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
          BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
        1 + 1 + (P.tasksCap * (certW + 1) + 1)))
  let slotCap := commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
    (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22
  let d₄Cap := P.tasksCap * slotCap + 1
  let settleWorkCap := 1 + 1 + d₁Cap + 1 + d₂Cap + 1 + d₃Cap + 1 + shiftBookFeeCap P.bookW + 1 + d₄Cap
  let cleanCap := (Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) * (prefixWorkCap + 1 + settleWorkCap) + 12
  let extraCap := prefixWorkCap + 1 + settleWorkCap
  prefixWorkCap + 1 + settleWorkCap + 1 + cleanCap + 1 + (extraCap + 1)

/-- Structural fit hypotheses linking a concrete `ShiftedBandPlanBundle` + band inputs to `SingleBandWorkParams`. -/
structure SingleBandParamsFit {N nGrp m : ℕ}
    {PProp : FieldSlot m → Proposal N nGrp} {book : LateUniformProbeFamily.Tuple PProp}
    {s : Store FreshSetupEntryCm.Tape Cell} {bandJob : Job}
    {main : List (Record N)} {past front : List Public}
    (firstLo firstHi : ℕ)
    (b : ShiftedBandPlanBundle PProp book s bandJob main past front)
    (P : SingleBandWorkParams) : Prop where
  hN : P.N = N
  hLo : P.lo = bandJob.band.lower
  hHi : P.hi = bandJob.band.upper
  hLsrc : P.Lsrc = b.Lsrc
  hCsrc : P.Csrc = b.Csrc
  hRawSrc : P.rawSrc = b.rawSrc
  hMaxSrc : P.maxSrcFields = b.maxSrcFields
  hLev : P.Lev = b.Lev
  hCev : P.Cev = b.Cev
  hRawEv : P.rawEv = b.rawEv
  hMaxEv : P.maxEvFields = b.maxEvFields
  hLod : P.Lod = b.Lod
  hCod : P.Cod = b.Cod
  hRawOd : P.rawOd = b.rawOd
  hMaxOd : P.maxOdFields = b.maxOdFields
  hOrdRowsLen : P.ordRowsLen = b.rowsGrp.length
  hOrdCount : P.ordCount = (accepted b.outsGrp).length
  hHeaderW : width (CompactSourceArchivePlanCm.savedHeader N nGrp b.QGrp b.rGrp b.seedGrp) ≤ P.headerW
  hBandW : width bandJob.band.tree ≤ P.bandW
  hBulkWinW : width (NarrowBandContextWireCm.bulk bandJob.band).tree ≤ P.bulkWinW
  hBookW : width (Wave3GCompactProbeMount.encoded PProp (some book)) ≤ P.bookW
  hOrdRowW : ∀ r ∈ b.rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ P.ordRowW
  hOrdFit : NarrowOrdinalPlanMountCm.fits P.ordM (accepted b.outsGrp).length b.rowsGrp
  hTasksLe : (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)).length ≤ P.tasksCap
  hWinW : ∀ w ∈ BandTargetWindowFramesCm.windows bandJob.band
      (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)),
      width w.tree ≤ P.winW
  hWTarget : AnchorBandBody.codeWidth (HistoryOpenedBandCm.requests bandJob main past front) ≤ P.wTargetCap
  hPrepWork :
    let req := HistoryOpenedBandCm.requests bandJob main past front
    let ps := BandDemandTargetMountCm.keys req
    let M := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi main past front
    let MReq := Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req
    NarrowHistoryDenseSearchCm.dispatchPrice
      (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M main past front)
      (AnchorBandBody.codeWidth req) MReq (BandTargetWindowFramesCm.windows bandJob.band ps) ≤ P.prepWorkCap
  hSrcPerWin : List.Forall₂ (fun w ps =>
    ∃ pl : ShiftedWindowPlan N m (accepted b.outsGrp) s w .source b.Lsrc b.Csrc b.rawSrc,
      pl.ps = ps ∧
      (joined (pl.ps.map Plan.group)).length ≤ b.maxSrcFields ∧
      pl.ps.length ≤ P.srcGroupsCap ∧ pl.js.length ≤ P.srcJsLenCap ∧
      (∀ j ∈ pl.js, NarrowFieldPacketRequestsCm.rowFee j ≤ P.srcJsRowFeeCap) ∧
      (∀ j ∈ pl.js, width j.packet ≤ P.srcJsFrameCap ∧ ∀ k', width (j.request k') ≤ P.srcJsFrameCap) ∧
      NarrowFieldPlanWalkCm.price w pl.rs ≤ P.srcWalkPriceCap ∧
      width w.tree ≤ P.winW)
    (BandTargetWindowFramesCm.windows bandJob.band
      (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)))
    b.srcPlans
  hEvGroups : b.evenPlan.ps.length ≤ P.evGroupsCap
  hEvJsLen : b.evenPlan.js.length ≤ P.evJsLenCap
  hEvJsRowFee : ∀ j ∈ b.evenPlan.js, NarrowFieldPacketRequestsCm.rowFee j ≤ P.evJsRowFeeCap
  hEvJsFrame : ∀ j ∈ b.evenPlan.js, width j.packet ≤ P.evJsFrameCap ∧ ∀ k', width (j.request k') ≤ P.evJsFrameCap
  hEvWalkPrice : NarrowFieldPlanWalkCm.price (NarrowBandContextWireCm.bulk bandJob.band) b.evenPlan.rs ≤ P.evWalkPriceCap
  hOdGroups : b.oddPlan.ps.length ≤ P.odGroupsCap
  hOdJsLen : b.oddPlan.js.length ≤ P.odJsLenCap
  hOdJsRowFee : ∀ j ∈ b.oddPlan.js, NarrowFieldPacketRequestsCm.rowFee j ≤ P.odJsRowFeeCap
  hOdJsFrame : ∀ j ∈ b.oddPlan.js, width j.packet ≤ P.odJsFrameCap ∧ ∀ k', width (j.request k') ≤ P.odJsFrameCap
  hOdWalkPrice : NarrowFieldPlanWalkCm.price (NarrowBandContextWireCm.bulk bandJob.band) b.oddPlan.rs ≤ P.odWalkPriceCap
  hItemsPerSlot : P.archiveRoom + 1 ≤ P.itemsPerSlotCap

/-! ### Section 2. Bounded Callback Execution & `singleBand_exec_of_shifted_bundle_bounded` -/

section BoundedCallbackExec
open private sourceLink_fromSlot_none fenceLink_fromSlot_none denseLink_fromSlot_none
  densePort_fenceAt densePort_outputAt queueLink_fromSlot_none_history beforeShift_history_eq
  from Wave3GConcreteGoldenOddNarrowBandExecCm
open private slotMulti slotItems exact_archive_paired mkSourceJobs mkBulkJobs
  mkSourceJobs_frames mkBulkJobs_frames key_bounds_of_requests from Wave3GConcreteGoldenNarrowPlanBridgeCm

set_option maxHeartbeats 16000000 in
/-- Bounded single-band execution theorem: exact drop-in upgrade of
`Wave3GConcreteGoldenNarrowPlanBridgeCm.singleBand_exec_of_shifted_bundle` delivering
explicit `size = tape (num info.u)`, `demands = Emit.stream info.u req 0`, AND
`work ≤ singleBandWorkCap P`! -/
theorem singleBand_exec_of_shifted_bundle_bounded
    {N nGrp m : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {PProp : FieldSlot m → Proposal N nGrp} {book : LateUniformProbeFamily.Tuple PProp}
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (bandJob : Job) (remJobs : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (beforeMiss : Bool)
    (firstLo firstHi : ℕ)
    (hMainRead : seed CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (b : ShiftedBandPlanBundle PProp book s bandJob main past front)
    (P : SingleBandWorkParams)
    (hFit : SingleBandParamsFit firstLo firstHi b P)
    (fair : Stream) (bOut : BandReadOut) (coins : List Bool)
    (hRead : (singleBandShellReader rh cg b.spec).read coins = some (bOut, []))
    (hCov : Draw.Covers fair 0 coins)
    (hNoMiss : missed bOut.bandReport = false)
    (hOneFee : ∀ it ∈ bOut.items, NarrowOddCertificateSurveyCm.oneFee it ≤ P.surveyOneFeeCap)
    (hFrameW : ∀ it ∈ bOut.items, width (CorrectedArchiveFrameCm.frame it.job) ≤ P.frameWCap) :
    let info := HistoryOpenedBandCm.metadata bandJob main past front
    let req := HistoryOpenedBandCm.requests bandJob main past front
    ∃ work : ℕ,
      work ≤ singleBandWorkCap P ∧
      CofinalOddLiveRationalOrderCm.Band main bandJob (past ++ front)
        (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis ∧
      BandCertEvidence (N := N) (m := m) (accepted b.outsGrp)
        (Wave3GCompactProbeMount.encoded PProp (some book)) bandJob bOut ∧
      (NarrowOddHistoryCallbackCm.fixed true).Exec
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is bandJob remJobs past front
            firstKeys laterKeys provenance beforeMiss) [] [])
        (HistoryDemandEmitCm.surveyState
          (HistoryBandRollCm.returned seed c s is bandJob remJobs past front
            (NarrowOddCertificateSurveyCm.rows bOut.items)
            firstKeys ((certificates bOut.multis).reverse ++ laterKeys)
            provenance (tape (num info.u)) (Emit.stream info.u req 0)
            (beforeMiss || missed bOut.bandReport)) [] [])
        coins work := by
  intro info req
  -- Unpack `Band` & `BandCertEvidence` cleanly from `singleBand_exec_of_shifted_bundle`!
  obtain ⟨_, _, _, hBand, hEvid, _⟩ :=
    singleBand_exec_of_shifted_bundle rh cg seed c s is bandJob remJobs main past front
      firstKeys laterKeys provenance beforeMiss firstLo firstHi hMainRead b fair bOut coins
      hRead hCov hNoMiss
  -- Replay the physical execution with explicit term-by-term work bounds!
  let ps := BandDemandTargetMountCm.keys req
  let ws := BandTargetWindowFramesCm.windows bandJob.band ps
  let wTarget := AnchorBandBody.codeWidth req
  let wNum := NarrowHistoryWidthMountCm.width N
  let grpBook := Wave3GCompactProbeMount.encoded PProp (some book)
  let acc := accepted b.outsGrp
  let blk := NarrowBandContextWireCm.bulk bandJob.band
  let lo := bandJob.band.lower
  let hi := bandJob.band.upper
  let A := P.archiveRoom
  have hAsrc : decodedArchiveRoom N b.Lsrc ≤ A := by
    dsimp only [A]; unfold SingleBandWorkParams.archiveRoom; rw [hFit.hN, hFit.hLsrc]; exact le_max_left _ _
  have hAev : decodedArchiveRoom N b.Lev ≤ A := by
    dsimp only [A]; unfold SingleBandWorkParams.archiveRoom; rw [hFit.hN, hFit.hLev]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hAod : decodedArchiveRoom N b.Lod ≤ A := by
    dsimp only [A]; unfold SingleBandWorkParams.archiveRoom; rw [hFit.hN, hFit.hLod]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hLimEq : NarrowBandContextWireCm.limits bandJob.band = BandLowerDependenciesCm.bounds lo hi := rfl
  -- 1. Bounded source windows + evenBulk + oddBulk
  obtain ⟨srcLists, mid1, evCells, mid2, odCells, hSrcRead, hEvRead, hOdRead, hAsm⟩ :=
    (singleBandShellReader_read_iff rh cg b.spec coins [] bOut).mp hRead
  obtain ⟨cSrc, wSrcBlock, hCoins1, hCovSrc, hWSrcBlockLe, hSrcBlockRun, hSrcLenLe, hSrcTreeW, hSrcValid⟩ :=
    sourceWindows_block_exec_bounded (lo := lo) (hi := hi) rh cg s b.outsGrp b.rowsGrp b.hTypedGrp
      b.hAccLen b.hArchive
      P.srcGroupsCap P.srcJsLenCap P.srcJsRowFeeCap P.srcJsFrameCap P.ordRowW P.ordM P.srcWalkPriceCap P.winW
      hFit.hOrdRowW hFit.hOrdFit hFit.hSrcPerWin hCov hSrcRead
  have hCovMid1 : Draw.Covers (Fair.drop cSrc.length fair) 0 mid1 := by
    rw [hCoins1] at hCov
    exact (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using (Draw.covers_append.mp hCov).2)
  obtain ⟨cEv, wEv, hMid1Eq, hCovEv, hWEvLe, hEvExecRaw, hEvLenLe, hEvTreeW, hEvValid⟩ :=
    lapKind_exec_of_read_bounded (lo := lo) (hi := hi) rh cg .evenBulk s blk [] [] b.outsGrp b.rowsGrp
      b.hTypedGrp b.hAccLen b.hArchive b.evenPlan b.hEvFieldsLe
      P.evGroupsCap P.evJsLenCap P.evJsRowFeeCap P.evJsFrameCap P.ordRowW P.ordM P.evWalkPriceCap P.bulkWinW
      hFit.hEvGroups hFit.hEvJsLen hFit.hEvJsRowFee hFit.hEvJsFrame hFit.hOrdRowW hFit.hOrdFit
      hFit.hEvWalkPrice hFit.hBulkWinW hCovMid1 hEvRead
  have hCovMid2 : Draw.Covers (Fair.drop (cSrc ++ cEv).length fair) 0 mid2 := by
    rw [hMid1Eq] at hCovMid1
    have h2 := (Draw.covers_append.mp hCovMid1).2
    rw [List.length_append]
    exact (Fair.covers_drop _ _ _ _).mpr (by
      have h3 := (Fair.covers_drop _ _ _ _).mp h2
      simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h3)
  let evReqs := (canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (parent blk .evenBulk) (span blk .evenBulk) (b.maxEvFields * scheduledCap N .evenBulk) true evCells).filterMap id
  let odReqs := (canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (parent blk .oddBulk) (span blk .oddBulk) (b.maxOdFields * scheduledCap N .oddBulk) true odCells).filterMap id
  let ev := batch BandShellRequestsCm.input evReqs
  let od := batch BandShellRequestsCm.input odReqs
  obtain ⟨cOd, wOd, hMid2Eq, hCovOd, hWOdLe, hOdExecRaw, hOdLenLe, hOdTreeW, hOdValid⟩ :=
    lapKind_exec_of_read_bounded (lo := lo) (hi := hi) rh cg .oddBulk s blk [] (ev ++ []) b.outsGrp b.rowsGrp
      b.hTypedGrp b.hAccLen b.hArchive b.oddPlan b.hOdFieldsLe
      P.odGroupsCap P.odJsLenCap P.odJsRowFeeCap P.odJsFrameCap P.ordRowW P.ordM P.odWalkPriceCap P.bulkWinW
      hFit.hOdGroups hFit.hOdJsLen hFit.hOdJsRowFee hFit.hOdJsFrame hFit.hOrdRowW hFit.hOrdFit
      hFit.hOdWalkPrice hFit.hBulkWinW hCovMid2 hOdRead
  have hCoinsEq : coins = cSrc ++ (cEv ++ cOd) := by rw [hCoins1, hMid1Eq, hMid2Eq, List.append_nil]
  -- 2. Bounded `NarrowBandShellsCm` + `producerPrefix_exec_bounded`
  let srcReqs := decodeSourceWindowsReqs (N := N) acc m lo hi b.maxSrcFields ws srcLists
  have hSrcFields : ∀ r ∈ srcReqs, r.archive.field ≤ m + 2 := fun r hr =>
    let ⟨_, _, _, hv, _⟩ := hSrcValid r hr; hv.fieldHi
  have hSrcUpper : ∀ r ∈ srcReqs, r.upper ≤ hi := fun r hr =>
    let ⟨_, _, _, hv, _⟩ := hSrcValid r hr; hv.hiEq.le
  let srcReports := mkSourceJobs (w := wNum) srcReqs hSrcFields hSrcUpper b.hKeyFit
  have hSrcMapShell : srcReports.map NarrowSourceTicketBatchCm.Report.shell = srcReqs := by
    simp [srcReports, mkSourceJobs, BulkJoinRadixWidthCm.sourceReport, List.map_map, Function.comp_def]
  let ordReqs := odReqs ++ evReqs
  have hOrdValid : ∀ r ∈ ordReqs,
      ValidShellReq (N := N) acc m lo hi blk.rational blk.upper 2 bandJob.band.bulkSpan true r ∧
      StripOrigin (N := N) acc blk.height 2 bandJob.band.bulkSpan r.archive := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact hOdValid r h1
    · exact hEvValid r h2
  have hOrdFields : ∀ r ∈ ordReqs, r.archive.field ≤ m + 2 := fun r hr => (hOrdValid r hr).1.fieldHi
  have hOrdUpper : ∀ r ∈ ordReqs, r.upper ≤ hi := fun r hr => (hOrdValid r hr).1.hiEq.le
  let ordReports := mkBulkJobs (w := wNum) ordReqs hOrdFields hOrdUpper b.hKeyFit
  have hOdEv : od ++ ev = batch BulkMarkedReportBatchCm.input ordReports := by
    rw [mkBulkJobs_frames]; simp [od, ev, ordReqs, batch, List.flatMap_append]
  have hWsLen : ws.length ≤ P.tasksCap := by
    simpa only [ws, BandTargetWindowFramesCm.windows, List.length_map] using hFit.hTasksLe
  have hSrcReqsLen : srcReqs.length ≤ P.tasksCap * b.maxSrcFields * scheduledCap N .source :=
    hSrcLenLe.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hWsLen))
  have hOrdReqsLen : ordReqs.length ≤ (b.maxOdFields + b.maxEvFields) * scheduledCap N .evenBulk := by
    change (odReqs ++ evReqs).length ≤ _
    rw [List.length_append, Nat.add_mul]
    have hCapSame : scheduledCap N .oddBulk = scheduledCap N .evenBulk := rfl
    rw [hCapSame] at hOdLenLe
    have h1 : odReqs.length ≤ b.maxOdFields * scheduledCap N .evenBulk := hOdLenLe
    have h2 : evReqs.length ≤ b.maxEvFields * scheduledCap N .evenBulk := hEvLenLe
    omega
  have hSrcTreeBounds : ∀ r ∈ srcReqs, width r.archive.tree ≤ A ∧ r.lower.size ≤ lo.size ∧ r.upper.size ≤ hi.size := by
    intro r hr
    obtain ⟨_, _, _, hv, _⟩ := hSrcValid r hr
    exact ⟨(hSrcTreeW r hr).trans hAsrc, hv.loEq ▸ le_rfl, hv.hiEq ▸ le_rfl⟩
  have hOrdTreeBounds : ∀ r ∈ ordReqs, width r.archive.tree ≤ A ∧ r.lower.size ≤ lo.size ∧ r.upper.size ≤ hi.size := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ⟨(hOdTreeW r h1).trans hAod, (hOdValid r h1).1.loEq ▸ le_rfl, (hOdValid r h1).1.hiEq ▸ le_rfl⟩
    · exact ⟨(hEvTreeW r h2).trans hAev, (hEvValid r h2).1.loEq ▸ le_rfl, (hEvValid r h2).1.hiEq ▸ le_rfl⟩
  have hSrcRowsLen : (batch (fun r => BandShellRequestsCm.input r.shell) srcReports).length ≤
      (P.tasksCap * b.maxSrcFields * scheduledCap N .source) * (shellInputWidthCap A lo.size hi.size + 1) := by
    rw [mkSourceJobs_frames]
    have hEach : ∀ r ∈ srcReqs, width (BandShellRequestsCm.input r) ≤ shellInputWidthCap A lo.size hi.size := by
      intro r hr
      have hb := hSrcTreeBounds r hr
      exact (shell_request_basic_bounds r hb.1 hb.2.1 hb.2.2).2.1
    exact (Packing.batch_length BandShellRequestsCm.input srcReqs hEach).trans
      (Nat.mul_le_mul_right _ hSrcReqsLen)
  let srcRowsCap := (P.tasksCap * b.maxSrcFields * scheduledCap N .source) * (shellInputWidthCap A lo.size hi.size + 1)
  let srcPassCap := fieldShellPassCap N lo hi false (scheduledCap N .source) b.Lsrc b.Csrc b.rawSrc
    P.srcGroupsCap b.maxSrcFields P.srcJsLenCap P.srcJsRowFeeCap P.srcJsFrameCap
    b.rowsGrp.length (accepted b.outsGrp).length P.ordRowW P.ordM P.srcWalkPriceCap
  let srcLapCap := shellWindowNextCap P.winW (scheduledCap N .source)
    ((b.maxSrcFields * scheduledCap N .source) * (shellFrameRoomCap (decodedArchiveRoom N b.Lsrc) lo.size hi.size + 1))
    srcPassCap
  let evPassCap := fieldShellPassCap N lo hi true (scheduledCap N .evenBulk) b.Lev b.Cev b.rawEv
    P.evGroupsCap b.maxEvFields P.evJsLenCap P.evJsRowFeeCap P.evJsFrameCap
    b.rowsGrp.length (accepted b.outsGrp).length P.ordRowW P.ordM P.evWalkPriceCap
  let evLapCap := shellWindowNextCap P.bulkWinW (scheduledCap N .evenBulk)
    ((b.maxEvFields * scheduledCap N .evenBulk) * (shellFrameRoomCap (decodedArchiveRoom N b.Lev) lo.size hi.size + 1))
    evPassCap
  let odPassCap := fieldShellPassCap N lo hi true (scheduledCap N .oddBulk) b.Lod b.Cod b.rawOd
    P.odGroupsCap b.maxOdFields P.odJsLenCap P.odJsRowFeeCap P.odJsFrameCap
    b.rowsGrp.length (accepted b.outsGrp).length P.ordRowW P.ordM P.odWalkPriceCap
  let odLapCap := shellWindowNextCap P.bulkWinW (scheduledCap N .oddBulk)
    ((b.maxOdFields * scheduledCap N .oddBulk) * (shellFrameRoomCap (decodedArchiveRoom N b.Lod) lo.size hi.size + 1))
    odPassCap
  have hWSrcBlockCap : wSrcBlock ≤ P.tasksCap * (srcLapCap + 2) + 1 :=
    hWSrcBlockLe.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hWsLen) 1)
  obtain ⟨wShell, hWShellLe, hShellRun, hShellFair⟩ := bandShells_exec_bounded blk
    (ws := ws) (sourceCap := scheduledCap N .source)
    (by rw [mkSourceJobs_frames]; exact hSrcBlockRun) hCovSrc
    hEvExecRaw hOdExecRaw
    hCovEv hCovOd hFit.hBulkWinW hSrcRowsLen hWSrcBlockCap hWEvLe hWOdLe
  let MOrdT := srcTicketItemRoomCap A lo.size hi.size wNum
  have hSrcTicketFits : ∀ r ∈ srcReports,
      r.w = wNum ∧ NarrowSourceTicketBatchCm.visits r ≤ MOrdT ∧
      width (BandShellRequestsCm.input r.shell) ≤ MOrdT ∧
      width (num wNum) ≤ MOrdT ∧ (NarrowSourceTicketBatchCm.output r).length ≤ MOrdT :=
    srcTicketItemRoomCap_fits srcReports
      (fun r hr => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; rfl)
      (fun r hr => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        exact hSrcTreeBounds q.val q.property)
  obtain ⟨prefixWork, hPrefixLe, hPrefixExec, _⟩ := producerPrefix_exec_bounded
    b.pos b.seedGrp seed c s is bandJob remJobs main past front firstKeys laterKeys provenance beforeMiss
    firstLo firstHi hMainRead b.hHeader P.headerW P.bandW hFit.hHeaderW hFit.hBandW
    ordReports srcReports MOrdT hSrcTicketFits hOdEv hShellRun hShellFair
  -- 3. Bounded `ordinarySupply_exec_bounded`, `NarrowBandTargetFencesCm`, `denseSupply_exec_bounded`, `trace_of_slots_items_bounded`
  let es := BulkMarkedBatchJoinCm.entries ordReports
  let bOrd := markedWitnessByteRoomCap A wNum
  let MOrd := ordEmitItemRoomCap A lo.size hi.size wNum
  let UOrd := sourceFencesItemRoomCap A lo.size hi.size wNum
  have hEsWitnessW : ∀ e ∈ es, width e.witness.tree ≤ bOrd := by
    intro e he
    obtain ⟨rep, hRepMem, hAct⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hJMem, rfl⟩ := List.mem_map.mp hAct
    have hJIn := (List.mem_filter.mp hJMem).1
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hRepMem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hJIn
    have hATr := (hOrdTreeBounds q.val q.property).1
    have hKeyLt : BulkMarkedDictionaryCm.key a.val < 2 ^ wNum := by
      have hv := (hOrdValid q.val q.property).1
      exact BulkJoinRadixWidthCm.shell_key a.property hv.fieldHi hv.hiEq.le b.hKeyFit
    exact marked_archive_width_le q.val.archive a.val hATr hKeyLt
  let hs := canonWitnesses wNum es 0 srcReqs
  obtain ⟨srcWork, hSrcWorkLe, hQueueTrace, hFromEs⟩ :=
    exists_canon_sourceQueue_trace_bounded wNum es 0 srcReqs hEsWitnessW hSrcTreeBounds
  have hSpanFit : NarrowSourceRepliesFencesCm.span srcReqs < 2 ^ wNum :=
    b.hSpanFit srcReqs hSrcLenLe (fun r hr => let ⟨w, hw, _, hv, _⟩ := hSrcValid r hr; ⟨w, hw, hv⟩)
  have hOrdWidth : ∀ r ∈ ordReports, r.width = wNum := by
    intro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; rfl
  have hOrdFitsM : ∀ r ∈ ordReports, r.width = wNum ∧ BulkMarkedReportBatchCm.visits r ≤ MOrd ∧
      width (BulkMarkedReportBatchCm.input r) ≤ MOrd ∧ width (num wNum) ≤ MOrd ∧
      (BulkMarkedReportBatchCm.output r).length ≤ MOrd := by
    have hLe := ordReportCap_le_room wNum ordReports hOrdWidth (fun r hr => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; exact hOrdTreeBounds q.val q.property)
    have hBase := Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap_fits wNum ordReports hOrdWidth
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hBase r hr
    exact ⟨h1, h2.trans hLe, h3.trans hLe, h4.trans hLe, h5.trans hLe⟩
  have hFencesFitsU : ∀ j ∈ NarrowSourceRepliesFencesCm.boundedJobs wNum 0 srcReqs (by simpa using hSpanFit),
      NarrowOddSourceFencesCm.fullRoom j ≤ UOrd ∧ width (NarrowSourceRepliesFencesCm.input j) ≤ UOrd ∧
      width (NarrowSourceRepliesFencesCm.context j) ≤ UOrd ∧
      width (NarrowSourceRepliesFencesCm.endContext j) ≤ UOrd ∧
      (NarrowOddSourceFencesCm.output j).length ≤ UOrd := by
    have hLe := sourceFencesCap_le_room wNum srcReqs hSpanFit hSrcTreeBounds
    have hBase := Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap_fits wNum srcReqs hSpanFit
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hBase j hj
    exact ⟨h1.trans hLe, h2.trans hLe, h3.trans hLe, h4.trans hLe, h5.trans hLe⟩
  have hQueryFitOrd : ∀ l ∈ srcReqs.flatMap labels, BulkMarkedDictionaryCm.key l < 2 ^ wNum := by
    intro l hl; obtain ⟨r, hr, hlr⟩ := List.mem_flatMap.mp hl
    exact BulkJoinRadixWidthCm.shell_key hlr (hSrcFields r hr) (hSrcUpper r hr) b.hKeyFit
  have hEntryFitOrd : ∀ e ∈ es, BulkMarkedDictionaryCm.key e.tag < 2 ^ wNum ∧ (word e.witness.tree).length ≤ bOrd := by
    intro e he
    refine ⟨?_, ?_⟩
    · obtain ⟨rep, hRepMem, hAct⟩ := List.mem_flatMap.mp he
      obtain ⟨j, hJMem, rfl⟩ := List.mem_map.mp hAct
      have hJIn := (List.mem_filter.mp hJMem).1
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hRepMem
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hJIn
      have hv := (hOrdValid q.val q.property).1
      exact BulkJoinRadixWidthCm.shell_key a.property hv.fieldHi hv.hiEq.le b.hKeyFit
    · have hWL : (word e.witness.tree).length = width e.witness.tree := by
        simpa [TreeIO.tape, BitTape.bits] using TreeIO.tape_len e.witness.tree
      rw [hWL]; exact hEsWitnessW e he
  have hSources := ordinarySupply_exec_bounded wNum bOrd MOrd UOrd (bOrd + 1) A
    (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) ordReports srcReqs []
    hQueueTrace hSpanFit hFencesFitsU hOrdFitsM hQueryFitOrd hEntryFitOrd (by omega)
  let hIssued := NarrowBandTargetFencesCm.reached wTarget ps
  let cs := NarrowOddHistoryEvidenceCm.options srcReqs hs
  let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
  have hCertKeysFit : ∀ certOpt ∈ cs, NarrowOddTargetRowsCm.key certOpt < 2 ^ wTarget := by
    intro certOpt hMem
    cases certOpt with
    | none => change 0 < 2 ^ wTarget; positivity
    | some cert =>
      obtain ⟨sReq, hsReq, _, _, _, rfl⟩ := NarrowOddHistoryEvidenceCm.exact_archive srcReqs hs cert hMem
      obtain ⟨w, hw, _, hv, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      change sReq.archive.parent < 2 ^ wTarget
      rw [hv.parentEq]
      exact (NarrowBandWindowRequestsCm.demand_fits req).2 p hp
  have hCertW : ∀ cert, some cert ∈ cs → width (PrivateCompletionDictionaryCm.record cert) ≤ certRecordRoomCap A wNum :=
    fun cert hMem => cert_record_width_le_of_options
      (fun r hr => (hSrcTreeBounds r hr).1)
      (fun hits hHits a ha => let ⟨e, he, hEq⟩ := hFromEs hits hHits a ha; hEq ▸ hEsWitnessW e he)
      hMem
  let denseJobs := Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs wTarget cs hCertKeysFit
  let certW := certRecordRoomCap A wNum
  let MDense := denseRowRoomCap A wNum wTarget
  have hDenseFrames : NarrowOddSourceQueueCm.certs srcReqs hs = denseJobs.map NarrowOddTargetRowsCm.input := by
    rw [Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_map_input, NarrowOddHistoryEvidenceCm.source_frames]
  have hDenseCerts : denseJobs.map NarrowOddTargetRowsCm.Job.certificate = cs :=
    Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_map_cert wTarget cs hCertKeysFit
  have hDenseFitsM : ∀ j ∈ denseJobs, j.width = wTarget ∧ NarrowOddTargetRowsCm.room j ≤ MDense ∧
      width (NarrowOddTargetRowsCm.input j) ≤ MDense ∧ width (NarrowOddTargetRowsCm.context j) ≤ MDense ∧
      (NarrowOddTargetRowsCm.output j).length ≤ MDense := by
    have hJW := Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_width wTarget cs hCertKeysFit
    have hJCert : ∀ j ∈ denseJobs, width (NarrowOddTargetRowsCm.input j) ≤ certW := by
      intro j hj
      have hcMem : j.certificate ∈ cs := by rw [← hDenseCerts]; exact List.mem_map_of_mem hj
      cases hC : j.certificate with
      | none =>
        change width (NarrowOddTargetRowsCm.raw j.certificate) ≤ certW
        rw [hC]; unfold NarrowOddTargetRowsCm.raw certW certRecordRoomCap
        simp only [Option.map_none, Option.getD_none]
        have : width T.nil = 1 := rfl; omega
      | some cert =>
        change width (NarrowOddTargetRowsCm.raw j.certificate) ≤ certW
        rw [hC]; exact hCertW cert (hC ▸ hcMem)
    have hLe := denseRowCap_le_room wTarget denseJobs hJW hJCert
    have hBase := Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap_fits wTarget denseJobs hJW
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hBase j hj
    exact ⟨h1, h2.trans hLe, h3.trans hLe, h4.trans hLe, h5.trans hLe⟩
  have hDemFits := NarrowBandWindowRequestsCm.demand_fits req
  have hDenseByteLe := denseByteCap_le_room cs ps hCertW
  have hEntryDense : ∀ r ∈ NarrowOddTargetRowsCm.rows (denseJobs.map NarrowOddTargetRowsCm.Job.certificate),
      r.1 < 2 ^ wTarget ∧ r.2.length ≤ certW := by
    rw [hDenseCerts]; intro r hr
    refine ⟨?_, ((Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits cs ps).1 r hr).trans hDenseByteLe⟩
    obtain ⟨cOpt, hcMem, hcNum⟩ := List.mem_filterMap.mp hr
    cases cOpt with
    | none => simp [NarrowOddTargetRowsCm.numbered] at hcNum
    | some cert =>
      simp only [NarrowOddTargetRowsCm.numbered, Option.map_some, Option.some.injEq] at hcNum
      subst hcNum; exact hCertKeysFit (some cert) hcMem
  have hDenseFit : ∀ t ∈ NarrowOddTargetLookupCm.slots (denseJobs.map NarrowOddTargetRowsCm.Job.certificate) ps,
      width (t.getD .nil) ≤ certW := by
    rw [hDenseCerts]; intro t ht
    exact ((Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits cs ps).2 t ht).trans hDenseByteLe
  have hDenseRaw := denseSupply_exec_bounded wTarget certW MDense denseJobs
    (NarrowOddSourceQueueCm.certs srcReqs hs) ps hDenseFrames hDenseFitsM
    hDemFits.2 hDemFits.1 hEntryDense hDenseFit
  have hDense : NarrowOddTargetDenseSupplyCm.block.Exec
      (NarrowOddTargetDenseSupplyCm.initial wTarget ps (NarrowOddSourceQueueCm.certs srcReqs hs))
      (NarrowOddTargetDenseSupplyCm.final wTarget cs ps)
      ((batch NarrowOddTargetRowsCm.input denseJobs).length + 1 + 1 +
        NarrowOddTargetRowsCm.price MDense denseJobs.length + 1 +
        NarrowOddTargetLookupCm.price wTarget certW cs ps + 1 +
        NarrowBandTargetDenseCm.price wTarget certW (NarrowOddTargetLookupCm.slots cs ps)) := by
    simpa only [hDenseCerts] using hDenseRaw
  -- 4. Bounded commit trace on `slots`!
  have hOrdCond : (∀ r ∈ ordReqs, r.archive.field ≤ m + 2) ∧ (∀ r ∈ ordReqs, r.upper ≤ hi) :=
    ⟨hOrdFields, hOrdUpper⟩
  have hBOutEq : bOut = {
      certs := NarrowOddHistoryEvidenceCm.readable slots
      bandReport := slots.map Option.isSome
      multis := slots.flatMap (slotMulti srcReqs hs)
      items := slots.flatMap (slotItems PProp book srcReqs hs) } := by
    rw [← hAsm]; unfold ShiftedBandPlanBundle.spec assembleShiftedBandReadOut
    have hOrdCond' := hOrdCond; dsimp only [ordReqs, odReqs, evReqs, blk, acc, lo, hi] at hOrdCond'
    simp only [dite_eq_left hOrdCond']; rfl
  have hSlotInCs : ∀ cert, some cert ∈ slots → some cert ∈ cs := by
    intro cert hm
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
    have h1 := List.mem_of_find?_eq_some hq
    obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp h1
    cases o with | none => simp at hid | some c2 => simp at hid; subst hid; exact ho
  have hSlotFld : ∀ o ∈ slots, ∀ mu ∈ slotMulti srcReqs hs o, ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 := by
    intro o ho mu hmu a ha
    have hmuIn : mu ∈ bOut.multis := by rw [hBOutEq]; exact List.mem_flatMap.mpr ⟨o, ho, hmu⟩
    have hR := hEvid.reports mu hmuIn
    rcases List.mem_cons.mp ha with rfl | hBlk
    · exact ⟨hR.1, hR.2.1⟩
    · have hB := hR.2.2.2.2 a hBlk; exact ⟨hB.1, hB.2.1⟩
  have hSlotItemsBnd : ∀ o ∈ slots, (slotItems PProp book srcReqs hs o).length ≤ P.itemsPerSlotCap ∧
      (∀ it ∈ slotItems PProp book srcReqs hs o, NarrowOddCertificateSurveyCm.oneFee it ≤ P.surveyOneFeeCap) ∧
      (∀ it ∈ slotItems PProp book srcReqs hs o, width (CorrectedArchiveFrameCm.frame it.job) ≤ P.frameWCap) := by
    intro o ho
    refine ⟨?_, ?_, ?_⟩
    · cases o with
      | none => simp [slotItems, slotMulti]
      | some c =>
        have hcIn : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs := hSlotInCs c ho
        let ex := exact_archive_paired srcReqs hs c hcIn
        let sReq := srcReqs[ex.choose]'ex.choose_spec.choose
        let hits := hs[ex.choose]'ex.choose_spec.choose_spec.choose
        let mu0 : Multi := ⟨sReq.archive, NarrowOddLiveCommitCm.chosen sReq hits⟩
        have hMultiEq : slotMulti srcReqs hs (some c) = [mu0] := by
          change (if h : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs then _ else []) = [mu0]
          rw [dite_eq_left hcIn]
        have hF : ∀ a ∈ mu0.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 :=
          hSlotFld (some c) ho mu0 (by rw [hMultiEq]; exact List.mem_singleton_self _)
        have hItemsEq : slotItems PProp book srcReqs hs (some c) =
            (shiftedBook_ready_of_field_bounds PProp book mu0.source mu0.bulk hF).selected := by
          unfold slotItems; rw [hMultiEq, List.flatMap_cons, List.flatMap_nil, List.append_nil, dite_eq_left hF]
        rw [hItemsEq]
        have hLenEq : (shiftedBook_ready_of_field_bounds PProp book mu0.source mu0.bulk hF).selected.length =
            (sReq.archive :: NarrowOddLiveCommitCm.chosen sReq hits).length := by
          unfold shiftedBook_ready_of_field_bounds
          dsimp only [mu0]
          rw [List.length_map, List.length_attach]
        rw [hLenEq]
        have hTr := (hSrcTreeBounds sReq (List.getElem_mem _)).1
        have hAlgLen := (archive_components_le sReq.archive).2.2.2.2.2.2.2
        have hChLen : (NarrowOddLiveCommitCm.chosen sReq hits).length ≤ A :=
          (NarrowOddNativeLocalRateCm.chosen_le sReq hits).trans
            ((NarrowOddTrieEnvelopeCm.wanted_bound sReq).trans (hAlgLen.trans hTr))
        have hIPS := hFit.hItemsPerSlot
        simp only [List.length_cons]
        dsimp only [A] at hChLen
        omega
    · intro it hit
      exact hOneFee it (by rw [hBOutEq]; exact List.mem_flatMap.mpr ⟨o, ho, hit⟩)
    · intro it hit
      exact hFrameW it (by rw [hBOutEq]; exact List.mem_flatMap.mpr ⟨o, ho, hit⟩)
  obtain ⟨commitWork, hCommitWorkLe, hCommitRaw⟩ := trace_of_slots_items_bounded
    PProp book srcReqs hs certW P.bookW P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap
    hFit.hBookW slots [] laterKeys hSlotInCs hSlotFld
    (fun c hc => hCertW c (hSlotInCs c hc)) hSlotItemsBnd
  have hCommitTrace : NarrowOddTargetCommitQueueCm.Trace (shiftedBook grpBook)
      (NarrowOddHistoryEvidenceCm.readable slots)
      (CorrectedArchiveLedgerAppendCm.stream []).reverse
      (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).reverse
      laterKeys ((certificates bOut.multis).reverse ++ laterKeys) commitWork := by
    have hItemsWrap : Wave3GConcreteGoldenSingleBandWorkStepCm.wrapSlotItems PProp book srcReqs hs =
        slotItems PProp book srcReqs hs := rfl
    have hMultiWrap : Wave3GConcreteGoldenSingleBandWorkStepCm.wrapSlotMulti srcReqs hs =
        slotMulti srcReqs hs := rfl
    simpa only [List.nil_append, hBOutEq, hItemsWrap, hMultiWrap] using hCommitRaw
  -- 5. Assemble `SingleBandOddCallbackInputs` with `draw_block_exec_tape_len_le` `cap` & `clean` bounds!
  let raw := HistoryOpenedBandCm.state seed c s is bandJob remJobs past front firstKeys laterKeys provenance beforeMiss
  let before := HistoryDemandEmitCm.surveyState raw [] []
  let latest := HistoryDemandEmitCm.install raw (tape (num info.u)) (Emit.stream info.u req 0)
  let q := BandDemandTargetMountCm.bank (HistoryOpenedBandCm.cascade c bandJob main past front)
    (CorrectedBandTargetQueueCm.input s is ws []) (BandTargetWindowFramesCm.suffix bandJob.band) [] []
  let hAfterHist := HistoryBandTargetsCm.withQueue (HistoryDemandEmitCm.surveyState latest [] []) q
  let fullBulk := NarrowBulkJoinInputCm.before wNum ordReports srcReqs []
  let armed := NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk wTarget ps [] laterKeys beforeMiss
  let x₁ := NarrowOddOrdinarySupplyCm.initial fullBulk []
  let done₁ := NarrowOddOrdinarySupplyCm.stopped
    (NarrowOddOrdinarySupplyCm.nativeState
      (BulkMarkedBatchJoinCm.done wNum ordReports (srcReqs.flatMap labels))
      (Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span srcReqs)) (num wNum)) []) [])
  let y₁ := NarrowOddOrdinarySupplyCm.initial done₁ ((batch id (NarrowOddSourceQueueCm.certs srcReqs hs)).reverse ++ [])
  let x₂ := NarrowBandTargetFencesCm.start wTarget ps
  let y₂ := NarrowBandTargetFencesCm.done wTarget ps
  let x₃ := NarrowOddTargetDenseSupplyCm.initial wTarget ps (NarrowOddSourceQueueCm.certs srcReqs hs)
  let y₃ := NarrowOddTargetDenseSupplyCm.final wTarget cs ps
  obtain ⟨hWrites, _⟩ := Wave3GConcreteGoldenOddNarrowReachCm.singleBand_commit_trace_exec
    grpBook slots beforeMiss hCommitTrace
  let x₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook grpBook)
    (batch id (NarrowOddHistoryEvidenceCm.readable slots))
    (CorrectedArchiveLedgerAppendCm.stream []).reverse laterKeys beforeMiss
  let y₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook grpBook) []
    (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).reverse
    ((certificates bOut.multis).reverse ++ laterKeys)
    (beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
  let m₀ := Block.fill NarrowOddHistoryCallbackCm.Extra armed
  let m₁ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.sourceLink
    (NarrowOddHistoryCallbackCm.setSeed m₀) y₁
  let m₂ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.fenceLink m₁ y₂
  let m₃ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.denseLink m₂ y₃
  let m₃' := NarrowOddHistoryCallbackCm.setShiftedBook m₃ grpBook
  let settled := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.queueLink m₃' y₄
  -- Port-alignment proofs (identical to `callback_exec_of_commit_trace`)
  have hSourceState : ∀ i, x₁ i = NarrowOddHistoryCallbackCm.sourceLink.get
      (NarrowOddHistoryCallbackCm.setSeed m₀) i := by
    intro i; cases i with
    | inl p =>
      have hne : NarrowOddHistoryCallbackCm.sourcePort (.inl p) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
      simp only [Link.get, NarrowOddHistoryCallbackCm.sourceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.setSeed, m₀, Block.fill, hne, ite_false]; rfl
    | inr p =>
      simp only [Link.get, NarrowOddHistoryCallbackCm.sourceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.sourcePort, NarrowOddHistoryCallbackCm.setSeed,
        NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
      rcases p with (p | (p | (p | u)))
      · rcases p with (p | p)
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
            NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, BulkMatchedSelectCm.bank, Merge.setup, Merge.bank]
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
            NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, BulkMatchedSelectCm.bank, Merge.setup]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, Walk.place, Walk.bank, TreeIO.tape, TreeIO.word, BitTape.bits]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, Walk.bank]
      · cases u; simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank]
  have hOldReqM₁ : m₁ NarrowOddHistoryCallbackCm.oldRequests = Lookup.requests wTarget ps.zipIdx := by
    have hS : NarrowOddHistoryCallbackCm.sourceLink.fromSlot NarrowOddHistoryCallbackCm.oldRequests = none :=
      sourceLink_fromSlot_none
        (fun q h => by
          have h1 := Sum.inl.inj h
          simp [NarrowHistoryBulkInputCm.bulkAt, NarrowBandWindowRequestMountCm.queryAt,
            NarrowBandPairSupplyReadyCm.queryAt] at h1) (fun _ => by nofun)
    have hSeed : NarrowOddHistoryCallbackCm.oldRequests ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
    simp only [m₁, NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]; rfl
  have hFencesState : ∀ i, x₂ i = NarrowOddHistoryCallbackCm.fenceLink.get m₁ i := by
    intro i; cases i with
    | requests => exact hOldReqM₁.symm
    | source =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .source))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | scratch =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .scratch))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | reversed =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .reversed))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | output =>
      have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
        (fun _ => by rw [densePort_fenceAt]; nofun) (fun _ => by rw [densePort_fenceAt]; nofun)
      change [] = m₁ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
      dsimp only [m₁]; rw [NarrowOddHistoryCallbackCm.install, hS]
      simp only [NarrowOddHistoryCallbackCm.setSeed, densePort_fenceAt,
        NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
      rw [ite_eq_right (by nofun)]
  have hDenseState : ∀ i, x₃ i = NarrowOddHistoryCallbackCm.denseLink.get m₂ i := by
    intro i
    by_cases hJ : i = NarrowOddTargetDenseSupplyCm.journalAt
    · subst hJ
      have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.sourceLog)
        (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
      have hS := NarrowOddHistoryCallbackCm.sourceLink.forward NarrowOddOrdinarySupplyCm.certificateAt
        NarrowOddHistoryCallbackCm.sourceLog rfl
      change (batch id (NarrowOddSourceQueueCm.certs srcReqs hs)).reverse =
        m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.journalAt)
      simp only [NarrowOddHistoryCallbackCm.densePort, ite_true, m₂, NarrowOddHistoryCallbackCm.install,
        hF, m₁, hS, y₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
        NarrowOddOrdinarySupplyCm.certificateAt, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
        NarrowOddSourceLapCm.journalAt, Sum.elim_inr, List.append_nil]
    · by_cases hR : i = NarrowOddTargetDenseSupplyCm.requestAt
      · subst hR
        have hF := NarrowOddHistoryCallbackCm.fenceLink.forward .requests NarrowOddHistoryCallbackCm.oldRequests rfl
        have hne1 : NarrowOddTargetDenseSupplyCm.requestAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
        change Lookup.requests wTarget ps.zipIdx = m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.requestAt)
        simp only [NarrowOddHistoryCallbackCm.densePort, hne1, ite_false, ite_true, m₂,
          NarrowOddHistoryCallbackCm.install, hF, y₂, NarrowBandTargetFencesCm.done, NarrowBandTargetFencesCm.bank]
      · by_cases hW : i = NarrowOddTargetDenseSupplyCm.widthAt
        · subst hW
          have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.oldWidth)
            (by simp [NarrowOddHistoryCallbackCm.oldWidth, NarrowOddHistoryCallbackCm.oldRequests,
              NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
              NarrowBandWindowRequestMountCm.queryAt, NarrowBandPairSupplyReadyCm.queryAt])
            (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
          have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.oldWidth)
            (fun q h => by
              have h1 := Sum.inl.inj h
              simp [NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
                NarrowHistoryBulkInputCm.bulkAt] at h1) (fun _ => by nofun)
          have hSeed : NarrowOddHistoryCallbackCm.oldWidth ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
          have hne1 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
          have hne2 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.requestAt := by nofun
          change tape (num wTarget) = m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.widthAt)
          simp only [NarrowOddHistoryCallbackCm.densePort, hne1, hne2, ite_false, ite_true, m₂,
            NarrowOddHistoryCallbackCm.install, hF, m₁, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed]; rfl
        · by_cases hFe : i = NarrowOddTargetDenseSupplyCm.fenceAt
          · subst hFe
            have hF := NarrowOddHistoryCallbackCm.fenceLink.forward .output
              (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt) rfl
            change NarrowBandTargetDenseMountCm.targetFences wTarget ps =
              m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
            simp only [m₂, NarrowOddHistoryCallbackCm.install, hF, y₂,
              NarrowBandTargetFencesCm.done, NarrowBandTargetFencesCm.bank]
          · have hPort : NarrowOddHistoryCallbackCm.densePort i = .inr (.inr (.inl i)) := by
              simp [NarrowOddHistoryCallbackCm.densePort, hJ, hR, hW]
            have hF := fenceLink_fromSlot_none (p := .inr (.inr (.inl i))) (by nofun)
              (fun h => by rw [densePort_fenceAt] at h; exact hFe (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
              (fun _ => by nofun)
            have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inl i))) (fun _ => by nofun) (fun _ => by nofun)
            have hSeed : (.inr (.inr (.inl i)) : NarrowOddHistoryCallbackCm.Tape) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
            change x₃ i = m₂ (NarrowOddHistoryCallbackCm.densePort i)
            rw [hPort]
            simp only [m₂, NarrowOddHistoryCallbackCm.install, hF, m₁, hS,
              NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false, m₀, Block.fill]
            rcases i with (i | ((i | i) | ((i | i) | i) | u))
            · cases i <;> first | rfl | exact (hW rfl).elim
            · cases i <;> first | rfl | exact (hR rfl).elim
            · cases i <;> rfl
            · cases i <;> first | rfl | exact (hFe rfl).elim
            · cases i <;> rfl
            · cases i <;> rfl
            · cases u; exact (hJ rfl).elim
  have hBookRead : m₃ (.inl (.inl (NarrowHistoryDensePortsCm.historySetup CompactSourcePlanCm.bookPort))) =
      tape grpBook := by
    dsimp only [m₃, m₂, m₁, m₀]; rw [beforeShift_history_eq]; exact b.hBook
  have hShiftBlank : ∀ i : Pair.Port, m₃ (NarrowOddHistoryCallbackCm.shiftPort i) = [] := by
    intro i
    have hD := denseLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
    have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
    have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (by nofun) (fun _ => by nofun)
    have hSeed : NarrowOddHistoryCallbackCm.shiftPort i ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
    dsimp only [m₃, m₂, m₁]
    rw [NarrowOddHistoryCallbackCm.install, hD, NarrowOddHistoryCallbackCm.install, hF,
      NarrowOddHistoryCallbackCm.install, hS]
    simp only [NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]; rfl
  have hQueueState : ∀ i, x₄ i = NarrowOddHistoryCallbackCm.queueLink.get m₃' i := by
    intro i
    by_cases hIn : i = NarrowOddTargetCommitQueueCm.inputPort
    · subst hIn
      have hShiftNone : NarrowOddHistoryCallbackCm.shiftLink.fromSlot
          (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt) = none := by
        cases h : NarrowOddHistoryCallbackCm.shiftLink.fromSlot _ with
        | none => rfl
        | some j =>
          have hb := Option.some.inj (NarrowOddHistoryCallbackCm.shiftLink.backward _ j h)
          rw [densePort_outputAt] at hb; cases hb
      have hD := NarrowOddHistoryCallbackCm.denseLink.forward NarrowOddTargetDenseSupplyCm.outputAt
        (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt) rfl
      change batch id (NarrowOddHistoryEvidenceCm.readable slots) =
        m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.inputPort)
      simp only [NarrowOddHistoryCallbackCm.queuePort, ite_true, m₃', NarrowOddHistoryCallbackCm.setShiftedBook,
        hShiftNone, m₃, NarrowOddHistoryCallbackCm.install, hD]
      exact (NarrowOddHistoryEvidenceCm.target_frames wTarget cs ps).symm
    · by_cases hBk : i = NarrowOddTargetCommitQueueCm.bookPort
      · subst hBk
        have hne : NarrowOddTargetCommitQueueCm.bookPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
        change tape (shiftedBook grpBook) =
          m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.bookPort)
        simp only [NarrowOddHistoryCallbackCm.queuePort, hne, ite_false, ite_true]
        exact (NarrowOddHistoryCallbackCm.setShiftedBook_bookScratch m₃ grpBook).symm
      · by_cases hLg : i = NarrowOddTargetCommitQueueCm.ledgerPort
        · subst hLg
          have hne1 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
          have hne2 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
          change (CorrectedArchiveLedgerAppendCm.stream []).reverse =
            m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.ledgerPort)
          simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, ite_false, ite_true, m₃',
            NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]; rfl
        · by_cases hKy : i = NarrowOddTargetCommitQueueCm.keyPort
          · subst hKy
            have hne1 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
            have hne2 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
            have hne3 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
            change laterKeys = m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.keyPort)
            simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, ite_false, ite_true, m₃',
              NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
            change laterKeys = hAfterHist NarrowHistoryDensePortsCm.historyKeys
            simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
              HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
              HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
              raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank,
              NarrowHistoryDensePortsCm.historyKeys, PrivateSeededPairedBandsCm.laterKeyPort]
          · by_cases hFl : i = NarrowOddTargetCommitQueueCm.failurePort
            · subst hFl
              have hne1 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
              have hne2 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
              have hne3 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
              have hne4 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.keyPort := by nofun
              change latch beforeMiss = m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.failurePort)
              simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, hne4, ite_false, ite_true, m₃',
                NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
              change latch beforeMiss = hAfterHist NarrowHistoryDensePortsCm.historyFailure
              simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
                HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
                HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
                raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank,
                NarrowHistoryDensePortsCm.historyFailure, PrivateSeededPairedBandsCm.failurePort]
            · have hQPort : NarrowOddHistoryCallbackCm.queuePort i = .inr (.inr (.inr (.inl i))) := by
                simp [NarrowOddHistoryCallbackCm.queuePort, hIn, hBk, hLg, hKy, hFl]
              have hShiftNone : NarrowOddHistoryCallbackCm.shiftLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none := by
                cases h : NarrowOddHistoryCallbackCm.shiftLink.fromSlot _ with
                | none => rfl
                | some j => have hb := Option.some.inj (NarrowOddHistoryCallbackCm.shiftLink.backward _ j h); cases hb
              have hD := denseLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
              have hF := fenceLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
              have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (fun _ => by nofun) (fun _ => by nofun)
              have hSeed : (.inr (.inr (.inr (.inl i))) : NarrowOddHistoryCallbackCm.Tape) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
              change x₄ i = m₃' (NarrowOddHistoryCallbackCm.queuePort i)
              rw [hQPort]
              simp only [m₃', NarrowOddHistoryCallbackCm.setShiftedBook, hShiftNone, m₃, m₂, m₁,
                NarrowOddHistoryCallbackCm.install, hD, hF, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed,
                ite_false, m₀, Block.fill]
              rcases i with ((i | i) | (i | u))
              · cases i <;> rfl
              · cases i <;> first | rfl | exact (hBk rfl).elim | exact (hKy rfl).elim
              · cases i <;> first | rfl | exact (hIn rfl).elim
              · cases u; exact (hFl rfl).elim
  -- Bound `settled (.inr i)` and `settled (.inl p)` directly via `block_exec_tape_len_le` / `draw_block_exec_tape_len_le`!
  let d₁Val :=
    (((BulkMarkedReportBatchCm.price MOrd ordReports.length + 1 +
        BulkMarkedRadixCm.price wNum bOrd es (srcReqs.flatMap labels)) + 1 +
      Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqs.length) + 1 +
      srcWork)
  let d₃Val :=
    ((((batch NarrowOddTargetRowsCm.input denseJobs).length + 1 + 1 +
        NarrowOddTargetRowsCm.price MDense denseJobs.length) + 1 +
      NarrowOddTargetLookupCm.price wTarget certW cs ps) + 1 +
      NarrowBandTargetDenseCm.price wTarget certW (NarrowOddTargetLookupCm.slots cs ps))
  let settleWork := 1 + 1 + d₁Val + 1 + NarrowBandTargetFencesCm.price wTarget ps + 1 + d₃Val + 1 +
    shiftBookFee grpBook + 1 + (commitWork + 1)
  have hSearchRun := NarrowOddHistoryCallbackCm.searched true m₀ grpBook rfl hBookRead hShiftBlank
    hSources hIssued hDense hWrites hSourceState hFencesState hDenseState hQueueState
  have hPrefixPrepared : (NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec
      (Block.fill NarrowHistoryDensePortsCm.Scratch before) armed coins prefixWork := by
    rw [hCoinsEq]
    simpa only [armed, fullBulk, hSrcMapShell] using hPrefixExec
  have hExtraSpace : ∀ i : NarrowOddHistoryCallbackCm.Extra,
      (settled (.inr i)).length ≤ prefixWork + 1 + settleWork := by
    intro i
    have hLen : (settled (.inr i)).length ≤ (m₀ (.inr i)).length + settleWork :=
      block_exec_tape_len_le _ hSearchRun (.inr i)
    have hZ : (m₀ (.inr i)).length = 0 := rfl
    omega
  let inp : Wave3GConcreteGoldenOddNarrowReachCm.SingleBandOddCallbackInputs before := {
    armed := armed, book := grpBook, coins := coins, prefixWork := prefixWork,
    prepared := hPrefixPrepared,
    x₁ := x₁, y₁ := y₁, d₁ := d₁Val, x₂ := x₂, y₂ := y₂,
    d₂ := NarrowBandTargetFencesCm.price wTarget ps, x₃ := x₃, y₃ := y₃, d₃ := d₃Val,
    x₄ := x₄, y₄ := y₄, d₄ := commitWork + 1, blank := rfl, bookRead := hBookRead,
    shiftBlank := hShiftBlank, sources := hSources, issued := hIssued, dense := hDense,
    writes := hWrites, sourceState := hSourceState, fencesState := hFencesState,
    denseState := hDenseState, queueState := hQueueState,
    cap := prefixWork + 1 + settleWork,
    space := hExtraSpace }
  have hExec := Wave3GConcreteGoldenOddNarrowReachCm.singleBand_callback_exec inp
  have hReportEq : bOut.bandReport = slots.map Option.isSome := by rw [hBOutEq]
  have hMissedEq : NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) =
      missed bOut.bandReport := by rw [hReportEq, commitQueue_missed_eq_latch_missed]
  have hFinalEq : inp.finalStore = HistoryDemandEmitCm.surveyState
      (HistoryBandRollCm.returned seed c s is bandJob remJobs past front
        (NarrowOddCertificateSurveyCm.rows bOut.items)
        firstKeys ((certificates bOut.multis).reverse ++ laterKeys)
        provenance (tape (num info.u)) (Emit.stream info.u req 0)
        (beforeMiss || missed bOut.bandReport))
      [] [] := by
    funext p
    unfold Wave3GConcreteGoldenOddNarrowReachCm.SingleBandOddCallbackInputs.finalStore NarrowHistoryDenseCleanCm.result
    by_cases hWin : p = NarrowHistoryDensePortsCm.historyWindows
    · subst hWin; simp only [true_or, ite_true]; rfl
    · by_cases hLiv : p = NarrowHistoryDensePortsCm.historyLive
      · subst hLiv; simp only [or_true, ite_true]; rfl
      · simp only [hWin, hLiv, or_self, ite_false]
        by_cases hLg : p = NarrowHistoryDensePortsCm.historyLedger
        · subst hLg; exact hExec.2.1
        · by_cases hKy : p = NarrowHistoryDensePortsCm.historyKeys
          · subst hKy; exact hExec.2.2.1
          · by_cases hFl : p = NarrowHistoryDensePortsCm.historyFailure
            · subst hFl
              have h1 := hExec.2.2.2
              change inp.settled (.inl (.inl NarrowHistoryDensePortsCm.historyFailure)) = _
              rw [h1]
              change latch (beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots))) = _
              rw [hMissedEq]
              simp only [Bool.true_and]; rfl
            · have hQNone := queueLink_fromSlot_none_history hLg hKy hFl
              change (NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.queueLink m₃' y₄) (.inl (.inl p)) = _
              rw [NarrowOddHistoryCallbackCm.install, hQNone]
              dsimp only [m₃']; rw [NarrowOddHistoryCallbackCm.setShiftedBook_base]
              dsimp only [m₃, m₂, m₁, m₀]; rw [beforeShift_history_eq]
              have hInstallEq : ∀ (x : HistoryDemandLiveInputCm.Live),
                  x ≠ HistoryDemandEmitCm.widthWire → x ≠ HistoryDemandEmitCm.demandWire →
                  latest x = raw x := fun x h1 h2 => by
                simp only [latest, HistoryDemandEmitCm.install, h1, h2, ite_false]
              change hAfterHist p = _
              rcases p with (((pS | pRt) | pEx) | (pSurv | pUnit))
              · change latest (.inl (.inl pS)) = _
                rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
              · rcases pRt with ((pCore | (pDem | pUnit2)) | pRest)
                · change latest (.inl (.inr (.inl (.inl pCore)))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                · rcases pDem with (pLow | (pCur | pBand))
                  · rcases pLow with ((pA | pA) | pU)
                    · cases pA <;> rfl
                    · cases pA; rfl
                    · cases pU; rfl
                  · rcases pCur with ((pSub | ⟨⟩) | pSub3)
                    · rfl
                    · exact (hLg rfl).elim
                    · cases pSub3 with
                      | targets => exact (hWin rfl).elim
                      | live => exact (hLiv rfl).elim
                      | _ => rfl
                  · cases pBand <;> rfl
                · cases pUnit2
                  change latest (.inl (.inr (.inl (.inr (.inr ()))))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                · change latest (.inl (.inr (.inr pRest))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  cases pRest <;> rfl
              · cases pEx with
                | spare =>
                  change latest (.inr .spare) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                | firstKeys =>
                  change latest (.inr .firstKeys) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                | laterKeys => exact (hKy rfl).elim
                | failure => exact (hFl rfl).elim
              · cases pSurv <;> rfl
              · cases pUnit; rfl
  refine ⟨inp.work, ?_, hBand, hEvid, hFinalEq ▸ hExec.1⟩
  -- Term-by-term bound `inp.work ≤ singleBandWorkCap P`!
  -- (a) Bound `NarrowHistoryDenseCleanCm.price` via `block_exec_tape_len_le` + `draw_block_exec_tape_len_le`!
  have hBaseTapeLen : ∀ p : NarrowHistoryDensePortsCm.Tape,
      (settled (.inl p)).length ≤ (Block.fill NarrowHistoryDensePortsCm.Scratch before p).length +
        prefixWork + settleWork := by
    intro p
    have h1 : (settled (.inl p)).length ≤ (armed p).length + settleWork :=
      block_exec_tape_len_le _ hSearchRun (.inl p)
    have h2 : (armed p).length ≤ (Block.fill NarrowHistoryDensePortsCm.Scratch before p).length + prefixWork :=
      draw_block_exec_tape_len_le _ hPrefixPrepared p
    omega
  have hWinClean : (settled (.inl (.inl NarrowHistoryDensePortsCm.historyWindows))).length ≤
      prefixWork + 1 + settleWork := by
    have h1 := hBaseTapeLen (.inl NarrowHistoryDensePortsCm.historyWindows)
    have hEmpty : (Block.fill NarrowHistoryDensePortsCm.Scratch before
        (.inl NarrowHistoryDensePortsCm.historyWindows)).length = 0 := rfl
    omega
  have hLivClean : (settled (.inl (.inl NarrowHistoryDensePortsCm.historyLive))).length ≤
      prefixWork + 1 + settleWork := by
    have h1 := hBaseTapeLen (.inl NarrowHistoryDensePortsCm.historyLive)
    have hEmpty : (Block.fill NarrowHistoryDensePortsCm.Scratch before
        (.inl NarrowHistoryDensePortsCm.historyLive)).length = 0 := rfl
    omega
  have hScrClean : NarrowHistoryDenseCleanCm.scratchWidth (fun i => settled (.inl i)) ≤
      Fintype.card NarrowHistoryDensePortsCm.Scratch * (prefixWork + 1 + settleWork) := by
    unfold NarrowHistoryDenseCleanCm.scratchWidth
    calc
      ∑ i : NarrowHistoryDensePortsCm.Scratch, (settled (.inl (.inr i))).length
          ≤ ∑ _i : NarrowHistoryDensePortsCm.Scratch, (prefixWork + 1 + settleWork) := by
            apply Finset.sum_le_sum
            intro i _
            have h1 := hBaseTapeLen (.inr i)
            have hEmpty : (Block.fill NarrowHistoryDensePortsCm.Scratch before (.inr i)).length = 0 := rfl
            omega
      _ = Fintype.card NarrowHistoryDensePortsCm.Scratch * (prefixWork + 1 + settleWork) := by
            simp [Finset.sum_const, smul_eq_mul]
  have hCleanLe : NarrowHistoryDenseCleanCm.price (fun i => settled (.inl i)) ≤
      (Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) * (prefixWork + 1 + settleWork) + 12 := by
    unfold NarrowHistoryDenseCleanCm.price
    dsimp only
    have hMul : (Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) * (prefixWork + 1 + settleWork) =
        Fintype.card NarrowHistoryDensePortsCm.Scratch * (prefixWork + 1 + settleWork) +
          2 * (prefixWork + 1 + settleWork) := by ring
    omega
  -- (b) Bound `prefixWork`, `d₁Val`, `d₂`, `d₃Val`, `shiftBookFee`, `d₄` against `singleBandWorkCap P`!
  let srcCap := scheduledCap N .source
  let bulkCap := scheduledCap N .evenBulk
  let srcReqsCap := P.tasksCap * b.maxSrcFields * srcCap
  let ordReqsCap := (b.maxOdFields + b.maxEvFields) * bulkCap
  have hSrcRepLen : srcReports.length = srcReqs.length := by
    simp [srcReports, mkSourceJobs]
  have hOrdRepLen : ordReports.length = ordReqs.length := by
    simp [ordReports, mkBulkJobs]
  have hSrcLabelsLen : (srcReqs.flatMap labels).length ≤ srcReqsCap * A := by
    have hEach : ∀ r ∈ srcReqs, (labels r).length ≤ A := fun r hr =>
      (shell_request_basic_bounds r (hSrcTreeBounds r hr).1 (hSrcTreeBounds r hr).2.1 (hSrcTreeBounds r hr).2.2).2.2.2.2
    exact (flatMap_len_le labels srcReqs A hEach).trans (Nat.mul_le_mul_right A hSrcReqsLen)
  have hOrdEntriesLen : es.length ≤ ordReqsCap * A := by
    have hEach : ∀ rep ∈ ordReports, (BulkMarkedBatchJoinCm.active (BulkMarkedReportBatchCm.jobs rep)).length ≤ A := by
      intro rep hrep
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hrep
      have hLab : (labels q.val).length ≤ A :=
        (shell_request_basic_bounds q.val (hOrdTreeBounds q.val q.property).1
          (hOrdTreeBounds q.val q.property).2.1 (hOrdTreeBounds q.val q.property).2.2).2.2.2.2
      unfold BulkMarkedBatchJoinCm.active
      rw [List.length_map]
      have hJobsLen : (BulkMarkedReportBatchCm.jobs (BulkJoinRadixWidthCm.bulkReport q.val (m + 2) hi wNum
          (hOrdFields q.val q.property) (hOrdUpper q.val q.property) b.hKeyFit)).length = (labels q.val).length := by
        unfold BulkMarkedReportBatchCm.jobs
        rw [List.length_map, List.length_attach]
        rfl
      exact (List.length_filter_le _ _).trans (hJobsLen.trans_le hLab)
    exact (flatMap_len_le (fun r => BulkMarkedBatchJoinCm.active (BulkMarkedReportBatchCm.jobs r)) ordReports A hEach).trans
      (by rw [hOrdRepLen]; exact Nat.mul_le_mul_right A hOrdReqsLen)
  have hIdsLen : (NarrowTicketMountCm.ids srcReports).length ≤ srcReqsCap * A := by
    have hEq : (NarrowTicketMountCm.ids srcReports).length = (srcReqs.flatMap labels).length := by
      unfold NarrowTicketMountCm.ids BulkMarkedRadixCm.keys
      rw [hSrcMapShell, List.length_map]
    rw [hEq]; exact hSrcLabelsLen
  have hWinQLe : (CorrectedBandTargetQueueCm.queue ws).length ≤ P.tasksCap * (P.winW + 1) := by
    unfold CorrectedBandTargetQueueCm.queue
    exact (Packing.batch_length Window.tree ws hFit.hWinW).trans (Nat.mul_le_mul_right _ hWsLen)
  have hTicketLe : NarrowBulkJoinInputCm.price wNum MOrdT srcReports ≤
      NarrowBulkJoinInputCm.contextFee wNum + 1 +
        (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
          Tickets.price wNum (srcReqsCap * A)) + 1 +
        (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6) := by
    unfold NarrowBulkJoinInputCm.price NarrowBulkTicketCostCm.price NarrowSourceTicketBatchCm.price Tickets.price
    have hWalk : Walk.price NarrowSourceTicketBatchCm.program MOrdT srcReports.length ≤
        Walk.price NarrowSourceTicketBatchCm.program MOrdT srcReqsCap :=
      walk_price_mono NarrowSourceTicketBatchCm.program (m₁ := MOrdT) le_rfl (hSrcRepLen.trans_le hSrcReqsLen)
    have hTix := Nat.mul_le_mul_right (6 * wNum + 8) hIdsLen
    have hPlain := (tickets_plain_len_le wNum (NarrowTicketMountCm.ids srcReports)).trans
      (Nat.mul_le_mul_right (wNum + 4) hIdsLen)
    have hNumW : (tape (num wNum)).length ≤ 4 * wNum.size + 4 := by
      rw [TreeIO.tape_len]; exact (BitTape.Genus.width_num wNum).trans (by omega)
    omega
  have hPrefixBound : prefixWork ≤ producerPrefixCap N P.headerW P.bandW P.prepWorkCap
      (P.tasksCap * (P.winW + 1))
      (bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap (P.tasksCap * (srcLapCap + 2) + 1) evLapCap odLapCap)
      (NarrowBulkJoinInputCm.contextFee wNum + 1 +
        (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
          Tickets.price wNum (srcReqsCap * A)) + 1 +
        (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6)) := by
    have hPrepLe := hFit.hPrepWork
    have hWinQLe' : (CorrectedBandTargetQueueCm.queue
        (BandTargetWindowFramesCm.windows bandJob.band
          (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)))).length ≤
        P.tasksCap * (P.winW + 1) := hWinQLe
    have hWShellLe' : wShell ≤ bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap
        (P.tasksCap * (srcLapCap + 2) + 1) evLapCap odLapCap := hWShellLe
    have hTicketLe' : NarrowBulkJoinInputCm.price (NarrowHistoryWidthMountCm.width N) MOrdT srcReports ≤
        NarrowBulkJoinInputCm.contextFee wNum + 1 +
          (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
            Tickets.price wNum (srcReqsCap * A)) + 1 +
          (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6) := hTicketLe
    unfold producerPrefixCap at hPrefixLe ⊢
    dsimp only at hPrefixLe ⊢
    omega
  -- Bound `d₁Val`
  have hD1Bound : d₁Val ≤
      (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
          (wNum * (3 * (ordReqsCap * A * (wNum + bOrd + 3)) + 3) + 1 + 1 +
            50 * (srcReqsCap * A + ordReqsCap * A + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
        Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
        (srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1)) := by
    unfold d₁Val BulkMarkedReportBatchCm.price BulkMarkedRadixCm.price
    have hWalkOrd : Walk.price BulkMarkedReportBatchCm.program MOrd ordReports.length ≤
        Walk.price BulkMarkedReportBatchCm.program MOrd ordReqsCap :=
      walk_price_mono BulkMarkedReportBatchCm.program (m₁ := MOrd) le_rfl (hOrdRepLen.trans_le hOrdReqsLen)
    have hInputEs : (BitTape.input wNum (BulkMarkedRadixCm.rows es)).length ≤ ordReqsCap * A * (wNum + bOrd + 3) := by
      have h1 := bitTape_input_len_le wNum bOrd (BulkMarkedRadixCm.rows es) (by
        intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact (hEntryFitOrd e he).2)
      rw [BulkMarkedRadixCm.rows, List.length_map] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hOrdEntriesLen)
    have hSortEs := Nat.mul_le_mul_left wNum (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hInputEs) 3)
    have hLookEs := (Lookup.price_le wNum bOrd (srcReqs.flatMap labels).length es.length).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50
        (show (srcReqs.flatMap labels).length + es.length + 1 ≤ srcReqsCap * A + ordReqsCap * A + 1 by omega)))
    have hWalkFen : Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqs.length ≤
        Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap :=
      walk_price_mono NarrowOddSourceFencesCm.emitter.code
        (m₁ := NarrowOddSourceFencesCm.emitter.fee UOrd) le_rfl hSrcReqsLen
    have hSrcW : srcWork ≤ srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1 :=
      hSrcWorkLe.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSrcReqsLen) 1)
    omega
  -- Bound `d₂`
  have hD2Bound : NarrowBandTargetFencesCm.price wTarget ps ≤
      3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
        (P.tasksCap * (P.wTargetCap + 3) + 1) := by
    unfold NarrowBandTargetFencesCm.price
    have hW : wTarget ≤ P.wTargetCap := hFit.hWTarget
    have hT : ps.length ≤ P.tasksCap := hFit.hTasksLe
    have hReqL := (lookup_requests_len_le wTarget ps).trans
      (Nat.mul_le_mul hT (show 2 * wTarget + 3 ≤ 2 * P.wTargetCap + 3 by omega))
    have hScanL := Nat.mul_le_mul hT (show 3 * wTarget + 5 ≤ 3 * P.wTargetCap + 5 by omega)
    have hFenL := (targetFences_len_le wTarget ps).trans
      (Nat.mul_le_mul hT (show wTarget + 3 ≤ P.wTargetCap + 3 by omega))
    omega
  -- Bound `d₃Val`
  have hCsLen : cs.length ≤ srcReqsCap := by
    have hOptLe : ∀ (ss : List Request) (hss : List (List Archive)),
        (NarrowOddHistoryEvidenceCm.options ss hss).length ≤ ss.length := by
      intro ss
      induction ss with
      | nil => intro hss; cases hss <;> simp [NarrowOddHistoryEvidenceCm.options]
      | cons s tl ih =>
        intro hss
        cases hss with
        | nil => simp [NarrowOddHistoryEvidenceCm.options]
        | cons h htl =>
          simp only [NarrowOddHistoryEvidenceCm.options, List.length_cons]
          exact Nat.succ_le_succ (ih htl)
    exact (hOptLe srcReqs hs).trans hSrcReqsLen
  have hDJLen : denseJobs.length ≤ srcReqsCap := by
    have h1 : denseJobs.length = cs.length := by rw [← hDenseCerts, List.length_map]
    rw [h1]; exact hCsLen
  have hMDenseMono : MDense ≤ denseRowRoomCap A wNum P.wTargetCap := by
    have hW : wTarget ≤ P.wTargetCap := hFit.hWTarget
    unfold MDense denseRowRoomCap
    have h1 : (certRecordRoomCap A wNum + 4 * wTarget + 3) ^ 4 ≤
        (certRecordRoomCap A wNum + 4 * P.wTargetCap + 3) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    omega
  have hD3Bound : d₃Val ≤
      ((((srcReqsCap * (certW + 1)) + 1 + 1 +
          NarrowOddTargetRowsCm.price (denseRowRoomCap A wNum P.wTargetCap) srcReqsCap) + 1 +
        (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
          50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
        (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
            BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
          1 + 1 + (P.tasksCap * (certW + 1) + 1))) := by
    unfold d₃Val NarrowOddTargetRowsCm.price NarrowOddTargetLookupCm.price NarrowBandTargetDenseCm.price
    have hW : wTarget ≤ P.wTargetCap := hFit.hWTarget
    have hT : ps.length ≤ P.tasksCap := hFit.hTasksLe
    have hBatchDJ : (batch NarrowOddTargetRowsCm.input denseJobs).length ≤ srcReqsCap * (certW + 1) := by
      have hEach : ∀ j ∈ denseJobs, width (NarrowOddTargetRowsCm.input j) ≤ certW := by
        intro j hj
        have hcMem : j.certificate ∈ cs := by rw [← hDenseCerts]; exact List.mem_map_of_mem hj
        cases hC : j.certificate with
        | none =>
          change width (NarrowOddTargetRowsCm.raw j.certificate) ≤ certW
          rw [hC]; unfold NarrowOddTargetRowsCm.raw certW certRecordRoomCap
          simp only [Option.map_none, Option.getD_none]
          have : width T.nil = 1 := rfl; omega
        | some cert =>
          change width (NarrowOddTargetRowsCm.raw j.certificate) ≤ certW
          rw [hC]; exact hCertW cert (hC ▸ hcMem)
      exact (Packing.batch_length NarrowOddTargetRowsCm.input denseJobs hEach).trans
        (Nat.mul_le_mul_right _ hDJLen)
    have hRowsFee : emitter.fee MDense ≤
        emitter.fee (denseRowRoomCap A wNum P.wTargetCap) := by
      unfold Packing.Emits.fee
      have hPow := Nat.pow_le_pow_left (show MDense + 2 ≤ denseRowRoomCap A wNum P.wTargetCap + 2 by omega)
        (BitYSeed.exp emitter)
      omega
    have hWalkRows := walk_price_mono emitter.code hRowsFee hDJLen
    have hRowsCsLen : (NarrowOddTargetRowsCm.rows cs).length ≤ srcReqsCap :=
      (List.length_filterMap_le _ _).trans hCsLen
    have hInputCs : (BitTape.input wTarget (NarrowOddTargetRowsCm.rows cs)).length ≤
        srcReqsCap * (P.wTargetCap + certW + 3) := by
      have h1 := bitTape_input_len_le wTarget certW (NarrowOddTargetRowsCm.rows cs) (by
        intro r hr; rw [← hDenseCerts] at hr; exact (hEntryDense r hr).2)
      exact h1.trans (Nat.mul_le_mul hRowsCsLen (by omega))
    have hSortCs := Nat.mul_le_mul hW (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hInputCs) 3)
    have hLookCs := (Lookup.price_le wTarget certW ps.length (NarrowOddTargetRowsCm.rows cs).length).trans
      (Nat.mul_le_mul
        (Nat.mul_le_mul_left 50 (show ps.length + (NarrowOddTargetRowsCm.rows cs).length + 1 ≤ P.tasksCap + srcReqsCap + 1 by omega))
        (Nat.pow_le_pow_left (show wTarget + certW + 2 ≤ P.wTargetCap + certW + 2 by omega) 2))
    have hSlotsLen : (NarrowOddTargetLookupCm.slots cs ps).length = ps.length := by
      simp [NarrowOddTargetLookupCm.slots]
    have hSelFee : BulkMatchedSelectCm.fee wTarget certW 1 + BulkMatchedPayloadCm.fee false wTarget [] + 8 + certW + 2 ≤
        BulkMatchedSelectCm.fee P.wTargetCap certW 1 + BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2 := by
      unfold BulkMatchedSelectCm.fee BulkMatchedSelectCm.charge BulkMatchedPayloadCm.fee
      simp only [List.length_nil, Bool.false_eq_true, ite_false]; omega
    have hDenseLoop := Nat.mul_le_mul (hSlotsLen.trans_le hT) hSelFee
    have hDenseStream : (NarrowBandTargetDenseCm.stream (NarrowOddTargetLookupCm.slots cs ps)).length ≤
        P.tasksCap * (certW + 1) := by
      unfold NarrowBandTargetDenseCm.stream
      have h1 := Packing.batch_length (fun t : Option T => t.getD .nil) (NarrowOddTargetLookupCm.slots cs ps)
        (fun t ht => hDenseFit t (by rwa [hDenseCerts]))
      rw [hSlotsLen] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hT)
    omega
  -- Bound `shiftBookFee` and `d₄`
  have hShiftLe : shiftBookFee grpBook ≤ shiftBookFeeCap P.bookW := shiftBookFee_le_cap grpBook hFit.hBookW
  have hSlotsLenEq : slots.length = ps.length := List.length_map _
  have hD4Bound : commitWork + 1 ≤ P.tasksCap *
      (commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
        (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22) + 1 := by
    have h1 := hCommitWorkLe.trans (Nat.mul_le_mul_right _ (hSlotsLenEq.trans_le hFit.hTasksLe))
    omega
  -- Combine all bounds into `inp.work ≤ singleBandWorkCap P`!
  have hSettleBound : settleWork ≤
      1 + 1 +
        (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
            (wNum * (3 * (ordReqsCap * A * (wNum + bOrd + 3)) + 3) + 1 + 1 +
              50 * (srcReqsCap * A + ordReqsCap * A + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
          Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
          (srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1)) + 1 +
        (3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
          (P.tasksCap * (P.wTargetCap + 3) + 1)) + 1 +
        ((((srcReqsCap * (certW + 1)) + 1 + 1 +
            NarrowOddTargetRowsCm.price (denseRowRoomCap A wNum P.wTargetCap) srcReqsCap) + 1 +
          (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
            50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
          (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
              BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
            1 + 1 + (P.tasksCap * (certW + 1) + 1))) + 1 +
        shiftBookFeeCap P.bookW + 1 +
        (P.tasksCap *
          (commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
            (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22) + 1) := by
    dsimp only [settleWork]
    omega
  -- Unfold `inp.work` and `singleBandWorkCap P`, rewriting the equality fields of `hFit`!
  have hCleanMul := Nat.mul_le_mul_left (Fintype.card NarrowHistoryDensePortsCm.Scratch + 2)
    (Nat.add_le_add (Nat.add_le_add_right hPrefixBound 1) hSettleBound)
  have hWorkLe : inp.work ≤
      producerPrefixCap N P.headerW P.bandW P.prepWorkCap (P.tasksCap * (P.winW + 1))
          (bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap (P.tasksCap * (srcLapCap + 2) + 1) evLapCap odLapCap)
          (NarrowBulkJoinInputCm.contextFee wNum + 1 +
            (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
              Tickets.price wNum (srcReqsCap * A)) + 1 +
            (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6)) + 1 +
        (1 + 1 +
          (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
              (wNum * (3 * (ordReqsCap * A * (wNum + bOrd + 3)) + 3) + 1 + 1 +
                50 * (srcReqsCap * A + ordReqsCap * A + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
            Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
            (srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1)) + 1 +
          (3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
            (P.tasksCap * (P.wTargetCap + 3) + 1)) + 1 +
          ((((srcReqsCap * (certW + 1)) + 1 + 1 +
              NarrowOddTargetRowsCm.price (denseRowRoomCap A wNum P.wTargetCap) srcReqsCap) + 1 +
            (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
              50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
            (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
                BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
              1 + 1 + (P.tasksCap * (certW + 1) + 1))) + 1 +
          shiftBookFeeCap P.bookW + 1 +
          (P.tasksCap *
            (commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
              (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22) + 1)) + 1 +
        ((Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) *
          (producerPrefixCap N P.headerW P.bandW P.prepWorkCap (P.tasksCap * (P.winW + 1))
              (bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap (P.tasksCap * (srcLapCap + 2) + 1) evLapCap odLapCap)
              (NarrowBulkJoinInputCm.contextFee wNum + 1 +
                (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
                  Tickets.price wNum (srcReqsCap * A)) + 1 +
                (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6)) + 1 +
            (1 + 1 +
              (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
                  (wNum * (3 * (ordReqsCap * A * (wNum + bOrd + 3)) + 3) + 1 + 1 +
                    50 * (srcReqsCap * A + ordReqsCap * A + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
                Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
                (srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1)) + 1 +
              (3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
                (P.tasksCap * (P.wTargetCap + 3) + 1)) + 1 +
              ((((srcReqsCap * (certW + 1)) + 1 + 1 +
                  NarrowOddTargetRowsCm.price (denseRowRoomCap A wNum P.wTargetCap) srcReqsCap) + 1 +
                (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
                  50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
                (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
                    BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
                  1 + 1 + (P.tasksCap * (certW + 1) + 1))) + 1 +
              shiftBookFeeCap P.bookW + 1 +
              (P.tasksCap *
                (commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
                  (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22) + 1))) + 12) + 1 +
        ((producerPrefixCap N P.headerW P.bandW P.prepWorkCap (P.tasksCap * (P.winW + 1))
            (bandShellsCap srcCap bulkCap P.bulkWinW srcRowsCap (P.tasksCap * (srcLapCap + 2) + 1) evLapCap odLapCap)
            (NarrowBulkJoinInputCm.contextFee wNum + 1 +
              (3 * srcRowsCap + 4 + 1 + NarrowSourceTicketBatchCm.price MOrdT srcReqsCap + 1 +
                Tickets.price wNum (srcReqsCap * A)) + 1 +
              (srcReqsCap * A * (wNum + 4) + 2) + 1 + (4 * wNum.size + 6)) + 1 +
          (1 + 1 +
            (((BulkMarkedReportBatchCm.price MOrd ordReqsCap + 1 +
                (wNum * (3 * (ordReqsCap * A * (wNum + bOrd + 3)) + 3) + 1 + 1 +
                  50 * (srcReqsCap * A + ordReqsCap * A + 1) * (wNum + bOrd + 2) ^ 2)) + 1 +
              Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee UOrd) srcReqsCap) + 1 +
              (srcReqsCap * (sourceLapEnvelopeRoomCap A lo.size hi.size wNum + 2) + 1)) + 1 +
            (3 * (P.tasksCap * (2 * P.wTargetCap + 3)) + 4 + 1 + (P.tasksCap * (3 * P.wTargetCap + 5) + 1) + 1 +
              (P.tasksCap * (P.wTargetCap + 3) + 1)) + 1 +
            ((((srcReqsCap * (certW + 1)) + 1 + 1 +
                NarrowOddTargetRowsCm.price (denseRowRoomCap A wNum P.wTargetCap) srcReqsCap) + 1 +
              (P.wTargetCap * (3 * (srcReqsCap * (P.wTargetCap + certW + 3)) + 3) + 1 + 1 +
                50 * (P.tasksCap + srcReqsCap + 1) * (P.wTargetCap + certW + 2) ^ 2)) + 1 +
              (P.tasksCap * (BulkMatchedSelectCm.fee P.wTargetCap certW 1 +
                  BulkMatchedPayloadCm.fee false P.wTargetCap [] + 8 + certW + 2) +
                1 + 1 + (P.tasksCap * (certW + 1) + 1))) + 1 +
            shiftBookFeeCap P.bookW + 1 +
            (P.tasksCap *
              (commitSlotFeeCap certW P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
                (slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22) + 1))) + 1) := by
    have hCleanLe' : NarrowHistoryDenseCleanCm.price (fun i => inp.settled (.inl i)) ≤
        (Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) * (prefixWork + 1 + settleWork) + 12 := hCleanLe
    unfold Wave3GConcreteGoldenOddNarrowReachCm.SingleBandOddCallbackInputs.work
    dsimp only [inp, settleWork] at hSettleBound hCleanLe' hCleanMul ⊢
    omega
  refine hWorkLe.trans_eq ?_
  unfold singleBandWorkCap
  rw [hFit.hN, hFit.hLo, hFit.hHi, hFit.hLsrc, hFit.hCsrc, hFit.hRawSrc, hFit.hMaxSrc,
    hFit.hLev, hFit.hCev, hFit.hRawEv, hFit.hMaxEv, hFit.hLod, hFit.hCod, hFit.hRawOd, hFit.hMaxOd,
    hFit.hOrdRowsLen, hFit.hOrdCount]
  rfl

end BoundedCallbackExec



/-! ### Section 3. Asymptotic `Rate` Theorems (`fieldShellPassCap_rate`, `singleBandWorkCap_rate`) -/

theorem fieldShellPassCap_rate {X : ℕ → Type} {a : ℝ}
    (bulk : Bool)
    {lo hi cap L C rawRoom groupsLen fieldsLen jsLen jsRowFeeCap jsFrameCap
      ordRowsLen ordCount ordRowW ordM walkPrice : Cost X}
    (ha : 0 ≤ a)
    (hLo : Rate 0 (fun N x => (lo N x).size)) (hHi : Rate 0 (fun N x => (hi N x).size))
    (hL : Rate 0 L) (hC : Rate 0 C)
    (hGrpRaw : Rate a (fun N x => groupsLen N x * rawRoom N x))
    (hGrpCap : Rate a (fun N x => groupsLen N x * cap N x))
    (hGrp : Rate a groupsLen)
    (hFldCap : Rate a (fun N x => fieldsLen N x * cap N x))
    (hFld : Rate a fieldsLen)
    (hJsLen : Rate a jsLen) (hJsRow : Rate 0 jsRowFeeCap) (hJsFrm : Rate 0 jsFrameCap)
    (hOrdRows : Rate a ordRowsLen) (hOrdCnt : Rate a ordCount)
    (hOrdRowW : Rate 0 ordRowW) (hOrdM : Rate 0 ordM) (hWalk : Rate a walkPrice) :
    Rate a (fun N x => fieldShellPassCap N (lo N x) (hi N x) bulk (cap N x) (L N x) (C N x) (rawRoom N x)
      (groupsLen N x) (fieldsLen N x) (jsLen N x) (jsRowFeeCap N x) (jsFrameCap N x)
      (ordRowsLen N x) (ordCount N x) (ordRowW N x) (ordM N x) (walkPrice N x)) := by
  let c := Rate.c (X := X)
  have h1 := (c 1).widen ha
  have hFare : Rate 0 (fun N x => NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry bulk N (L N x) (C N x) + 2) :=
    (NarrowRationalCallbackFareCm.rate NarrowPacketGroupedPassCm.entry bulk hL hC).add (c 2)
  have hRoom : Rate 0 (fun N x => NarrowRationalCarrierWidthCm.room N (L N x)) :=
    NarrowUniformCarrierRateCm.retainedRoom_rate hL
  have hAlgFare : Rate 0 (fun N x => NarrowPaidGroupRateCm.algebraicFare NarrowPacketGroupedPassCm.entry N (L N x)) :=
    NarrowPaidGroupRateCm.algebraic_rate NarrowPacketGroupedPassCm.entry hL
  have hPerFldLe : ∀ N x,
      fieldsLen N x * NarrowActualCensusChargesCm.perField (cap N x) (NarrowRationalCarrierWidthCm.room N (L N x)) (L N x)
        (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N (L N x) (NarrowRationalCarrierWidthCm.room N (L N x))) ≤
      (fieldsLen N x * cap N x + fieldsLen N x) *
        NarrowPaidGroupRateCm.algebraicFare NarrowPacketGroupedPassCm.entry N (L N x) := by
    intro N x
    by_cases hc0 : cap N x = 0
    · rw [hc0]
      unfold NarrowActualCensusChargesCm.perField NarrowPaidGroupRateCm.algebraicFare
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · have h1 := NarrowPaidGroupRateCm.retained_le NarrowPacketGroupedPassCm.entry N (L N x) (cap N x) (Nat.pos_of_ne_zero hc0)
      calc
        fieldsLen N x * NarrowActualCensusChargesCm.perField (cap N x) _ _ _
            ≤ fieldsLen N x * (cap N x * NarrowPaidGroupRateCm.algebraicFare NarrowPacketGroupedPassCm.entry N (L N x)) :=
              Nat.mul_le_mul_left _ h1
        _ = (fieldsLen N x * cap N x) * NarrowPaidGroupRateCm.algebraicFare NarrowPacketGroupedPassCm.entry N (L N x) := by ring
        _ ≤ (fieldsLen N x * cap N x + fieldsLen N x) * NarrowPaidGroupRateCm.algebraicFare NarrowPacketGroupedPassCm.entry N (L N x) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hPerFld : Rate a (fun N x => fieldsLen N x *
      NarrowActualCensusChargesCm.perField (cap N x) (NarrowRationalCarrierWidthCm.room N (L N x)) (L N x)
        (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N (L N x) (NarrowRationalCarrierWidthCm.room N (L N x)))) :=
    ((hFldCap.add hFld).right hAlgFare).mono (Eventually.of_forall hPerFldLe)
  have hOpenBase0 : Rate 0 (fun N x => groupOpeningBaseCap N (L N x) (C N x) 0) :=
    groupOpeningBaseCap_rate hL hC (c 0)
  have hGrpOpen : Rate a (fun N x => groupsLen N x * groupOpeningBaseCap N (L N x) (C N x) (cap N x)) := by
    apply ((hGrp.right hOpenBase0).add (hGrpCap.right hRoom)).mono
    exact Eventually.of_forall fun N x => by
      have hSplit : groupOpeningBaseCap N (L N x) (C N x) (cap N x) =
          groupOpeningBaseCap N (L N x) (C N x) 0 + cap N x * NarrowRationalCarrierWidthCm.room N (L N x) := by
        unfold groupOpeningBaseCap; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; omega
      rw [hSplit, Nat.mul_add, Nat.mul_assoc]
  have hWire : Rate a (fun N x => groupsLen N x * groupOpeningBaseCap N (L N x) (C N x) (cap N x) +
      6 * fieldsLen N x * (L N x + 1)) :=
    hGrpOpen.add (((c 6).left hFld).right (hL.add (c 1)))
  have hReqLen : Rate a (fun N x => groupsLen N x * (L N x + 4 * C N x + 8) + fieldsLen N x * (L N x + 1)) :=
    (hGrp.right ((hL.add ((c 4).left hC)).add (c 8))).add (hFld.right (hL.add (c 1)))
  have hGrpWork : Rate a (fun N x =>
      groupsLen N x * (rawRoom N x * (NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry bulk N (L N x) (C N x) + 2)) +
      (groupsLen N x * groupOpeningBaseCap N (L N x) (C N x) (cap N x) + 6 * fieldsLen N x * (L N x + 1)) +
      fieldsLen N x * NarrowActualCensusChargesCm.perField (cap N x) (NarrowRationalCarrierWidthCm.room N (L N x)) (L N x)
        (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N (L N x) (NarrowRationalCarrierWidthCm.room N (L N x)))) := by
    have hR : Rate a (fun N x => groupsLen N x * (rawRoom N x * (NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry bulk N (L N x) (C N x) + 2))) :=
      (hGrpRaw.right hFare).mono (Eventually.of_forall fun N x => by rw [Nat.mul_assoc])
    exact (hR.add hWire).add hPerFld
  have hAllow : Rate a (fun N x => NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry bulk
      N (L N x) (C N x) (cap N x) (rawRoom N x) (groupsLen N x) (fieldsLen N x)) := by
    have hFix0 : Rate 0 (fun N x => NarrowOrderedGroupDepthCm.fixed N (L N x) (C N x) 0) := by
      have hIn : Rate 0 (fun N x => NarrowGroupWireFareCm.inputRoom (L N x) (C N x)) :=
        (hL.add ((c 4).left hC)).add (c 2)
      have hHd : Rate 0 (fun N x => NarrowGroupWireFareCm.headerRoom (L N x) (C N x)) :=
        (hL.add ((c 8).left hC)).add (c 6)
      have hSeed := NarrowGroupWireFareCm.seed_rate hL hC
      exact (((((c 6).left hIn).add hSeed).add hHd).add (c 50)).mono (Eventually.of_forall fun N x => by
        unfold NarrowOrderedGroupDepthCm.fixed; simp only [Nat.zero_mul, Nat.add_zero]; omega)
    have hGrpFix : Rate a (fun N x => groupsLen N x * NarrowOrderedGroupDepthCm.fixed N (L N x) (C N x) (cap N x)) :=
      ((hGrp.right hFix0).add (hGrpCap.right hRoom)).mono (Eventually.of_forall fun N x => by
        have hS : NarrowOrderedGroupDepthCm.fixed N (L N x) (C N x) (cap N x) =
            NarrowOrderedGroupDepthCm.fixed N (L N x) (C N x) 0 + cap N x * NarrowRationalCarrierWidthCm.room N (L N x) := by
          unfold NarrowOrderedGroupDepthCm.fixed; simp only [Nat.zero_mul, Nat.add_zero]; omega
        rw [hS, Nat.mul_add, Nat.mul_assoc])
    have hR : Rate a (fun N x => groupsLen N x * (rawRoom N x * (NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry bulk N (L N x) (C N x) + 2))) :=
      (hGrpRaw.right hFare).mono (Eventually.of_forall fun N x => by rw [Nat.mul_assoc])
    exact (((hR.add (hGrpFix.add (hFld.right ((c 6).left (hL.add (c 1)))))).add hPerFld).add h1).mono
      (Eventually.of_forall fun N x => by unfold NarrowOrderedGroupDepthCm.allowance; omega)
  have hGrpM : Rate 0 (fun N x => NarrowChronologicalGroupFramesCm.room (L N x) (C N x)) :=
    (c 2000).left ((hL.add hC).add (c 1))
  have hWalkGrp := Walk.price_rate NarrowGroupFramesCm.program hGrpM hFld
  have hPkt : Rate a (fun N x => jsLen N x * (jsRowFeeCap N x + 2 + 3 * (jsFrameCap N x + 1)) + 7) :=
    (hJsLen.right (((hJsRow.add (c 2)).add ((c 3).left (hJsFrm.add (c 1)))))).add ((c 7).widen ha)
  have hShellM : Rate 0 (fun N x => shellFrameRoomCap (decodedArchiveRoom N (L N x)) (lo N x).size (hi N x).size) :=
    shellFrameRoomCap_rate (decodedArchiveRoom_rate hL) hLo hHi
  have hWalkShell := Walk.price_rate NarrowShellRequestFramesCm.code hShellM hAllow
  have hOrd := ordinalPlanCap_rate hOrdRows hOrdCnt hOrdRowW hOrdM hWalk
  have hTotal :=
    ((((((((hOrd.add ((c 4).left (hJsLen.right (hJsFrm.add (c 1))))).add hPkt).add
      ((c 4).left (hFld.right (hL.add (c 1))))).add hWalkGrp).add ((c 4).left hReqLen)).add hGrpWork).add
      ((((c 4).left hAllow).add ((c 2).left (hAllow.right (hShellM.add (c 1))))).add hAllow)).add hWalkShell).add
      ((c 60).widen ha)
  exact hTotal.mono (Eventually.of_forall fun N x => by unfold fieldShellPassCap; dsimp only; ring_nf; omega)

/-- Clean master single-band work rate theorem: `Rate a (fun N x => singleBandWorkCap (P N x))`. -/
theorem singleBandWorkCap_rate {X : ℕ → Type} {a b_src b_blk η_b : ℝ}
    (P : ∀ N, X N → SingleBandWorkParams)
    (hN : ∀ᶠ N in atTop, ∀ x, (P N x).N = N)
    (ha : 0 ≤ a)
    (hEtaB : 3 * η_b ≤ a)
    -- Rate 0 local widths & parameters
    (hLo : Rate 0 (fun N x => (P N x).lo.size)) (hHi : Rate 0 (fun N x => (P N x).hi.size))
    (hHdrW : Rate 0 (fun N x => (P N x).headerW)) (hBandW : Rate 0 (fun N x => (P N x).bandW))
    (hWinW : Rate 0 (fun N x => (P N x).winW)) (hBulkWinW : Rate 0 (fun N x => (P N x).bulkWinW))
    (hLsrc : Rate 0 (fun N x => (P N x).Lsrc)) (hCsrc : Rate 0 (fun N x => (P N x).Csrc))
    (hLev : Rate 0 (fun N x => (P N x).Lev)) (hCev : Rate 0 (fun N x => (P N x).Cev))
    (hLod : Rate 0 (fun N x => (P N x).Lod)) (hCod : Rate 0 (fun N x => (P N x).Cod))
    (hSrcJsRow : Rate 0 (fun N x => (P N x).srcJsRowFeeCap)) (hSrcJsFrm : Rate 0 (fun N x => (P N x).srcJsFrameCap))
    (hEvJsRow : Rate 0 (fun N x => (P N x).evJsRowFeeCap)) (hEvJsFrm : Rate 0 (fun N x => (P N x).evJsFrameCap))
    (hOdJsRow : Rate 0 (fun N x => (P N x).odJsRowFeeCap)) (hOdJsFrm : Rate 0 (fun N x => (P N x).odJsFrameCap))
    (hOrdRowW : Rate 0 (fun N x => (P N x).ordRowW)) (hOrdM : Rate 0 (fun N x => (P N x).ordM))
    (hWTarget : Rate 0 (fun N x => (P N x).wTargetCap))
    -- Scheduled cap rates
    (hSrcCap : Rate b_src (fun N (_ : X N) => scheduledCap N .source))
    (hBlkCap : Rate b_blk (fun N (_ : X N) => scheduledCap N .evenBulk))
    -- Rate `a` combined band counts & charges
    (hTasks : Rate a (fun N x => (P N x).tasksCap))
    (hPrepWork : Rate a (fun N x => (P N x).prepWorkCap))
    (hSrcReqs : Rate a (fun N x => (P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source))
    (hSrcTaskGrpRaw : Rate a (fun N x => (P N x).tasksCap * ((P N x).srcGroupsCap * (P N x).rawSrc)))
    (hSrcTaskGrpCap : Rate a (fun N x => (P N x).tasksCap * ((P N x).srcGroupsCap * scheduledCap N .source)))
    (hSrcTaskGrp : Rate a (fun N x => (P N x).tasksCap * (P N x).srcGroupsCap))
    (hSrcTaskFld : Rate a (fun N x => (P N x).tasksCap * (P N x).maxSrcFields))
    (hSrcTaskJs : Rate a (fun N x => (P N x).tasksCap * (P N x).srcJsLenCap))
    (hSrcTaskOrdR : Rate a (fun N x => (P N x).tasksCap * (P N x).ordRowsLen))
    (hSrcTaskOrdC : Rate a (fun N x => (P N x).tasksCap * (P N x).ordCount))
    (hSrcTaskWalk : Rate a (fun N x => (P N x).tasksCap * (P N x).srcWalkPriceCap))
    (hEvGrpRaw : Rate a (fun N x => (P N x).evGroupsCap * (P N x).rawEv))
    (hEvGrpCap : Rate a (fun N x => (P N x).evGroupsCap * scheduledCap N .evenBulk))
    (hEvGrp : Rate a (fun N x => (P N x).evGroupsCap))
    (hEvFldCap : Rate a (fun N x => (P N x).maxEvFields * scheduledCap N .evenBulk))
    (hEvFld : Rate a (fun N x => (P N x).maxEvFields))
    (hEvJs : Rate a (fun N x => (P N x).evJsLenCap))
    (hEvWalk : Rate a (fun N x => (P N x).evWalkPriceCap))
    (hOdGrpRaw : Rate a (fun N x => (P N x).odGroupsCap * (P N x).rawOd))
    (hOdGrpCap : Rate a (fun N x => (P N x).odGroupsCap * scheduledCap N .evenBulk))
    (hOdGrp : Rate a (fun N x => (P N x).odGroupsCap))
    (hOdFldCap : Rate a (fun N x => (P N x).maxOdFields * scheduledCap N .evenBulk))
    (hOdFld : Rate a (fun N x => (P N x).maxOdFields))
    (hOdJs : Rate a (fun N x => (P N x).odJsLenCap))
    (hOdWalk : Rate a (fun N x => (P N x).odWalkPriceCap))
    (hOrdRows : Rate a (fun N x => (P N x).ordRowsLen))
    (hOrdCnt : Rate a (fun N x => (P N x).ordCount))
    -- Probe book & per-slot commit rates
    (hBookW : Rate η_b (fun N x => (P N x).bookW))
    (hCommitTotal : Rate a (fun N x => (P N x).tasksCap *
      (commitSlotFeeCap (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N))
        (P N x).bookW ((P N x).itemsPerSlotCap * ((P N x).frameWCap + 1))
        (slotSurveyVisitsCap (P N x).itemsPerSlotCap (P N x).surveyOneFeeCap (P N x).frameWCap) + 22))) :
    Rate a (fun N x => singleBandWorkCap (P N x)) := by
  let c := Rate.c (X := X)
  have h1 := (c 1).widen ha
  have hWNum : Rate (X := X) 0 (fun N _ => NarrowHistoryWidthMountCm.width N) :=
    (c 32).left (Rate.bits.add (c 1))
  have hArchRoom : Rate 0 (fun N x => (P N x).archiveRoom) := by
    have h1 := decodedArchiveRoom_rate hLsrc
    have h2 := decodedArchiveRoom_rate hLev
    have h3 := decodedArchiveRoom_rate hLod
    apply ((h1.add h2).add h3).mono
    filter_upwards [hN] with N hNEq x
    unfold SingleBandWorkParams.archiveRoom; rw [hNEq x]; omega
  have hOrdReqs : Rate a (fun N x => ((P N x).maxOdFields + (P N x).maxEvFields) * scheduledCap N .evenBulk) :=
    (hOdFldCap.add hEvFldCap).mono (Eventually.of_forall fun N x => by rw [Nat.add_mul])
  let srcBlockFn : Cost X := fun N x =>
    (P N x).tasksCap * (shellWindowNextCap (P N x).winW (scheduledCap N .source)
      (((P N x).maxSrcFields * scheduledCap N .source) *
        (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size + 1))
      (fieldShellPassCap N (P N x).lo (P N x).hi false (scheduledCap N .source)
        (P N x).Lsrc (P N x).Csrc (P N x).rawSrc (P N x).srcGroupsCap (P N x).maxSrcFields
        (P N x).srcJsLenCap (P N x).srcJsRowFeeCap (P N x).srcJsFrameCap
        (P N x).ordRowsLen (P N x).ordCount (P N x).ordRowW (P N x).ordM (P N x).srcWalkPriceCap) + 2) + 1
  have hSrcBlock : Rate a srcBlockFn := by
    have hSrcPassScaled := fieldShellPassCap_rate false ha hLo hHi hLsrc hCsrc
      (cap := fun N (_ : X N) => scheduledCap N .source)
      (rawRoom := fun N x => (P N x).rawSrc)
      (groupsLen := fun N x => (P N x).tasksCap * (P N x).srcGroupsCap)
      (fieldsLen := fun N x => (P N x).tasksCap * (P N x).maxSrcFields)
      (jsLen := fun N x => (P N x).tasksCap * (P N x).srcJsLenCap)
      (ordRowsLen := fun N x => (P N x).tasksCap * (P N x).ordRowsLen)
      (ordCount := fun N x => (P N x).tasksCap * (P N x).ordCount)
      (walkPrice := fun N x => (P N x).tasksCap * (P N x).srcWalkPriceCap)
      (hSrcTaskGrpRaw.mono (Eventually.of_forall fun N x => by rw [Nat.mul_assoc]))
      (hSrcTaskGrpCap.mono (Eventually.of_forall fun N x => by rw [Nat.mul_assoc]))
      hSrcTaskGrp hSrcReqs hSrcTaskFld hSrcTaskJs hSrcJsRow hSrcJsFrm hSrcTaskOrdR hSrcTaskOrdC
      hOrdRowW hOrdM hSrcTaskWalk
    have hSrcShellM : Rate 0 (fun N x => shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size) :=
      shellFrameRoomCap_rate (decodedArchiveRoom_rate hLsrc) hLo hHi
    have hCtxSrc : Rate 0 (fun N _ => 4 * (scheduledCap N .source).size + 8) :=
      ((c 4).left hSrcCap.size).add (c 8)
    have hTasksWin : Rate a (fun N x => (P N x).tasksCap * (P N x).winW) := hTasks.right hWinW
    have hTasksCtx : Rate a (fun N x => (P N x).tasksCap * (4 * (scheduledCap N .source).size + 8)) :=
      hTasks.right hCtxSrc
    have hTasksNew : Rate a (fun N x => (P N x).tasksCap *
        (((P N x).maxSrcFields * scheduledCap N .source) *
          (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size + 1))) :=
      (hSrcReqs.right (hSrcShellM.add (c 1))).mono (Eventually.of_forall fun N x => by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc])
    have hTasksOrd0 : Rate a (fun N x => (P N x).tasksCap *
        ordinalPlanCap (P N x).ordRowsLen (P N x).ordCount (P N x).ordRowW (P N x).ordM (P N x).srcWalkPriceCap) := by
      have hOrdSc := ordinalPlanCap_rate hSrcTaskOrdR hSrcTaskOrdC hOrdRowW hOrdM hSrcTaskWalk
      have hWalkZero : Rate 0 (fun N x => Walk.price NarrowAcceptedOrdinalCm.program (P N x).ordM 0) :=
        Walk.price_rate NarrowAcceptedOrdinalCm.program hOrdM (c 0)
      apply (((c 2).left hOrdSc).add ((c 40).left (hTasks.right (hWalkZero.add (c 1))))).mono
      exact Eventually.of_forall fun N x => by
        by_cases ht : (P N x).tasksCap = 0
        · simp [ht]
        · unfold ordinalPlanCap; dsimp only
          have hPos : 1 ≤ (P N x).tasksCap := Nat.pos_of_ne_zero ht
          have hSz : ((P N x).ordCount).size ≤ ((P N x).tasksCap * (P N x).ordCount).size :=
            Nat.size_le_size (Nat.le_mul_of_pos_left _ hPos)
          have hWalkMul : ∀ (code : T) (M n t : ℕ), t * Walk.price code M n ≤ Walk.price code M (t * n) + t * Walk.price code M 0 := by
            intro code M n t; unfold Walk.price; ring_nf; omega
          have hW1 := hWalkMul NarrowAcceptedOrdinalCm.program (P N x).ordM (P N x).ordRowsLen (P N x).tasksCap
          have hMulSz : (P N x).tasksCap * ((P N x).ordCount * (4 * (P N x).ordCount.size + 5)) ≤
              ((P N x).tasksCap * (P N x).ordCount) * (4 * ((P N x).tasksCap * (P N x).ordCount).size + 5) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          have hW0 : 1 ≤ Walk.price NarrowAcceptedOrdinalCm.program (P N x).ordM 0 := by
            unfold Walk.price; omega
          have hC1 : (P N x).tasksCap * (4 * (P N x).ordCount.size) ≤
              4 * ((P N x).tasksCap * (P N x).ordCount * (4 * ((P N x).tasksCap * (P N x).ordCount).size + 5)) +
              (P N x).tasksCap * 4 := by
            by_cases hc : (P N x).ordCount = 0
            · simp [hc]
            · have hLe1 : (P N x).tasksCap ≤ (P N x).tasksCap * (P N x).ordCount :=
                Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)
              have hLe2 : (P N x).tasksCap * (4 * (P N x).ordCount.size) ≤
                  ((P N x).tasksCap * (P N x).ordCount) * (4 * ((P N x).tasksCap * (P N x).ordCount).size + 5) :=
                Nat.mul_le_mul hLe1 (by omega)
              omega
          have hC2 : (P N x).tasksCap * 4 ≤ (P N x).tasksCap * (4 * (Walk.price NarrowAcceptedOrdinalCm.program (P N x).ordM 0 + 1)) :=
            Nat.mul_le_mul_left _ (by omega)
          have hC3 : (P N x).tasksCap * 1 ≤ (P N x).tasksCap * (Walk.price NarrowAcceptedOrdinalCm.program (P N x).ordM 0 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          ring_nf at hW1 hMulSz hC1 hC2 hC3 ⊢
          omega
    have hTasksPass : Rate a (fun N x => (P N x).tasksCap *
        fieldShellPassCap N (P N x).lo (P N x).hi false (scheduledCap N .source)
          (P N x).Lsrc (P N x).Csrc (P N x).rawSrc (P N x).srcGroupsCap (P N x).maxSrcFields
          (P N x).srcJsLenCap (P N x).srcJsRowFeeCap (P N x).srcJsFrameCap
          (P N x).ordRowsLen (P N x).ordCount (P N x).ordRowW (P N x).ordM (P N x).srcWalkPriceCap) := by
      have hWShTasks : Rate a (fun N x => Walk.price NarrowShellRequestFramesCm.code
          (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size)
          (P N x).tasksCap) :=
        Walk.price_rate NarrowShellRequestFramesCm.code hSrcShellM hTasks
      have hShAdd : Rate a (fun N x => (P N x).tasksCap *
          (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size + 1)) :=
        hTasks.right (hSrcShellM.add (c 1))
      have hExtra := (hTasksOrd0.add hWShTasks).add (((c 10).left hShAdd).add ((c 80).left hTasks))
      apply (hSrcPassScaled.add hExtra).mono
      exact Eventually.of_forall fun N x => by
        have hWalkMul : ∀ (code : T) (M n t : ℕ), t * Walk.price code M n ≤ Walk.price code M (t * n) + 3 * t := by
          intro code M n t; unfold Walk.price; ring_nf; omega
        have hWalkAdd : ∀ (code : T) (M a b : ℕ), Walk.price code M (a + b) ≤ Walk.price code M a + Walk.price code M b := by
          intro code M a b; unfold Walk.price; ring_nf; omega
        have hW1 := hWalkMul NarrowGroupFramesCm.program
          (NarrowChronologicalGroupFramesCm.room (P N x).Lsrc (P N x).Csrc) (P N x).maxSrcFields (P N x).tasksCap
        let allow1 := NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry false N
          (P N x).Lsrc (P N x).Csrc (scheduledCap N .source) (P N x).rawSrc (P N x).srcGroupsCap (P N x).maxSrcFields
        let allowT := NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry false N
          (P N x).Lsrc (P N x).Csrc (scheduledCap N .source) (P N x).rawSrc
          ((P N x).tasksCap * (P N x).srcGroupsCap) ((P N x).tasksCap * (P N x).maxSrcFields)
        have hAllowMul : (P N x).tasksCap * allow1 ≤ allowT + (P N x).tasksCap := by
          dsimp only [allow1, allowT]; unfold NarrowOrderedGroupDepthCm.allowance; ring_nf; omega
        let shM := shellFrameRoomCap (decodedArchiveRoom N (P N x).Lsrc) (P N x).lo.size (P N x).hi.size
        have hW2 : (P N x).tasksCap * Walk.price NarrowShellRequestFramesCm.code shM allow1 ≤
            Walk.price NarrowShellRequestFramesCm.code shM allowT +
              Walk.price NarrowShellRequestFramesCm.code shM (P N x).tasksCap + 3 * (P N x).tasksCap := by
          have hA := hWalkMul NarrowShellRequestFramesCm.code shM allow1 (P N x).tasksCap
          have hB := walk_price_mono NarrowShellRequestFramesCm.code (m₁ := shM) le_rfl hAllowMul
          have hC := hWalkAdd NarrowShellRequestFramesCm.code shM allowT (P N x).tasksCap
          omega
        have hAllowSh : (P N x).tasksCap * (allow1 * (shM + 1)) ≤
            allowT * (shM + 1) + (P N x).tasksCap * (shM + 1) := by
          calc
            (P N x).tasksCap * (allow1 * (shM + 1))
                = ((P N x).tasksCap * allow1) * (shM + 1) := by ring
            _ ≤ (allowT + (P N x).tasksCap) * (shM + 1) := Nat.mul_le_mul_right _ hAllowMul
            _ = allowT * (shM + 1) + (P N x).tasksCap * (shM + 1) := by ring
        unfold fieldShellPassCap
        dsimp only [allow1, allowT, shM] at hAllowMul hW2 hAllowSh ⊢
        ring_nf at hW1 hW2 hAllowMul hAllowSh ⊢
        omega
    apply (((((c 4).left hTasksWin).add ((c 5).left hTasksCtx)).add ((c 2).left hTasksNew)).add
      (((c 2).left hTasksPass).add ((c 20).left hTasks))).add h1 |>.mono
    exact Eventually.of_forall fun N x => by
      dsimp only [srcBlockFn]; unfold shellWindowNextCap; dsimp only
      have hMax : max (P N x).winW (4 * (scheduledCap N .source).size + 8) ≤
          (P N x).winW + (4 * (scheduledCap N .source).size + 8) := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hM1 := Nat.mul_le_mul_left (P N x).tasksCap hMax
      ring_nf at hM1 ⊢; omega
  have hEvPass := fieldShellPassCap_rate true ha hLo hHi hLev hCev
    hEvGrpRaw hEvGrpCap hEvGrp hEvFldCap hEvFld hEvJs hEvJsRow hEvJsFrm hOrdRows hOrdCnt hOrdRowW hOrdM hEvWalk
  have hOdPass := fieldShellPassCap_rate true ha hLo hHi hLod hCod
    hOdGrpRaw hOdGrpCap hOdGrp hOdFldCap hOdFld hOdJs hOdJsRow hOdJsFrm hOrdRows hOrdCnt hOrdRowW hOrdM hOdWalk
  have hCtxBlk : Rate 0 (fun N _ => 4 * (scheduledCap N .evenBulk).size + 8) :=
    ((c 4).left hBlkCap.size).add (c 8)
  have hEvShellM := shellFrameRoomCap_rate (decodedArchiveRoom_rate hLev) hLo hHi
  have hOdShellM := shellFrameRoomCap_rate (decodedArchiveRoom_rate hLod) hLo hHi
  let evLapFn : Cost X := fun N x => shellWindowNextCap (P N x).bulkWinW (scheduledCap N .evenBulk)
    (((P N x).maxEvFields * scheduledCap N .evenBulk) *
      (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lev) (P N x).lo.size (P N x).hi.size + 1))
    (fieldShellPassCap N (P N x).lo (P N x).hi true (scheduledCap N .evenBulk)
      (P N x).Lev (P N x).Cev (P N x).rawEv (P N x).evGroupsCap (P N x).maxEvFields
      (P N x).evJsLenCap (P N x).evJsRowFeeCap (P N x).evJsFrameCap
      (P N x).ordRowsLen (P N x).ordCount (P N x).ordRowW (P N x).ordM (P N x).evWalkPriceCap)
  have hEvLap : Rate a evLapFn := by
    apply ((((c 4).left hBulkWinW).add ((c 5).left hCtxBlk)).widen ha).add
      ((((c 2).left (hEvFldCap.right (hEvShellM.add (c 1)))).add ((c 2).left hEvPass)).add ((c 20).widen ha)) |>.mono
    exact Eventually.of_forall fun N x => by dsimp only [evLapFn]; unfold shellWindowNextCap; dsimp only; omega
  let odLapFn : Cost X := fun N x => shellWindowNextCap (P N x).bulkWinW (scheduledCap N .evenBulk)
    (((P N x).maxOdFields * scheduledCap N .evenBulk) *
      (shellFrameRoomCap (decodedArchiveRoom N (P N x).Lod) (P N x).lo.size (P N x).hi.size + 1))
    (fieldShellPassCap N (P N x).lo (P N x).hi true (scheduledCap N .evenBulk)
      (P N x).Lod (P N x).Cod (P N x).rawOd (P N x).odGroupsCap (P N x).maxOdFields
      (P N x).odJsLenCap (P N x).odJsRowFeeCap (P N x).odJsFrameCap
      (P N x).ordRowsLen (P N x).ordCount (P N x).ordRowW (P N x).ordM (P N x).odWalkPriceCap)
  have hOdLap : Rate a odLapFn := by
    apply ((((c 4).left hBulkWinW).add ((c 5).left hCtxBlk)).widen ha).add
      ((((c 2).left (hOdFldCap.right (hOdShellM.add (c 1)))).add ((c 2).left hOdPass)).add ((c 20).widen ha)) |>.mono
    exact Eventually.of_forall fun N x => by dsimp only [odLapFn]; unfold shellWindowNextCap; dsimp only; omega
  have hShellInp : Rate 0 (fun N x => shellInputWidthCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size) := by
    unfold shellInputWidthCap; exact ((hArchRoom.add ((c 4).left hLo)).add ((c 4).left hHi)).add (c 4)
  let srcRowsFn : Cost X := fun N x =>
    ((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) *
      (shellInputWidthCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size + 1)
  have hSrcRows : Rate a srcRowsFn := hSrcReqs.right (hShellInp.add (c 1))
  let shellWorkFn : Cost X := fun N x => bandShellsCap (scheduledCap N .source) (scheduledCap N .evenBulk)
    (P N x).bulkWinW (srcRowsFn N x) (srcBlockFn N x) (evLapFn N x) (odLapFn N x)
  have hShellWork : Rate a shellWorkFn := by
    have hCtxS : Rate 0 (fun N _ => 4 * (scheduledCap N .source).size + 8) := ((c 4).left hSrcCap.size).add (c 8)
    have hMeta : Rate a (fun N x => 6 * ((P N x).bulkWinW + 1) + (4 * (scheduledCap N .source).size + 8) +
        3 * (4 * (scheduledCap N .evenBulk).size + 8)) :=
      ((((c 6).left (hBulkWinW.add (c 1))).add hCtxS).add ((c 3).left hCtxBlk)).widen ha
    apply (((((hSrcBlock.add ((c 4).left hSrcRows)).add hEvLap).add hOdLap).add hMeta).add ((c 40).widen ha)).mono
    exact Eventually.of_forall fun N x => by dsimp only [shellWorkFn]; unfold bandShellsCap; dsimp only; omega
  have hMOrdT := srcTicketItemRoomCap_rate hArchRoom hLo hHi hWNum
  have hSrcLabels := hSrcReqs.right hArchRoom
  have hOrdEntries := hOrdReqs.right hArchRoom
  have hWNumTape : Rate (X := X) 0 (fun N _ => (tape (num (NarrowHistoryWidthMountCm.width N))).length) :=
    ((c 4).left hWNum.size).add (c 4) |>.mono (Eventually.of_forall fun N _ => by
      rw [TreeIO.tape_len]; have := BitTape.Genus.width_num (NarrowHistoryWidthMountCm.width N); omega)
  have hCtxFee0 : Rate (X := X) 0 (fun N _ => NarrowBulkJoinInputCm.contextFee (NarrowHistoryWidthMountCm.width N)) := by
    have hWidP : Rate (X := X) 0 (fun N _ => CascadeTerminalWireCm.widthPrice (NarrowHistoryWidthMountCm.width N)) :=
      Once.price_rate _ (zerosFast.fee_rate (((c 5).left hWNum).add (c 1)))
    exact (((c 10).left hWNumTape).add hWidP).add (c 30) |>.mono (Eventually.of_forall fun N _ => by
      unfold NarrowBulkJoinInputCm.contextFee copyFee; omega)
  let ticketWorkFn : Cost X := fun N x =>
    NarrowBulkJoinInputCm.contextFee (NarrowHistoryWidthMountCm.width N) + 1 +
      (3 * srcRowsFn N x + 4 + 1 +
        NarrowSourceTicketBatchCm.price (srcTicketItemRoomCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size
          (NarrowHistoryWidthMountCm.width N))
          ((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) + 1 +
        Tickets.price (NarrowHistoryWidthMountCm.width N)
          (((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) * (P N x).archiveRoom)) + 1 +
      ((((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) * (P N x).archiveRoom) *
          (NarrowHistoryWidthMountCm.width N + 4) + 2) + 1 +
      (4 * (NarrowHistoryWidthMountCm.width N).size + 6)
  have hTicketWork : Rate a ticketWorkFn := by
    have hWalkTix := Walk.price_rate NarrowSourceTicketBatchCm.program hMOrdT hSrcReqs
    have hTixP : Rate a (fun N x => Tickets.price (NarrowHistoryWidthMountCm.width N)
        (((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) * (P N x).archiveRoom)) :=
      ((hSrcLabels.right (((c 6).left hWNum).add (c 8))).add (hWNum.widen ha)).add ((c 4).widen ha) |>.mono
        (Eventually.of_forall fun N x => by unfold Tickets.price; omega)
    exact (((((hCtxFee0.widen ha).add ((c 3).left hSrcRows)).add hWalkTix).add hTixP).add
      (hSrcLabels.right (hWNum.add (c 4)))).add (((c 4).left hWNum.size).add (c 30) |>.widen ha) |>.mono
      (Eventually.of_forall fun N x => by dsimp only [ticketWorkFn]; unfold NarrowSourceTicketBatchCm.price; omega)
  let prefixWorkFn : Cost X := fun N x => producerPrefixCap N (P N x).headerW (P N x).bandW (P N x).prepWorkCap
    ((P N x).tasksCap * ((P N x).winW + 1)) (shellWorkFn N x) (ticketWorkFn N x)
  have hPrefixWork : Rate a prefixWorkFn := by
    have hLoad0 : Rate 0 (fun N x => capsMountCap N (P N x).headerW + 1 + bandWireMountCap (P N x).bandW + 1 +
        widthMountCap N (P N x).headerW) :=
      ((((capsMountCap_rate hHdrW).add (c 1)).add (bandWireMountCap_rate hBandW)).add (c 1)).add (widthMountCap_rate hHdrW)
    have hCopy := ((c 3).left (hTasks.right (hWinW.add (c 1)))).add ((c 4).widen ha)
    exact ((((hPrepWork.add ((c 2).left hCopy)).add ((c 2).left (hLoad0.widen ha))).add
      ((c 2).left hShellWork)).add hTicketWork).add ((c 20).widen ha) |>.mono
      (Eventually.of_forall fun N x => by dsimp only [prefixWorkFn]; unfold producerPrefixCap; dsimp only; omega)
  have hBOrd := markedWitnessByteRoomCap_rate hArchRoom hWNum
  have hMOrd := ordEmitItemRoomCap_rate hArchRoom hLo hHi hWNum
  have hUOrd := sourceFencesItemRoomCap_rate hArchRoom hLo hHi hWNum
  have hSrcLapEnv := sourceLapEnvelopeRoomCap_rate hArchRoom hLo hHi hWNum
  let d1Fn : Cost X := fun N x =>
    (((BulkMarkedReportBatchCm.price (ordEmitItemRoomCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size
          (NarrowHistoryWidthMountCm.width N))
          (((P N x).maxOdFields + (P N x).maxEvFields) * scheduledCap N .evenBulk) + 1 +
        (NarrowHistoryWidthMountCm.width N *
          (3 * ((((P N x).maxOdFields + (P N x).maxEvFields) * scheduledCap N .evenBulk * (P N x).archiveRoom) *
            (NarrowHistoryWidthMountCm.width N + markedWitnessByteRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 3)) + 3) +
          1 + 1 +
          50 * (((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) * (P N x).archiveRoom +
              (((P N x).maxOdFields + (P N x).maxEvFields) * scheduledCap N .evenBulk * (P N x).archiveRoom) + 1) *
            (NarrowHistoryWidthMountCm.width N + markedWitnessByteRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 2) ^ 2)) + 1 +
      Walk.price NarrowOddSourceFencesCm.emitter.code
        (NarrowOddSourceFencesCm.emitter.fee (sourceFencesItemRoomCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size
          (NarrowHistoryWidthMountCm.width N)))
        ((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source)) + 1 +
      (((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) *
        (sourceLapEnvelopeRoomCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size (NarrowHistoryWidthMountCm.width N) + 2) + 1))
  have hD1 : Rate a d1Fn := by
    have hOrdP := Walk.price_rate BulkMarkedReportBatchCm.program hMOrd hOrdReqs
    have hSort1 := hWNum.left (((c 3).left (hOrdEntries.right ((hWNum.add hBOrd).add (c 3)))).add ((c 3).widen ha))
    have hLook1 := ((c 50).left ((hSrcLabels.add hOrdEntries).add h1)).right (((hWNum.add hBOrd).add (c 2)).pow 2)
    have hUFee : Rate 0 (fun N x => NarrowOddSourceFencesCm.emitter.fee
        (sourceFencesItemRoomCap (P N x).archiveRoom (P N x).lo.size (P N x).hi.size (NarrowHistoryWidthMountCm.width N))) :=
      NarrowOddSourceFencesCm.emitter.fee_rate hUOrd
    have hFen := Walk.price_rate NarrowOddSourceFencesCm.emitter.code hUFee hSrcReqs
    have hSrcQ := (hSrcReqs.right (hSrcLapEnv.add (c 2))).add h1
    exact (((((hOrdP.add hSort1).add hLook1).add hFen).add hSrcQ).add ((c 20).widen ha)).mono
      (Eventually.of_forall fun N x => by dsimp only [d1Fn]; unfold BulkMarkedReportBatchCm.price; omega)
  let d2Fn : Cost X := fun N x =>
    3 * ((P N x).tasksCap * (2 * (P N x).wTargetCap + 3)) + 4 + 1 +
      ((P N x).tasksCap * (3 * (P N x).wTargetCap + 5) + 1) + 1 +
      ((P N x).tasksCap * ((P N x).wTargetCap + 3) + 1)
  have hD2 : Rate a d2Fn :=
    (((((c 3).left (hTasks.right (((c 2).left hWTarget).add (c 3)))).add
      (hTasks.right (((c 3).left hWTarget).add (c 5)))).add
      (hTasks.right (hWTarget.add (c 3)))).add ((c 20).widen ha)).mono
      (Eventually.of_forall fun N x => by dsimp only [d2Fn]; omega)
  have hCertW := certRecordRoomCap_rate hArchRoom hWNum
  have hMDense := denseRowRoomCap_rate hArchRoom hWNum hWTarget
  let d3Fn : Cost X := fun N x =>
    (((((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) *
          (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 1) + 1 + 1 +
        NarrowOddTargetRowsCm.price (denseRowRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) (P N x).wTargetCap)
          ((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source)) + 1 +
      ((P N x).wTargetCap * (3 * (((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) *
          ((P N x).wTargetCap + certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 3)) + 3) + 1 + 1 +
        50 * ((P N x).tasksCap + ((P N x).tasksCap * (P N x).maxSrcFields * scheduledCap N .source) + 1) *
          ((P N x).wTargetCap + certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 2) ^ 2)) + 1 +
      ((P N x).tasksCap * (BulkMatchedSelectCm.fee (P N x).wTargetCap
            (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N)) 1 +
          BulkMatchedPayloadCm.fee false (P N x).wTargetCap [] + 8 +
          certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 2) +
        1 + 1 + ((P N x).tasksCap * (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 1) + 1)))
  have hD3 : Rate a d3Fn := by
    have hRowFee : Rate 0 (fun N x => emitter.fee
        (denseRowRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) (P N x).wTargetCap)) :=
      emitter.fee_rate hMDense
    have hWalkR := Walk.price_rate emitter.code hRowFee hSrcReqs
    have hSort2 := hWTarget.left (((c 3).left (hSrcReqs.right ((hWTarget.add hCertW).add (c 3)))).add ((c 3).widen ha))
    have hLook2 := ((c 50).left ((hTasks.add hSrcReqs).add h1)).right (((hWTarget.add hCertW).add (c 2)).pow 2)
    have hSel0 : Rate 0 (fun N x => BulkMatchedSelectCm.fee (P N x).wTargetCap
        (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N)) 1 +
        BulkMatchedPayloadCm.fee false (P N x).wTargetCap [] + 8 +
        certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N) + 2) := by
      exact (((c 10).left hWTarget).add ((c 4).left hCertW)).add (c 60) |>.mono (Eventually.of_forall fun N x => by
        unfold BulkMatchedSelectCm.fee BulkMatchedSelectCm.charge BulkMatchedPayloadCm.fee
        simp only [List.length_nil, Bool.false_eq_true, ite_false]; omega)
    exact (((((hSrcReqs.right (hCertW.add (c 1))).add hWalkR).add hSort2).add hLook2).add
      ((hTasks.right hSel0).add (hTasks.right (hCertW.add (c 1))))).add ((c 20).widen ha) |>.mono
      (Eventually.of_forall fun N x => by dsimp only [d3Fn]; unfold NarrowOddTargetRowsCm.price; omega)
  let shiftFn : Cost X := fun N x => shiftBookFeeCap (P N x).bookW
  have hShift : Rate a shiftFn := (shiftBookFeeCap_rate hBookW).widen hEtaB
  let d4Fn : Cost X := fun N x => (P N x).tasksCap *
    (commitSlotFeeCap (certRecordRoomCap (P N x).archiveRoom (NarrowHistoryWidthMountCm.width N))
      (P N x).bookW ((P N x).itemsPerSlotCap * ((P N x).frameWCap + 1))
      (slotSurveyVisitsCap (P N x).itemsPerSlotCap (P N x).surveyOneFeeCap (P N x).frameWCap) + 22) + 1
  have hD4 : Rate a d4Fn := hCommitTotal.add h1
  let settleFn : Cost X := fun N x => 1 + 1 + d1Fn N x + 1 + d2Fn N x + 1 + d3Fn N x + 1 + shiftFn N x + 1 + d4Fn N x
  have hSettle : Rate a settleFn :=
    (((((hD1.add hD2).add hD3).add hShift).add hD4).add ((c 10).widen ha)).mono
      (Eventually.of_forall fun N x => by dsimp only [settleFn]; omega)
  have hFinal := ((c (Fintype.card NarrowHistoryDensePortsCm.Scratch + 5)).left (hPrefixWork.add hSettle)).add
    ((c (Fintype.card NarrowHistoryDensePortsCm.Scratch + 40)).widen ha)
  apply hFinal.mono
  filter_upwards [hN] with N hNEq x
  have hCapEq : singleBandWorkCap (P N x) =
      prefixWorkFn N x + 1 + settleFn N x + 1 +
        ((Fintype.card NarrowHistoryDensePortsCm.Scratch + 2) * (prefixWorkFn N x + 1 + settleFn N x) + 12) + 1 +
        ((prefixWorkFn N x + 1 + settleFn N x) + 1) := by
    unfold singleBandWorkCap
    rw [hNEq x]
  rw [hCapEq]
  let p := prefixWorkFn N x
  let s := settleFn N x
  let K := Fintype.card NarrowHistoryDensePortsCm.Scratch
  change p + 1 + s + 1 + ((K + 2) * (p + 1 + s) + 12) + 1 + ((p + 1 + s) + 1) ≤
    (K + 5) * (p + s) + (K + 40)
  ring_nf
  omega



/-! ### Section 4. Multi-Band `OddNarrowTotalWorkCap` & `buildTwoPass_of_guardedAdaptiveRead_bounded` -/

/-- Coin-independent per-schedule envelope for the complete two-pass Odd-Narrow run
(`CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d)`). -/
structure OddNarrowTotalWorkParams where
  bandCount : ℕ
  workCap : ℕ
  itemsStreamCap : ℕ
  jobCtxWCap : ℕ
  jobBandWCap : ℕ
  sizeLenCap : ℕ
  demandsLenCap : ℕ
  keysPerBandCap : ℕ

/-- Deterministic closed-form upper bound on `CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d)`. -/
@[expose] def oddNarrowTotalWorkCap (T : OddNarrowTotalWorkParams) : ℕ :=
  let perBandRoll := T.workCap + 6 * T.itemsStreamCap + 3 * T.jobCtxWCap + 3 * T.jobBandWCap +
    T.sizeLenCap + T.demandsLenCap + 64
  let frontCap := perBandRoll + 1
  let tailCap := T.bandCount * perBandRoll + 1
  let handoffCap := 4 * T.keysPerBandCap + 32
  let finalCap := 3 * T.keysPerBandCap + 3 * (T.bandCount * T.keysPerBandCap) + 32
  ((frontCap + 1 + handoffCap) + 1 + tailCap) + 1 + finalCap

theorem oddNarrowTotalWorkCap_rate {X : ℕ → Type} {a : ℝ}
    (T : ∀ N, X N → OddNarrowTotalWorkParams)
    (ha : 0 ≤ a)
    (hCount : Rate 0 (fun N x => (T N x).bandCount))
    (hWork : Rate a (fun N x => (T N x).workCap))
    (hItems : Rate a (fun N x => (T N x).itemsStreamCap))
    (hCtx : Rate a (fun N x => (T N x).jobCtxWCap))
    (hBand : Rate a (fun N x => (T N x).jobBandWCap))
    (hSize : Rate a (fun N x => (T N x).sizeLenCap))
    (hDem : Rate a (fun N x => (T N x).demandsLenCap))
    (hKeys : Rate a (fun N x => (T N x).keysPerBandCap)) :
    Rate a (fun N x => oddNarrowTotalWorkCap (T N x)) := by
  let c := Rate.c (X := X)
  have hPer : Rate a (fun N x =>
      (T N x).workCap + 6 * (T N x).itemsStreamCap + 3 * (T N x).jobCtxWCap +
      3 * (T N x).jobBandWCap + (T N x).sizeLenCap + (T N x).demandsLenCap + 64) :=
    (((((hWork.add ((c 6).left hItems)).add ((c 3).left hCtx)).add ((c 3).left hBand)).add hSize).add hDem).add
      ((c 64).widen ha)
  have hTail : Rate a (fun N x => (T N x).bandCount *
      ((T N x).workCap + 6 * (T N x).itemsStreamCap + 3 * (T N x).jobCtxWCap +
        3 * (T N x).jobBandWCap + (T N x).sizeLenCap + (T N x).demandsLenCap + 64) + 1) :=
    (hCount.left hPer).add ((c 1).widen ha)
  have hTotKeys : Rate a (fun N x => (T N x).bandCount * (T N x).keysPerBandCap) :=
    hCount.left hKeys
  exact ((((hPer.add hTail).add ((c 7).left hKeys)).add ((c 3).left hTotKeys)).add ((c 100).widen ha)).mono
    (Eventually.of_forall fun N x => by unfold oddNarrowTotalWorkCap; dsimp only; omega)

/-- Invariant-threaded guarded adaptive per-band execution carrying explicit coin-independent
work and tape-length caps (`workCap`, `itemsStreamCap`, `sizeLenCap`, `demandsLenCap`, `keysPerBandCap`). -/
structure GuardedShiftedAdaptiveExecBounded {N nGrp mSlot m : ℕ}
    (acc : List (Accepted nGrp)) (grpBook : T)
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop)
    (main : List (Record N))
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ)
    (allJobs : List Job) (hAllLen : allJobs.length = m)
    (T : OddNarrowTotalWorkParams) where
  hBandCount : m ≤ T.bandCount
  hJobsGeom : ∀ (idx : Fin m),
    let j := allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)
    width j.context ≤ T.jobCtxWCap ∧ width j.band.tree.right ≤ T.jobBandWCap
  step :
    ∀ (idx : Fin m) (remJobs : List Job)
      (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (firstKeys keys provenance : List Cell) (bad : Bool)
      (w : Stream) (bOut : BandReadOut) (coins : List Bool),
      Inv idx.val pastItems frontItems →
      (stepReader idx pastItems frontItems).read coins = some (bOut, []) →
      Draw.Covers w 0 coins →
      missed bOut.bandReport = false →
      ∃ (size demands : List Cell) (work : ℕ),
        work ≤ T.workCap ∧
        (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows frontItems)).length ≤ T.itemsStreamCap ∧
        (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).length ≤ T.itemsStreamCap ∧
        size.length ≤ T.sizeLenCap ∧
        demands.length ≤ T.demandsLenCap ∧
        (certificates bOut.multis).length ≤ T.keysPerBandCap ∧
        Inv (idx.val + 1) (pastItems ++ frontItems) bOut.items ∧
        CofinalOddLiveRationalOrderCm.Band main (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm))
          (NarrowOddCertificateSurveyCm.rows pastItems ++
            NarrowOddCertificateSurveyCm.rows frontItems)
          (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis ∧
        BandCertEvidence (N := N) (m := mSlot) acc grpBook
          (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)) bOut ∧
        (NarrowOddHistoryCallbackCm.fixed true).Exec
          (HistoryDemandEmitCm.surveyState
            (HistoryOpenedBandCm.state seed c s is
              (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)) remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              firstKeys keys provenance bad) [] [])
          (HistoryDemandEmitCm.surveyState
            (HistoryBandRollCm.returned seed c s is
              (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)) remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              (NarrowOddCertificateSurveyCm.rows bOut.items)
              firstKeys ((certificates bOut.multis).reverse ++ keys)
              provenance size demands (bad || missed bOut.bandReport)) [] [])
          coins work

open CorrectedRuntimeBandQueueCm (rolledFee) in
private theorem roll_fee_le_perBand (j : Job) (front new : List Public) (size demands : List Cell)
    (work : ℕ) (T : OddNarrowTotalWorkParams)
    (hWork : work ≤ T.workCap)
    (hFront : (CorrectedArchiveLedgerAppendCm.stream front).length ≤ T.itemsStreamCap)
    (hNew : (CorrectedArchiveLedgerAppendCm.stream new).length ≤ T.itemsStreamCap)
    (hCtx : width j.context ≤ T.jobCtxWCap)
    (hBand : width j.band.tree.right ≤ T.jobBandWCap)
    (hSize : size.length ≤ T.sizeLenCap)
    (hDem : demands.length ≤ T.demandsLenCap) :
    NarrowHistoryRollCm.fee j front new size demands work + 2 ≤
      T.workCap + 6 * T.itemsStreamCap + 3 * T.jobCtxWCap + 3 * T.jobBandWCap +
        T.sizeLenCap + T.demandsLenCap + 64 := by
  unfold NarrowHistoryRollCm.fee CorrectedRuntimeBandQueueCm.readFee rolledFee
    BandProgressTapesCm.fee BandTargetWindowFramesCm.suffix
  simp only [List.length_reverse, TreeIO.tape_len]
  omega

private theorem buildLaterChain_of_guardedAdaptiveRead_bounded
    {N nGrp mSlot base high m : ℕ}
    {acc : List (Accepted nGrp)} {grpBook : T}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    {Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop}
    {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {allJobs : List Job} {hAllLen : allJobs.length = m}
    {T : OddNarrowTotalWorkParams}
    (execStep : GuardedShiftedAdaptiveExecBounded (mSlot := mSlot) acc grpBook stepReader Inv main seed c s is allJobs hAllLen T)
    (firstKeys : List Cell)
    {jobs : List Job}
    (hJobs : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs base high jobs) :
    ∀ (offset : ℕ) (hOff : offset + jobs.length = m)
      (_hSuffix : ∀ (k : ℕ) (hk : k < jobs.length),
        jobs[k]'hk = allJobs[offset + k]'(by omega)),
      ∀ (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
        (keys provenance : List Cell) (bad : Bool)
        (w : Stream) (mid midS : List Bool) (outs : List BandReadOut),
        Inv offset pastItems frontItems →
        (Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom stepReader offset pastItems frontItems).read mid =
          some (outs, midS) →
        Draw.Covers w 0 mid →
        missed (outs.flatMap BandReadOut.bandReport) = false →
        let perBandRoll := T.workCap + 6 * T.itemsStreamCap + 3 * T.jobCtxWCap + 3 * T.jobBandWCap +
          T.sizeLenCap + T.demandsLenCap + 64
        ∃ (pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item)
          (endKeys endProgress : List Cell) (cBack : List Bool) (late : ℕ)
          (laterMulti : List Multi),
          late ≤ jobs.length * perBandRoll ∧
          endKeys.length ≤ keys.length + jobs.length * T.keysPerBandCap ∧
          mid = cBack ++ midS ∧
          List.Forall₂ (BandCertEvidence (N := N) (m := mSlot) acc grpBook) jobs outs ∧
          Nonempty (Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain N main base seed c s is
            firstKeys high jobs pastItems frontItems keys provenance bad w
            pastEndItems frontEndItems endKeys endProgress
            (bad || missed (outs.flatMap BandReadOut.bandReport))
            cBack late laterMulti outs) := by
  induction hJobs with
  | nil =>
    intro offset hOff _ pastItems frontItems keys provenance bad w mid midS outs _ hRead _ _
    have hGe : ¬ offset < m := by simp at hOff; omega
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_right hGe] at hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    refine ⟨pastItems, frontItems, keys, provenance, [], 0, [], Nat.zero_le _, by simp, rfl, .nil, ?_⟩
    simpa only [List.flatMap_nil, missed, Bool.or_false] using
      ⟨Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain.done pastItems frontItems keys provenance bad w⟩
  | cons j js hDesc hRest ih =>
    intro offset hOff hSuffix pastItems frontItems keys provenance bad w mid midS outs hInv hRead hCov hNoMissAll
    have hLt : offset < m := by simp only [List.length_cons] at hOff; omega
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_left hLt,
      Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨bHead, mid1, hHeadRead, hTailBind⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hTailBind
    obtain ⟨restOuts, mid2, hTailRead, hDone⟩ := hTailBind
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨hOutsEq, hMid2Eq⟩ := hDone
    subst hOutsEq; rw [hMid2Eq] at hTailRead
    obtain ⟨cHead, rfl, _, hHeadExact⟩ :=
      Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ hHeadRead
    obtain ⟨hCovHead, hCovTail⟩ := Wave3GConcreteGoldenAdaptiveNarrowCm.covers_split_drop hCov
    simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_eq_false_iff] at hNoMissAll
    have hJobEq : j = allJobs[offset]'(hLt.trans_eq hAllLen.symm) := by
      simpa only [List.getElem_cons_zero, Nat.add_zero] using hSuffix 0 (Nat.zero_lt_succ _)
    obtain ⟨sizeH, demandsH, workH, hWkH, hFrH, hNwH, hSzH, hDmH, hKyH, hInvNext, hBandH, hEvidH, hScanH⟩ :=
      execStep.step ⟨offset, hLt⟩ js pastItems frontItems firstKeys keys provenance bad
        w bHead cHead hInv hHeadExact hCovHead hNoMissAll.1
    have hGeom := execStep.hJobsGeom ⟨offset, hLt⟩
    rw [← hJobEq] at hBandH hEvidH hScanH hGeom
    let stepH : Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandStep N main seed c s is firstKeys j js
        (NarrowOddCertificateSurveyCm.rows pastItems)
        (NarrowOddCertificateSurveyCm.rows frontItems) keys provenance bad w := {
      descending := hDesc, newItems := bHead.items, first := bHead.multis, size := sizeH,
      demands := demandsH, report := bHead.bandReport, coins := cHead, work := workH,
      band := hBandH, scan := hScanH, fair := hCovHead }
    obtain ⟨pEI, fEI, eK, eP, cBackRest, lateRest, lmRest, hLateRest, hEndKeysRest, rfl, hEvidRest, ⟨tailChain⟩⟩ :=
      ih (offset + 1) (by simp only [List.length_cons] at hOff; omega)
        (fun k hk => by
          have := hSuffix (k + 1) (Nat.succ_lt_succ hk)
          simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using this)
        (pastItems ++ frontItems) bHead.items
        ((certificates bHead.multis).reverse ++ keys)
        ((BandProgressTapesCm.tagged sizeH demandsH).reverse ++ provenance)
        (bad || missed bHead.bandReport) (Fair.drop cHead.length w) mid1 midS restOuts
        hInvNext hTailRead hCovTail hNoMissAll.2
    have hBadAssoc :
        ((bad || missed bHead.bandReport) || missed (restOuts.flatMap BandReadOut.bandReport)) =
        (bad || missed ((bHead :: restOuts).flatMap BandReadOut.bandReport)) := by
      simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_assoc]
    rw [hBadAssoc] at tailChain
    have hRollHead := roll_fee_le_perBand j (NarrowOddCertificateSurveyCm.rows frontItems)
      (NarrowOddCertificateSurveyCm.rows bHead.items) sizeH demandsH workH T
      hWkH hFrH hNwH hGeom.1 hGeom.2 hSzH hDmH
    refine ⟨pEI, fEI, eK, eP, cHead ++ cBackRest,
      NarrowHistoryRollCm.fee j (NarrowOddCertificateSurveyCm.rows frontItems)
        (NarrowOddCertificateSurveyCm.rows bHead.items) sizeH demandsH workH + 2 + lateRest,
      bHead.multis ++ lmRest, ?_, ?_, (List.append_assoc _ _ _).symm, .cons hEvidH hEvidRest, ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · simp only [List.length_append, List.length_reverse] at hEndKeysRest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · cases bHead with
      | mk certsB repB multisB itemsB =>
        exact ⟨Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain.step stepH certsB tailChain⟩

/-- Complete bounded two-pass Odd-Narrow execution builder: extends `buildTwoPass_of_guardedAdaptiveRead`
with the deterministic coin-independent upper bound
`CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d) ≤ oddNarrowTotalWorkCap T`! -/
theorem buildTwoPass_of_guardedAdaptiveRead_bounded
    {N nGrp mSlot base m : ℕ}
    {acc : List (Accepted nGrp)} {grpBook : T}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    {Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop}
    {T : OddNarrowTotalWorkParams}
    (mInst : Store CofinalWinningDriverCm.Tape Cell)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (main : List (Record N))
    (firstJob : Job) (restJobs : List Job) (provenance : List Cell)
    (fair : Stream)
    (hDesc0 : firstJob.lower ≤ firstJob.upper)
    (hJobs : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs base firstJob.lower restJobs)
    (hLen : (firstJob :: restJobs).length = m)
    (hInv0 : Inv 0 [] [])
    (execStep : GuardedShiftedAdaptiveExecBounded (mSlot := mSlot) acc grpBook stepReader Inv main seed c s is
      (firstJob :: restJobs) hLen T)
    (hStartOn : ∀ p,
      NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] []) [] p =
      mInst (CofinalOddNarrowRunCm.historyPort p))
    (hOutBlankAll : ∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) = [])
    (midN midS : List Bool) (out : NarrowAfterWideOut)
    (hRead : (Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep stepReader).read midN = some (out, midS))
    (hCov : Draw.Covers fair 0 midN)
    (hNoMiss : missed out.report = false) :
    ∃ (d : TwoPassOddNarrowData N) (outs : List BandReadOut),
      d.mInst = mInst ∧
      d.j = firstJob ∧
      d.js = restJobs ∧
      midN = (d.front ++ d.back) ++ midS ∧
      d.firstMulti = out.firstMulti ∧
      d.laterMulti = out.laterMulti ∧
      d.pastEnd = NarrowOddCertificateSurveyCm.rows out.pastItems ∧
      d.frontEnd = NarrowOddCertificateSurveyCm.rows out.frontItems ∧
      d.firstBad = false ∧
      d.endBad = false ∧
      out.pastItems ++ out.frontItems = outs.flatMap BandReadOut.items ∧
      out.firstMulti ++ out.laterMulti = outs.flatMap BandReadOut.multis ∧
      List.Forall₂ (BandCertEvidence (N := N) (m := mSlot) acc grpBook) (firstJob :: restJobs) outs ∧
      (let r := buildOddNarrowReach d
       CofinalOddNarrowReachedClockCm.work r ≤ oddNarrowTotalWorkCap T ∧
       CofinalOddNarrowRunCm.block.Exec mInst
         (CofinalOddNarrowRunCm.returned mInst (CofinalOddNarrowReachedClockCm.done r))
         (d.front ++ d.back) (CofinalOddNarrowReachedClockCm.work r) ∧
       Draw.Covers fair 0 (d.front ++ d.back) ∧
       CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
         out.firstMulti out.laterMulti (CofinalOddNarrowReachedClockCm.done r)) := by
  have hPos : 0 < m := by simp only [List.length_cons] at hLen; omega
  unfold Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep at hRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
  obtain ⟨outs, midEnd, hBandsRead, hAsmDone⟩ := hRead
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hAsmDone
  obtain ⟨hOutEq, hMidEndEq⟩ := hAsmDone
  subst hOutEq; rw [hMidEndEq] at hBandsRead
  rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_left hPos,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hBandsRead
  obtain ⟨b0, midAfter0, hRead0, hRestBind⟩ := hBandsRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRestBind
  obtain ⟨laterOuts, midEnd', hLaterRead, hConsDone⟩ := hRestBind
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hConsDone
  obtain ⟨hOutsEq, hMidEnd'Eq⟩ := hConsDone
  subst hOutsEq; rw [hMidEnd'Eq] at hLaterRead
  have hRepSplit : missed b0.bandReport = false ∧ missed (laterOuts.flatMap BandReadOut.bandReport) = false := by
    have hRep : (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).report =
        b0.bandReport ++ laterOuts.flatMap BandReadOut.bandReport := by
      simp [Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide]
    rw [hRep, LaterBandTargetLatchCm.missed_append, Bool.or_eq_false_iff] at hNoMiss
    exact hNoMiss
  obtain ⟨cFront, rfl, _, hExact0⟩ :=
    Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ hRead0
  obtain ⟨hCov0, hCovRest⟩ := Wave3GConcreteGoldenAdaptiveNarrowCm.covers_split_drop hCov
  obtain ⟨size0, demands0, early, hWk0, hFr0, hNw0, hSz0, hDm0, hKy0, hInv1, hBand0, hEvid0, hScan0⟩ :=
    execStep.step ⟨0, hPos⟩ restJobs [] [] [] [] provenance false fair b0 cFront hInv0 hExact0 hCov0 hRepSplit.1
  have hGeom0 := execStep.hJobsGeom ⟨0, hPos⟩
  simp only [List.getElem_cons_zero] at hBand0 hEvid0 hScan0 hGeom0
  have hScan0' : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] [])
      (HistoryDemandEmitCm.surveyState
        (HistoryBandRollCm.returned seed c s is firstJob restJobs [] []
          (NarrowOddCertificateSurveyCm.rows b0.items)
          [] (certificates b0.multis).reverse provenance size0 demands0 (missed b0.bandReport)) [] [])
      cFront early := by
    simpa only [NarrowOddCertificateSurveyCm.rows, List.map_nil, List.append_nil, Bool.false_or] using hScan0
  obtain ⟨pastEndItems, frontEndItems, endKeys, endProgress, cBack, late, laterMulti,
    hLateLe, hEndKeysLe, rfl, hEvidRest, ⟨chain⟩⟩ :=
    buildLaterChain_of_guardedAdaptiveRead_bounded execStep (certificates b0.multis).reverse hJobs
      1 (by simp only [List.length_cons] at hLen; omega)
      (fun k hk => by simp only [List.getElem_cons_succ, Nat.add_comm 1 k])
      [] b0.items [] ((BandProgressTapesCm.tagged size0 demands0).reverse ++ provenance) false
      (Fair.drop cFront.length fair) midAfter0 midS laterOuts
      (by simpa only [List.nil_append] using hInv1)
      (by simpa only [List.nil_append] using hLaterRead) hCovRest hRepSplit.2
  let firstBad := missed b0.bandReport
  let endBad := false || missed (laterOuts.flatMap BandReadOut.bandReport)
  let d : TwoPassOddNarrowData N := {
    mInst := mInst, seed := seed, c := c, s := s, is := is, main := main, base := base,
    j := firstJob, js := restJobs, firstFront := NarrowOddCertificateSurveyCm.rows b0.items,
    pastEnd := NarrowOddCertificateSurveyCm.rows pastEndItems,
    frontEnd := NarrowOddCertificateSurveyCm.rows frontEndItems,
    provenance := provenance, size := size0, demands := demands0, endKeys := endKeys,
    endProgress := endProgress, firstBad := firstBad, endBad := endBad, fair := fair,
    firstMulti := b0.multis, laterMulti := laterMulti, front := cFront, back := cBack,
    early := early, late := late, descending := hDesc0, begin := hBand0, head := hScan0',
    aFair := hCov0, tail := Wave3GConcreteGoldenOddNarrowBandExecCm.buildLaterChain chain,
    hStartOn := hStartOn, hOutBlank := fun i => hOutBlankAll _ _ i }
  obtain ⟨hExec, hCovNar, hFin⟩ := Wave3GConcreteGoldenOddNarrowReachCm.twoPass_oddNarrow_exec_and_finished d
  obtain ⟨hItemsSum, hMultisSum, hAsm⟩ := Wave3GConcreteGoldenOddNarrowBandExecCm.laterBandChain_items_eq chain
  have hAsm0 := hAsm b0 rfl rfl
  -- Bound `CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d) ≤ oddNarrowTotalWorkCap T`!
  have hRestCount : restJobs.length ≤ T.bandCount := by
    have h1 := execStep.hBandCount
    simp only [List.length_cons] at hLen; omega
  have hFrontWorkLe : (buildOddNarrowReach d).frontWork ≤
      (T.workCap + 6 * T.itemsStreamCap + 3 * T.jobCtxWCap + 3 * T.jobBandWCap +
        T.sizeLenCap + T.demandsLenCap + 64) + 1 := by
    have hRoll0 := roll_fee_le_perBand firstJob [] (NarrowOddCertificateSurveyCm.rows b0.items)
      size0 demands0 early T hWk0 (by simp [CorrectedArchiveLedgerAppendCm.stream, batch])
      hNw0 hGeom0.1 hGeom0.2 hSz0 hDm0
    unfold NarrowHistoryRollCm.fee at hRoll0
    dsimp only [buildOddNarrowReach, d]
    omega
  have hTailWorkLe : (buildOddNarrowReach d).tailWork ≤
      T.bandCount * (T.workCap + 6 * T.itemsStreamCap + 3 * T.jobCtxWCap + 3 * T.jobBandWCap +
        T.sizeLenCap + T.demandsLenCap + 64) + 1 := by
    dsimp only [buildOddNarrowReach, d]
    have h1 := hLateLe.trans (Nat.mul_le_mul_right _ hRestCount)
    omega
  have hHandoffLe : CofinalOddNarrowCostCm.handoffFee (buildOddNarrowReach d).first ≤
      4 * T.keysPerBandCap + 32 := by
    unfold CofinalOddNarrowCostCm.handoffFee
    change 4 * (certificates b0.multis).reverse.length + 7 + 1 + (4 * (latch firstBad).length + 7) ≤ _
    rw [List.length_reverse]
    have hL : (latch firstBad).length ≤ 1 := by cases firstBad <;> simp [latch]
    omega
  have hFinalLe : CofinalOddNarrowCostCm.finalFee (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) ≤
      3 * T.keysPerBandCap + 3 * (T.bandCount * T.keysPerBandCap) + 32 := by
    unfold CofinalOddNarrowCostCm.finalFee CofinalOddNarrowCostCm.copyFee
    change ((3 * (certificates b0.multis).reverse.length + 4 + 1 + (3 * (latch firstBad).length + 4)) + 1 +
        (3 * endKeys.length + 4)) + 1 + (3 * (latch endBad).length + 4) ≤ _
    rw [List.length_reverse]
    have hEK : endKeys.length ≤ T.bandCount * T.keysPerBandCap := by
      simp only [List.length_nil, Nat.zero_add] at hEndKeysLe
      exact hEndKeysLe.trans (Nat.mul_le_mul_right _ hRestCount)
    have hL1 : (latch firstBad).length ≤ 1 := by cases firstBad <;> simp [latch]
    have hL2 : (latch endBad).length ≤ 1 := by cases endBad <;> simp [latch]
    omega
  have hTotalWorkLe : CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d) ≤ oddNarrowTotalWorkCap T := by
    unfold CofinalOddNarrowReachedClockCm.work CofinalOddNarrowCostCm.price CofinalOddNarrowCostCm.twoPassFee
      oddNarrowTotalWorkCap
    dsimp only
    omega
  refine ⟨d, b0 :: laterOuts, rfl, rfl, rfl, (List.append_assoc _ _ _).symm, rfl, hAsm0.2.2.symm,
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.1.symm,
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.2.1.symm, hRepSplit.1,
    by dsimp only [d, endBad]; rw [hRepSplit.2]; rfl,
    ?_, ?_, .cons hEvid0 hEvidRest, hTotalWorkLe, hExec, hCovNar, ?_⟩
  · rw [hAsm0.1, hAsm0.2.1, hItemsSum]; simp only [List.nil_append, List.flatMap_cons]
  · change b0.multis ++ (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti =
      (b0 :: laterOuts).flatMap BandReadOut.multis
    rw [hAsm0.2.2, hMultisSum, List.flatMap_cons]
  · change CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
      b0.multis (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    rw [hAsm0.2.2]; exact hFin

end Wave3GConcreteGoldenSingleBandWorkCm

#print axioms Wave3GConcreteGoldenSingleBandWorkCm.singleBand_exec_of_shifted_bundle_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkCm.fieldShellPassCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkCm.buildTwoPass_of_guardedAdaptiveRead_bounded
