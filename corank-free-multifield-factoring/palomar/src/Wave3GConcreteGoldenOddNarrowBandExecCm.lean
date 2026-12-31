/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenOddNarrowBandBaseCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
public import NarrowHistoryShellMountCm
import all Wave3GConcreteGoldenOddNarrowReachCm
import all CofinalOddNarrowRunCm
import all NarrowOddCertificateCommitCm
import all HistoryDemandEmitCm

public section

noncomputable section
namespace Wave3GConcreteGoldenOddNarrowBandExecCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (cutoff gen)
open CofinalScheduledWinsCm (coefficient)
open BandArchiveRationalParityCm (Archive)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job)
open PairedBandOrdinalCm (archiveAt)
open PrivateCompletionMaskCm (Certificate)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open LaterBandTargetLatchCm (latch missed)
open NativeMixedLedger (Family FieldSlot slotID)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open CompactSourceTemplateCm (Window)
open CofinalWinningDriverCm (Tape)
open CofinalOddNarrowRunCm (historyPort narrowPort returned afterHistory resident)
open NarrowHistoryResultTransferCm (target)
open NarrowOddHistoryCallbackCm (Base Extra shiftedBook shiftBookFee setShiftedBook
  chronoContext shiftPort sourceLink fenceLink denseLink queueLink)
open NarrowHistoryDensePortsCm (History historySetup historyLedger historyKeys historyFailure
  historyWindows historyLive)
open Wave3GConcreteGoldenStage2ReadyCm (initialSeedFirst preludeSetupBank)
open Wave3GConcreteGoldenOddNarrowReachCm
  (SingleBandOddCallbackInputs singleBand_callback_exec singleBand_commit_trace_exec
   TwoPassOddNarrowData buildOddNarrowReach twoPass_oddNarrow_exec_and_finished
   historyPort_inl_eq_historyAt singleBand_callback_work_rate oddNarrow_scheduled_band_rate
   oddNarrow_reach_work_rate oddNarrow_room_paying_eventual
   NarrowMultiCertFields narrowMultiCert_from_commit_and_reports
   BandReadOut NarrowAfterWideOut readBandsFrom assembleNarrowAfterWide narrowAfterWide)
open private publicOrPrivate from CofinalWinningDriverCm
open CorrectedRuntimeBandQueueCm (rolledFee)
open CorrectedRuntimeBandQueueCm (rolledFee)
open private widthPort demands from CorrectedRuntimeBandQueueCm
open NarrowHistoryShellMountCm (select)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq NarrowOddHistoryCallbackCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowHistoryDensePortsCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowHistoryDensePortsCm.History := Classical.decEq _
local instance : DecidableEq NarrowHistoryShellMountCm.Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units


/-- Build `List NarrowOddTargetRowsCm.Job` from `cs : List (Option Certificate)` when every
certificate parent fits below `2 ^ w`. -/
@[expose] def mkDenseJobs (w : ℕ) : (cs : List (Option Certificate)) →
    (∀ c ∈ cs, NarrowOddTargetRowsCm.key c < 2 ^ w) → List NarrowOddTargetRowsCm.Job
  | [], _ => []
  | c :: rest, h =>
    ⟨c, w, h c List.mem_cons_self⟩ :: mkDenseJobs w rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem mkDenseJobs_map_cert (w : ℕ) (cs : List (Option Certificate))
    (h : ∀ c ∈ cs, NarrowOddTargetRowsCm.key c < 2 ^ w) :
    (mkDenseJobs w cs h).map NarrowOddTargetRowsCm.Job.certificate = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [mkDenseJobs, ih]

theorem mkDenseJobs_map_input (w : ℕ) (cs : List (Option Certificate))
    (h : ∀ c ∈ cs, NarrowOddTargetRowsCm.key c < 2 ^ w) :
    (mkDenseJobs w cs h).map NarrowOddTargetRowsCm.input = cs.map NarrowOddTargetRowsCm.raw := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [mkDenseJobs, NarrowOddTargetRowsCm.input, ih]

theorem mkDenseJobs_width (w : ℕ) (cs : List (Option Certificate))
    (h : ∀ c ∈ cs, NarrowOddTargetRowsCm.key c < 2 ^ w) :
    ∀ j ∈ mkDenseJobs w cs h, j.width = w := by
  induction cs with
  | nil => intro j hj; cases hj
  | cons c rest ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · rfl
    · exact ih _ j hmem

/-- Complete single-band execution package ready to assemble `SingleBandOddCallbackInputs`,
`NarrowOddHistoryCallbackCm.fixed true`, `NarrowOddCommittedHistoryCm.Added`, and
`CofinalOddLiveRationalOrderCm.Band`. -/
structure SingleBandConcreteInput (N : ℕ) where
  seed : Store CappedPrivateFirstBandCm.Port Cell
  c : Store AnchorBandBody.Tape Cell
  s : Store FreshSetupEntryCm.Tape Cell
  is : List ℕ
  bandJob : Job
  remJobs : List Job
  main : List (Record N)
  past : List Public
  front : List Public
  firstKeys : List Cell
  laterKeys : List Cell
  provenance : List Cell
  beforeMiss : Bool
  grpBook : T
  hBookPort : s CompactSourcePlanCm.bookPort = tape grpBook
  ordReports : List BulkMarkedReportBatchCm.Report
  srcReports : List NarrowSourceTicketBatchCm.Report
  coins : List Bool
  prefixWork : ℕ
  hPrefixExec :
    let raw := HistoryOpenedBandCm.state seed c s is bandJob remJobs past front firstKeys laterKeys provenance beforeMiss
    let before := HistoryDemandEmitCm.surveyState raw [] []
    let info := HistoryOpenedBandCm.metadata bandJob main past front
    let req := HistoryOpenedBandCm.requests bandJob main past front
    let w := AnchorBandBody.codeWidth req
    let ps := BandDemandTargetMountCm.keys req
    let latest := HistoryDemandEmitCm.install raw (tape (num info.u)) (Emit.stream info.u req 0)
    let q := BandDemandTargetMountCm.bank (HistoryOpenedBandCm.cascade c bandJob main past front)
      (CorrectedBandTargetQueueCm.input s is (BandTargetWindowFramesCm.windows bandJob.band ps) [])
      (BandTargetWindowFramesCm.suffix bandJob.band) [] []
    let hAfterHist := HistoryBandTargetsCm.withQueue (HistoryDemandEmitCm.surveyState latest [] []) q
    let fullBulk := NarrowBulkJoinInputCm.before (NarrowHistoryWidthMountCm.width N) ordReports
      (srcReports.map NarrowSourceTicketBatchCm.Report.shell) []
    (NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec
      (Block.fill NarrowHistoryDensePortsCm.Scratch before)
      (NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk w ps [] laterKeys beforeMiss)
      coins prefixWork
  -- Ordinary supply trace & width bounds
  bOrd : ℕ
  OOrd : ℕ
  WOrd : ℕ
  SOrd : ℕ
  BOrd : ℕ
  hs : List (List Archive)
  srcWork : ℕ
  hSrcTrace : NarrowOddSourceQueueCm.Trace (NarrowHistoryWidthMountCm.width N) bOrd OOrd WOrd SOrd BOrd
    (BulkMarkedBatchJoinCm.entries ordReports) 0
    (srcReports.map NarrowSourceTicketBatchCm.Report.shell) hs srcWork
  hSpanFit : NarrowSourceRepliesFencesCm.span (srcReports.map NarrowSourceTicketBatchCm.Report.shell) <
    2 ^ NarrowHistoryWidthMountCm.width N
  hOrdWidth : ∀ r ∈ ordReports, r.width = NarrowHistoryWidthMountCm.width N
  hQueryFitOrd : ∀ l ∈ (srcReports.map NarrowSourceTicketBatchCm.Report.shell).flatMap BandShellRequestsCm.labels,
    BulkMarkedDictionaryCm.key l < 2 ^ NarrowHistoryWidthMountCm.width N
  hEntryFitOrd : ∀ e ∈ BulkMarkedBatchJoinCm.entries ordReports,
    BulkMarkedDictionaryCm.key e.tag < 2 ^ NarrowHistoryWidthMountCm.width N ∧
    (word e.witness.tree).length ≤ bOrd
  hONonzero : 1 ≤ OOrd
  -- Dense lookup & commit queue readiness
  hCertKeysFit :
    let req := HistoryOpenedBandCm.requests bandJob main past front
    let w := AnchorBandBody.codeWidth req
    let cs := NarrowOddHistoryEvidenceCm.options (srcReports.map NarrowSourceTicketBatchCm.Report.shell) hs
    ∀ c ∈ cs, NarrowOddTargetRowsCm.key c < 2 ^ w
  hSlotsReady :
    let req := HistoryOpenedBandCm.requests bandJob main past front
    let ps := BandDemandTargetMountCm.keys req
    let cs := NarrowOddHistoryEvidenceCm.options (srcReports.map NarrowSourceTicketBatchCm.Report.shell) hs
    let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
    ∀ cert, some cert ∈ slots → Nonempty (NarrowOddHistoryEvidenceCm.Ready (shiftedBook grpBook) cert)

/-- Helper: `sourceLink.fromSlot` is `none` away from `.inl (bulkAt _)` and `.inr (.inl _)`. -/
private theorem sourceLink_fromSlot_none {p : NarrowOddHistoryCallbackCm.Tape}
    (h1 : ∀ q, p ≠ .inl (NarrowHistoryBulkInputCm.bulkAt q))
    (h2 : ∀ q, p ≠ .inr (.inl q)) :
    sourceLink.fromSlot p = none := by
  cases h : sourceLink.fromSlot p with
  | none => rfl
  | some i =>
    have hb := Option.some.inj (sourceLink.backward p i h)
    cases i with
    | inl q => exact (h1 q hb.symm).elim
    | inr q => exact (h2 q hb.symm).elim

/-- Helper: `fenceLink.fromSlot` is `none` away from `oldRequests`, `densePort fenceAt`, and fence scratch. -/
private theorem fenceLink_fromSlot_none {p : NarrowOddHistoryCallbackCm.Tape}
    (h1 : p ≠ NarrowOddHistoryCallbackCm.oldRequests)
    (h2 : p ≠ NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
    (h3 : ∀ q : NarrowOddHistoryCallbackCm.Fence, p ≠ .inr (.inr (.inr (.inr (.inl q))))) :
    fenceLink.fromSlot p = none := by
  cases h : fenceLink.fromSlot p with
  | none => rfl
  | some i =>
    have hb := Option.some.inj (fenceLink.backward p i h)
    cases i with
    | requests => exact (h1 hb.symm).elim
    | output => exact (h2 hb.symm).elim
    | source => exact (h3 .source hb.symm).elim
    | scratch => exact (h3 .scratch hb.symm).elim
    | reversed => exact (h3 .reversed hb.symm).elim

/-- Helper: `denseLink.fromSlot` is `none` away from `sourceLog`, `oldRequests`, `oldWidth`, and dense scratch. -/
private theorem denseLink_fromSlot_none {p : NarrowOddHistoryCallbackCm.Tape}
    (h1 : p ≠ NarrowOddHistoryCallbackCm.sourceLog)
    (h2 : p ≠ NarrowOddHistoryCallbackCm.oldRequests)
    (h3 : p ≠ NarrowOddHistoryCallbackCm.oldWidth)
    (h4 : ∀ q : NarrowOddHistoryCallbackCm.Dense, p ≠ .inr (.inr (.inl q))) :
    denseLink.fromSlot p = none := by
  cases h : denseLink.fromSlot p with
  | none => rfl
  | some i =>
    have hb := Option.some.inj (denseLink.backward p i h)
    change NarrowOddHistoryCallbackCm.densePort i = p at hb
    unfold NarrowOddHistoryCallbackCm.densePort at hb
    split_ifs at hb
    · exact (h1 hb.symm).elim
    · exact (h2 hb.symm).elim
    · exact (h3 hb.symm).elim
    · exact (h4 i hb.symm).elim

private theorem densePort_fenceAt :
    NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt =
      .inr (.inr (.inl NarrowOddTargetDenseSupplyCm.fenceAt)) := by
  unfold NarrowOddHistoryCallbackCm.densePort
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]

private theorem densePort_outputAt :
    NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt =
      .inr (.inr (.inl NarrowOddTargetDenseSupplyCm.outputAt)) := by
  unfold NarrowOddHistoryCallbackCm.densePort
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]

/-- Helper: `queueLink.fromSlot` is `none` on any history port other than `ledger`, `keys`, `failure`. -/
private theorem queueLink_fromSlot_none_history {p : History}
    (hL : p ≠ historyLedger) (hK : p ≠ historyKeys) (hF : p ≠ historyFailure) :
    queueLink.fromSlot (.inl (.inl p)) = none := by
  cases h : queueLink.fromSlot (.inl (.inl p)) with
  | none => rfl
  | some i =>
    have hb := Option.some.inj (queueLink.backward (.inl (.inl p)) i h)
    change NarrowOddHistoryCallbackCm.queuePort i = .inl (.inl p) at hb
    unfold NarrowOddHistoryCallbackCm.queuePort at hb
    split_ifs at hb
    all_goals first
      | (rw [densePort_outputAt] at hb; cases hb)
      | exact (hL (Sum.inl.inj (Sum.inl.inj hb)).symm).elim
      | exact (hK (Sum.inl.inj (Sum.inl.inj hb)).symm).elim
      | exact (hF (Sum.inl.inj (Sum.inl.inj hb)).symm).elim
      | cases hb

/-- Helper: `install` leaves any `History` port unchanged through `setSeed`, `sourceLink`,
`fenceLink`, `denseLink`, and `setShiftedBook`. -/
private theorem beforeShift_history_eq
    (armed : Store Base Cell)
    (y₁ : Store NarrowOddOrdinarySupplyCm.Tape Cell)
    (y₂ : Store NarrowOddHistoryCallbackCm.Fence Cell)
    (y₃ : Store NarrowOddHistoryCallbackCm.Dense Cell)
    (p : History) :
    (NarrowOddHistoryCallbackCm.install denseLink
      (NarrowOddHistoryCallbackCm.install fenceLink
        (NarrowOddHistoryCallbackCm.install sourceLink
          (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) y₃)
      (.inl (.inl p)) = armed (.inl p) := by
  have hD : denseLink.fromSlot (.inl (.inl p)) = none :=
    denseLink_fromSlot_none (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
  have hF : fenceLink.fromSlot (.inl (.inl p)) = none :=
    fenceLink_fromSlot_none (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
  have hS : sourceLink.fromSlot (.inl (.inl p)) = none :=
    sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
  have hSeed : (.inl (.inl p) : NarrowOddHistoryCallbackCm.Tape) ≠ chronoContext := by nofun
  simp only [NarrowOddHistoryCallbackCm.install, hD, hF, hS,
    NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]
  rfl

/-- Concrete single-band constructor producing `SingleBandOddCallbackInputs`, exact
`NarrowOddHistoryCallbackCm.fixed true` execution into `HistoryBandRollCm.returned`,
and `NarrowOddCommittedHistoryCm.Added` on `shiftedBook b.grpBook`. -/
theorem buildSingleBandOddCallbackInputs {N : ℕ} (b : SingleBandConcreteInput N) :
    let raw := HistoryOpenedBandCm.state b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
      b.firstKeys b.laterKeys b.provenance b.beforeMiss
    let before := HistoryDemandEmitCm.surveyState raw [] []
    let info := HistoryOpenedBandCm.metadata b.bandJob b.main b.past b.front
    let req := HistoryOpenedBandCm.requests b.bandJob b.main b.past b.front
    let ps := BandDemandTargetMountCm.keys req
    let sourceReqs := b.srcReports.map NarrowSourceTicketBatchCm.Report.shell
    let cs := NarrowOddHistoryEvidenceCm.options sourceReqs b.hs
    let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
    ∃ (inp : SingleBandOddCallbackInputs before) (newPub : List Public) (nextKeys : List Cell)
      (added : NarrowOddCommittedHistoryCm.Added slots (stream []).reverse
        (stream newPub).reverse b.laterKeys nextKeys),
      inp.coins = b.coins ∧
      inp.book = b.grpBook ∧
      (stream newPub).reverse = (stream added.corrected).reverse ∧
      nextKeys = (certificates added.kept).reverse ++ b.laterKeys ∧
      inp.finalStore = HistoryDemandEmitCm.surveyState
        (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
          added.corrected b.firstKeys ((certificates added.kept).reverse ++ b.laterKeys)
          b.provenance (tape (num info.u)) (Emit.stream info.u req 0)
          (b.beforeMiss || NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
        [] [] ∧
      (NarrowOddHistoryCallbackCm.fixed true).Exec before
        (HistoryDemandEmitCm.surveyState
          (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
            added.corrected b.firstKeys ((certificates added.kept).reverse ++ b.laterKeys)
            b.provenance (tape (num info.u)) (Emit.stream info.u req 0)
            (b.beforeMiss || NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
          [] [])
        b.coins inp.work := by
  intro raw before info req ps sourceReqs cs slots
  let w := AnchorBandBody.codeWidth req
  let wNum := NarrowHistoryWidthMountCm.width N
  let latest := HistoryDemandEmitCm.install raw (tape (num info.u)) (Emit.stream info.u req 0)
  let q := BandDemandTargetMountCm.bank (HistoryOpenedBandCm.cascade b.c b.bandJob b.main b.past b.front)
    (CorrectedBandTargetQueueCm.input b.s b.is (BandTargetWindowFramesCm.windows b.bandJob.band ps) [])
    (BandTargetWindowFramesCm.suffix b.bandJob.band) [] []
  let hAfterHist := HistoryBandTargetsCm.withQueue (HistoryDemandEmitCm.surveyState latest [] []) q
  let fullBulk := NarrowBulkJoinInputCm.before wNum b.ordReports sourceReqs []
  let armed := NarrowHistoryDenseSearchCm.armed hAfterHist b.s fullBulk w ps [] b.laterKeys b.beforeMiss
  -- 1. Ordinary supply (`NarrowOddOrdinarySupplyCm.reached`)
  let UOrd := sourceFencesCap wNum sourceReqs b.hSpanFit
  let MOrd := ordReportCap wNum b.ordReports
  obtain ⟨d₁, hSources⟩ := NarrowOddOrdinarySupplyCm.reached wNum b.bOrd MOrd UOrd
    b.OOrd b.WOrd b.SOrd b.BOrd b.ordReports sourceReqs [] b.hSrcTrace b.hSpanFit
    (sourceFencesCap_fits wNum sourceReqs b.hSpanFit)
    (ordReportCap_fits wNum b.ordReports b.hOrdWidth)
    b.hQueryFitOrd b.hEntryFitOrd b.hONonzero
  let x₁ := NarrowOddOrdinarySupplyCm.initial fullBulk []
  let done₁ := NarrowOddOrdinarySupplyCm.stopped
    (NarrowOddOrdinarySupplyCm.nativeState
      (BulkMarkedBatchJoinCm.done wNum b.ordReports (sourceReqs.flatMap BandShellRequestsCm.labels))
      (Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span sourceReqs)) (num wNum)) []) [])
  let y₁ := NarrowOddOrdinarySupplyCm.initial done₁ ((batch id (NarrowOddSourceQueueCm.certs sourceReqs b.hs)).reverse ++ [])
  -- 2. Target fences (`NarrowBandTargetFencesCm.reached`)
  let hIssued := NarrowBandTargetFencesCm.reached w ps
  let x₂ := NarrowBandTargetFencesCm.start w ps
  let y₂ := NarrowBandTargetFencesCm.done w ps
  -- 3. Dense lookup (`NarrowOddTargetDenseSupplyCm.reached`)
  let denseJobs := mkDenseJobs w cs b.hCertKeysFit
  let bDense := denseByteCap cs ps
  let MDense := denseRowCap denseJobs
  have hDenseFrames : NarrowOddSourceQueueCm.certs sourceReqs b.hs = denseJobs.map NarrowOddTargetRowsCm.input := by
    rw [mkDenseJobs_map_input, NarrowOddHistoryEvidenceCm.source_frames]
  have hDemFits := NarrowBandWindowRequestsCm.demand_fits req
  have hDenseCerts : denseJobs.map NarrowOddTargetRowsCm.Job.certificate = cs :=
    mkDenseJobs_map_cert w cs b.hCertKeysFit
  have hEntryDense : ∀ r ∈ NarrowOddTargetRowsCm.rows (denseJobs.map NarrowOddTargetRowsCm.Job.certificate),
      r.1 < 2 ^ w ∧ r.2.length ≤ bDense := by
    rw [hDenseCerts]
    intro r hr
    refine ⟨?_, (denseByteCap_fits cs ps).1 r hr⟩
    obtain ⟨cOpt, hcMem, hcNum⟩ := List.mem_filterMap.mp hr
    cases cOpt with
    | none => simp [NarrowOddTargetRowsCm.numbered] at hcNum
    | some cert =>
      simp only [NarrowOddTargetRowsCm.numbered, Option.map_some, Option.some.injEq] at hcNum
      subst hcNum
      exact b.hCertKeysFit (some cert) hcMem
  have hDenseFit : ∀ t ∈ NarrowOddTargetLookupCm.slots (denseJobs.map NarrowOddTargetRowsCm.Job.certificate) ps,
      width (t.getD .nil) ≤ bDense := by
    rw [hDenseCerts]
    exact (denseByteCap_fits cs ps).2
  obtain ⟨d₃, hDenseRaw⟩ := NarrowOddTargetDenseSupplyCm.reached w bDense MDense denseJobs
    (NarrowOddSourceQueueCm.certs sourceReqs b.hs) ps hDenseFrames
    (denseRowCap_fits w denseJobs (mkDenseJobs_width w cs b.hCertKeysFit))
    hDemFits.2 hDemFits.1 hEntryDense hDenseFit
  have hDense : NarrowOddTargetDenseSupplyCm.block.Exec
      (NarrowOddTargetDenseSupplyCm.initial w ps (NarrowOddSourceQueueCm.certs sourceReqs b.hs))
      (NarrowOddTargetDenseSupplyCm.final w cs ps) d₃ := by
    rwa [hDenseCerts] at hDenseRaw
  let x₃ := NarrowOddTargetDenseSupplyCm.initial w ps (NarrowOddSourceQueueCm.certs sourceReqs b.hs)
  let y₃ := NarrowOddTargetDenseSupplyCm.final w cs ps
  -- 4. Commit queue (`NarrowOddHistoryEvidenceCm.trace` + `singleBand_commit_trace_exec`)
  obtain ⟨newPub, nextKeys, commitWork, hCommitTrace⟩ :=
    NarrowOddHistoryEvidenceCm.trace (shiftedBook b.grpBook) slots [] b.laterKeys b.hSlotsReady
  obtain ⟨hWrites, ⟨added⟩⟩ := singleBand_commit_trace_exec b.grpBook slots b.beforeMiss hCommitTrace
  let x₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook b.grpBook)
    (batch id (NarrowOddHistoryEvidenceCm.readable slots)) (stream []).reverse b.laterKeys b.beforeMiss
  let y₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook b.grpBook) [] (stream newPub).reverse nextKeys
    (b.beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
  -- 5. Wiring checks for `SingleBandOddCallbackInputs`
  let m₀ := Block.fill Extra armed
  let m₁ := NarrowOddHistoryCallbackCm.install sourceLink (NarrowOddHistoryCallbackCm.setSeed m₀) y₁
  let m₂ := NarrowOddHistoryCallbackCm.install fenceLink m₁ y₂
  let m₃ := NarrowOddHistoryCallbackCm.install denseLink m₂ y₃
  let m₃' := setShiftedBook m₃ b.grpBook
  let settled := NarrowOddHistoryCallbackCm.install queueLink m₃' y₄
  have hBlank : m₀ chronoContext = [] := rfl
  have hSourceState : ∀ i, x₁ i = sourceLink.get (NarrowOddHistoryCallbackCm.setSeed m₀) i := by
    intro i
    cases i with
    | inl p =>
      have hne : NarrowOddHistoryCallbackCm.sourcePort (.inl p) ≠ chronoContext := by nofun
      change fullBulk p = (if NarrowOddHistoryCallbackCm.sourcePort (.inl p) = chronoContext
        then [.bit true] else armed (NarrowHistoryBulkInputCm.bulkAt p))
      rw [ite_eq_right hne]
      rfl
    | inr p =>
      simp only [Link.get, sourceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.sourcePort, NarrowOddHistoryCallbackCm.setSeed,
        chronoContext, m₀, Block.fill]
      rcases p with (p | (p | (p | u)))
      · rcases p with (p | p)
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial,
            NarrowOddOrdinarySupplyCm.bank, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
            BulkMatchedSelectCm.bank, Merge.setup, Merge.bank]
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial,
            NarrowOddOrdinarySupplyCm.bank, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
            BulkMatchedSelectCm.bank, Merge.setup]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial,
          NarrowOddOrdinarySupplyCm.bank, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
          Walk.place, Walk.bank, TreeIO.tape, TreeIO.word, BitTape.bits]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial,
          NarrowOddOrdinarySupplyCm.bank, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
          Walk.bank]
      · cases u; simp [x₁, NarrowOddOrdinarySupplyCm.initial,
          NarrowOddOrdinarySupplyCm.bank, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank]
  have hOldReqM₁ : m₁ NarrowOddHistoryCallbackCm.oldRequests = Lookup.requests w ps.zipIdx := by
    have hS : sourceLink.fromSlot NarrowOddHistoryCallbackCm.oldRequests = none :=
      sourceLink_fromSlot_none
        (fun q h => by
          have h1 := Sum.inl.inj h
          simp [NarrowHistoryBulkInputCm.bulkAt, NarrowBandWindowRequestMountCm.queryAt,
            NarrowBandPairSupplyReadyCm.queryAt] at h1)
        (fun _ => by nofun)
    have hSeed : NarrowOddHistoryCallbackCm.oldRequests ≠ chronoContext := by nofun
    simp only [m₁, NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]
    rfl
  have hFencesState : ∀ i, x₂ i = fenceLink.get m₁ i := by
    intro i
    cases i with
    | requests => exact hOldReqM₁.symm
    | source =>
      have hS : sourceLink.fromSlot (.inr (.inr (.inr (.inr (.inl .source))))) = none :=
        sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get, fenceLink,
        ExpandedRadixRecoveryCm.injection, NarrowOddHistoryCallbackCm.fencePort, m₁,
        NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed,
        chronoContext, m₀, Block.fill]
    | scratch =>
      have hS : sourceLink.fromSlot (.inr (.inr (.inr (.inr (.inl .scratch))))) = none :=
        sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get, fenceLink,
        ExpandedRadixRecoveryCm.injection, NarrowOddHistoryCallbackCm.fencePort, m₁,
        NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed,
        chronoContext, m₀, Block.fill]
    | reversed =>
      have hS : sourceLink.fromSlot (.inr (.inr (.inr (.inr (.inl .reversed))))) = none :=
        sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get, fenceLink,
        ExpandedRadixRecoveryCm.injection, NarrowOddHistoryCallbackCm.fencePort, m₁,
        NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed,
        chronoContext, m₀, Block.fill]
    | output =>
      have hS : sourceLink.fromSlot (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt) = none :=
        sourceLink_fromSlot_none (fun _ => by rw [densePort_fenceAt]; nofun) (fun _ => by rw [densePort_fenceAt]; nofun)
      change [] = m₁ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
      dsimp only [m₁]
      rw [NarrowOddHistoryCallbackCm.install, hS]
      simp only [NarrowOddHistoryCallbackCm.setSeed, densePort_fenceAt, chronoContext, m₀, Block.fill]
      rw [ite_eq_right (by nofun)]
  have hDenseState : ∀ i, x₃ i = denseLink.get m₂ i := by
    intro i
    by_cases hJ : i = NarrowOddTargetDenseSupplyCm.journalAt
    · subst hJ
      have hF : fenceLink.fromSlot NarrowOddHistoryCallbackCm.sourceLog = none :=
        fenceLink_fromSlot_none (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
      have hS := sourceLink.forward NarrowOddOrdinarySupplyCm.certificateAt
        NarrowOddHistoryCallbackCm.sourceLog rfl
      change (batch id (NarrowOddSourceQueueCm.certs sourceReqs b.hs)).reverse =
        m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.journalAt)
      simp only [NarrowOddHistoryCallbackCm.densePort, ite_true, m₂, NarrowOddHistoryCallbackCm.install,
        hF, m₁, hS, y₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
        NarrowOddOrdinarySupplyCm.certificateAt, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
        NarrowOddSourceLapCm.journalAt, Sum.elim_inr, List.append_nil]
    · by_cases hR : i = NarrowOddTargetDenseSupplyCm.requestAt
      · subst hR
        have hF := fenceLink.forward .requests NarrowOddHistoryCallbackCm.oldRequests rfl
        have hne1 : NarrowOddTargetDenseSupplyCm.requestAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
        change Lookup.requests w ps.zipIdx =
          m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.requestAt)
        simp only [NarrowOddHistoryCallbackCm.densePort, hne1, ite_false, ite_true, m₂,
          NarrowOddHistoryCallbackCm.install, hF, y₂, NarrowBandTargetFencesCm.done,
          NarrowBandTargetFencesCm.bank]
      · by_cases hW : i = NarrowOddTargetDenseSupplyCm.widthAt
        · subst hW
          have hF : fenceLink.fromSlot NarrowOddHistoryCallbackCm.oldWidth = none :=
            fenceLink_fromSlot_none
              (by simp [NarrowOddHistoryCallbackCm.oldWidth, NarrowOddHistoryCallbackCm.oldRequests,
                NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
                NarrowBandWindowRequestMountCm.queryAt, NarrowBandPairSupplyReadyCm.queryAt])
              (by rw [densePort_fenceAt]; nofun)
              (fun _ => by nofun)
          have hS : sourceLink.fromSlot NarrowOddHistoryCallbackCm.oldWidth = none :=
            sourceLink_fromSlot_none
              (fun q h => by
                have h1 := Sum.inl.inj h
                simp [NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
                  NarrowHistoryBulkInputCm.bulkAt] at h1)
              (fun _ => by nofun)
          have hSeed : NarrowOddHistoryCallbackCm.oldWidth ≠ chronoContext := by nofun
          have hne1 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
          have hne2 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.requestAt := by nofun
          change tape (num w) =
            m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.widthAt)
          simp only [NarrowOddHistoryCallbackCm.densePort, hne1, hne2, ite_false, ite_true,
            m₂, NarrowOddHistoryCallbackCm.install, hF, m₁, hS,
            NarrowOddHistoryCallbackCm.setSeed, hSeed]
          rfl
        · by_cases hFe : i = NarrowOddTargetDenseSupplyCm.fenceAt
          · subst hFe
            have hF := fenceLink.forward .output
              (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt) rfl
            change NarrowBandTargetDenseMountCm.targetFences w ps =
              m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
            simp only [m₂, NarrowOddHistoryCallbackCm.install, hF, y₂,
              NarrowBandTargetFencesCm.done, NarrowBandTargetFencesCm.bank]
          · have hPort : NarrowOddHistoryCallbackCm.densePort i = .inr (.inr (.inl i)) := by
              simp [NarrowOddHistoryCallbackCm.densePort, hJ, hR, hW]
            have hF : fenceLink.fromSlot (.inr (.inr (.inl i))) = none :=
              fenceLink_fromSlot_none (by nofun)
                (by
                  intro h
                  rw [densePort_fenceAt] at h
                  exact hFe (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
                (fun _ => by nofun)
            have hS : sourceLink.fromSlot (.inr (.inr (.inl i))) = none :=
              sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
            have hSeed : (.inr (.inr (.inl i)) : NarrowOddHistoryCallbackCm.Tape) ≠ chronoContext := by nofun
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
  have hBookRead : m₃ (.inl (.inl (historySetup CompactSourcePlanCm.bookPort))) = tape b.grpBook := by
    dsimp only [m₃, m₂, m₁, m₀]
    rw [beforeShift_history_eq]
    exact b.hBookPort
  have hShiftBlank : ∀ i : Pair.Port, m₃ (shiftPort i) = [] := by
    intro i
    have hD : denseLink.fromSlot (shiftPort i) = none :=
      denseLink_fromSlot_none (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
    have hF : fenceLink.fromSlot (shiftPort i) = none :=
      fenceLink_fromSlot_none (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
    have hS : sourceLink.fromSlot (shiftPort i) = none :=
      sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
    have hSeed : shiftPort i ≠ chronoContext := by nofun
    dsimp only [m₃, m₂, m₁]
    rw [NarrowOddHistoryCallbackCm.install, hD, NarrowOddHistoryCallbackCm.install, hF,
      NarrowOddHistoryCallbackCm.install, hS]
    simp only [NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]
    rfl
  have hQueueState : ∀ i, x₄ i = queueLink.get m₃' i := by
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
      have hD := denseLink.forward NarrowOddTargetDenseSupplyCm.outputAt
        (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt) rfl
      change batch id (NarrowOddHistoryEvidenceCm.readable slots) =
        m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.inputPort)
      simp only [NarrowOddHistoryCallbackCm.queuePort, ite_true, m₃', setShiftedBook, hShiftNone,
        m₃, NarrowOddHistoryCallbackCm.install, hD]
      exact (NarrowOddHistoryEvidenceCm.target_frames w cs ps).symm
    · by_cases hBk : i = NarrowOddTargetCommitQueueCm.bookPort
      · subst hBk
        have hne : NarrowOddTargetCommitQueueCm.bookPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
        change tape (shiftedBook b.grpBook) =
          m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.bookPort)
        simp only [NarrowOddHistoryCallbackCm.queuePort, hne, ite_false, ite_true]
        exact (NarrowOddHistoryCallbackCm.setShiftedBook_bookScratch m₃ b.grpBook).symm
      · by_cases hLg : i = NarrowOddTargetCommitQueueCm.ledgerPort
        · subst hLg
          have hne1 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
          have hne2 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
          change (stream []).reverse =
            m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.ledgerPort)
          simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, ite_false, ite_true,
            m₃', NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
          rfl
        · by_cases hKy : i = NarrowOddTargetCommitQueueCm.keyPort
          · subst hKy
            have hne1 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
            have hne2 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
            have hne3 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
            change b.laterKeys =
              m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.keyPort)
            simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, ite_false, ite_true,
              m₃', NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
            change b.laterKeys = hAfterHist historyKeys
            simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
              HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
              HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
              raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank, historyKeys,
              PrivateSeededPairedBandsCm.laterKeyPort]
          · by_cases hFl : i = NarrowOddTargetCommitQueueCm.failurePort
            · subst hFl
              have hne1 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
              have hne2 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
              have hne3 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
              have hne4 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.keyPort := by nofun
              change latch b.beforeMiss =
                m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.failurePort)
              simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, hne4, ite_false, ite_true,
                m₃', NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
              change latch b.beforeMiss = hAfterHist historyFailure
              simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
                HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
                HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
                raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank, historyFailure,
                PrivateSeededPairedBandsCm.failurePort]
            · have hQPort : NarrowOddHistoryCallbackCm.queuePort i = .inr (.inr (.inr (.inl i))) := by
                simp [NarrowOddHistoryCallbackCm.queuePort, hIn, hBk, hLg, hKy, hFl]
              have hShiftNone : NarrowOddHistoryCallbackCm.shiftLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none := by
                cases h : NarrowOddHistoryCallbackCm.shiftLink.fromSlot _ with
                | none => rfl
                | some j =>
                  have hb := Option.some.inj (NarrowOddHistoryCallbackCm.shiftLink.backward _ j h)
                  cases hb
              have hD : denseLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none :=
                denseLink_fromSlot_none (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
              have hF : fenceLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none :=
                fenceLink_fromSlot_none (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
              have hS : sourceLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none :=
                sourceLink_fromSlot_none (fun _ => by nofun) (fun _ => by nofun)
              have hSeed : (.inr (.inr (.inr (.inl i))) : NarrowOddHistoryCallbackCm.Tape) ≠ chronoContext := by nofun
              change x₄ i = m₃' (NarrowOddHistoryCallbackCm.queuePort i)
              rw [hQPort]
              simp only [m₃', setShiftedBook, hShiftNone, m₃, m₂, m₁, NarrowOddHistoryCallbackCm.install,
                hD, hF, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false, m₀, Block.fill]
              rcases i with ((i | i) | (i | u))
              · cases i <;> rfl
              · cases i <;> first | rfl | exact (hBk rfl).elim | exact (hKy rfl).elim
              · cases i <;> first | rfl | exact (hIn rfl).elim
              · cases u; exact (hFl rfl).elim
  let inp : SingleBandOddCallbackInputs before := {
    armed := armed
    book := b.grpBook
    coins := b.coins
    prefixWork := b.prefixWork
    prepared := b.hPrefixExec
    x₁ := x₁
    y₁ := y₁
    d₁ := d₁
    x₂ := x₂
    y₂ := y₂
    d₂ := NarrowBandTargetFencesCm.price w ps
    x₃ := x₃
    y₃ := y₃
    d₃ := d₃
    x₄ := x₄
    y₄ := y₄
    d₄ := commitWork + 1
    blank := hBlank
    bookRead := hBookRead
    shiftBlank := hShiftBlank
    sources := hSources
    issued := hIssued
    dense := hDense
    writes := hWrites
    sourceState := hSourceState
    fencesState := hFencesState
    denseState := hDenseState
    queueState := hQueueState
    cap := extraSpaceCap settled
    space := extraSpaceCap_le settled
  }
  have hExec := singleBand_callback_exec inp
  have hArchEq : (stream newPub).reverse = (stream added.corrected).reverse := by
    simpa [stream, batch] using added.archiveTape
  have hKeyEq : nextKeys = (certificates added.kept).reverse ++ b.laterKeys := added.keyTape
  have hFinalEq : inp.finalStore = HistoryDemandEmitCm.surveyState
      (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
        added.corrected b.firstKeys ((certificates added.kept).reverse ++ b.laterKeys)
        b.provenance (tape (num info.u)) (Emit.stream info.u req 0)
        (b.beforeMiss || NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
      [] [] := by
    funext p
    unfold SingleBandOddCallbackInputs.finalStore NarrowHistoryDenseCleanCm.result
    by_cases hWin : p = historyWindows
    · subst hWin; simp only [true_or, ite_true]; rfl
    · by_cases hLiv : p = historyLive
      · subst hLiv; simp only [or_true, ite_true]; rfl
      · simp only [hWin, hLiv, or_self, ite_false]
        by_cases hLg : p = historyLedger
        · subst hLg
          have h1 := hExec.2.1
          change inp.settled (.inl (.inl historyLedger)) = _
          rw [h1]
          exact hArchEq
        · by_cases hKy : p = historyKeys
          · subst hKy
            have h1 := hExec.2.2.1
            change inp.settled (.inl (.inl historyKeys)) = _
            rw [h1]
            exact hKeyEq
          · by_cases hFl : p = historyFailure
            · subst hFl
              have h1 := hExec.2.2.2
              change inp.settled (.inl (.inl historyFailure)) = _
              rw [h1]
              change latch (b.beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots))) = _
              simp only [Bool.true_and]
              rfl
            · have hQNone := queueLink_fromSlot_none_history hLg hKy hFl
              change (NarrowOddHistoryCallbackCm.install queueLink m₃' y₄) (.inl (.inl p)) = _
              rw [NarrowOddHistoryCallbackCm.install, hQNone]
              dsimp only [m₃']
              rw [NarrowOddHistoryCallbackCm.setShiftedBook_base]
              dsimp only [m₃, m₂, m₁, m₀]
              rw [beforeShift_history_eq]
              have hInstallEq : ∀ (x : HistoryDemandLiveInputCm.Live),
                  x ≠ HistoryDemandEmitCm.widthWire → x ≠ HistoryDemandEmitCm.demandWire →
                  latest x = raw x := fun x h1 h2 => by
                simp only [latest, HistoryDemandEmitCm.install, h1, h2, ite_false]
              change hAfterHist p = _
              rcases p with (((pS | pRt) | pEx) | (pSurv | pUnit))
              · change latest (.inl (.inl pS)) = _
                rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                rfl
              · rcases pRt with ((pCore | (pDem | pUnit2)) | pRest)
                · change latest (.inl (.inr (.inl (.inl pCore)))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  rfl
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
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  rfl
                · change latest (.inl (.inr (.inr pRest))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  cases pRest <;> rfl
              · cases pEx with
                | spare =>
                  change latest (.inr .spare) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  rfl
                | firstKeys =>
                  change latest (.inr .firstKeys) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  rfl
                | laterKeys => exact (hKy rfl).elim
                | failure => exact (hFl rfl).elim
              · cases pSurv <;> rfl
              · cases pUnit; rfl
  refine ⟨inp, newPub, nextKeys, added, rfl, rfl, hArchEq, hKeyEq, hFinalEq, ?_⟩
  rw [← hFinalEq]
  exact hExec.1

/-- Complete single-band execution + `CofinalOddLiveRationalOrderCm.Band` theorem when every
target in `keys req` hits (`∀ p ∈ ps, ∃ c, first p cs = some c`) and all rational factors are
contracted below `bandJob.lower`. -/
theorem singleBand_exec_and_band {N : ℕ} (b : SingleBandConcreteInput N)
    (hAllHit :
      let req := HistoryOpenedBandCm.requests b.bandJob b.main b.past b.front
      let ps := BandDemandTargetMountCm.keys req
      let cs := NarrowOddHistoryEvidenceCm.options (b.srcReports.map NarrowSourceTicketBatchCm.Report.shell) b.hs
      ∀ p ∈ ps, ∃ c, NarrowOddTargetLookupCm.first p cs = some c)
    (hContracted :
      let sourceReqs := b.srcReports.map NarrowSourceTicketBatchCm.Report.shell
      let cs := NarrowOddHistoryEvidenceCm.options sourceReqs b.hs
      ∀ c, some c ∈ cs →
        ∀ s ∈ sourceReqs, ∀ hits ∈ b.hs,
          c = NarrowOddCertificateCommitCm.certificate s.archive (NarrowOddLiveCommitCm.chosen s hits) →
          (∀ pe ∈ s.archive.rational.factors, pe.1 ≤ b.bandJob.lower) ∧
          (∀ a ∈ NarrowOddLiveCommitCm.chosen s hits, ∀ pe ∈ a.rational.factors, pe.1 ≤ b.bandJob.lower)) :
    let raw := HistoryOpenedBandCm.state b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
      b.firstKeys b.laterKeys b.provenance b.beforeMiss
    let before := HistoryDemandEmitCm.surveyState raw [] []
    let info := HistoryOpenedBandCm.metadata b.bandJob b.main b.past b.front
    let req := HistoryOpenedBandCm.requests b.bandJob b.main b.past b.front
    let ps := BandDemandTargetMountCm.keys req
    let cs := NarrowOddHistoryEvidenceCm.options (b.srcReports.map NarrowSourceTicketBatchCm.Report.shell) b.hs
    let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
    ∃ (inp : SingleBandOddCallbackInputs before) (newPub : List Public) (nextKeys : List Cell)
      (added : NarrowOddCommittedHistoryCm.Added slots (stream []).reverse
        (stream newPub).reverse b.laterKeys nextKeys),
      inp.coins = b.coins ∧
      inp.book = b.grpBook ∧
      NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) = false ∧
      CofinalOddLiveRationalOrderCm.Band b.main b.bandJob (b.past ++ b.front) added.corrected added.kept ∧
      (NarrowOddHistoryCallbackCm.fixed true).Exec before
        (HistoryDemandEmitCm.surveyState
          (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
            added.corrected b.firstKeys ((certificates added.kept).reverse ++ b.laterKeys)
            b.provenance (tape (num info.u)) (Emit.stream info.u req 0) b.beforeMiss)
          [] [])
        b.coins inp.work := by
  intro raw before info req ps cs slots
  obtain ⟨inp, newPub, nextKeys, added, hCoins, hBook, _, _, _, hExec⟩ :=
    buildSingleBandOddCallbackInputs b
  have hNoMiss : NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) = false := by
    apply Wave3GConcreteGoldenOddNarrowReachCm.commitQueue_missed_false_of_all_some
    intro sl hsl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsl
    obtain ⟨c, hc⟩ := hAllHit p hp
    rw [hc]; rfl
  have hBand : CofinalOddLiveRationalOrderCm.Band b.main b.bandJob (b.past ++ b.front)
      added.corrected added.kept := by
    apply CofinalOddLiveRationalOrderCm.from_dense b.main b.bandJob (b.past ++ b.front) added hAllHit
    intro m hm a ha pe hpe
    have hMemCert : m.certificate ∈ slots.filterMap id := by
      rw [← added.dense]
      exact List.mem_map_of_mem hm
    obtain ⟨opt, hOptMem, hOptId⟩ := List.mem_filterMap.mp hMemCert
    have hSome : opt = some m.certificate := by cases opt <;> simp at hOptId ⊢; exact hOptId
    subst hSome
    obtain ⟨p, _, hpEq⟩ := List.mem_map.mp hOptMem
    have hInCs : some m.certificate ∈ cs := by
      have hInF := List.mem_of_find?_eq_some hpEq
      obtain ⟨o2, ho2, ho2id⟩ := List.mem_filterMap.mp hInF
      cases o2 with
      | none => simp at ho2id
      | some c2 => simp at ho2id; subst ho2id; exact ho2
    obtain ⟨sReq, hsReq, hits, hHits, _, hCertEq⟩ :=
      NarrowOddHistoryEvidenceCm.exact_archive _ _ m.certificate hInCs
    have hContr := hContracted m.certificate hInCs sReq hsReq hits hHits hCertEq
    -- Notice `m.certificate = (m.source.parent, m.archives.tree)` determines `m.source` and `m.bulk`
    -- via `NarrowOddCertificateCommitCm.certificate` injectivity:
    have hArchTreeEq : BitYPrivate.listTree Archive.tree m.archives =
        BitYPrivate.listTree Archive.tree (sReq.archive :: NarrowOddLiveCommitCm.chosen sReq hits) := by
      have h1 := congrArg Prod.snd hCertEq
      exact h1
    have hListEq : ∀ (xs ys : List Archive),
        BitYPrivate.listTree Archive.tree xs = BitYPrivate.listTree Archive.tree ys →
        xs.map Archive.tree = ys.map Archive.tree := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
      | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ys =>
          have ⟨hxy, htl⟩ := T.pair.inj h
          exact congrArg₂ List.cons hxy (ih ys htl)
    have hTrees := hListEq m.archives (sReq.archive :: NarrowOddLiveCommitCm.chosen sReq hits) hArchTreeEq
    have hTreeMem : a.tree ∈ (sReq.archive :: NarrowOddLiveCommitCm.chosen sReq hits).map Archive.tree := by
      rw [← hTrees]
      exact List.mem_map_of_mem ha
    obtain ⟨a', ha', hTreeEq⟩ := List.mem_map.mp hTreeMem
    have hFacEq : a.rational.factors = a'.rational.factors := by
      have h1 := congrArg (fun t : T => t.right.left) hTreeEq.symm
      have hInj : Function.Injective BitYPrivate.factorsTree := by
        intro u
        induction u with
        | nil => intro v hv; cases v with | nil => rfl | cons _ _ => cases hv
        | cons e u ih =>
          intro v hv
          cases v with
          | nil => cases hv
          | cons f v =>
            obtain ⟨hHead, hTail⟩ := T.pair.inj hv
            obtain ⟨hP, hE⟩ := T.pair.inj hHead
            exact congrArg₂ List.cons (Prod.ext (BitYLocal.num_inj hP) (BitYLocal.num_inj hE)) (ih hTail)
      exact hInj h1
    rw [hFacEq] at hpe
    rcases List.mem_cons.mp ha' with rfl | hInChosen
    · exact hContr.1 pe hpe
    · exact hContr.2 a' hInChosen pe hpe
  rw [hNoMiss, Bool.or_false] at hExec
  exact ⟨inp, newPub, nextKeys, added, hCoins, hBook, hNoMiss, hBand, hExec⟩

/-- Room-level single-band callback work rate at `2 * B column + margin / 2` combining
`singleBand_callback_work_rate` (including `shiftBookFee`) with `oddNarrow_scheduled_band_rate`. -/
theorem singleBand_scheduled_work_rate {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ) {u W : ℝ} {η : ℚ} (entry : T)
    {before : ∀ N, X N → Store NarrowHistoryDensePortsCm.History Cell}
    (inp : ∀ N (x : X N), SingleBandOddCallbackInputs (before N x))
    {q V tasks bulkV sourceRoom bulkRoom sourceCountRoom bulkCountRoom control : Cost X}
    (colEq : value column.base = room.common)
    (marginPos : 0 < (margin : ℝ))
    (window : 2 * W - u ≤ (B column : ℝ) + (margin : ℝ) / 8)
    (etaPos : 0 < (η : ℝ))
    (pool : (η : ℝ) ≤ Coppersmith.eta_copp)
    (requests : Rate (B column : ℝ) tasks)
    (box : Rate W V)
    (bulkBox : Rate (B column : ℝ) bulkV)
    (prime : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Real.exp ((u - δ) * IntegerInputScales.H N) ≤ (q N x : ℝ))
    (sourceWidth : Rate 0 sourceRoom)
    (bulkWidth : Rate 0 bulkRoom)
    (sourceCounters : Rate 0 sourceCountRoom)
    (bulkCounters : Rate 0 bulkCountRoom)
    (other : Rate (2 * (B column : ℝ) + (margin : ℝ) / 4) control)
    (paidPrefix : ∀ᶠ N : ℕ in atTop, ∀ x, (inp N x).prefixWork ≤
      NarrowStrictWorkJoinCm.sourceRaw N (tasks N x) (V N x) (q N x)
        (NarrowRationalCallbackFareCm.fare entry false N (sourceRoom N x) (sourceCountRoom N x)) +
      2 * NarrowStrictWorkJoinCm.sharedRaw N (bulkV N x) 2
        (NarrowRationalCallbackFareCm.fare entry true N (bulkRoom N x) (bulkCountRoom N x)) +
      NarrowStrictWorkJoinCm.retainedSource η N (tasks N x)
        (NarrowPaidGroupRateCm.algebraicFare entry N (sourceRoom N x)) +
      2 * NarrowStrictWorkJoinCm.retainedBulk η N
        (NarrowPaidGroupRateCm.algebraicFare entry N (bulkRoom N x)) + control N x)
    (hD1 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).d₁))
    (hD2 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).d₂))
    (hD3 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).d₃))
    (hBookW : Rate 0 (fun N x => width (inp N x).book))
    (hD4 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).d₄))
    (hClean : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => NarrowHistoryDenseCleanCm.price (fun i => (inp N x).settled (.inl i))))
    (hCap : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).cap)) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (inp N x).work) := by
  have hPref := oddNarrow_scheduled_band_rate room column margin entry colEq marginPos window
    etaPos pool requests box bulkBox prime sourceWidth bulkWidth sourceCounters bulkCounters
    other paidPrefix
  exact singleBand_callback_work_rate
    (fun N x => (inp N x).prefixWork) (fun N x => (inp N x).d₁)
    (fun N x => (inp N x).d₂) (fun N x => (inp N x).d₃)
    (fun N x => (inp N x).d₄)
    (fun N x => NarrowHistoryDenseCleanCm.price (fun i => (inp N x).settled (.inl i)))
    (fun N x => (inp N x).cap) (fun N x => (inp N x).book)
    hPref hD1 hD2 hD3 hBookW hD4 hClean hCap

/-! ### Section 4. Post-`CofinalWideFirstHistoryCm.install` Driver Store Wiring (`mInst`) -/

/-- `historyPort p` is never equal to `finishPort (.inr (directPort i))`. -/
theorem historyPort_ne_finishPort_directPort (p : CofinalOddNarrowRunCm.History)
    (i : NarrowWideDirectRecoveryCm.Direct) :
    historyPort p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) := by
  intro h
  have h1 := CofinalWinningDriverCm.finish.forward (.inl p) _ (congrArg some h)
  have h2 := CofinalWinningDriverCm.finish.forward (.inr (NarrowWideDirectRecoveryCm.directPort i)) _ rfl
  cases Option.some.inj (h1.symm.trans h2)

/-- `narrowPort q` is never equal to `finishPort (.inr (directPort i))`. -/
theorem narrowPort_ne_finishPort_directPort (q : CofinalOddNarrowRunCm.Narrow)
    (i : NarrowWideDirectRecoveryCm.Direct) :
    narrowPort q ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) := by
  intro h
  have h1 := CofinalWinningDriverCm.finish.forward (.inr (CofinalNarrowWideStageCm.narrowAt q)) _ (congrArg some h)
  have h2 := CofinalWinningDriverCm.finish.forward (.inr (NarrowWideDirectRecoveryCm.directPort i)) _ rfl
  have hEq := Sum.inr.inj (Option.some.inj (h1.symm.trans h2))
  cases i with
  | inl p => cases hEq
  | inr p => cases hEq

/-- `CofinalWideFirstHistoryCm.ledger` is definitionally `historyPort (.inl (.inl HistoryDemandLiveInputCm.mainLedger))`. -/
theorem wideFirstLedger_eq_historyPort_mainLedger :
    CofinalWideFirstHistoryCm.ledger = historyPort (.inl (.inl HistoryDemandLiveInputCm.mainLedger)) := by
  rw [historyPort_inl_eq_historyAt]
  rfl

/-- `CofinalWideFirstHistoryCm.ledger` is never equal to `narrowPort q`. -/
theorem wideFirstLedger_ne_narrowPort (q : CofinalOddNarrowRunCm.Narrow) :
    CofinalWideFirstHistoryCm.ledger ≠ narrowPort q := by
  rw [wideFirstLedger_eq_historyPort_mainLedger]
  intro h
  have h1 := CofinalWinningDriverCm.finish.forward
    (.inl (.inl (.inl HistoryDemandLiveInputCm.mainLedger))) _ (congrArg some h)
  have h2 := CofinalWinningDriverCm.finish.forward (.inr (CofinalNarrowWideStageCm.narrowAt q)) _ rfl
  cases Option.some.inj (h1.symm.trans h2)

/-- `historyPort (.inr ())` (the first-pass failure latch save slot) is disjoint from
`CofinalWideFirstHistoryCm.ledger`. -/
theorem historyPort_inr_ne_wideFirstLedger :
    historyPort (.inr ()) ≠ CofinalWideFirstHistoryCm.ledger := by
  rw [wideFirstLedger_eq_historyPort_mainLedger]
  intro h
  have h1 := CofinalWinningDriverCm.finish.forward (.inl (.inr ())) _ (congrArg some h)
  have h2 := CofinalWinningDriverCm.finish.forward
    (.inl (.inl (.inl HistoryDemandLiveInputCm.mainLedger))) _ rfl
  cases Option.some.inj (h1.symm.trans h2)

/-- Complete Stage-3 post-`CofinalWideFirstHistoryCm.install` wiring theorem:
given `mPrep` carrying `historyFirst` on `historyPort (.inl _)` and blank `historyPort (.inr ())`
+ blank `narrowPort (target i)`, any post-Wide store `mWide` agreeing with `mPrep` away from
`finishPort (.inr (directPort _))`, and `mInst := write mWide ledger (wideHist.reverse ++ mWide ledger)`:
1. `seedInst` holds the exact extended `(main ++ wide.map Receipt.record)` reverse receipt stream,
2. `hStartOn` holds for `TwoPassOddNarrowData` on `mInst`,
3. `hOutBlank` holds for `TwoPassOddNarrowData` on `mInst` for ANY `last` and `firstBad`! -/
theorem mInst_startOn_and_outBlank
    {N : ℕ} (firstLo firstHi : ℕ)
    (main : List (Record N)) (wide : List (WideNarrowReceiptCm.Receipt N))
    (sSetup : Store FreshSetupEntryCm.Tape Cell)
    (firstJob : Job) (restJobs : List Job)
    (mPrep mWide : Store Tape Cell)
    (hPrepHist : ∀ p, mPrep (historyPort (.inl p)) =
      HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state
          (initialSeedFirst (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
          (fun _ => []) sSetup [] firstJob restJobs [] [] [] [] [] false) [] [] p)
    (hPrepLatchBlank : mPrep (historyPort (.inr ())) = [])
    (hPrepNarrowBlank : ∀ i : NarrowHistoryResultTransferCm.Item, mPrep (narrowPort (target i)) = [])
    (hWideAway : ∀ p, (∀ i, p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) →
      mPrep p = mWide p) :
    let mInst := CofinalWideUniformDemandAppendCm.write mWide CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output firstLo firstHi wide).reverse ++ mWide CofinalWideFirstHistoryCm.ledger)
    let seedInst := initialSeedFirst
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi)
        (main ++ wide.map WideNarrowReceiptCm.Receipt.record)).reverse
    seedInst CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi)
        (main ++ wide.map WideNarrowReceiptCm.Receipt.record)).reverse ∧
    (∀ p, NarrowFirstResultHandoffCm.bank
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seedInst (fun _ => []) sSetup [] firstJob restJobs [] [] [] [] [] false) [] [])
      [] p = mInst (historyPort p)) ∧
    (∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      resident (afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad))) (target i) = []) := by
  intro mInst seedInst
  have hWideHist : ∀ p, mWide (historyPort p) = mPrep (historyPort p) := fun p =>
    (hWideAway (historyPort p) (historyPort_ne_finishPort_directPort p)).symm
  have hWideLedger : mWide CofinalWideFirstHistoryCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse := by
    rw [wideFirstLedger_eq_historyPort_mainLedger, hWideHist, hPrepHist]
    rfl
  have hCombinedLedger :
      (WideNarrowHistoryCm.output firstLo firstHi wide).reverse ++ mWide CofinalWideFirstHistoryCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi)
        (main ++ wide.map WideNarrowReceiptCm.Receipt.record)).reverse := by
    rw [hWideLedger]
    simpa [HistoryDemandLiveInputCm.bank] using
      CofinalWideFirstHistoryCm.survey_receipt firstLo firstHi main wide
  refine ⟨by simp [seedInst, initialSeedFirst], ?_, ?_⟩
  · intro p
    cases p with
    | inr u =>
      cases u
      change [] = mInst (historyPort (.inr ()))
      simp only [mInst, CofinalWideUniformDemandAppendCm.write, historyPort_inr_ne_wideFirstLedger, ite_false]
      rw [hWideHist, hPrepLatchBlank]
    | inl q =>
      by_cases hML : q = .inl HistoryDemandLiveInputCm.mainLedger
      · subst hML
        rw [← wideFirstLedger_eq_historyPort_mainLedger]
        simp only [mInst, CofinalWideUniformDemandAppendCm.write, ite_true, hCombinedLedger]
        simp [NarrowFirstResultHandoffCm.bank, HistoryDemandEmitCm.surveyState,
          HistoryDemandLiveInputCm.bank, HistoryOpenedBandCm.state,
          PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank,
          HistoryDemandLiveInputCm.mainLedger, seedInst, initialSeedFirst]
      · have hNeL : historyPort (.inl q) ≠ CofinalWideFirstHistoryCm.ledger := by
          rw [wideFirstLedger_eq_historyPort_mainLedger]
          intro h
          have h1 := CofinalWinningDriverCm.finish.forward (.inl (.inl q)) _ (congrArg some h)
          have h2 := CofinalWinningDriverCm.finish.forward
            (.inl (.inl (.inl HistoryDemandLiveInputCm.mainLedger))) _ rfl
          exact hML (Sum.inl.inj (Sum.inl.inj (Option.some.inj (h1.symm.trans h2))))
        simp only [mInst, CofinalWideUniformDemandAppendCm.write, hNeL, ite_false]
        rw [hWideHist, hPrepHist]
        rcases q with (((pSeed | pRt) | pEx) | (pSurv | pUnit))
        · by_cases hL : pSeed = CappedPrivateFirstBandCm.ledger
          · subst hL; exact (hML rfl).elim
          · simp [NarrowFirstResultHandoffCm.bank, HistoryDemandEmitCm.surveyState,
              HistoryDemandLiveInputCm.bank, HistoryOpenedBandCm.state,
              PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank,
              seedInst, initialSeedFirst, hL]
        · rfl
        · cases pEx <;> rfl
        · rfl
        · rfl
  · intro last firstBad i
    change afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad)) (narrowPort (target i)) = []
    have hFromNone : CofinalOddNarrowRunCm.history.fromSlot (narrowPort (target i)) = none := by
      cases h : CofinalOddNarrowRunCm.history.fromSlot (narrowPort (target i)) with
      | none => rfl
      | some q =>
        have hb := Option.some.inj (CofinalOddNarrowRunCm.history.backward _ q h)
        have h1 := CofinalWinningDriverCm.finish.forward (.inl q) _ (congrArg some hb)
        have h2 := CofinalWinningDriverCm.finish.forward
          (.inr (CofinalNarrowWideStageCm.narrowAt (target i))) _ rfl
        cases Option.some.inj (h1.symm.trans h2)
    simp only [afterHistory, CofinalOddNarrowRunCm.update, hFromNone,
      mInst, CofinalWideUniformDemandAppendCm.write, (wideFirstLedger_ne_narrowPort (target i)).symm, ite_false]
    rw [← hWideAway (narrowPort (target i)) (narrowPort_ne_finishPort_directPort (target i))]
    exact hPrepNarrowBlank i

/-! ### Section 5. Multi-Band `TwoPassOddNarrowData` Fold, `NarrowMultiCertFields` Discharge,
and Combined Multi-Band Work Rate -/

/-- One step of the later-band Odd-Narrow fold (corresponding to a single `j ∈ restJobs`). -/
structure LaterBandStep (N : ℕ) (main : List (Record N))
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (firstKeys : List Cell)
    (j : Job) (js : List Job)
    (past front : List Public) (keys provenance : List Cell) (bad : Bool)
    (w : Stream) where
  descending : j.lower ≤ j.upper
  newItems : List NarrowOddCertificateSurveyCm.Item
  first : List Multi
  size : List Cell
  demands : List Cell
  report : List Bool
  coins : List Bool
  work : ℕ
  band : CofinalOddLiveRationalOrderCm.Band main j (past ++ front)
    (NarrowOddCertificateSurveyCm.rows newItems) first
  scan : (NarrowOddHistoryCallbackCm.fixed true).Exec
    (HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seed c s is j js past front firstKeys keys provenance bad) [] [])
    (HistoryDemandEmitCm.surveyState
      (HistoryBandRollCm.returned seed c s is j js past front
        (NarrowOddCertificateSurveyCm.rows newItems) firstKeys
        ((certificates first).reverse ++ keys) provenance size demands (bad || missed report)) [] [])
    coins work
  fair : Draw.Covers w 0 coins

/-- Inductive chain of later-band concrete executions across `jobs : List Job`, carrying
per-band `NarrowOddCertificateSurveyCm.Item` lists (so `pastItems`/`frontItems` and
`BandReadOut` alignment with `narrowAfterWide` are tracked automatically!). -/
inductive LaterBandChain (N : ℕ) (main : List (Record N)) (base : ℕ)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (firstKeys : List Cell) :
    ℕ → List Job → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item →
      List Cell → List Cell → Bool → Stream →
      List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item →
      List Cell → List Cell → Bool → List Bool → ℕ → List Multi → List BandReadOut → Type
  | done (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (keys provenance : List Cell) (bad : Bool) (w : Stream) :
      LaterBandChain N main base seed c s is firstKeys base [] pastItems frontItems keys provenance bad w
        pastItems frontItems keys provenance bad [] 0 [] []
  | step {j : Job} {js : List Job}
      {pastItems frontItems pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
      {keys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
      {w : Stream} {back : List Bool} {later : ℕ} {rest : List Multi} {restOuts : List BandReadOut}
      (head : LaterBandStep N main seed c s is firstKeys j js
        (NarrowOddCertificateSurveyCm.rows pastItems)
        (NarrowOddCertificateSurveyCm.rows frontItems) keys provenance bad w)
      (certsHead : List T)
      (tail : LaterBandChain N main base seed c s is firstKeys j.lower js
        (pastItems ++ frontItems) head.newItems
        ((certificates head.first).reverse ++ keys)
        ((BandProgressTapesCm.tagged head.size head.demands).reverse ++ provenance)
        (bad || missed head.report) (Fair.drop head.coins.length w)
        pastEndItems frontEndItems endKeys endProgress endBad back later rest restOuts) :
      LaterBandChain N main base seed c s is firstKeys j.upper (j :: js) pastItems frontItems keys provenance bad w
        pastEndItems frontEndItems endKeys endProgress endBad
        (head.coins ++ back)
        (NarrowHistoryRollCm.fee j (NarrowOddCertificateSurveyCm.rows frontItems)
          (NarrowOddCertificateSurveyCm.rows head.newItems) head.size head.demands head.work + 2 + later)
        (head.first ++ rest)
        (⟨certsHead, head.report, head.first, head.newItems⟩ :: restOuts)

private theorem rows_append (a b : List NarrowOddCertificateSurveyCm.Item) :
    NarrowOddCertificateSurveyCm.rows (a ++ b) =
      NarrowOddCertificateSurveyCm.rows a ++ NarrowOddCertificateSurveyCm.rows b := by
  simp [NarrowOddCertificateSurveyCm.rows]

/-- Fold a `LaterBandChain` directly into `CofinalOddTwoPassRationalReceiptCm.Later`. -/
theorem buildLaterChain {N base high : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {firstKeys keys provenance endKeys endProgress : List Cell}
    {bad endBad : Bool} {jobs : List Job}
    {pastItems frontItems pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
    {w : Stream} {back : List Bool} {late : ℕ} {laterMulti : List Multi} {outs : List BandReadOut}
    (chain : LaterBandChain N main base seed c s is firstKeys high jobs pastItems frontItems
      keys provenance bad w pastEndItems frontEndItems endKeys endProgress endBad back late laterMulti outs) :
    CofinalOddTwoPassRationalReceiptCm.Later main base seed c s is firstKeys high jobs
      (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems)
      keys provenance bad
      (NarrowOddCertificateSurveyCm.rows pastEndItems) (NarrowOddCertificateSurveyCm.rows frontEndItems)
      endKeys endProgress endBad w back late laterMulti := by
  induction chain with
  | done => exact .done _ _ _ _ _ _
  | @step j js pastItems frontItems pastEndItems frontEndItems keys provenance endKeys endProgress
      bad endBad w back later rest restOuts head _ tail ih =>
    have hRowsApp : NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) =
        NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems :=
      rows_append pastItems frontItems
    rw [hRowsApp] at ih
    exact .step head.descending head.band head.scan head.fair ih

private theorem laterBandChain_items_helper {N base high : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell} {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ} {fk ks pv eK eP : List Cell}
    {b eB : Bool} {js : List Job}
    {pI fI pEI fEI : List NarrowOddCertificateSurveyCm.Item}
    {w : Stream} {bk : List Bool} {lt : ℕ} {lm : List Multi} {os : List BandReadOut}
    (ch : LaterBandChain N main base seed c s is fk high js pI fI ks pv b w
      pEI fEI eK eP eB bk lt lm os) :
    pEI = pI ++ ((fI :: os.map BandReadOut.items).dropLast.flatten) ∧
    fEI = (fI :: os.map BandReadOut.items).getLast (List.cons_ne_nil _ _) := by
  induction ch with
  | done => simp
  | @step _ _ pI fI _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ tl ih2 =>
    obtain ⟨hp, hf⟩ := ih2
    constructor
    · rw [hp, List.append_assoc]
      simp only [List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.flatten_cons]
    · rw [hf]
      simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)]

/-- Exact `assembleNarrowAfterWide` item/multi alignment for a `LaterBandChain` preceded by Band 0. -/
theorem laterBandChain_items_eq {N base high : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {firstKeys keys provenance endKeys endProgress : List Cell}
    {bad endBad : Bool} {jobs : List Job}
    {pastItems frontItems pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
    {w : Stream} {back : List Bool} {late : ℕ} {laterMulti : List Multi} {outs : List BandReadOut}
    (chain : LaterBandChain N main base seed c s is firstKeys high jobs pastItems frontItems
      keys provenance bad w pastEndItems frontEndItems endKeys endProgress endBad back late laterMulti outs) :
    pastEndItems ++ frontEndItems = pastItems ++ frontItems ++ outs.flatMap BandReadOut.items ∧
    laterMulti = outs.flatMap BandReadOut.multis ∧
    (∀ b0 : BandReadOut, b0.items = frontItems → pastItems = [] →
      (assembleNarrowAfterWide (b0 :: outs)).pastItems = pastEndItems ∧
      (assembleNarrowAfterWide (b0 :: outs)).frontItems = frontEndItems ∧
      (assembleNarrowAfterWide (b0 :: outs)).laterMulti = laterMulti) := by
  induction chain with
  | done pastItems frontItems keys provenance bad w =>
    refine ⟨by simp, rfl, ?_⟩
    intro b0 hb0 hp0
    subst hp0 hb0
    simp [assembleNarrowAfterWide]
  | @step j js pastItems frontItems pastEndItems frontEndItems keys provenance endKeys endProgress
      bad endBad w back later rest restOuts head certsHead tail ih =>
    obtain ⟨hItems, hMultis, _⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [hItems]
      simp [List.append_assoc]
    · rw [hMultis]
      simp
    · intro b0 hb0 hp0
      subst hp0 hb0
      obtain ⟨hpEnd, hfEnd⟩ := laterBandChain_items_helper tail
      have hp' : pastEndItems = (b0.items :: head.newItems :: restOuts.map BandReadOut.items).dropLast.flatten := by
        simpa [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] using hpEnd
      have hf' : frontEndItems =
          (b0.items :: head.newItems :: restOuts.map BandReadOut.items).getLast (List.cons_ne_nil _ _) := by
        simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hfEnd
      refine ⟨hp'.symm, hf'.symm, ?_⟩
      simp [assembleNarrowAfterWide, hMultis]

/-- Complete multi-band constructor (`buildConcreteTwoPassOddNarrow`):
folds Band 0 (`firstJob`) + `LaterBandChain` (`restJobs`) starting from Stage 3's post-`install`
store `mInst` (using `mInst_startOn_and_outBlank`), producing:
1. `d : TwoPassOddNarrowData N` with `d.mInst = mInst`, `d.j = firstJob`, `d.js = restJobs`,
2. `CofinalOddNarrowRunCm.block.Exec mInst (returned mInst (done (buildOddNarrowReach d))) (d.front ++ d.back) (work (buildOddNarrowReach d))`
   + `Draw.Covers` + `CofinalOddTwoPassRationalReceiptCm.Finished`,
3. Exact `pastItems`, `frontItems` matching `assembleNarrowAfterWide` and `NarrowOddCertificateSurveyCm.rows`! -/
theorem buildConcreteTwoPassOddNarrow
    {N base : ℕ}
    (mInst : Store Tape Cell)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (main : List (Record N))
    (firstJob : Job) (restJobs : List Job) (provenance : List Cell)
    (fair : Stream)
    (hDesc0 : firstJob.lower ≤ firstJob.upper)
    (firstItems : List NarrowOddCertificateSurveyCm.Item)
    (firstMulti : List Multi) (size0 demands0 : List Cell) (firstBad : Bool)
    (cFront : List Bool) (early : ℕ) (certs0 : List T) (report0 : List Bool)
    (hBegin : CofinalOddLiveRationalOrderCm.Band main firstJob []
      (NarrowOddCertificateSurveyCm.rows firstItems) firstMulti)
    (hHead : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] [])
      (HistoryDemandEmitCm.surveyState
        (HistoryBandRollCm.returned seed c s is firstJob restJobs [] []
          (NarrowOddCertificateSurveyCm.rows firstItems)
          [] (certificates firstMulti).reverse provenance size0 demands0 firstBad) [] [])
      cFront early)
    (hAFair : Draw.Covers fair 0 cFront)
    {pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
    {endKeys endProgress : List Cell} {endBad : Bool}
    {cBack : List Bool} {late : ℕ} {laterMulti : List Multi} {laterOuts : List BandReadOut}
    (chain : LaterBandChain N main base seed c s is (certificates firstMulti).reverse
      firstJob.lower restJobs [] firstItems []
      ((BandProgressTapesCm.tagged size0 demands0).reverse ++ provenance) false
      (Fair.drop cFront.length fair)
      pastEndItems frontEndItems endKeys endProgress endBad cBack late laterMulti laterOuts)
    (hStartOn : ∀ p,
      NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] []) [] p =
      mInst (historyPort p))
    (hOutBlank : ∀ i,
      resident
        (afterHistory mInst
          (NarrowFirstResultHandoffCm.bank
            (NarrowHistoryRollCm.state seed c s is []
              (NarrowOddCertificateSurveyCm.rows pastEndItems)
              (NarrowOddCertificateSurveyCm.rows frontEndItems)
              (certificates firstMulti).reverse endKeys endProgress endBad)
            (latch firstBad)))
        (target i) = []) :
    ∃ d : TwoPassOddNarrowData N,
      d.mInst = mInst ∧
      d.j = firstJob ∧
      d.js = restJobs ∧
      d.front = cFront ∧
      d.back = cBack ∧
      d.firstMulti = firstMulti ∧
      d.laterMulti = laterMulti ∧
      d.pastEnd = NarrowOddCertificateSurveyCm.rows pastEndItems ∧
      d.frontEnd = NarrowOddCertificateSurveyCm.rows frontEndItems ∧
      let r := buildOddNarrowReach d
      CofinalOddNarrowRunCm.block.Exec mInst
        (returned mInst (CofinalOddNarrowReachedClockCm.done r))
        (cFront ++ cBack) (CofinalOddNarrowReachedClockCm.work r) ∧
      Draw.Covers fair 0 (cFront ++ cBack) ∧
      CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
        firstMulti laterMulti (CofinalOddNarrowReachedClockCm.done r) ∧
      let b0 : BandReadOut := ⟨certs0, report0, firstMulti, firstItems⟩
      (assembleNarrowAfterWide (b0 :: laterOuts)).pastItems = pastEndItems ∧
      (assembleNarrowAfterWide (b0 :: laterOuts)).frontItems = frontEndItems ∧
      (assembleNarrowAfterWide (b0 :: laterOuts)).firstMulti = firstMulti ∧
      (assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti = laterMulti := by
  let d : TwoPassOddNarrowData N := {
    mInst := mInst
    seed := seed
    c := c
    s := s
    is := is
    main := main
    base := base
    j := firstJob
    js := restJobs
    firstFront := NarrowOddCertificateSurveyCm.rows firstItems
    pastEnd := NarrowOddCertificateSurveyCm.rows pastEndItems
    frontEnd := NarrowOddCertificateSurveyCm.rows frontEndItems
    provenance := provenance
    size := size0
    demands := demands0
    endKeys := endKeys
    endProgress := endProgress
    firstBad := firstBad
    endBad := endBad
    fair := fair
    firstMulti := firstMulti
    laterMulti := laterMulti
    front := cFront
    back := cBack
    early := early
    late := late
    descending := hDesc0
    begin := hBegin
    head := hHead
    aFair := hAFair
    tail := buildLaterChain chain
    hStartOn := hStartOn
    hOutBlank := hOutBlank
  }
  obtain ⟨hExec, hCov, hFin⟩ := twoPass_oddNarrow_exec_and_finished d
  obtain ⟨_, _, hAsm⟩ := laterBandChain_items_eq chain
  have hAsm0 := hAsm ⟨certs0, report0, firstMulti, firstItems⟩ rfl rfl
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hExec, hCov, hFin, hAsm0.1, hAsm0.2.1, rfl, hAsm0.2.2⟩

/-- Discharge `NarrowMultiCertFields` directly from `TwoPassOddNarrowData` (whose `pastEnd` and
`frontEnd` are `NarrowOddCertificateSurveyCm.rows pastItems` / `rows frontItems`) and grouped
strip census witnesses (`NarrowGroupedStripRationalSoundCm.CertifiedPaid` +
`NarrowCensusFieldsScreenCm.Batch` via `ReachedNarrowCRTGroupedReportsCm.reached`!). -/
theorem buildNarrowMultiCertFields_of_grouped_census
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N kFam : ℕ} [NeZero N] (F : Family N kFam) (grpBook : T) (rowCount : ℕ)
    (d : TwoPassOddNarrowData N)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hPastRows : d.pastEnd = NarrowOddCertificateSurveyCm.rows pastItems)
    (hFrontRows : d.frontEnd = NarrowOddCertificateSurveyCm.rows frontItems)
    (hBelowWide : rowCount + (pastItems ++ frontItems).length ≤ WideAuxJobInputCm.origin rowCount N)
    (hItems : ∀ it ∈ pastItems ++ frontItems,
      2 ≤ it.job.archive.field ∧
      it.job.archive.field < kFam + 1 ∧
      CorrectedArchiveBookMountCm.savedBook it.job = shiftedBook grpBook ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width N) it.job.archive.point ∧
      ∀ (j : FieldSlot kFam),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm (F.proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job))
    (hCensusReports : ∀ mRule ∈ d.firstMulti ++ d.laterMulti,
      ∃ (jSrc : FieldSlot kFam) (eSrc : T) (RSrc : BitYSource.Rank.Request N) (fldSrc iSrc : ℕ)
        (ansSrc : List (Option (T × T))) (rsSrc : List (NarrowCensusFieldsScreenCm.Carrier RSrc))
        (fldsSrc : List (NarrowCensusFieldsScreenCm.Field eSrc RSrc)) (grpsSrc : List (List T))
        (wSrc : Stream) (cSrc : List Bool),
        mRule.source.field = slotID jSrc ∧
        mRule.source.bulk = false ∧
        mRule.source.parent.Prime ∧
        ¬ mRule.source.parent ∣ N ∧
        NarrowGroupedStripRationalSoundCm.CertifiedPaid RSrc false fldSrc iSrc ansSrc ∧
        rsSrc.map NarrowCensusFieldsScreenCm.Carrier.tree = NarrowCensusFieldMountCm.entries iSrc ansSrc ∧
        NarrowCensusFieldsScreenCm.Batch eSrc RSrc rsSrc fldsSrc grpsSrc wSrc cSrc ∧
        mRule.source.tree ∈ grpsSrc.flatten ∧
        RSrc.s.Q = (F.proposal jSrc).Q ∧
        RSrc.s.r = (F.proposal jSrc).r ∧
        RSrc.params.y ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
        (∀ a ∈ mRule.bulk,
          ∃ (jBlk : FieldSlot kFam) (eBlk : T) (RBlk : BitYSource.Rank.Request N) (fldBlk iBlk : ℕ)
            (ansBlk : List (Option (T × T))) (rsBlk : List (NarrowCensusFieldsScreenCm.Carrier RBlk))
            (fldsBlk : List (NarrowCensusFieldsScreenCm.Field eBlk RBlk)) (grpsBlk : List (List T))
            (wBlk : Stream) (cBlk : List Bool),
            a.field = slotID jBlk ∧
            a.bulk = true ∧
            NarrowGroupedStripRationalSoundCm.CertifiedPaid RBlk true fldBlk iBlk ansBlk ∧
            rsBlk.map NarrowCensusFieldsScreenCm.Carrier.tree = NarrowCensusFieldMountCm.entries iBlk ansBlk ∧
            NarrowCensusFieldsScreenCm.Batch eBlk RBlk rsBlk fldsBlk grpsBlk wBlk cBlk ∧
            a.tree ∈ grpsBlk.flatten ∧
            RBlk.s.Q = (F.proposal jBlk).Q ∧
            RBlk.s.r = (F.proposal jBlk).r ∧
            RBlk.params.y ≤ FifthOwnRationalPopulation.rationalCutoff N)) :
    NarrowMultiCertFields F grpBook rowCount (d.firstMulti ++ d.laterMulti) pastItems frontItems := by
  have hFin := (twoPass_oddNarrow_exec_and_finished d).2.2
  obtain ⟨past, front, hViews, hPastTape, hFrontTape⟩ := hFin.chronology
  have hChron : (NarrowOddCertificateSurveyCm.rows pastItems ++
      NarrowOddCertificateSurveyCm.rows frontItems).map archiveAt =
      CofinalOddTwoPassRationalReceiptCm.views (d.firstMulti ++ d.laterMulti) := by
    obtain ⟨hArch, _⟩ := d.tail.ordered_views
    change (d.pastEnd ++ d.frontEnd).map archiveAt =
      ([] ++ d.firstFront).map archiveAt ++ CofinalOddTwoPassRationalReceiptCm.views d.laterMulti at hArch
    rw [List.nil_append, d.begin.archives, hPastRows, hFrontRows] at hArch
    simpa only [CofinalOddTwoPassRationalReceiptCm.views, List.flatMap_append, List.map_append] using hArch
  apply narrowMultiCert_from_commit_and_reports F grpBook rowCount d.firstMulti d.laterMulti
    pastItems frontItems hChron hBelowWide hItems
  intro mRule hm
  obtain ⟨jSrc, eSrc, RSrc, fldSrc, iSrc, ansSrc, rsSrc, fldsSrc, grpsSrc, wSrc, cSrc,
    hFld, hBlkF, hPr, hNdvd, hPaidSrc, hStoredSrc, hBatchSrc, hInSrc, hQSrc, hRSrc, hCutSrc, hBulk⟩ :=
    hCensusReports mRule hm
  have hRepSrc : ReachedNarrowCRTGroupedReportsCm.ReportAt RSrc false mRule.source :=
    ReachedNarrowCRTGroupedReportsCm.reached rh grh hPaidSrc hStoredSrc hBatchSrc hInSrc
  refine ⟨jSrc, RSrc, hFld, hBlkF, hPr, hNdvd, hRepSrc, hQSrc, hRSrc, hCutSrc, ?_⟩
  intro a ha
  obtain ⟨jBlk, eBlk, RBlk, fldBlk, iBlk, ansBlk, rsBlk, fldsBlk, grpsBlk, wBlk, cBlk,
    hBFld, hBTrue, hPaidBlk, hStoredBlk, hBatchBlk, hInBlk, hQBlk, hRBlk, hCutBlk⟩ := hBulk a ha
  have hRepBlk : ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true a :=
    ReachedNarrowCRTGroupedReportsCm.reached rh grh hPaidBlk hStoredBlk hBatchBlk hInBlk
  exact ⟨jBlk, RBlk, hBFld, hBTrue, hRepBlk, hQBlk, hRBlk, hCutBlk⟩

/-- Exact multi-band `Rate (2 * B column + margin / 2)` bound on
`CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach (d N x))` directly from
`oddNarrow_reach_work_rate`, `NarrowOddReentryCostCm.rate`, and `oddNarrow_room_paying_eventual`! -/
theorem concreteTwoPass_work_rate {X : ℕ → Type}
    (column : Parameters) (margin : ℚ) (marginPos : 0 ≤ (margin : ℝ))
    (d : ∀ N, X N → TwoPassOddNarrowData N)
    (hEarly : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).early))
    (hLate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).late))
    (hFirstFront : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (stream (d N x).firstFront).length))
    (hCtx0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (tape (d N x).j.context).length))
    (hBand0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (tape (d N x).j.band.tree.right).length))
    (hSize0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).size.length))
    (hDem0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).demands.length))
    (hFirstKeys : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (certificates (d N x).firstMulti).length))
    (hEndKeys : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).endKeys.length)) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach (d N x))) := by
  have hSign : 0 ≤ 2 * (B column : ℝ) + (margin : ℝ) / 2 := hEarly.sign
  let c := Rate.c (X := X)
  have hZeroStream : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun _ _ => (stream []).length) :=
    (c 0).widen hSign
  have hLap0 := NarrowOddReentryCostCm.rate (fun N x => (d N x).j) (fun _ _ => [])
    (fun N x => (d N x).firstFront) (fun N x => (d N x).size) (fun N x => (d N x).demands)
    hZeroStream hFirstFront hCtx0 hBand0 hSize0 hDem0
  have hFrontRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (buildOddNarrowReach (d N x)).frontWork) := by
    apply (hEarly.add (hLap0.add ((c 1).widen hSign))).mono
    exact Eventually.of_forall fun N x => by
      dsimp only [buildOddNarrowReach]
      unfold NarrowOddReentryCostCm.lapFee NarrowHistoryRollCm.fee
      omega
  have hTailRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (buildOddNarrowReach (d N x)).tailWork) := by
    exact hLate.add ((c 1).widen hSign)
  have hHandoffRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowCostCm.handoffFee (buildOddNarrowReach (d N x)).first) := by
    apply (((c 4).left hFirstKeys).add ((c 32).widen hSign)).mono
    exact Eventually.of_forall fun N x => by
      unfold CofinalOddNarrowCostCm.handoffFee
      change 4 * ((certificates (d N x).firstMulti).reverse).length + 7 + 1 +
          (4 * (latch (d N x).firstBad).length + 7) ≤ _
      rw [List.length_reverse]
      have hLatchLen : (latch (d N x).firstBad).length ≤ 1 := by
        cases (d N x).firstBad <;> simp [latch]
      omega
  have hFinalRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowCostCm.finalFee
        (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach (d N x)))) := by
    apply ((((c 3).left hFirstKeys).add ((c 3).left hEndKeys)).add ((c 32).widen hSign)).mono
    exact Eventually.of_forall fun N x => by
      unfold CofinalOddNarrowCostCm.finalFee CofinalOddNarrowCostCm.copyFee
      change ((3 * ((certificates (d N x).firstMulti).reverse).length + 4 + 1 +
          (3 * (latch (d N x).firstBad).length + 4)) + 1 +
          (3 * (d N x).endKeys.length + 4)) + 1 +
          (3 * (latch (d N x).endBad).length + 4) ≤ _
      rw [List.length_reverse]
      have hL1 : (latch (d N x).firstBad).length ≤ 1 := by cases (d N x).firstBad <;> simp [latch]
      have hL2 : (latch (d N x).endBad).length ≤ 1 := by cases (d N x).endBad <;> simp [latch]
      omega
  exact oddNarrow_reach_work_rate column margin marginPos
    (fun N x => buildOddNarrowReach (d N x)) hFrontRate hTailRate hHandoffRate hFinalRate

/-- Room-level paying corollary: combines `concreteTwoPass_work_rate` with
`oddNarrow_room_paying_eventual` to yield `CofinalOddNarrowRunCm.block.Exec`, `Draw.Covers`,
and both clock bounds (`work ≤ cutoff k N / 2 ∧ work ≤ cutoff k N - cutoff k N / 2`) eventually! -/
theorem concreteTwoPass_room_paying_eventual {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (d : ∀ N, X N → TwoPassOddNarrowData N)
    (hEarly : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).early))
    (hLate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).late))
    (hFirstFront : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (stream (d N x).firstFront).length))
    (hCtx0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (tape (d N x).j.context).length))
    (hBand0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (tape (d N x).j.band.tree.right).length))
    (hSize0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).size.length))
    (hDem0 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).demands.length))
    (hFirstKeys : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (certificates (d N x).firstMulti).length))
    (hEndKeys : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (d N x).endKeys.length)) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let r := buildOddNarrowReach (d N x)
      CofinalOddNarrowRunCm.block.Exec r.input
        (returned r.input (CofinalOddNarrowReachedClockCm.done r))
        (r.front ++ r.tail) (CofinalOddNarrowReachedClockCm.work r) ∧
      Draw.Covers r.fair 0 (r.front ++ r.tail) ∧
      CofinalOddNarrowReachedClockCm.work r ≤ cutoff k N / 2 ∧
      CofinalOddNarrowReachedClockCm.work r ≤ cutoff k N - cutoff k N / 2 :=
  oddNarrow_room_paying_eventual room column privateRates z margin k zp mp mr genEq colEq hclock
    (fun N x => buildOddNarrowReach (d N x))
    (concreteTwoPass_work_rate column margin mp.le d hEarly hLate hFirstFront hCtx0 hBand0
      hSize0 hDem0 hFirstKeys hEndKeys)

end Wave3GConcreteGoldenOddNarrowBandExecCm

#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandFieldPass
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandProducerExec
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandOddCallbackInputs
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.singleBand_exec_and_band
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.singleBand_scheduled_work_rate
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.mInst_startOn_and_outBlank
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildLaterChain
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.laterBandChain_items_eq
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildConcreteTwoPassOddNarrow
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildNarrowMultiCertFields_of_grouped_census
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.concreteTwoPass_work_rate
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.concreteTwoPass_room_paying_eventual

