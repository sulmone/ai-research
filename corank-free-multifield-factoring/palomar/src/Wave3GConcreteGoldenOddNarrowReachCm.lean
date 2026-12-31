/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage3InstCm
public import CofinalOddTwoPassRationalReceiptCm
public import NarrowOddCallbackBillCm
public import NarrowOddHistoryEvidenceCm
public import NarrowOddNativeLocalRateCm
public import NarrowOddReentryCostCm
public import NarrowPaidGroupRateCm
public import NarrowPaidGroupCensusCm
public import NarrowOddCommittedHistoryCm
public import NarrowOddSameWordCleanHitCm
public import CofinalCRTActualMultiReceiptsCm
public import ExactAuxJobListCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
import all HistoryDemandEmitCm
import all CofinalOddNarrowRunCm
import all CofinalOddNarrowReachedClockCm
import all NarrowHistoryRollCm
import all NarrowHistoryTwoPassCm
import all NarrowOddHistoryCallbackCm
import all HistoryDemandLiveInputCm
import all RetimedMainFloorOrdinaryCm
import all ExpandedPublicWalkCm

public section

/-! Concrete Stage-3 Odd-Narrow Execution, Work-Rate Bounds, Post-Narrow Certificates,
and Deterministic Band-Miss Reader (`Wave3GConcreteGoldenOddNarrowReachCm`):

1. Single-Band & Multi-Band Odd-Narrow Execution (`CofinalOddNarrowReachedClockCm.Reach` +
   `CofinalOddTwoPassRationalReceiptCm.Finished`) from Stage 3's post-`install` store `mInst`,
   using the patched 2-slot-shifted GroupedAux probe book (`NarrowOddHistoryCallbackCm.shiftedBook`)
   and reading the exact Stage-4 post-Narrow ports (`pastAt`, `frontAt`, `firstKeyPort`,
   `laterKeyPort`, `firstMiss`, `laterMiss`).
2. Explicit Stage-3 Odd-Narrow Work-Rate Theorems (`Rate (2 * B column + margin / 2)` via
   `NarrowOddCallbackBillCm.rate`, `NarrowOddHistoryCallbackCm.shiftBook_rate`,
   `NarrowOddReentryCostCm.rate`, `NarrowPaidGroupRateCm.scheduled`, and
   `CofinalOddNarrowReachedClockCm.rate`), plus room-level `CofinalOddNarrowReachedClockCm.paying`.
3. Concrete Post-Narrow Certificates for Stage 4 (`NarrowMultiCertFields` matching
   `Wave3GConcreteGoldenExecInstCm.ConcreteNarrowMultiCert`, `CofinalCRTActualMultiReceiptsCm.paid`,
   `CofinalMixedCoreLiveCm.Snapshot`, `CofinalMixedCoreLiveCm.SurveyFit`, and
   `CofinalWinningMixedCm.FieldTrace`).
4. Concrete Deterministic Post-Wide Narrow Reader (`narrowAfterWide`) with depth bound, exact
   coin-prefix consumption, and `LaterBandTargetLatchCm.missed` / `NarrowOddSameWordCleanHitCm`
   clean-hit miss transfer. -/
noncomputable section
namespace Wave3GConcreteGoldenOddNarrowReachCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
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
open CofinalWinningDriverCm (Tape)
open CofinalOddNarrowRunCm (historyPort narrowPort returned afterHistory resident)
open NarrowHistoryResultTransferCm (target)
open NarrowOddHistoryCallbackCm (Base Extra shiftedBook shiftBookFee setShiftedBook
  chronoContext shiftPort sourceLink fenceLink denseLink queueLink)
open CorrectedRuntimeBandQueueCm (rolledFee)
open private publicOrPrivate from CofinalWinningDriverCm
open NarrowHistoryDensePortsCm (historySetup historyLedger historyKeys historyFailure)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Single-Band & Multi-Band Odd-Narrow Execution (`Reach` + `Finished`) -/

/-- Exact concrete inputs for one band's `NarrowOddHistoryCallbackCm.fixed true` callback
(using the patched 2-slot-shifted GroupedAux probe book `shiftedBook book`). -/
structure SingleBandOddCallbackInputs
    (before : Store NarrowHistoryDensePortsCm.History Cell) where
  armed : Store Base Cell
  book : T
  coins : List Bool
  prefixWork : ℕ
  prepared : (NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec
    (Block.fill NarrowHistoryDensePortsCm.Scratch before) armed coins prefixWork
  x₁ : Store NarrowOddOrdinarySupplyCm.Tape Cell
  y₁ : Store NarrowOddOrdinarySupplyCm.Tape Cell
  d₁ : ℕ
  x₂ : Store NarrowOddHistoryCallbackCm.Fence Cell
  y₂ : Store NarrowOddHistoryCallbackCm.Fence Cell
  d₂ : ℕ
  x₃ : Store NarrowOddHistoryCallbackCm.Dense Cell
  y₃ : Store NarrowOddHistoryCallbackCm.Dense Cell
  d₃ : ℕ
  x₄ : Store NarrowOddHistoryCallbackCm.Queue Cell
  y₄ : Store NarrowOddHistoryCallbackCm.Queue Cell
  d₄ : ℕ
  blank : Block.fill Extra armed chronoContext = []
  bookRead :
    (NarrowOddHistoryCallbackCm.install denseLink
      (NarrowOddHistoryCallbackCm.install fenceLink
        (NarrowOddHistoryCallbackCm.install sourceLink
          (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) y₃)
      (.inl (.inl (historySetup CompactSourcePlanCm.bookPort))) =
    tape book
  shiftBlank : ∀ i : Pair.Port,
    (NarrowOddHistoryCallbackCm.install denseLink
      (NarrowOddHistoryCallbackCm.install fenceLink
        (NarrowOddHistoryCallbackCm.install sourceLink
          (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) y₃)
      (shiftPort i) = []
  sources : NarrowOddOrdinarySupplyCm.block.Exec x₁ y₁ d₁
  issued : NarrowBandTargetFencesCm.block.Exec x₂ y₂ d₂
  dense : NarrowOddTargetDenseSupplyCm.block.Exec x₃ y₃ d₃
  writes : (NarrowOddTargetCommitQueueCm.block true).Exec x₄ y₄ d₄
  sourceState : ∀ i, x₁ i =
    sourceLink.get (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) i
  fencesState : ∀ i, x₂ i =
    fenceLink.get (NarrowOddHistoryCallbackCm.install sourceLink
      (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) i
  denseState : ∀ i, x₃ i =
    denseLink.get (NarrowOddHistoryCallbackCm.install fenceLink
      (NarrowOddHistoryCallbackCm.install sourceLink
        (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) i
  queueState : ∀ i, x₄ i =
    queueLink.get
      (setShiftedBook
        (NarrowOddHistoryCallbackCm.install denseLink
          (NarrowOddHistoryCallbackCm.install fenceLink
            (NarrowOddHistoryCallbackCm.install sourceLink
              (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) y₃)
        book) i
  cap : ℕ
  space : ∀ i : Extra,
    (NarrowOddHistoryCallbackCm.install queueLink
      (setShiftedBook
        (NarrowOddHistoryCallbackCm.install denseLink
          (NarrowOddHistoryCallbackCm.install fenceLink
            (NarrowOddHistoryCallbackCm.install sourceLink
              (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra armed)) y₁) y₂) y₃)
        book) y₄ (.inr i)).length ≤ cap

/-- Settled full tape store after `NarrowOddHistoryCallbackCm.search true`. -/
@[expose] def SingleBandOddCallbackInputs.settled
    {before : Store NarrowHistoryDensePortsCm.History Cell}
    (s : SingleBandOddCallbackInputs before) : Store NarrowOddHistoryCallbackCm.Tape Cell :=
  NarrowOddHistoryCallbackCm.install queueLink
    (setShiftedBook
      (NarrowOddHistoryCallbackCm.install denseLink
        (NarrowOddHistoryCallbackCm.install fenceLink
          (NarrowOddHistoryCallbackCm.install sourceLink
            (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra s.armed)) s.y₁) s.y₂) s.y₃)
      s.book) s.y₄

/-- Cleaned base store after `NarrowHistoryDenseCleanCm.block`. -/
@[expose] def SingleBandOddCallbackInputs.finalStore
    {before : Store NarrowHistoryDensePortsCm.History Cell}
    (s : SingleBandOddCallbackInputs before) : Store NarrowHistoryDensePortsCm.History Cell :=
  NarrowHistoryDenseCleanCm.result (fun i => s.settled (.inl i))

/-- Exact additive single-band callback work expression (including `shiftBookFee s.book`). -/
@[expose] def SingleBandOddCallbackInputs.work
    {before : Store NarrowHistoryDensePortsCm.History Cell}
    (s : SingleBandOddCallbackInputs before) : ℕ :=
  s.prefixWork + 1 +
    (1 + 1 + s.d₁ + 1 + s.d₂ + 1 + s.d₃ + 1 + shiftBookFee s.book + 1 + s.d₄) +
    1 + NarrowHistoryDenseCleanCm.price (fun i => s.settled (.inl i)) + 1 + (s.cap + 1)

/-- Single-band `NarrowOddHistoryCallbackCm.fixed true` execution with exact additive work bill
and settled history-port readouts (`ledger`, `keys`, `failure`). -/
theorem singleBand_callback_exec
    {before : Store NarrowHistoryDensePortsCm.History Cell}
    (s : SingleBandOddCallbackInputs before) :
    (NarrowOddHistoryCallbackCm.fixed true).Exec before s.finalStore s.coins s.work ∧
    s.settled (.inl (.inl historyLedger)) =
      s.y₄ NarrowOddTargetCommitQueueCm.ledgerPort ∧
    s.settled (.inl (.inl historyKeys)) =
      s.y₄ NarrowOddTargetCommitQueueCm.keyPort ∧
    s.settled (.inl (.inl historyFailure)) =
      s.y₄ NarrowOddTargetCommitQueueCm.failurePort := by
  have hSearch := NarrowOddHistoryCallbackCm.searched true (Block.fill Extra s.armed) s.book
    s.blank s.bookRead s.shiftBlank s.sources s.issued s.dense s.writes
    s.sourceState s.fencesState s.denseState s.queueState
  have hCall := NarrowOddCallbackBillCm.reached NarrowHistoryProducerCm.fixedBlock true before
    s.prepared hSearch s.cap s.space
  have hPorts := NarrowOddHistoryCallbackCm.history_ports
    (setShiftedBook
      (NarrowOddHistoryCallbackCm.install denseLink
        (NarrowOddHistoryCallbackCm.install fenceLink
          (NarrowOddHistoryCallbackCm.install sourceLink
            (NarrowOddHistoryCallbackCm.setSeed (Block.fill Extra s.armed)) s.y₁) s.y₂) s.y₃)
      s.book) s.y₄
  exact ⟨hCall, hPorts.1, hPorts.2.1, hPorts.2.2⟩

/-- Build the `NarrowOddTargetCommitQueueCm.block true` execution and `NarrowOddCommittedHistoryCm.Added`
chronology directly from a `NarrowOddTargetCommitQueueCm.Trace` on `shiftedBook book`. -/
theorem singleBand_commit_trace_exec
    (book : T) (slots : List (Option Certificate))
    {old new keys nextKeys : List Cell} {commitWork : ℕ} (failed : Bool)
    (trace : NarrowOddTargetCommitQueueCm.Trace (shiftedBook book)
      (NarrowOddHistoryEvidenceCm.readable slots) old new keys nextKeys commitWork) :
    (NarrowOddTargetCommitQueueCm.block true).Exec
      (NarrowOddTargetCommitQueueCm.state (shiftedBook book)
        (batch id (NarrowOddHistoryEvidenceCm.readable slots)) old keys failed)
      (NarrowOddTargetCommitQueueCm.state (shiftedBook book)
        [] new nextKeys (failed || (true && NarrowOddTargetCommitQueueCm.missed
          (NarrowOddHistoryEvidenceCm.readable slots))))
      (commitWork + 1) ∧
    Nonempty (NarrowOddCommittedHistoryCm.Added slots old new keys nextKeys) :=
  ⟨NarrowOddTargetCommitQueueCm.reached trace true failed,
   NarrowOddCommittedHistoryCm.reached trace slots rfl⟩

/-- Exact handoff equality between the closed first-band store and the initial later-band store. -/
theorem handoff_ready_eq
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (jobs : List Job)
    (past front : List Public) (laterKeys provenance : List Cell) (firstBad : Bool) :
    NarrowFirstResultHandoffCm.ready
      (NarrowHistoryRollCm.state seed c s is jobs past front [] laterKeys provenance firstBad) =
    NarrowHistoryRollCm.state seed c s is jobs past front laterKeys [] provenance false := by
  funext i
  rcases i with ((_ | e) | p)
  · rfl
  · cases e <;> rfl
  · rcases p with (p | ⟨⟩) <;> rfl

/-- Explicit-work first-pass roll (`NarrowOddHistoryTwoPassCm.first.Exec` with transparent work
`early + 1 + rolledFee ...` so `frontWork` can be directly rate-bounded). -/
theorem first_rolled_exact
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job)
    (past front new : List Public)
    (firstKeys laterKeys provenance size demands : List Cell)
    (beforeMiss afterMiss : Bool)
    {coins : List Bool} {early : ℕ}
    (run : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (HistoryDemandEmitCm.surveyState (HistoryBandRollCm.returned seed c s is j js past front new
        firstKeys laterKeys provenance size demands afterMiss) [] []) coins early) :
    NarrowOddHistoryTwoPassCm.first.Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
        ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss)
      coins
      (early + 1 + rolledFee (stream front).reverse (stream new).reverse (tape j.context)
        (BandTargetWindowFramesCm.suffix j.band) size demands) := by
  have hClose := HistoryBandRollCm.closed seed c s is j js past front new firstKeys laterKeys
    provenance size demands afterMiss
  simpa only [NarrowOddHistoryTwoPassCm.first, NarrowHistoryRollCm.state, List.append_nil] using
    run.seq hClose.draw

/-- Complete multi-band Two-Pass Odd-Narrow execution package starting from Stage 3's post-`install`
driver store `mInst` across `j :: js` (e.g. `ExactAuxJobListCm.jobs pStock.numeric column.descending`). -/
structure TwoPassOddNarrowData (N : ℕ) where
  mInst : Store Tape Cell
  seed : Store CappedPrivateFirstBandCm.Port Cell
  c : Store AnchorBandBody.Tape Cell
  s : Store FreshSetupEntryCm.Tape Cell
  is : List ℕ
  main : List (Record N)
  base : ℕ
  j : Job
  js : List Job
  firstFront : List Public
  pastEnd : List Public
  frontEnd : List Public
  provenance : List Cell
  size : List Cell
  demands : List Cell
  endKeys : List Cell
  endProgress : List Cell
  firstBad : Bool
  endBad : Bool
  fair : Stream
  firstMulti : List Multi
  laterMulti : List Multi
  front : List Bool
  back : List Bool
  early : ℕ
  late : ℕ
  descending : j.lower ≤ j.upper
  begin : CofinalOddLiveRationalOrderCm.Band main j [] firstFront firstMulti
  head : (NarrowOddHistoryCallbackCm.fixed true).Exec
    (HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seed c s is j js [] [] [] [] provenance false) [] [])
    (HistoryDemandEmitCm.surveyState
      (HistoryBandRollCm.returned seed c s is j js [] [] firstFront
        [] (certificates firstMulti).reverse provenance size demands firstBad) [] [])
    front early
  aFair : Draw.Covers fair 0 front
  tail : CofinalOddTwoPassRationalReceiptCm.Later main base seed c s is
    (certificates firstMulti).reverse j.lower js [] firstFront []
    ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) false
    pastEnd frontEnd endKeys endProgress endBad (Fair.drop front.length fair) back late laterMulti
  hStartOn : ∀ p,
    NarrowFirstResultHandoffCm.bank
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seed c s is j js [] [] [] [] provenance false) [] []) [] p =
    mInst (historyPort p)
  hOutBlank : ∀ i,
    resident
      (afterHistory mInst
        (NarrowFirstResultHandoffCm.bank
          (NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd
            (certificates firstMulti).reverse endKeys endProgress endBad)
          (latch firstBad)))
      (target i) = []

/-- Construct `CofinalOddNarrowReachedClockCm.Reach` directly from `TwoPassOddNarrowData`
with exact transparent `frontWork` and `tailWork`. -/
def buildOddNarrowReach {N : ℕ} (d : TwoPassOddNarrowData N) :
    CofinalOddNarrowReachedClockCm.Reach :=
  let hFirst := first_rolled_exact d.seed d.c d.s d.is d.j d.js [] [] d.firstFront
    [] (certificates d.firstMulti).reverse d.provenance d.size d.demands false d.firstBad d.head
  have hFirst' : NarrowOddHistoryTwoPassCm.first.Exec
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state d.seed d.c d.s d.is d.j d.js [] [] [] [] d.provenance false) [] [])
      (NarrowHistoryRollCm.state d.seed d.c d.s d.is d.js [] d.firstFront
        [] (certificates d.firstMulti).reverse
        ((BandProgressTapesCm.tagged d.size d.demands).reverse ++ d.provenance) d.firstBad)
      d.front
      (d.early + 1 + rolledFee (stream []).reverse (stream d.firstFront).reverse (tape d.j.context)
        (BandTargetWindowFramesCm.suffix d.j.band) d.size d.demands) := by
    simpa only [List.nil_append] using hFirst
  have hReadyEq := handoff_ready_eq d.seed d.c d.s d.is d.js [] d.firstFront
    (certificates d.firstMulti).reverse
    ((BandProgressTapesCm.tagged d.size d.demands).reverse ++ d.provenance) d.firstBad
  let hLater := NarrowOddHistoryTwoPassCm.later_reached d.tail.trace
  { input := d.mInst
    start := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state d.seed d.c d.s d.is d.j d.js [] [] [] [] d.provenance false) [] []
    first := NarrowHistoryRollCm.state d.seed d.c d.s d.is d.js [] d.firstFront
      [] (certificates d.firstMulti).reverse
      ((BandProgressTapesCm.tagged d.size d.demands).reverse ++ d.provenance) d.firstBad
    last := NarrowHistoryRollCm.state d.seed d.c d.s d.is [] d.pastEnd d.frontEnd
      (certificates d.firstMulti).reverse d.endKeys d.endProgress d.endBad
    fair := d.fair
    front := d.front
    tail := d.back
    frontWork := d.early + 1 + rolledFee (stream []).reverse (stream d.firstFront).reverse
      (tape d.j.context) (BandTargetWindowFramesCm.suffix d.j.band) d.size d.demands
    tailWork := d.late + 1
    began := hFirst'
    more := hReadyEq.symm ▸ hLater.1
    cover := d.aFair
    fresh := hLater.2
    firstBlank := rfl
    startOn := d.hStartOn
    outputBlank := d.hOutBlank }

/-- Exact two-pass execution + fair-stream coverage + `CofinalOddTwoPassRationalReceiptCm.Finished`
for `buildOddNarrowReach d`! -/
theorem twoPass_oddNarrow_exec_and_finished {N : ℕ} (d : TwoPassOddNarrowData N) :
    let r := buildOddNarrowReach d
    CofinalOddNarrowRunCm.block.Exec d.mInst (returned d.mInst (CofinalOddNarrowReachedClockCm.done r))
      (d.front ++ d.back) (CofinalOddNarrowReachedClockCm.work r) ∧
    Draw.Covers d.fair 0 (d.front ++ d.back) ∧
    CofinalOddTwoPassRationalReceiptCm.Finished d.main d.base d.j.upper
      d.firstMulti d.laterMulti (CofinalOddNarrowReachedClockCm.done r) := by
  intro r
  have hExec := CofinalOddNarrowReachedClockCm.reached r
  obtain ⟨hArch, hKeys⟩ := d.tail.ordered_views
  change (d.pastEnd ++ d.frontEnd).map archiveAt =
    ([] ++ d.firstFront).map archiveAt ++ CofinalOddTwoPassRationalReceiptCm.views d.laterMulti at hArch
  rw [List.nil_append, d.begin.archives] at hArch
  have hArch' : (d.pastEnd ++ d.frontEnd).map archiveAt =
      CofinalOddTwoPassRationalReceiptCm.views (d.firstMulti ++ d.laterMulti) := by
    simpa only [CofinalOddTwoPassRationalReceiptCm.views, List.flatMap_append, List.map_append]
      using hArch
  rw [List.append_nil] at hKeys
  have hHist : CofinalOddLiveRationalOrderCm.History d.main d.base d.j.upper []
      (d.firstMulti ++ d.laterMulti) := .next d.descending d.begin d.tail.history
  refine ⟨hExec.1, hExec.2, hHist, ⟨d.pastEnd, d.frontEnd, hArch', rfl, rfl⟩, rfl, hKeys⟩

/-- `CofinalOddNarrowRunCm.historyPort (.inl p)` is definitionally equal to
`CofinalHistoryJobsMountCm.historyAt p` for every history port `p`. -/
theorem historyPort_inl_eq_historyAt (p : HistoryDemandLiveInputCm.Port) :
    historyPort (.inl p) = CofinalHistoryJobsMountCm.historyAt p := by
  unfold historyPort CofinalWinningDriverCm.finishPort publicOrPrivate
  have hMiss : ¬ ∃ i, CofinalNarrowWideStageCm.compactAt i = .inl (.inl p) := by
    rintro ⟨i, hi⟩
    cases i <;> cases hi
  rw [dite_eq_right hMiss]
  rfl

/-- Exact Stage-4 port readouts on the post-Narrow driver store
`mNar := returned d.mInst (done (buildOddNarrowReach d))`:
- `pastAt`, `frontAt` (for `CofinalPostNarrowArchiveCm` and `CofinalMixedCoreLiveCm.Snapshot`),
- `firstKeyPort`, `laterKeyPort` via `bandView` (for `CofinalPostNarrowMultiRulesCm`),
- `firstMiss`, `laterMiss` via `narrowPort (target _)` (for `LaterBandTargetLatchCm.latch`). -/
theorem returned_oddNarrow_stage4_ports {N : ℕ} (d : TwoPassOddNarrowData N) :
    let r := buildOddNarrowReach d
    let mNar := returned d.mInst (CofinalOddNarrowReachedClockCm.done r)
    mNar CofinalPostNarrowArchiveCm.pastAt = (stream d.pastEnd).reverse ∧
    mNar CofinalPostNarrowArchiveCm.frontAt = (stream d.frontEnd).reverse ∧
    CofinalPostNarrowRulesCm.bandView mNar PrivateSeededPairedBandsCm.firstKeyPort =
      (certificates d.firstMulti).reverse ∧
    CofinalPostNarrowRulesCm.bandView mNar PrivateSeededPairedBandsCm.laterKeyPort =
      (certificates d.laterMulti).reverse ∧
    mNar (narrowPort (target .firstMiss)) = latch d.firstBad ∧
    mNar (narrowPort (target .laterMiss)) = latch d.endBad := by
  intro r mNar
  have hFin := (twoPass_oddNarrow_exec_and_finished d).2.2
  have hReads := CofinalPostNarrowRulesCm.reads mNar
  have hPast : mNar CofinalPostNarrowArchiveCm.pastAt = (stream d.pastEnd).reverse := by
    change mNar (CofinalHistoryJobsMountCm.historyAt (.inl HistoryDemandLiveInputCm.oldLedger)) = _
    rw [← historyPort_inl_eq_historyAt]
    exact CofinalOddNarrowRunCm.history_on d.mInst (CofinalOddNarrowReachedClockCm.done r)
      (.inl (.inl HistoryDemandLiveInputCm.oldLedger))
  have hFront : mNar CofinalPostNarrowArchiveCm.frontAt = (stream d.frontEnd).reverse := by
    change mNar (CofinalHistoryJobsMountCm.historyAt (.inl HistoryDemandLiveInputCm.liveLedger)) = _
    rw [← historyPort_inl_eq_historyAt]
    exact CofinalOddNarrowRunCm.history_on d.mInst (CofinalOddNarrowReachedClockCm.done r)
      (.inl (.inl HistoryDemandLiveInputCm.liveLedger))
  have hFirstK : CofinalPostNarrowRulesCm.bandView mNar PrivateSeededPairedBandsCm.firstKeyPort =
      (certificates d.firstMulti).reverse := by
    rw [hReads.2.1, ← historyPort_inl_eq_historyAt]
    exact (CofinalOddNarrowRunCm.history_on d.mInst (CofinalOddNarrowReachedClockCm.done r)
      (.inl (.inl PrivateSeededPairedBandsCm.firstKeyPort))).trans hFin.firstLog
  have hLaterK : CofinalPostNarrowRulesCm.bandView mNar PrivateSeededPairedBandsCm.laterKeyPort =
      (certificates d.laterMulti).reverse := by
    rw [hReads.2.2, ← historyPort_inl_eq_historyAt]
    exact (CofinalOddNarrowRunCm.history_on d.mInst (CofinalOddNarrowReachedClockCm.done r)
      (.inl (.inl PrivateSeededPairedBandsCm.laterKeyPort))).trans hFin.laterLog
  have hFirstM : mNar (narrowPort (target .firstMiss)) = latch d.firstBad :=
    CofinalOddNarrowRunCm.returned_on d.mInst (CofinalOddNarrowReachedClockCm.done r) .firstMiss
  have hLaterM : mNar (narrowPort (target .laterMiss)) = latch d.endBad :=
    CofinalOddNarrowRunCm.returned_on d.mInst (CofinalOddNarrowReachedClockCm.done r) .laterMiss
  exact ⟨hPast, hFront, hFirstK, hLaterK, hFirstM, hLaterM⟩

/-! ### Section 2. Explicit Stage-3 Odd-Narrow Work-Rate & Room Clock-Fit Theorems -/

/-- Exact single-band callback work-rate theorem accounting for the patched 2-slot-shifted
GroupedAux probe book (`shiftBookFee book`) via `NarrowOddHistoryCallbackCm.shiftBook_rate`. -/
theorem singleBand_callback_work_rate {X : ℕ → Type} {a : ℝ}
    (produceWork source fence dense commit clean sweep : Cost X)
    (book : ∀ N, X N → T)
    (produce : Rate a produceWork)
    (src : Rate a source)
    (fenceRate : Rate a fence)
    (lookup : Rate a dense)
    (bookWidth : Rate 0 (fun N x => width (book N x)))
    (writes : Rate a commit)
    (cleanRate : Rate a clean)
    (sweepRate : Rate a sweep) :
    Rate a (fun N x =>
      produceWork N x + 1 +
        (1 + 1 + source N x + 1 + fence N x + 1 + dense N x + 1 +
          shiftBookFee (book N x) + 1 + commit N x) +
        1 + clean N x + 1 + (sweep N x + 1)) := by
  have hBase := NarrowOddCallbackBillCm.rate produceWork source fence dense commit clean sweep
    produce src fenceRate lookup writes cleanRate sweepRate
  have hShift : Rate a (fun N x => shiftBookFee (book N x)) :=
    (NarrowOddHistoryCallbackCm.shiftBook_rate book bookWidth).widen produce.sign
  have hOne : Rate a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen produce.sign
  exact (hBase.add (hShift.add hOne)).mono (Eventually.of_forall fun N x => by omega)

/-- Room-level Odd-Narrow single-band / grouped-queue rate at `2 * B column + margin / 2`
directly from `NarrowPaidGroupRateCm.scheduled` and `room.close`. -/
theorem oddNarrow_scheduled_band_rate {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ) {u W : ℝ} {η : ℚ} (entry : T)
    {q V tasks bulkV sourceRoom bulkRoom sourceCountRoom bulkCountRoom control measured : Cost X}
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
    (paid : ∀ᶠ N : ℕ in atTop, ∀ x, measured N x ≤
      NarrowStrictWorkJoinCm.sourceRaw N (tasks N x) (V N x) (q N x)
        (NarrowRationalCallbackFareCm.fare entry false N (sourceRoom N x) (sourceCountRoom N x)) +
      2 * NarrowStrictWorkJoinCm.sharedRaw N (bulkV N x) 2
        (NarrowRationalCallbackFareCm.fare entry true N (bulkRoom N x) (bulkCountRoom N x)) +
      NarrowStrictWorkJoinCm.retainedSource η N (tasks N x)
        (NarrowPaidGroupRateCm.algebraicFare entry N (sourceRoom N x)) +
      2 * NarrowStrictWorkJoinCm.retainedBulk η N
        (NarrowPaidGroupRateCm.algebraicFare entry N (bulkRoom N x)) + control N x) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) measured := by
  have hBcol : (B column : ℝ) = (room.common : ℝ) := by
    change (value column.base : ℝ) = _; exact_mod_cast colEq
  have hClose : Coppersmith.b_copp < (B column : ℝ) := by
    rw [hBcol]
    exact room.narrowLower.trans room.wider
  have hQuart := NarrowPaidGroupRateCm.scheduled entry hClose marginPos.le window etaPos pool
    requests box bulkBox prime sourceWidth bulkWidth sourceCounters bulkCounters other paid
  exact hQuart.widen (by linarith)

/-- Exact two-pass Odd-Narrow total work-rate theorem at `2 * B column + margin / 2`
combining `frontWork`, `tailWork` (e.g. via `NarrowOddReentryCostCm.rate` +
`oddNarrow_scheduled_band_rate`), `handoffFee`, and `finalFee`. -/
theorem oddNarrow_reach_work_rate {X : ℕ → Type}
    (column : Parameters) (margin : ℚ) (marginPos : 0 ≤ (margin : ℝ))
    (reaches : ∀ N, X N → CofinalOddNarrowReachedClockCm.Reach)
    (frontRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (reaches N x).frontWork))
    (tailRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (reaches N x).tailWork))
    (handoffRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowCostCm.handoffFee (reaches N x).first))
    (finalRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowCostCm.finalFee (CofinalOddNarrowReachedClockCm.done (reaches N x)))) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowReachedClockCm.work (reaches N x)) := by
  have _ := marginPos
  exact CofinalOddNarrowReachedClockCm.rate reaches frontRate tailRate handoffRate finalRate

/-- Room-level Stage-3 Odd-Narrow paying theorem: discharges `a < coefficient k` via
`Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds` and applies
`CofinalOddNarrowReachedClockCm.paying`. -/
theorem oddNarrow_room_paying_eventual {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (reaches : ∀ N, X N → CofinalOddNarrowReachedClockCm.Reach)
    (bound : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalOddNarrowReachedClockCm.work (reaches N x))) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let r := reaches N x
      CofinalOddNarrowRunCm.block.Exec r.input
        (returned r.input (CofinalOddNarrowReachedClockCm.done r))
        (r.front ++ r.tail) (CofinalOddNarrowReachedClockCm.work r) ∧
      Draw.Covers r.fair 0 (r.front ++ r.tail) ∧
      CofinalOddNarrowReachedClockCm.work r ≤ cutoff k N / 2 ∧
      CofinalOddNarrowReachedClockCm.work r ≤ cutoff k N - cutoff k N / 2 := by
  have hStrict : 2 * (B column : ℝ) + (margin : ℝ) / 2 < (BitYCutoffCm.coefficient (gen k) : ℝ) :=
    (Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock).2.2.1
  exact CofinalOddNarrowReachedClockCm.paying k reaches bound hStrict

/-! ### Section 3. Concrete Post-Narrow Certificates for Stage 4 (`NarrowMultiCertFields`,
`Paid`, `Snapshot`, `SurveyFit`, `FieldTrace`) -/

/-- Exact post-Narrow multi-rule & survey-item certificate fields matching
`Wave3GConcreteGoldenExecInstCm.ConcreteNarrowMultiCert` field-for-field (with
`savedBook it.job = shiftedBook grpBook`!). -/
structure NarrowMultiCertFields {N kFam : ℕ} [NeZero N]
    (F : Family N kFam) (grpBook : T) (rowCount : ℕ)
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) : Prop where
  archivesEq : NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems) =
    ms.flatMap Multi.archives
  belowWide : rowCount + (pastItems ++ frontItems).length ≤
    WideAuxJobInputCm.origin rowCount N
  itemCert : ∀ it ∈ pastItems ++ frontItems,
    2 ≤ it.job.archive.field ∧
    it.job.archive.field < kFam + 1 ∧
    CorrectedArchiveBookMountCm.savedBook it.job = shiftedBook grpBook ∧
    NativeReturnedBox.Box (LateUniformProbeFamily.width N) it.job.archive.point ∧
    ∀ (j : FieldSlot kFam),
      it.job.archive.field = slotID j →
      MainReturnedNormFactors.ValidNorm (F.proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom it.job)
  ruleCert : ∀ mRule ∈ ms,
    ∃ (jSrc : FieldSlot kFam) (cutoffSrc : ℕ),
      mRule.source.field = slotID jSrc ∧
      mRule.source.bulk = false ∧
      mRule.source.parent.Prime ∧
      ¬ mRule.source.parent ∣ N ∧
      mRule.source.parent ∣
        ReachedNarrowCRTArchiveRulesCm.magnitude
          (F.proposal jSrc).Q (F.proposal jSrc).r mRule.source ∧
      cutoffSrc ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      FifthPrintedGateWiring.accepts cutoffSrc
        (ReachedNarrowCRTArchiveRulesCm.magnitude
          (F.proposal jSrc).Q (F.proposal jSrc).r mRule.source / mRule.source.parent)
        mRule.source.rational.factors ∧
      (∀ a ∈ mRule.bulk,
        ∃ (jBlk : FieldSlot kFam) (cutoffBlk : ℕ),
          a.field = slotID jBlk ∧
          a.bulk = true ∧
          cutoffBlk ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
          FifthPrintedGateWiring.accepts cutoffBlk
            (ReachedNarrowCRTArchiveRulesCm.magnitude
              (F.proposal jBlk).Q (F.proposal jBlk).r a)
            a.rational.factors)

/-- Helper: `NarrowOddCertificateSurveyCm.rows` maps `archiveAt` to `Option.some` of `archives`. -/
theorem rows_map_archiveAt (xs : List NarrowOddCertificateSurveyCm.Item) :
    (NarrowOddCertificateSurveyCm.rows xs).map archiveAt =
      (NarrowOddCertificateSurveyCm.archives xs).map some := by
  simp only [NarrowOddCertificateSurveyCm.rows, NarrowOddCertificateSurveyCm.archives, List.map_map]
  rfl

/-- Recover exact `archives (pastItems ++ frontItems) = (firstMulti ++ laterMulti).flatMap Multi.archives`
directly from `CofinalOddTwoPassRationalReceiptCm.Finished.chronology` when `past = rows pastItems`
and `front = rows frontItems`! -/
theorem archivesEq_of_chronology
    {firstMulti laterMulti : List Multi}
    {pastItems frontItems : List NarrowOddCertificateSurveyCm.Item}
    (hChron : (NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems).map archiveAt =
      CofinalOddTwoPassRationalReceiptCm.views (firstMulti ++ laterMulti)) :
    NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems) =
      (firstMulti ++ laterMulti).flatMap Multi.archives := by
  have hLeft : (NarrowOddCertificateSurveyCm.rows pastItems ++
      NarrowOddCertificateSurveyCm.rows frontItems).map archiveAt =
      (NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems)).map some := by
    rw [List.map_append, rows_map_archiveAt, rows_map_archiveAt, ← List.map_append]
    simp only [NarrowOddCertificateSurveyCm.archives, List.map_append]
  rw [hLeft] at hChron
  exact List.map_injective_iff.mpr (Option.some_injective Archive) hChron

/-- Discharge `NarrowMultiCertFields` from committed `pastItems`/`frontItems` (on `shiftedBook grpBook`)
and per-rule `ReachedNarrowCRTGroupedReportsCm.ReportAt` witnesses! -/
theorem narrowMultiCert_from_commit_and_reports
    {N kFam : ℕ} [NeZero N] (F : Family N kFam) (grpBook : T) (rowCount : ℕ)
    (firstMulti laterMulti : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hChron : (NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems).map archiveAt =
      CofinalOddTwoPassRationalReceiptCm.views (firstMulti ++ laterMulti))
    (hBelowWide : rowCount + (pastItems ++ frontItems).length ≤
      WideAuxJobInputCm.origin rowCount N)
    (hItems : ∀ it ∈ pastItems ++ frontItems,
      2 ≤ it.job.archive.field ∧
      it.job.archive.field < kFam + 1 ∧
      CorrectedArchiveBookMountCm.savedBook it.job = shiftedBook grpBook ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width N) it.job.archive.point ∧
      ∀ (j : FieldSlot kFam),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm (F.proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job))
    (hReports : ∀ mRule ∈ firstMulti ++ laterMulti,
      ∃ (jSrc : FieldSlot kFam) (RSrc : BitYSource.Rank.Request N),
        mRule.source.field = slotID jSrc ∧
        mRule.source.bulk = false ∧
        mRule.source.parent.Prime ∧
        ¬ mRule.source.parent ∣ N ∧
        ReachedNarrowCRTGroupedReportsCm.ReportAt RSrc false mRule.source ∧
        RSrc.s.Q = (F.proposal jSrc).Q ∧
        RSrc.s.r = (F.proposal jSrc).r ∧
        RSrc.params.y ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
        (∀ a ∈ mRule.bulk,
          ∃ (jBlk : FieldSlot kFam) (RBlk : BitYSource.Rank.Request N),
            a.field = slotID jBlk ∧
            a.bulk = true ∧
            ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true a ∧
            RBlk.s.Q = (F.proposal jBlk).Q ∧
            RBlk.s.r = (F.proposal jBlk).r ∧
            RBlk.params.y ≤ FifthOwnRationalPopulation.rationalCutoff N)) :
    NarrowMultiCertFields F grpBook rowCount (firstMulti ++ laterMulti) pastItems frontItems := by
  refine ⟨archivesEq_of_chronology hChron, hBelowWide, hItems, ?_⟩
  intro mRule hm
  obtain ⟨jSrc, RSrc, hFld, hBlkF, hPr, hNdvd, hRep, hQ, hR, hCut, hBulk⟩ := hReports mRule hm
  obtain ⟨hDiv, hAcc⟩ := ReachedNarrowCRTGroupedReportsCm.source_report hRep
  rw [hQ, hR] at hDiv hAcc
  refine ⟨jSrc, RSrc.params.y, hFld, hBlkF, hPr, hNdvd, hDiv, hCut, hAcc, ?_⟩
  intro a ha
  obtain ⟨jBlk, RBlk, hBFld, hBTrue, hBRep, hBQ, hBR, hBCut⟩ := hBulk a ha
  have hBAcc : FifthPrintedGateWiring.accepts RBlk.params.y
      (ReachedNarrowCRTArchiveRulesCm.magnitude RBlk.s.Q RBlk.s.r a) a.rational.factors := by
    simpa [NarrowGroupedStripRationalSoundCm.divisor] using hBRep.checked
  rw [hBQ, hBR] at hBAcc
  exact ⟨jBlk, RBlk.params.y, hBFld, hBTrue, hBCut, hBAcc⟩

/-- Direct CRT `Paid` certificate for every selected Odd-Narrow `Multi` rule via
`CofinalCRTActualMultiReceiptsCm.paid`. -/
theorem narrowMulti_crt_paid {N kFam : ℕ} [NeZero N]
    (F : Family N kFam) (j : FieldSlot kFam) (ordinal : ℕ)
    (rs : List BulkMarkedReportBatchCm.Report) (src : BandShellRequestsCm.Request)
    {tickets : List BitTape.Row} {as : List Archive}
    (seen : CofinalOddSelectedArchiveReceiptCm.ordered rs src tickets as)
    {R : BitYSource.Rank.Request N}
    (sourceReach : ReachedNarrowCRTGroupedReportsCm.ReportAt R false src.archive)
    (sourceQ : R.s.Q = (F.proposal j).Q) (sourceR : R.s.r = (F.proposal j).r)
    (sourceRough : ∀ p : ℕ, p.Prime → p ≤ R.params.y → ¬ p ∣ N)
    (bulkReach : ∀ r ∈ rs, r.shell.archive.field = slotID j →
      ∃ S : BitYSource.Rank.Request N,
        ReachedNarrowCRTGroupedReportsCm.ReportAt S true r.shell.archive ∧
        S.s.Q = (F.proposal j).Q ∧ S.s.r = (F.proposal j).r ∧
        (∀ p : ℕ, p.Prime → p ≤ S.params.y → ¬ p ∣ N))
    (resident : src.archive.field = slotID j)
    (unit : IsUnit ((F.proposal j).Q : ZMod N))
    (prime : src.archive.parent.Prime) (targetRough : ¬ src.archive.parent ∣ N) :
    ReachedNarrowCRTRuleBookCm.Paid F
      ((⟨src.archive, NarrowOddLiveCommitCm.chosen src as⟩ : Multi).rule ordinal) :=
  CofinalCRTActualMultiReceiptsCm.paid F j ordinal rs src seen sourceReach sourceQ sourceR
    sourceRough bulkReach resident unit prime targetRough

/-- Build `CofinalMixedCoreLiveCm.Snapshot` on the post-Narrow mirrored store `m` directly from
Stage-3 `pastEnd`/`frontEnd`, Stage-1 probe books `M`/`W`/`A`, and Stage-2 trimmed `records`. -/
@[expose] def buildPostNarrowSnapshot {N : ℕ} (m : Store Tape Cell)
    (privateCount firstLo firstHi commonLo countCall : ℕ) (key M W A : T)
    (pastEnd frontEnd : List Public) (records : List (Record N))
    (pastRead : m CofinalPostNarrowArchiveCm.pastAt = (stream pastEnd).reverse)
    (frontRead : m CofinalPostNarrowArchiveCm.frontAt = (stream frontEnd).reverse)
    (mainRead : m CofinalPostNarrowProbeBooksCm.mainAt = tape M)
    (wideRead : m CofinalPostNarrowProbeBooksCm.wideAt = tape W)
    (narrowRead : m CofinalPostNarrowProbeBooksCm.narrowAt = tape A)
    (recipeFree : m CofinalPostNarrowRecipeSlotsCm.recipeContext = [])
    (rationalFree : m CofinalCRTResidentContextsCm.rationalHeader = [])
    (stockHeader : m CofinalWinningSurveyMountCm.maskAt = tape (Survey.state
      (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (stockRows : m CofinalPrepareReceiptsCm.stockReceipt =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) records).reverse)
    (original : m CofinalWinningRecoveryBootCm.original = Compact.bin N)
    (bootFree : CofinalRecoveryBootExecCm.Blank m)
    (cursor : m CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N firstLo firstHi key privateCount))
    (stamp : m CofinalWidePortsMountCm.stampAt =
      tape (.pair (num 1) (num (WideAuxJobInputCm.origin privateCount N))))
    (parityFree : m CofinalPostNarrowRulesCm.mixedAt = [])
    (seedModel : T) (seedA : ℕ) (seedFit : seedA < N)
    (seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA)
    (seedRead : m CofinalWinningMeasuredBootCm.seedSource = tape seedModel) :
    CofinalMixedCoreLiveCm.Snapshot N m where
  privateCount := privateCount
  firstLo := firstLo
  firstHi := firstHi
  commonLo := commonLo
  key := key
  M := M
  W := W
  A := A
  past := pastEnd
  frontier := frontEnd
  records := records
  countCall := countCall
  pastRead := pastRead
  frontRead := frontRead
  mainRead := mainRead
  wideRead := wideRead
  narrowRead := narrowRead
  recipeFree := recipeFree
  rationalFree := rationalFree
  stockHeader := stockHeader
  stockRows := stockRows
  original := original
  bootFree := bootFree
  cursor := cursor
  stamp := stamp
  parityFree := parityFree
  seedModel := seedModel
  seedA := seedA
  seedFit := seedFit
  seedPath := seedPath
  seedRead := seedRead

/-- Explicit finite survey-fit limit for any `CofinalMixedCoreLiveCm.Snapshot`. -/
@[expose] def postNarrowSurveyLimit {N : ℕ} {m : Store Tape Cell}
    (snap : CofinalMixedCoreLiveCm.Snapshot N m) : ℕ :=
  max (width (BandLowerDependenciesCm.bounds snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N)))
    (max snap.records.length.size
      (snap.records.foldr (fun r acc =>
        max acc (max (width (HistoryDemandSurveyCm.mainFrame snap.firstLo snap.firstHi r))
          (max (Survey.wr (HistoryDemandSurveyCm.mainKeys snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r))
            (HistoryDemandSurveyCm.mainFee snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r)))) 0))

private theorem le_foldr_max_nat {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ xs.foldr (fun a acc => max acc (f a)) 0
  | [], _, h => nomatch h
  | a :: xs, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_right _ _
    · exact (le_foldr_max_nat f xs x hmem).trans (le_max_left _ _)

/-- Every `CofinalMixedCoreLiveCm.Snapshot` automatically satisfies `SurveyFit` at
`postNarrowSurveyLimit snap` (with zero extra hypotheses!). -/
theorem buildPostNarrowSurveyFit {N : ℕ} {m : Store Tape Cell}
    (snap : CofinalMixedCoreLiveCm.Snapshot N m) :
    CofinalMixedCoreLiveCm.SurveyFit snap (postNarrowSurveyLimit snap) := by
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro r hr
  have hElem := le_foldr_max_nat
    (fun r => max (width (HistoryDemandSurveyCm.mainFrame snap.firstLo snap.firstHi r))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r))
        (HistoryDemandSurveyCm.mainFee snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r)))
    snap.records r hr
  have hElem' : max (width (HistoryDemandSurveyCm.mainFrame snap.firstLo snap.firstHi r))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r))
        (HistoryDemandSurveyCm.mainFee snap.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r)) ≤
      postNarrowSurveyLimit snap :=
    hElem.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨(le_max_left _ _).trans hElem',
    ((le_max_left _ _).trans (le_max_right _ _)).trans hElem',
    ((le_max_right _ _).trans (le_max_right _ _)).trans hElem'⟩

/-- Construct `CofinalWinningMixedCm.FieldTrace` for any family kind (`.main`, `.wide`, `.narrow`)
from Stage-1 archive receipts (`List.Forall₂ OutcomeR`, `header`, `archive`). -/
@[expose] def buildPostNarrowFieldTrace {N : ℕ} (m : Store Tape Cell)
    (kind : CofinalLiveFieldFamilyCm.Kind)
    (degree Q r cap : ℕ) (seed : T)
    (outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted degree)))
    (rows : List T)
    (typed : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong degree)) outs rows)
    (fit : rows.length ≤ cap)
    (header : ∃ sigma : ℕ, m (CofinalLiveFieldFamilyCm.source kind CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigma N degree Q r seed))
    (archive : m (CofinalLiveFieldFamilyCm.source kind CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil)) :
    CofinalWinningMixedCm.FieldTrace N m kind where
  degree := degree
  Q := Q
  r := r
  cap := cap
  seed := seed
  outs := outs
  rows := rows
  typed := typed
  fit := fit
  header := header
  archive := archive

/-! ### Section 4. Concrete Deterministic Post-Wide Narrow Reader (`narrowAfterWide`)
and Per-Band Miss / Clean-Hit Characterization -/

/-- Per-band deterministic output produced by one Odd-Narrow band reader. -/
structure BandReadOut where
  certs : List T
  bandReport : List Bool
  multis : List Multi
  items : List NarrowOddCertificateSurveyCm.Item

/-- Aggregated post-Wide two-pass Odd-Narrow output returned by `narrowAfterWide`. -/
structure NarrowAfterWideOut where
  narrowCerts : List (List T)
  report : List Bool
  firstMulti : List Multi
  laterMulti : List Multi
  pastItems : List NarrowOddCertificateSurveyCm.Item
  frontItems : List NarrowOddCertificateSurveyCm.Item

/-- Sequential reader executing bands `i .. m - 1` deterministically on `postWideCoins`. -/
@[expose] def readBandsFrom {m : ℕ} (bandReader : Fin m → Reader BandReadOut) :
    (i : ℕ) → Reader (List BandReadOut)
  | j =>
    if h : j < m then
      (bandReader ⟨j, h⟩).bind fun out =>
        (readBandsFrom bandReader (j + 1)).bind fun rest =>
          .done (out :: rest)
    else
      .done []
termination_by j => m - j

/-- Assemble `NarrowAfterWideOut` from the list of per-band outputs (band 0 supplies
`firstMulti`, remaining bands supply `laterMulti`; last band's items form `frontItems`
and earlier bands' items form `pastItems` matching the two-pass roll). -/
@[expose] def assembleNarrowAfterWide (outs : List BandReadOut) : NarrowAfterWideOut :=
  match outs with
  | [] => ⟨[], [], [], [], [], []⟩
  | b0 :: rest =>
    let allItems := (b0 :: rest).map BandReadOut.items
    let past := allItems.dropLast.flatten
    let front := allItems.getLast (List.cons_ne_nil _ _)
    ⟨(b0 :: rest).map BandReadOut.certs,
     (b0 :: rest).flatMap BandReadOut.bandReport,
     b0.multis,
     rest.flatMap BandReadOut.multis,
     past,
     front⟩

/-- Deterministic post-Wide Narrow coin reader `narrowAfterWide`: reads all `m` descending
bands sequentially and returns `NarrowAfterWideOut` together with the remaining coin suffix
`remCoins` entering Stage 4! -/
@[expose] def narrowAfterWide {m : ℕ} (bandReader : Fin m → Reader BandReadOut) :
    Reader NarrowAfterWideOut :=
  (readBandsFrom bandReader 0).bind fun outs => .done (assembleNarrowAfterWide outs)

/-- Exact depth bound for `readBandsFrom` when each band reader has depth `≤ bandCap`. -/
theorem readBandsFrom_depth_le {m : ℕ} (bandReader : Fin m → Reader BandReadOut) (bandCap : ℕ)
    (hCap : ∀ i : Fin m, (bandReader i).depth ≤ bandCap) :
    ∀ j : ℕ, (readBandsFrom bandReader j).depth ≤ (m - j) * bandCap := by
  intro j
  induction h : m - j generalizing j with
  | zero =>
    have hGe : ¬ j < m := by omega
    rw [readBandsFrom, dite_eq_right hGe]
    simp [Reader.depth]
  | succ d ih =>
    have hLt : j < m := by omega
    rw [readBandsFrom, dite_eq_left hLt]
    have hNext : m - (j + 1) = d := by omega
    have hIH := ih (j + 1) hNext
    have hStep : ((bandReader ⟨j, hLt⟩).bind fun out =>
        (readBandsFrom bandReader (j + 1)).bind fun rest => .done (out :: rest)).depth ≤
        (bandReader ⟨j, hLt⟩).depth + d * bandCap := by
      apply Wave3GConcreteGoldenStage3InstCm.reader_depth_bind_reachable
        (bandReader ⟨j, hLt⟩) _ (d * bandCap) (fun _ => True) (fun _ _ => trivial)
      intro out _
      have hInner := Wave3GConcreteGoldenStage3InstCm.reader_depth_bind_reachable
        (readBandsFrom bandReader (j + 1)) (fun rest => .done (out :: rest)) 0
        (fun _ => True) (fun _ _ => trivial) (fun _ _ => le_rfl)
      omega
    calc _ ≤ (bandReader ⟨j, hLt⟩).depth + d * bandCap := hStep
      _ ≤ bandCap + d * bandCap := Nat.add_le_add_right (hCap ⟨j, hLt⟩) _
      _ = (d + 1) * bandCap := by rw [Nat.succ_mul, Nat.add_comm]

/-- Depth bound for `narrowAfterWide`: `(narrowAfterWide bandReader).depth ≤ m * bandCap`. -/
theorem narrowAfterWide_depth_le {m : ℕ} (bandReader : Fin m → Reader BandReadOut) (bandCap : ℕ)
    (hCap : ∀ i : Fin m, (bandReader i).depth ≤ bandCap) :
    (narrowAfterWide bandReader).depth ≤ m * bandCap := by
  unfold narrowAfterWide
  have h1 := Wave3GConcreteGoldenStage3InstCm.reader_depth_bind_reachable
    (readBandsFrom bandReader 0) (fun outs => .done (assembleNarrowAfterWide outs)) 0
    (fun _ => True) (fun _ _ => trivial) (fun _ _ => le_rfl)
  have h2 := readBandsFrom_depth_le bandReader bandCap hCap 0
  simp only [Nat.sub_zero] at h2
  omega

/-- General coin-prefix consumption theorem for any `FairStoppedSuffix.Reader`:
if `r.read bs = some (a, rem)`, then `∃ c, bs = c ++ rem ∧ c.length ≤ r.depth`. -/
theorem reader_read_prefix_le {α : Type} :
    ∀ (r : Reader α) (bs : List Bool) (a : α) (rem : List Bool),
      r.read bs = some (a, rem) → ∃ c : List Bool, bs = c ++ rem ∧ c.length ≤ r.depth
  | .done x, bs, a, rem, h => by
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.2], by simp [Reader.depth]⟩
  | .draw _ _, [], _, _, h => by
    simp [Reader.read] at h
  | .draw l r, false :: bs, a, rem, h => by
    simp only [Reader.read] at h
    obtain ⟨c, hc, hlen⟩ := reader_read_prefix_le l bs a rem h
    refine ⟨false :: c, by simp [hc], ?_⟩
    simp only [List.length_cons, Reader.depth]
    have : l.depth ≤ max l.depth r.depth := le_max_left _ _
    omega
  | .draw l r, true :: bs, a, rem, h => by
    simp only [Reader.read] at h
    obtain ⟨c, hc, hlen⟩ := reader_read_prefix_le r bs a rem h
    refine ⟨true :: c, by simp [hc], ?_⟩
    simp only [List.length_cons, Reader.depth]
    have : r.depth ≤ max l.depth r.depth := le_max_right _ _
    omega

/-- Coin-consumption characterization for `narrowAfterWide`: when `narrowAfterWide` succeeds on
`postWideCoins` returning `(res, remCoins)`, there is a consumed prefix `cNar` with
`postWideCoins = cNar ++ remCoins` and `cNar.length ≤ m * bandCap`. -/
theorem narrowAfterWide_read_coins {m : ℕ} (bandReader : Fin m → Reader BandReadOut) (bandCap : ℕ)
    (hCap : ∀ i : Fin m, (bandReader i).depth ≤ bandCap)
    (postWideCoins remCoins : List Bool) (res : NarrowAfterWideOut)
    (hRead : (narrowAfterWide bandReader).read postWideCoins = some (res, remCoins)) :
    ∃ cNar : List Bool, postWideCoins = cNar ++ remCoins ∧ cNar.length ≤ m * bandCap := by
  obtain ⟨cNar, hEq, hLen⟩ := reader_read_prefix_le (narrowAfterWide bandReader) postWideCoins res remCoins hRead
  exact ⟨cNar, hEq, hLen.trans (narrowAfterWide_depth_le bandReader bandCap hCap)⟩

/-- Exact relation between `LaterBandTargetLatchCm.missed` and per-target miss bits:
`missed report = false ↔ ∀ b ∈ report, b = true`. -/
theorem missed_eq_false_iff (report : List Bool) :
    missed report = false ↔ ∀ b ∈ report, b = true := by
  have hClear := LaterBandTargetLatchCm.clear_iff report
  constructor
  · intro h
    apply hClear.mp
    simp [LaterBandTargetLatchCm.latch, h]
  · intro h
    have hL := hClear.mpr h
    cases hm : missed report with
    | false => rfl
    | true => simp [LaterBandTargetLatchCm.latch, hm] at hL

/-- Exact relation between `NarrowOddTargetCommitQueueCm.missed (readable slots)` and
`NarrowOddTargetLookupCm.first` hitting every target: if every slot is `some c`, the commit
queue never sets the miss latch! -/
theorem commitQueue_missed_false_of_all_some :
    ∀ (slots : List (Option Certificate)),
      (∀ s ∈ slots, s.isSome = true) →
      NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) = false
  | [], _ => rfl
  | none :: _, h => by
    have := h none List.mem_cons_self
    simp at this
  | some c :: rest, h => by
    have hTail := commitQueue_missed_false_of_all_some rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
    change (!NarrowOddTargetCommitQueueCm.retained (NarrowOddTargetRowsCm.raw (some c)) ||
      NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable rest)) = false
    rw [hTail]
    rfl

/-- Per-band clean-hit to zero-miss bridge via `NarrowOddSameWordCleanHitCm.same_word`:
if for every target `q ∈ targets`, the stock clean event holds on a valid band form & source/bulk
mount, then `targets.map (fun q => NarrowOddTargetLookupCm.first q (options sources hits))` has
every slot `isSome = true` and `NarrowOddTargetCommitQueueCm.missed = false`! -/
theorem narrowBand_no_miss_of_same_word_clean
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n Q r lower upper w b M W D B i work : ℕ}
    (f : FieldIncidences.Form (n + 2))
    (points : Finset (ℕ × ℕ)) (xs : List (Option ℤ))
    (ready : (ℕ × ℕ) → Option ℤ → Prop) (missing : (ℕ × ℕ) → ℕ → List (Option ℤ) → Prop)
    (sources : List BandShellRequestsCm.Request) (bulk : List BulkMarkedRadixCm.Entry)
    (hits : List (List Archive)) (targets : List ℕ)
    (trace : NarrowOddSourceQueueCm.Trace w b M W D B bulk i sources hits work)
    (bounded : ∀ src ∈ sources, ∀ pe ∈ src.archive.algebraic.factors, pe.1 ≤ src.upper)
    (lowerOnTape : ∀ src ∈ sources, src.lower = lower)
    (mountSource : ∀ tgt ∈ targets, ∀ v ∈ points, ∀ z,
      Wave3GPhysicalSourceObs.observe (Q := Q) (r := r) f v xs = some z →
      Wave3GPhysicalSourceObs.ordinary upper (some z) → ready v (some z) →
      Nonempty (NarrowNativeShellCoverageCm.Source
        (MainParentChildIncidences.tapeForm Q r f xs) lower upper tgt v sources))
    (mountBulk : ∀ tgt ∈ targets, ∀ v ∈ points, ∀ z,
      Wave3GPhysicalSourceObs.observe (Q := Q) (r := r) f v xs = some z →
      ∀ src : NarrowNativeShellCoverageCm.Source
        (MainParentChildIncidences.tapeForm Q r f xs) lower upper tgt v sources,
      ∀ q ∈ Wave3GPhysicalSourceObs.tags (NarrowNonemptyShellDebit.shell lower upper) (some z),
        ¬ missing v q xs → ∃ e ∈ bulk, e.tag = BandShellRequestsCm.address src.request q)
    (stock : 0 < StrongConcentration.total points
      (Wave3GAnchorRetention.cleanBit (Wave3GPhysicalSourceObs.observe (Q := Q) (r := r) f)
        (fun v z => Wave3GPhysicalSourceObs.ordinary upper z ∧ ready v z ∧
          (Wave3GPhysicalSourceObs.tags (NarrowNonemptyShellDebit.shell lower upper) z).Nonempty)
        (fun _ z => Wave3GPhysicalSourceObs.tags (NarrowNonemptyShellDebit.shell lower upper) z)
        missing) xs) :
    let slots := targets.map (fun tgt =>
      NarrowOddTargetLookupCm.first tgt (NarrowOddHistoryEvidenceCm.options sources hits))
    (∀ s ∈ slots, s.isSome = true) ∧
    NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) = false := by
  intro slots
  have hAll : ∀ s ∈ slots, s.isSome = true := by
    intro s hs
    obtain ⟨tgt, hTgt, rfl⟩ := List.mem_map.mp hs
    obtain ⟨c, hc⟩ := NarrowOddSameWordCleanHitCm.same_word rh grh f points xs ready missing
      sources bulk hits trace bounded lowerOnTape (mountSource tgt hTgt) (mountBulk tgt hTgt) stock
    simp [hc]
  exact ⟨hAll, commitQueue_missed_false_of_all_some slots hAll⟩

/-- Band-level miss probability transfer directly via `NarrowOddSameWordCleanHitCm.transfer`. -/
theorem narrowBand_miss_prob_transfer {Ω : Type} (law : FiniteExpectation.Law Ω) (q : ℕ)
    (source : Ω → List BandShellRequestsCm.Request) (hits : Ω → List (List Archive))
    (clean reportGap : Ω → Prop)
    (realized : ∀ w ∈ law.support, clean w → ¬ reportGap w →
      ∃ c, NarrowOddTargetLookupCm.first q
        (NarrowOddHistoryEvidenceCm.options (source w) (hits w)) = some c) :
    law.prob (fun w => NarrowOddTargetLookupCm.first q
        (NarrowOddHistoryEvidenceCm.options (source w) (hits w)) = none) ≤
      law.prob (fun w => ¬ clean w) + law.prob reportGap :=
  NarrowOddSameWordCleanHitCm.transfer law q source hits clean reportGap realized

end Wave3GConcreteGoldenOddNarrowReachCm

#print axioms Wave3GConcreteGoldenOddNarrowReachCm.singleBand_callback_exec
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.singleBand_commit_trace_exec
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.handoff_ready_eq
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.first_rolled_exact
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.buildOddNarrowReach
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.twoPass_oddNarrow_exec_and_finished
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.historyPort_inl_eq_historyAt
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.returned_oddNarrow_stage4_ports
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.singleBand_callback_work_rate
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.oddNarrow_scheduled_band_rate
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.oddNarrow_reach_work_rate
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.oddNarrow_room_paying_eventual
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.rows_map_archiveAt
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.archivesEq_of_chronology
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowMultiCert_from_commit_and_reports
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowMulti_crt_paid
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.buildPostNarrowSnapshot
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.buildPostNarrowSurveyFit
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.buildPostNarrowFieldTrace
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.readBandsFrom_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowAfterWide_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.reader_read_prefix_le
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowAfterWide_read_coins
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.missed_eq_false_iff
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.commitQueue_missed_false_of_all_some
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowBand_no_miss_of_same_word_clean
#print axioms Wave3GConcreteGoldenOddNarrowReachCm.narrowBand_miss_prob_transfer
