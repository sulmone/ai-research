/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenPhysReadersCm
public import NarrowHistoryProducerCm
public import NarrowPaidGroupCensusCm
public import NarrowOrderedGroupReaderCm
public import NarrowOrderedGroupDepthCm
public import NarrowLiveGroupedPacketReaderCm
public import NarrowOddOrdinarySupplyCm
public import NarrowBandTargetFencesCm
public import NarrowOddTargetDenseSupplyCm
public import NarrowOddTargetCommitQueueCm
public import NarrowOddHistoryCallbackCm
public import CofinalOddLiveRationalOrderCm
public import CofinalOddTwoPassRationalReceiptCm
public import NarrowGroupedStripOriginCm
public import ReachedNarrowCRTGroupedReportsCm
public import CofinalWideFirstHistoryCm
public import ReachedNarrowCRTHistoryPublicCm
public import NarrowFieldShellPassCm
public import NarrowOrdinalPlanMountCm
public import NarrowPacketShellPassCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningDriverCm
public import CorrectedRuntimeBandQueueCm
public import NarrowHistoryShellMountCm
import all NarrowFieldPacketRequestsCm
import all NarrowHistoryBandWireMountCm
import all NarrowShellWindowQueueCm
import all NarrowBulkJoinInputCm
import all NarrowHistoryWidthMountCm
import all CorrectedBandTargetQueueCm
import all HistoryDemandEmitCm
import all NarrowBandShellsCm
import all BulkMarkedBatchJoinCm
import all AddressPoolCm
import all CofinalGroupedAuxCm
import all RadixCompletionRecoveryCm
import all AuxiliaryFromPlanCm

@[expose] public section

/-! Concrete Per-Band & Multi-Band Odd-Narrow Execution, Post-`install` Store Wiring,
`TwoPassOddNarrowData` Fold, `NarrowMultiCertFields` Discharge, and Room Work-Rate Bounds
(`Wave3GConcreteGoldenOddNarrowBandExecCm`):

1. Automatic finite fitting bounds (`bandDemandCap`, `bandRequestCap`, `sourceFencesCap`,
   `ordReportCap`, `denseRowCap`, `denseByteCap`, `extraSpaceCap`, `bandSpaceCap`, `workerCleanCap`).
2. Concrete single-band shell pass (`buildSingleBandFieldPass` via `NarrowOrdinalPlanMountCm`,
   `NarrowOrderedGroupReaderCm` / `NarrowPaidGroupCensusCm.Actual`, `NarrowPacketShellPassCm`,
   `NarrowFieldShellPassCm`, `NarrowShellWindowQueueCm`) and full producer prefix
   (`buildSingleBandProducerExec` via `HistoryOpenedBandCm.run`, `NarrowHistoryDenseSearchCm.prepared`,
   `NarrowHistoryProducerCm.literal_ready`, `NarrowBandShellsCm.reached`, `NarrowHistoryBulkInputCm.reached`,
   and `NarrowHistoryProducerCm.produced`).
3. Concrete single-band `SingleBandOddCallbackInputs` constructor (`buildSingleBandOddCallbackInputs`),
   exact store identity `finalStore_eq_returned`, `singleBand_exec_and_band`
   (`NarrowOddHistoryCallbackCm.fixed true` + `NarrowOddCommittedHistoryCm.Added` +
   `CofinalOddLiveRationalOrderCm.Band`), and `singleBand_scheduled_work_rate`
   (`Rate (2 * B column + margin / 2)`).
4. Post-`CofinalWideFirstHistoryCm.install` driver store wiring (`mInst_hStartOn`, `mInst_hOutBlank`,
   `mInst_seed_ledger`) from Stage 2's `mPrep` through Stage 3 Wide (`mWide`) and `install`.
5. Multi-band fold (`buildLaterChain`, `buildConcreteTwoPassOddNarrow`) producing
   `d : TwoPassOddNarrowData (u * v)` (with `d.front ++ d.back` aligned with `narrowAfterWide`),
   `NarrowMultiCertFields` (via `NarrowGroupedStripOriginCm` / `ReachedNarrowCRTGroupedReportsCm.reached`),
   and `concreteTwoPass_work_rate` + `concreteTwoPass_room_paying_eventual`
   (`Rate (2 * B column + margin / 2)`). -/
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
open NarrowHistoryShellMountCm (select)
open private stepState from NarrowFieldPacketRequestsCm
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

/-! ### Section 1. Automatic Finite Fitting Bounds -/

private theorem le_foldr_max_nat {α : Type} (f : α → ℕ) (base : ℕ) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ xs.foldr (fun a acc => max acc (f a)) base
  | [], _, h => nomatch h
  | a :: xs, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_right _ _
    · exact (le_foldr_max_nat f base xs x hmem).trans (le_max_left _ _)

private theorem base_le_foldr_max_nat {α : Type} (f : α → ℕ) (base : ℕ) :
    ∀ (xs : List α), base ≤ xs.foldr (fun a acc => max acc (f a)) base
  | [] => le_rfl
  | _ :: xs => (base_le_foldr_max_nat f base xs).trans (le_max_left _ _)

/-- Automatic demand-survey cap `M` for `HistoryOpenedBandCm.run`. -/
def bandDemandCap {N : ℕ} (j : Job) (firstLo firstHi : ℕ)
    (main : List (Record N)) (past front : List Public) : ℕ :=
  let base := max (width (BandLowerDependenciesCm.bounds j.lower j.upper))
    (main.length + (past ++ front).length).size
  let mCap := main.foldr (fun r acc =>
    max acc (max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys j.lower j.upper r))
        (HistoryDemandSurveyCm.mainFee j.lower j.upper r)))) base
  (past ++ front).foldr (fun r acc =>
    max acc (max (width (CorrectedPublicLowerDemandCm.frame r))
      (max (Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r))
        (CorrectedPublicLowerDemandCm.quote j.lower j.upper r)))) mCap

theorem bandDemandCap_fits {N : ℕ} (j : Job) (firstLo firstHi : ℕ)
    (main : List (Record N)) (past front : List Public) :
    let M := bandDemandCap j firstLo firstHi main past front
    width (BandLowerDependenciesCm.bounds j.lower j.upper) ≤ M ∧
    (main.length + (past ++ front).length).size ≤ M ∧
    (∀ r ∈ main, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys j.lower j.upper r) ≤ M ∧
      HistoryDemandSurveyCm.mainFee j.lower j.upper r ≤ M) ∧
    (∀ r ∈ past ++ front, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ M ∧
      CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ M) := by
  intro M
  let base := max (width (BandLowerDependenciesCm.bounds j.lower j.upper))
    (main.length + (past ++ front).length).size
  let mCap := main.foldr (fun r acc =>
    max acc (max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys j.lower j.upper r))
        (HistoryDemandSurveyCm.mainFee j.lower j.upper r)))) base
  have hBaseM : base ≤ mCap := base_le_foldr_max_nat _ base main
  have hMCapM : mCap ≤ M := base_le_foldr_max_nat _ mCap (past ++ front)
  refine ⟨(le_max_left _ _).trans (hBaseM.trans hMCapM),
    (le_max_right _ _).trans (hBaseM.trans hMCapM), ?_, ?_⟩
  · intro r hr
    have h := (le_foldr_max_nat (fun r => max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys j.lower j.upper r))
        (HistoryDemandSurveyCm.mainFee j.lower j.upper r))) base main r hr).trans hMCapM
    exact ⟨(le_max_left _ _).trans h,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  · intro r hr
    have h := le_foldr_max_nat (fun r => max (width (CorrectedPublicLowerDemandCm.frame r))
      (max (Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r))
        (CorrectedPublicLowerDemandCm.quote j.lower j.upper r))) mCap (past ++ front) r hr
    exact ⟨(le_max_left _ _).trans h,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

/-- Automatic request-formatter cap `M` for `NarrowBandHistoryRequestCm.fits`. -/
def bandRequestCap (band : Window) (requests : List (List ℕ)) : ℕ :=
  let w := AnchorBandBody.codeWidth requests
  let ts := BandTargetWindowFramesCm.windows band (BandDemandTargetMountCm.keys requests)
  let hw := NarrowBandWindowRequestsCm.demand_fits requests
  let hCount : 0 + ts.length ≤ 2 ^ w := by
    simpa only [ts, w, BandTargetWindowFramesCm.windows, List.length_map, Nat.zero_add] using hw.1.le
  let hKeys : ∀ t ∈ ts, t.prime < 2 ^ w := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact hw.2 p hp
  (NarrowBandWindowRequestsCm.jobs w 0 ts hCount hKeys).foldr (fun j acc =>
    max acc (max (NarrowBandWindowRequestsCm.room j)
      (max (width (NarrowBandWindowRequestsCm.input j))
        (max (width (NarrowBandWindowRequestsCm.context w j.index))
          (max (width (NarrowBandWindowRequestsCm.context w (j.index + 1)))
            (NarrowBandWindowRequestsCm.output j).length))))) 0

theorem bandRequestCap_fits (band : Window) (requests : List (List ℕ)) :
    NarrowBandHistoryRequestCm.fits band requests (bandRequestCap band requests) := by
  let w := AnchorBandBody.codeWidth requests
  intro j hj
  have h := le_foldr_max_nat (fun j : NarrowBandWindowRequestsCm.Job =>
    max (NarrowBandWindowRequestsCm.room j)
      (max (width (NarrowBandWindowRequestsCm.input j))
        (max (width (NarrowBandWindowRequestsCm.context w j.index))
          (max (width (NarrowBandWindowRequestsCm.context w (j.index + 1)))
            (NarrowBandWindowRequestsCm.output j).length)))) 0 _ j hj
  exact ⟨(le_max_left _ _).trans h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h,
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h⟩

/-- Automatic fence cap `U` for `NarrowOddOrdinarySupplyCm.reached`. -/
def sourceFencesCap (w : ℕ) (source : List BandShellRequestsCm.Request)
    (total : NarrowSourceRepliesFencesCm.span source < 2 ^ w) : ℕ :=
  (NarrowSourceRepliesFencesCm.boundedJobs w 0 source (by simpa using total)).foldr (fun j acc =>
    max acc (max (NarrowOddSourceFencesCm.fullRoom j)
      (max (width (NarrowSourceRepliesFencesCm.input j))
        (max (width (NarrowSourceRepliesFencesCm.context j))
          (max (width (NarrowSourceRepliesFencesCm.endContext j))
            (NarrowOddSourceFencesCm.output j).length))))) 0

theorem sourceFencesCap_fits (w : ℕ) (source : List BandShellRequestsCm.Request)
    (total : NarrowSourceRepliesFencesCm.span source < 2 ^ w) :
    let U := sourceFencesCap w source total
    ∀ j ∈ NarrowSourceRepliesFencesCm.boundedJobs w 0 source (by simpa using total),
      NarrowOddSourceFencesCm.fullRoom j ≤ U ∧
      width (NarrowSourceRepliesFencesCm.input j) ≤ U ∧
      width (NarrowSourceRepliesFencesCm.context j) ≤ U ∧
      width (NarrowSourceRepliesFencesCm.endContext j) ≤ U ∧
      (NarrowOddSourceFencesCm.output j).length ≤ U := by
  intro U j hj
  have h := le_foldr_max_nat (fun j : NarrowSourceRepliesFencesCm.Job =>
    max (NarrowOddSourceFencesCm.fullRoom j)
      (max (width (NarrowSourceRepliesFencesCm.input j))
        (max (width (NarrowSourceRepliesFencesCm.context j))
          (max (width (NarrowSourceRepliesFencesCm.endContext j))
            (NarrowOddSourceFencesCm.output j).length)))) 0 _ j hj
  exact ⟨(le_max_left _ _).trans h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h,
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans h⟩

/-- Automatic ordinary-report cap `M` for `NarrowOddOrdinarySupplyCm.reached`. -/
def ordReportCap (w : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report) : ℕ :=
  ordinary.foldr (fun r acc =>
    max acc (max (BulkMarkedReportBatchCm.visits r)
      (max (width (BulkMarkedReportBatchCm.input r))
        (max (width (num w)) (BulkMarkedReportBatchCm.output r).length)))) 0

theorem ordReportCap_fits (w : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report)
    (hw : ∀ r ∈ ordinary, r.width = w) :
    let M := ordReportCap w ordinary
    ∀ r ∈ ordinary, r.width = w ∧ BulkMarkedReportBatchCm.visits r ≤ M ∧
      width (BulkMarkedReportBatchCm.input r) ≤ M ∧ width (num w) ≤ M ∧
      (BulkMarkedReportBatchCm.output r).length ≤ M := by
  intro M r hr
  have h := le_foldr_max_nat (fun r : BulkMarkedReportBatchCm.Report =>
    max (BulkMarkedReportBatchCm.visits r)
      (max (width (BulkMarkedReportBatchCm.input r))
        (max (width (num w)) (BulkMarkedReportBatchCm.output r).length))) 0 ordinary r hr
  exact ⟨hw r hr, (le_max_left _ _).trans h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h,
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h⟩

/-- Automatic cap `M` for `NarrowOddTargetDenseSupplyCm.reached`. -/
def denseRowCap (jobs : List NarrowOddTargetRowsCm.Job) : ℕ :=
  jobs.foldr (fun j acc =>
    max acc (max (NarrowOddTargetRowsCm.room j)
      (max (width (NarrowOddTargetRowsCm.input j))
        (max (width (NarrowOddTargetRowsCm.context j))
          (NarrowOddTargetRowsCm.output j).length)))) 0

theorem denseRowCap_fits (w : ℕ) (jobs : List NarrowOddTargetRowsCm.Job)
    (hw : ∀ j ∈ jobs, j.width = w) :
    let M := denseRowCap jobs
    ∀ j ∈ jobs, j.width = w ∧ NarrowOddTargetRowsCm.room j ≤ M ∧
      width (NarrowOddTargetRowsCm.input j) ≤ M ∧
      width (NarrowOddTargetRowsCm.context j) ≤ M ∧
      (NarrowOddTargetRowsCm.output j).length ≤ M := by
  intro M j hj
  have h := le_foldr_max_nat (fun j : NarrowOddTargetRowsCm.Job =>
    max (NarrowOddTargetRowsCm.room j)
      (max (width (NarrowOddTargetRowsCm.input j))
        (max (width (NarrowOddTargetRowsCm.context j))
          (NarrowOddTargetRowsCm.output j).length))) 0 jobs j hj
  exact ⟨hw j hj, (le_max_left _ _).trans h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h,
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h⟩

/-- Automatic byte/width cap `b` for `NarrowOddTargetDenseSupplyCm.reached`. -/
def denseByteCap (cs : List (Option Certificate)) (targets : List ℕ) : ℕ :=
  let b1 := (NarrowOddTargetRowsCm.rows cs).foldr (fun r acc => max acc r.2.length) 0
  (NarrowOddTargetLookupCm.slots cs targets).foldr (fun t acc => max acc (width (t.getD .nil))) b1

theorem denseByteCap_fits (cs : List (Option Certificate)) (targets : List ℕ) :
    let b := denseByteCap cs targets
    (∀ r ∈ NarrowOddTargetRowsCm.rows cs, r.2.length ≤ b) ∧
    (∀ t ∈ NarrowOddTargetLookupCm.slots cs targets, width (t.getD .nil) ≤ b) := by
  intro b
  let b1 := (NarrowOddTargetRowsCm.rows cs).foldr (fun r acc => max acc r.2.length) 0
  have hb1 : b1 ≤ b := base_le_foldr_max_nat (fun t : Option T => width (t.getD .nil)) b1 _
  exact ⟨fun r hr => (le_foldr_max_nat (fun r : BitTape.Row => r.2.length) 0 _ r hr).trans hb1,
    fun t ht => le_foldr_max_nat (fun t : Option T => width (t.getD .nil)) b1 _ t ht⟩

/-- Automatic `Extra` scratch-tape length cap for `SingleBandOddCallbackInputs`. -/
def extraSpaceCap (m : Store NarrowOddHistoryCallbackCm.Tape Cell) : ℕ :=
  Finset.univ.sup (fun i : Extra => (m (.inr i)).length)

theorem extraSpaceCap_le (m : Store NarrowOddHistoryCallbackCm.Tape Cell) :
    ∀ i : Extra, (m (.inr i)).length ≤ extraSpaceCap m :=
  fun i => Finset.le_sup (f := fun i : Extra => (m (.inr i)).length) (Finset.mem_univ i)

/-- Automatic `NarrowHistoryShellMountCm.Band` scratch-tape length cap. -/
def bandSpaceCap (m : Store NarrowHistoryShellMountCm.Tape Cell) : ℕ :=
  Finset.univ.sup (fun i : NarrowHistoryShellMountCm.Band => (m (.inr i)).length)

theorem bandSpaceCap_le (m : Store NarrowHistoryShellMountCm.Tape Cell) :
    ∀ i : NarrowHistoryShellMountCm.Band, (m (.inr i)).length ≤ bandSpaceCap m :=
  fun i => Finset.le_sup (f := fun i : NarrowHistoryShellMountCm.Band => (m (.inr i)).length) (Finset.mem_univ i)

/-- Automatic `NarrowShellWindowQueueCm.cleanup` cap on `NarrowShellWindowQueueCm.Worker`. -/
def workerCleanCap (done : Store NarrowShellWindowQueueCm.Worker Cell) : ℕ :=
  Finset.univ.sup (fun p : NarrowShellWindowQueueCm.Worker => (NarrowShellWindowQueueCm.cleared done p).length)

theorem workerCleanCap_fits (done : Store NarrowShellWindowQueueCm.Worker Cell) :
    NarrowShellWindowQueueCm.cleanup done (workerCleanCap done) :=
  fun p _ => Finset.le_sup
    (f := fun p : NarrowShellWindowQueueCm.Worker => (NarrowShellWindowQueueCm.cleared done p).length)
    (Finset.mem_univ p)

/-! ### Section 2. Concrete Single-Band Shell Pass & Producer Prefix Execution -/

/-- Concrete single-window / single-pass execution for `NarrowShellWindowQueueCm.lapKind k`
directly from Stage-1's GroupedAux archive `s` (`hTypedGrp`, `hArchive`), a `NarrowFieldPlanWalkCm`
run, `NarrowOrderedGroupReaderCm.reached` / `NarrowPaidGroupCensusCm.Actual` on the pass's coins,
and `NarrowPacketShellPassCm.continued`. -/
theorem buildSingleBandFieldPass
    {N nGrp L C rawRoom : ℕ}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k : NarrowFieldPacketRequestsCm.Kind)
    (s : Store FreshSetupEntryCm.Tape Cell) (win : Window) (ws : List Window) (prior : List Cell)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    (MOrd : ℕ)
    (hOrdFit : NarrowOrdinalPlanMountCm.fits MOrd (AcceptedFieldArchiveCm.accepted outsGrp).length rowsGrp)
    (planOuts : List NarrowFieldPlanWalkCm.Outcome)
    (hPlanWalk : NarrowFieldPlanWalkCm.block.Exec
      (NarrowFieldPlanWalkCm.start s win (List.range (AcceptedFieldArchiveCm.accepted outsGrp).length))
      (NarrowFieldPlanWalkCm.done s win planOuts)
      (NarrowFieldPlanWalkCm.price win planOuts))
    (js : List NarrowFieldPacketRequestsCm.Job)
    (hPlanMatches : NarrowOrdinalPlanMountCm.done s win planOuts NarrowOrdinalPlanMountCm.resultAt =
      NarrowFieldPacketRequestsCm.unopened js NarrowFieldPacketRequestsCm.pendingAt)
    (plans : List (@NarrowOrderedGroupReaderCm.Plan N NarrowPacketGroupedPassCm.entry
      (NarrowGroupedStripTranscriptCm.scheduledCap N k) L C rawRoom))
    {fair : Stream} {word : List Bool}
    (hCovered : Draw.Covers fair 0 word)
    (hSlots : (NarrowGroupedStripTranscriptCm.scheduledCap N k).size ≤ C)
    (hValid : NarrowAddressRunsCm.Valid none (plans.map NarrowOrderedGroupReaderCm.Plan.group))
    (hFrames : batch id (js.map (fun j => j.request k)) =
      batch NarrowGroupFramesCm.template (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)))
    (hHorizon : NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry
      (NarrowPacketGroupedPassCm.bulk k) N L C (NarrowGroupedStripTranscriptCm.scheduledCap N k) rawRoom
      plans.length (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)).length ≤
      word.length)
    (lo hi MShell : ℕ)
    (rs : List (Option BandShellRequestsCm.Request))
    (hOutDecode : ∀ out tail,
      (NarrowOrderedGroupReaderCm.reader rh grh (NarrowPacketGroupedPassCm.bulk k) plans).read word =
        some (out, tail) →
      NarrowPacketGroupedPassCm.bank (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished js) k)
        (NarrowGroupedPassCm.finished
          (NarrowGroupFramesCm.last none (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)))
          (NarrowGroupedStripTranscriptCm.scheduledCap N k) (out ++ []))
        NarrowPacketGroupedPassCm.output = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw))
    (hShellFit : NarrowPacketShellPassCm.fits lo hi MShell rs) :
    let cap := NarrowGroupedStripTranscriptCm.scheduledCap N k
    let b := BandLowerDependenciesCm.bounds lo hi
    ∃ tail used paid wire,
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      (NarrowShellWindowQueueCm.lapKind k).Exec
        (NarrowShellWindowQueueCm.place s b cap (win :: ws) prior)
        (NarrowShellWindowQueueCm.place s b cap ws (batch BandShellRequestsCm.input (rs.filterMap id) ++ prior))
        used paid ∧
      ∃ out, NarrowPaidGroupCensusCm.Actual NarrowPacketGroupedPassCm.entry (NarrowPacketGroupedPassCm.bulk k)
        cap L C rawRoom rh grh (plans.map NarrowOrderedGroupReaderCm.Plan.group) out fair used wire := by
  intro cap b
  have hDepth : (NarrowOrderedGroupReaderCm.reader rh grh (NarrowPacketGroupedPassCm.bulk k) plans).depth ≤
      word.length :=
    (NarrowOrderedGroupDepthCm.depth_bound (rh := rh) (grh := grh)
      (bulk := NarrowPacketGroupedPassCm.bulk k) plans).trans hHorizon
  obtain ⟨out, tail, hRead⟩ := SmallFactorStreamedGuarantee.reads
    (NarrowOrderedGroupReaderCm.reader rh grh (NarrowPacketGroupedPassCm.bulk k) plans) word hDepth
  obtain ⟨used, wire, hWordEq, hActual⟩ := NarrowOrderedGroupReaderCm.reached hCovered hRead
  obtain ⟨rational, hTrace, _⟩ := NarrowPaidGroupCensusCm.projected hActual
  obtain ⟨work, hPaid, _⟩ := NarrowUniformGroupWorkCm.projected hTrace
  have hWidths := NarrowChronologicalGroupFramesCm.flat_width plans
  have hReady := NarrowChronologicalGroupFramesCm.fits (cap := cap)
    (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)) hSlots hWidths
  have hInit := NarrowChronologicalGroupFramesCm.initial cap L C hSlots
  obtain ⟨hPass, hFair⟩ := NarrowChronologicalPacketMountCm.reached k js [] hFrames hValid hReady hInit hPaid
  have hData := hOutDecode out tail hRead
  have hShell := NarrowPacketShellPassCm.continued hPass lo hi MShell rs hData hShellFit
  obtain ⟨_, hOrd⟩ := NarrowOrdinalPlanMountCm.reached s win MOrd hTypedGrp hArchive hOrdFit planOuts hPlanWalk
  have hPut : NarrowFieldShellPassCm.put
      (NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened []) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.bank (fun _ => []) (Walk.place [] b [])))
      (NarrowFieldPacketRequestsCm.unopened js NarrowFieldPacketRequestsCm.pendingAt) =
      NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened js) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.start lo hi []) := by
    funext p
    rcases p with ((p | p) | (p | p))
    · rcases p with (p | p)
      · cases p <;>
          simp [NarrowFieldShellPassCm.put, NarrowFieldShellPassCm.packetAt,
            NarrowPacketShellPassCm.bank, NarrowPacketGroupedPassCm.bank,
            NarrowFieldPacketRequestsCm.unopened, NarrowFieldPacketRequestsCm.pendingAt,
            stepState, NarrowFieldPacketRequestsCm.bank, Walk.bank]
      · have hne : (Sum.inl (Sum.inl (Sum.inr p)) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
        simp only [NarrowFieldShellPassCm.put, hne, ite_false]
        rcases p with (⟨⟩ | (p | p)) <;> rfl
    · have hne : (Sum.inl (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]
      rfl
    · have hne : (Sum.inr (Sum.inl p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]
      cases p <;> rfl
    · have hne : (Sum.inr (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]
      rfl
  have hFieldPass := NarrowFieldShellPassCm.mounted hOrd hPlanMatches rfl (hPut ▸ hShell)
  have hOutEq : NarrowFieldShellPassCm.bank
      (NarrowFieldShellPassCm.drained (NarrowOrdinalPlanMountCm.done s win planOuts))
      (NarrowPacketShellPassCm.bank
        (NarrowPacketShellPassCm.drained
          (NarrowPacketGroupedPassCm.bank (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished js) k)
            (NarrowGroupedPassCm.finished
              (NarrowGroupFramesCm.last none (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)))
              cap (out ++ []))))
        (NarrowArchiveShellMountCm.endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id))))
      NarrowFieldShellPassCm.output =
      batch BandShellRequestsCm.input (rs.filterMap id) := rfl
  have hSameSetup : ∀ p, NarrowFieldShellPassCm.bank
      (NarrowFieldShellPassCm.drained (NarrowOrdinalPlanMountCm.done s win planOuts))
      (NarrowPacketShellPassCm.bank
        (NarrowPacketShellPassCm.drained
          (NarrowPacketGroupedPassCm.bank (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished js) k)
            (NarrowGroupedPassCm.finished
              (NarrowGroupFramesCm.last none (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)))
              cap (out ++ []))))
        (NarrowArchiveShellMountCm.endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id))))
      (.inl (.inl (.inl (.inl (.inl p))))) = s p := fun _ => rfl
  have hSameBounds : NarrowFieldShellPassCm.bank
      (NarrowFieldShellPassCm.drained (NarrowOrdinalPlanMountCm.done s win planOuts))
      (NarrowPacketShellPassCm.bank
        (NarrowPacketShellPassCm.drained
          (NarrowPacketGroupedPassCm.bank (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished js) k)
            (NarrowGroupedPassCm.finished
              (NarrowGroupFramesCm.last none (NarrowAddressRunsCm.joined (plans.map NarrowOrderedGroupReaderCm.Plan.group)))
              cap (out ++ []))))
        (NarrowArchiveShellMountCm.endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id))))
      (.inr (.inr (.inr .ctx))) = tape b := rfl
  obtain ⟨paid, hLap⟩ := NarrowShellWindowQueueCm.next k ws prior
    (batch BandShellRequestsCm.input (rs.filterMap id))
    hFieldPass hOutEq hSameSetup hSameBounds (workerCleanCap_fits _)
  exact ⟨tail, used, paid, wire, hWordEq, hFair, hLap, out, hActual⟩

private theorem select_fromSlot_none_of_ne (p : NarrowHistoryShellMountCm.Tape)
    (h1 : ∀ pS, p ≠ .inl (.inl (historySetup pS)))
    (h2 : p ≠ .inl NarrowHistoryBulkInputCm.ordinaryAt)
    (h3 : p ≠ .inl NarrowHistoryBulkInputCm.sourceAt)
    (h4 : ∀ q, p ≠ .inr q) :
    select.fromSlot p = none := by
  cases h : select.fromSlot p with
  | none => rfl
  | some q =>
    have hb : NarrowHistoryShellMountCm.port q = p := Option.some.inj (select.backward p q h)
    rcases q with (((((((a | b) | c) | d) | e) | f) | g) | j)
    all_goals try cases g
    all_goals try cases j
    all_goals first
      | exact (h1 _ hb.symm).elim
      | exact (h2 hb.symm).elim
      | exact (h3 hb.symm).elim
      | exact (h4 _ hb.symm).elim

/-- Concrete single-band `NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock`
execution starting from `HistoryOpenedBandCm.state ...`, chaining `HistoryOpenedBandCm.run`,
`NarrowHistoryDenseSearchCm.prepared`, `NarrowHistoryProducerCm.literal_ready`,
`NarrowBandShellsCm.reached`, `NarrowHistoryBulkInputCm.reached`, and
`NarrowHistoryProducerCm.produced`. -/
theorem buildSingleBandProducerExec
    {N nGrp QGrp rGrp : ℕ} (pos : 0 < N) (seedGrp : T)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (bandJob : Job) (remJobs : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (beforeMiss : Bool)
    (firstLo firstHi : ℕ)
    (hMainRead : seed CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (hHeader : s CompactSourcePlanCm.headerPort =
      tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp))
    (ordReports : List BulkMarkedReportBatchCm.Report)
    (srcReports : List NarrowSourceTicketBatchCm.Report)
    (MOrdT : ℕ)
    (hSrcTicketFits : ∀ r ∈ srcReports,
      r.w = NarrowHistoryWidthMountCm.width N ∧
      NarrowSourceTicketBatchCm.visits r ≤ MOrdT ∧
      width (BandShellRequestsCm.input r.shell) ≤ MOrdT ∧
      width (num (NarrowHistoryWidthMountCm.width N)) ≤ MOrdT ∧
      (NarrowSourceTicketBatchCm.output r).length ≤ MOrdT)
    {ev od : List Cell} {fair : Stream} {cSrc cEv cOd : List Bool} {workEv workOd : ℕ}
    (hOdEv : od ++ ev = batch BulkMarkedReportBatchCm.input ordReports)
    (hSrcTrace :
      let req := HistoryOpenedBandCm.requests bandJob main past front
      let ps := BandDemandTargetMountCm.keys req
      NarrowShellWindowQueueCm.Trace s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.sourceCap N)
        (BandTargetWindowFramesCm.windows bandJob.band ps)
        (batch (fun r => BandShellRequestsCm.input r.shell) srcReports) fair cSrc)
    (hEvenRun : (NarrowShellWindowQueueCm.lapKind .evenBulk).Exec
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [NarrowBandContextWireCm.bulk bandJob.band] [])
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [] (ev ++ []))
      cEv workEv)
    (hOddRun : (NarrowShellWindowQueueCm.lapKind .oddBulk).Exec
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [NarrowBandContextWireCm.bulk bandJob.band] (ev ++ []))
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [] (od ++ (ev ++ [])))
      cOd workOd)
    (hEvFair : Draw.Covers (Fair.drop cSrc.length fair) 0 cEv)
    (hOdFair : Draw.Covers (Fair.drop (cSrc ++ cEv).length fair) 0 cOd) :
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
    ∃ prefixWork,
      (NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec
        (Block.fill NarrowHistoryDensePortsCm.Scratch before)
        (NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk w ps [] laterKeys beforeMiss)
        (cSrc ++ (cEv ++ cOd)) prefixWork ∧
      Draw.Covers fair 0 (cSrc ++ (cEv ++ cOd)) := by
  intro raw before info req w ps latest q hAfterHist fullBulk
  let M := bandDemandCap bandJob firstLo firstHi main past front
  have hDFits := bandDemandCap_fits bandJob firstLo firstHi main past front
  have hHistRun := HistoryOpenedBandCm.run seed c s is bandJob remJobs main past front
    firstKeys laterKeys provenance beforeMiss firstLo firstHi M hMainRead
    hDFits.1 hDFits.2.1 hDFits.2.2.1 hDFits.2.2.2
  have hAlign : info.u = w := by
    change Emit.space (main.length + (past ++ front).length) (Survey.largest req) =
      Emit.space req.length (Survey.largest req)
    simp [req, HistoryOpenedBandCm.requests, HistoryDemandNumberedCm.requests,
      CorrectedPublicLowerDemandCm.requests]
  have hPorts := NarrowBandWindowRequestMountCm.exact_history (HistoryDemandEmitCm.surveyState latest [] []) q
  have hWinActual : hAfterHist historyWindows =
      CorrectedBandTargetQueueCm.queue (BandTargetWindowFramesCm.windows bandJob.band ps) := hPorts.1
  have hWidthActual : hAfterHist NarrowBandWindowRequestMountCm.widthAt = tape (num w) := by
    refine hPorts.2.trans ?_
    change tape (num info.u) = tape (num w)
    rw [hAlign]
  have hPrep := NarrowHistoryDenseSearchCm.prepared before hAfterHist s bandJob.band req [] laterKeys beforeMiss
    (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M main past front)
    (bandRequestCap bandJob.band req) hHistRun hWinActual hWidthActual
    (bandRequestCap_fits bandJob.band req)
  let base0 := NarrowHistoryDenseSearchCm.armed hAfterHist s NarrowHistoryDenseSearchCm.emptyBulk w ps [] laterKeys beforeMiss
  let m0 := Block.fill NarrowHistoryShellMountCm.Band base0
  have hCopyWin := ReachedNarrowCRTHistoryPublicCm.copied_run m0 rfl
  let mCopied := ReachedNarrowCRTHistoryPublicCm.copied m0
  have hHeaderAt : mCopied NarrowHistoryCapsMountCm.headerAt =
      tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp) := by
    have hne : NarrowHistoryCapsMountCm.headerAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]
    exact hHeader
  have hSrcFree : mCopied NarrowHistoryCapsMountCm.sourceAt = [] := by
    have hne : NarrowHistoryCapsMountCm.sourceAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  have hBlkFree : mCopied NarrowHistoryCapsMountCm.bulkAt = [] := by
    have hne : NarrowHistoryCapsMountCm.bulkAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  have hBandAt : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.bandAt =
      BandTargetWindowFramesCm.suffix bandJob.band := by
    have hne1 : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.bandAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]
    rfl
  have hLimFree : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.limitsAt = [] := by
    have hne1 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.limitsAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]
    rfl
  have hBulkWinFree : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.bulkAt = [] := by
    have hne1 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.bulkAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]
    rfl
  have hWidthFree : mCopied NarrowHistoryWidthMountCm.numericAt = [] := by
    have hne : NarrowHistoryWidthMountCm.numericAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  obtain ⟨_, hLoadRun⟩ := NarrowHistoryProducerCm.literal_ready mCopied N nGrp QGrp rGrp seedGrp bandJob.band pos
    hHeaderAt hSrcFree hBlkFree ⟨hBandAt, hLimFree, hBulkWinFree⟩ hWidthFree
  let ready0 := NarrowHistoryWidthMountCm.placed
    (NarrowHistoryBandWireMountCm.placed (NarrowHistoryCapsMountCm.placed mCopied N true true) bandJob.band true) N
  obtain ⟨wShell, hShellRun, hFair⟩ := NarrowBandShellsCm.reached (NarrowBandContextWireCm.bulk bandJob.band)
    hSrcTrace hEvenRun hOddRun hEvFair hOdFair
  let shellStart := NarrowBandShellsCm.start s (NarrowBandContextWireCm.limits bandJob.band)
    (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N)
    (BandTargetWindowFramesCm.windows bandJob.band ps) (some (NarrowBandContextWireCm.bulk bandJob.band))
  let shellDone := NarrowBandShellsCm.done s (NarrowBandContextWireCm.limits bandJob.band)
    (NarrowScheduledCapsCm.bulkCap N) (some (NarrowBandContextWireCm.bulk bandJob.band))
    (batch (fun r => BandShellRequestsCm.input r.shell) srcReports) (od ++ ev)
  have hProjEq : ReachedNarrowCRTHistoryPublicCm.project ready0 = shellStart := by
    funext p
    unfold ReachedNarrowCRTHistoryPublicCm.project ready0 shellStart
    by_cases hpWin : p = .inl NarrowShellWindowQueueCm.windowsAt
    · subst hpWin
      have h1 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
      have h2 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
      have h3 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
      have h4 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
      have h5 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
      simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
        NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
        show NarrowHistoryShellMountCm.port (.inl NarrowShellWindowQueueCm.windowsAt) =
          ReachedNarrowCRTHistoryPublicCm.windowOut from rfl,
        h1, h2, h3, h4, h5, and_false, ite_false, ite_true]
      exact hWinActual
    · by_cases hpLim : p = .inl (.inl (.inr (.inr (.inr .ctx))))
      · subst hpLim
        have h1 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
        simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
          show NarrowHistoryShellMountCm.port (.inl (.inl (.inr (.inr (.inr .ctx))))) =
            NarrowHistoryBandWireMountCm.limitsAt from rfl, h1, ite_false, ite_true]
        rfl
      · by_cases hpBulkWin : p = NarrowBandShellsCm.bulkWindowAt
        · subst hpBulkWin
          have h1 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
          have h2 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
          simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
            show NarrowHistoryShellMountCm.port NarrowBandShellsCm.bulkWindowAt =
              NarrowHistoryBandWireMountCm.bulkAt from rfl, h1, h2, and_self, ite_false, ite_true]
          rfl
        · by_cases hpSrcCap : p = .inl NarrowShellWindowQueueCm.capAt
          · subst hpSrcCap
            have h1 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
            have h2 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
            have h3 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
            simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
              NarrowHistoryCapsMountCm.placed,
              show NarrowHistoryShellMountCm.port (.inl NarrowShellWindowQueueCm.capAt) =
                NarrowHistoryCapsMountCm.sourceAt from rfl, h1, h2, h3, and_false, and_self, ite_false, ite_true]
            rfl
          · by_cases hpBlkCap : p = NarrowBandShellsCm.bulkCapAt
            · subst hpBlkCap
              have h1 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
              have h2 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
              have h3 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
              have h4 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
              simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
                NarrowHistoryCapsMountCm.placed,
                show NarrowHistoryShellMountCm.port NarrowBandShellsCm.bulkCapAt =
                  NarrowHistoryCapsMountCm.bulkAt from rfl, h1, h2, h3, h4, and_false, and_self, ite_false, ite_true]
              rfl
            · have hPortInj : Function.Injective NarrowHistoryShellMountCm.port := by
                intro a b hab
                have h1 := select.forward a _ (congrArg some hab)
                have h2 := select.forward b _ rfl
                exact Option.some.inj (h1.symm.trans h2)
              have h1 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryWidthMountCm.numericAt := by
                intro h
                rcases p with (((((((a | b) | c) | d) | e) | f) | g) | j)
                all_goals try cases g
                all_goals try cases j
                all_goals simp [NarrowHistoryShellMountCm.port, NarrowHistoryWidthMountCm.numericAt,
                  NarrowHistoryBulkInputCm.numericAt, NarrowHistoryBulkInputCm.ordinaryAt,
                  NarrowHistoryBulkInputCm.sourceAt, NarrowHistoryBulkInputCm.bulkAt,
                  NarrowBulkJoinInputCm.widthSlot] at h
              have h2 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryBandWireMountCm.limitsAt :=
                fun h => hpLim (hPortInj h)
              have h3 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryBandWireMountCm.bulkAt :=
                fun h => hpBulkWin (hPortInj h)
              have h4 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryCapsMountCm.sourceAt :=
                fun h => hpSrcCap (hPortInj h)
              have h5 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryCapsMountCm.bulkAt :=
                fun h => hpBlkCap (hPortInj h)
              have h6 : NarrowHistoryShellMountCm.port p ≠ ReachedNarrowCRTHistoryPublicCm.windowOut :=
                fun h => hpWin (hPortInj h)
              simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
                NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
                h1, h2, h3, h4, h5, h6, and_false, ite_false]
              rcases p with (((((((pS | p1) | p2) | p3) | p4) | p5) | p6) | p7)
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rcases p5 with (p5 | (p5 | p5))
                · rfl
                · rfl
                · cases p5 with
                  | ctx => exact (hpLim rfl).elim
                  | _ => rfl
              · cases p6 with
                | windows => exact (hpWin rfl).elim
                | cap => exact (hpSrcCap rfl).elim
                | output => rfl
              · cases p7 with
                | bulkWindow => exact (hpBulkWin rfl).elim
                | bulkCap => exact (hpBlkCap rfl).elim
                | source => rfl
  have hShellRun' : NarrowBandShellsCm.block.Exec
      (ReachedNarrowCRTHistoryPublicCm.project ready0) shellDone (cSrc ++ (cEv ++ cOd)) wShell := by
    rw [hProjEq]
    exact hShellRun
  have hPlanned := (ReachedNarrowCRTHistoryPublicCm.shells (a := ready0) (b := ready0)
    (fun _ _ => rfl) hShellRun').1
  let filled := ReachedNarrowCRTHistoryPublicCm.finished ready0 shellDone
  let baseBulk := NarrowBulkJoinInputCm.base
    (batch (fun r => BandShellRequestsCm.input r.shell) srcReports)
    (batch BulkMarkedReportBatchCm.input ordReports) [] [] [] (tape (num (NarrowHistoryWidthMountCm.width N)))
  let base1 := NarrowHistoryDenseSearchCm.armed hAfterHist s baseBulk w ps [] laterKeys beforeMiss
  have hBulkRun := NarrowHistoryBulkInputCm.reached hAfterHist s w (NarrowHistoryWidthMountCm.width N) MOrdT
    ps [] laterKeys beforeMiss ordReports srcReports [] hSrcTicketFits
  have hStored : ∀ i, filled (.inl i) = base1 i := by
    intro i
    by_cases hOrd : i = NarrowHistoryBulkInputCm.ordinaryAt
    · subst hOrd
      have hAt := ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
        (i := .inl (.inr .output)) (j := .inl NarrowHistoryBulkInputCm.ordinaryAt) rfl
      exact hAt.trans hOdEv
    · by_cases hSrc : i = NarrowHistoryBulkInputCm.sourceAt
      · subst hSrc
        exact ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
          (i := .inr .source) (j := .inl NarrowHistoryBulkInputCm.sourceAt) rfl
      · by_cases hSetup : ∃ pS, i = .inl (historySetup pS)
        · obtain ⟨pS, rfl⟩ := hSetup
          exact ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
            (i := NarrowHistoryShellMountCm.fieldAt pS) (j := .inl (.inl (historySetup pS))) rfl
        · have hNone : select.fromSlot (.inl i) = none :=
            select_fromSlot_none_of_ne (.inl i)
              (fun pS h => hSetup ⟨pS, Sum.inl.inj h⟩)
              (fun h => hOrd (Sum.inl.inj h))
              (fun h => hSrc (Sum.inl.inj h))
              (fun _ h => by cases h)
          have hOff := ExpandedRadixRecoveryCm.overlay_off select ready0 shellDone hNone
          change filled (.inl i) = base1 i
          rw [show filled (.inl i) = ready0 (.inl i) from hOff]
          by_cases hNum : i = NarrowHistoryBulkInputCm.numericAt
          · subst hNum
            have hW : ready0 (.inl NarrowHistoryBulkInputCm.numericAt) =
                tape (num (NarrowHistoryWidthMountCm.width N)) := by
              simp [ready0, NarrowHistoryWidthMountCm.placed, NarrowHistoryWidthMountCm.numericAt]
            exact hW
          · have h1 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryWidthMountCm.numericAt :=
              fun h => hNum (Sum.inl.inj h)
            have h2 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
            have h3 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
            have h4 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
            have h5 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
            have h6 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
            simp only [ready0, NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
              NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
              h1, h2, h3, h4, h5, h6, and_false, ite_false]
            change base0 i = base1 i
            rcases i with (i | ((i | i) | i))
            · rfl
            · rcases i with (((p | p) | p) | p)
              · rcases p with ((p | p) | (p | p))
                · cases p with
                  | src => exact (hOrd rfl).elim
                  | _ => rfl
                · rcases p with (p | p)
                  · rfl
                  · cases p with
                    | false => exact (hNum rfl).elim
                    | true => rfl
                · cases p with
                  | src => exact (hSrc rfl).elim
                  | _ => rfl
                · rcases p with ((p | p) | (p | ⟨⟩))
                  · cases p <;> rfl
                  · cases p <;> rfl
                  · cases p <;> rfl
                  · rfl
              · rfl
              · rfl
              · rfl
            · rfl
            · rfl
  obtain ⟨prodWork, hProd⟩ := NarrowHistoryProducerCm.produced NarrowHistoryWidthMountCm.block
    hCopyWin hLoadRun hPlanned hBulkRun hStored (bandSpaceCap_le filled)
  exact ⟨_, by simpa only [NarrowOddHistoryCallbackCm.prefix, NarrowHistoryProducerCm.fixedBlock,
    List.nil_append] using hPrep.draw.seq hProd, hFair⟩

/-! ### Section 3. Concrete Single-Band Callback Inputs (`buildSingleBandOddCallbackInputs`),
Store Identity `finalStore_eq_returned`, & Per-Band Work Rate -/


end Wave3GConcreteGoldenOddNarrowBandExecCm

#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandFieldPass
#print axioms Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandProducerExec
