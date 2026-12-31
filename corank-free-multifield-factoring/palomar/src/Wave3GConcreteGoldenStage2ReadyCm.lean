/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage2ReadyBaseCm
public import Batteries.Tactic.OpenPrivate
public import Wave3GConcreteGoldenStage2InstCm
import all Wave3GConcreteGoldenStage2InstCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import CofinalHistoryJobsMountCm
import all CofinalHistoryJobsMountCm
import all MainPaidSignedLedgerCm

public section

/-! Concrete Stage-1 -> Stage-2 Entry Helpers & Plug-and-Play Prelude Wrapper (Part 3).

Imports `Wave3GConcreteGoldenStage2ReadyBaseCm` (which exports Parts 1 & 2 in the same
`namespace Wave3GConcreteGoldenStage2ReadyCm`) and supplies:
- `stage2FrameCap` (`Rate 0`), `stage2_frameCap_ge_30`, `stage2_frameCap_ge_45`,
- `stage2_recFits_of_served` (`hRecFits`),
- `stage2_pickFits_and_frameWidth_of_served` (`hPickFits` + `hFrameWidth`),
- `compactIn_of_outPrelude` (`hCompactIn` from 2 pointwise `outPrelude` equalities),
- `prepReady_of_outPrelude` (`hPrepReady` from 1 pointwise `outPrelude` equality),
- `stage2_concrete_exec_from_prelude` (plug-and-play Stage-2 execution wrapper). -/

noncomputable section
namespace Wave3GConcreteGoldenStage2ReadyCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting Served)
open RetimedMainCallbackCm (Plan)
open MainResidentFloorWorkCm (engine fixed)
open MainHybridRunCm (Ready Paid desk fuel)
open ProbePlanNumbersCm (Query saved)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalWinningDriverCm (Tape receipt canContinue)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GCRTEndpointCertificate (Fibre)
open CofinalIdealWinningFloorCm (Seeded)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GConcreteOpeningWiringCm (SetupOpened)
open CofinalOversampleProductionObservedCm (source privateOut)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost flags_and_no_factor_of_map_frame_eq)
open private batch_picked_receipt_eq from Wave3GConcreteGoldenStage2InstCm
open private publicOrPrivate from CofinalWinningDriverCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open private runtime history from CofinalHistoryJobsMountCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000

/-! ### Section 3. Stage-2 Entry Helpers (`hRecFits`, `hPickFits`, `hTime30`, `hFrameWidth`,
`compactIn_of_outPrelude`, `prepReady_of_outPrelude`, `stage2_concrete_exec_from_prelude`) -/

section Stage2EntryHelpers

/-- Explicit `Rate 0` frame-width cap `M` simultaneously discharging `30 ≤ M`,
`MainReceiptProjectionCm.fits lo hi M completed`, `MainFactorPickCm.Fits lo hi M numbered`,
and `∀ r ∈ numbered, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M`. -/
@[expose] def stage2FrameCap (N W archW endOrdinal lo hi : ℕ) : ℕ :=
  120 * (CofinalReachedMainSurveyWidthCm.envelope N W endOrdinal lo hi + 1) +
  archW + signedWidthCap (BitTape.Private.FactorScan.bound N W) endOrdinal.size +
  4 * N.size + 200

theorem stage2FrameCap_rate {X : ℕ → Type}
    {W archW endOrdinal lo hi : Cost X} {ordR loR hiR : ℝ}
    (hW : Rate 0 W) (hArch : Rate 0 archW)
    (hOrd : Rate ordR endOrdinal) (hLo : Rate loR lo) (hHi : Rate hiR hi) :
    Rate 0 (fun N x => stage2FrameCap N (W N x) (archW N x) (endOrdinal N x) (lo N x) (hi N x)) := by
  have hEnv := CofinalReachedMainSurveyWidthCm.rate hW hOrd hLo hHi
  have hR := BitTape.Private.FactorScan.bound_rate hW
  have hOrdS := hOrd.size
  have hSgn : Rate 0 (fun N x =>
      signedWidthCap (BitTape.Private.FactorScan.bound N (W N x)) (endOrdinal N x).size) := by
    unfold signedWidthCap
    exact ((hR.left ((((Rate.c 16).left hR).add ((Rate.c 4).left hOrdS)).add (Rate.c 260))).add
      ((Rate.c 8).left hOrdS)).add (Rate.c 20)
  unfold stage2FrameCap
  exact (((((Rate.c 120).left (hEnv.add (Rate.c 1))).add hArch).add hSgn).add
    ((Rate.c 4).left Rate.bits)).add (Rate.c 200)

theorem stage2_frameCap_ge_30 (N W archW endOrdinal lo hi : ℕ) :
    30 ≤ stage2FrameCap N W archW endOrdinal lo hi := by
  unfold stage2FrameCap; omega

theorem stage2_frameCap_ge_45 (N W archW endOrdinal lo hi : ℕ) :
    45 ≤ stage2FrameCap N W archW endOrdinal lo hi := by
  unfold stage2FrameCap; omega

theorem stage2_recFits_of_served {N W archW endOrdinal lo hi : ℕ}
    (completed : List (ReachedRow N))
    (hIdx : ∀ r ∈ completed, r.index ≤ endOrdinal)
    (hArch : ∀ r ∈ completed, width r.row.archive ≤ archW)
    (hAns : ∀ r ∈ completed, width (BitTape.Private.FactorScan.tree r.answer) ≤
      BitTape.Private.FactorScan.bound N W) :
    MainReceiptProjectionCm.fits lo hi (stage2FrameCap N W archW endOrdinal lo hi) completed := by
  intro r hr
  let R := BitTape.Private.FactorScan.bound N W
  let env := CofinalReachedMainSurveyWidthCm.envelope N W endOrdinal lo hi
  have hri : r.index.size ≤ endOrdinal.size := Nat.size_le_size (hIdx r hr)
  have hrecW : width (r.receipt lo hi) ≤ env := by
    have hfw := CofinalMainSurveyWidthCm.frame_width (r.index, r.answer) lo hi
    change width (r.receipt lo hi) ≤ _ at hfw
    have hans := hAns r hr
    unfold env CofinalReachedMainSurveyWidthCm.envelope
    dsimp only at hfw ⊢
    omega
  have hvis : MainReceiptProjectionCm.visit (r.receipt lo hi) ≤
      stage2FrameCap N W archW endOrdinal lo hi := by
    unfold MainReceiptProjectionCm.visit stage2FrameCap
    dsimp only [env] at hrecW
    omega
  have hout : width (r.output 0 lo hi) ≤ stage2FrameCap N W archW endOrdinal lo hi := by
    unfold ReachedRow.output InitialMainSignedRowCm.output
    have hrt := (rowTree_le_archive r.row).trans (hArch r hr)
    have hsgn := signed_width_le r.index R endOrdinal.size r.answer (hAns r hr) hri
    simp only [TreeIO.pair_width]
    change width (BitYPrivate.rowTree r.row.original) + width (r.receipt lo hi) + 1 +
      width (InitialMainSignedRowCm.signed 0 r.index r.answer) + 1 ≤ _
    unfold stage2FrameCap
    dsimp only [env, R] at hrecW hsgn
    omega
  have hnil : width T.nil ≤ stage2FrameCap N W archW endOrdinal lo hi := by
    change 1 ≤ stage2FrameCap N W archW endOrdinal lo hi
    unfold stage2FrameCap; omega
  have hseg : (Packing.segment (r.receipt lo hi)).length ≤ stage2FrameCap N W archW endOrdinal lo hi := by
    simp only [Packing.segment, List.length_append, TreeIO.tape_len, List.length_singleton]
    unfold stage2FrameCap
    dsimp only [env] at hrecW
    omega
  exact ⟨hvis, hout, hnil, hseg⟩

theorem stage2_pickFits_and_frameWidth_of_served {N W archW endOrdinal lo hi : ℕ}
    (numbered : List (Record N))
    (hIdx : ∀ r ∈ numbered, r.1 ≤ endOrdinal)
    (hAns : ∀ r ∈ numbered, width (BitTape.Private.FactorScan.tree r.2) ≤
      BitTape.Private.FactorScan.bound N W) :
    MainFactorPickCm.Fits lo hi (stage2FrameCap N W archW endOrdinal lo hi) numbered ∧
    ∀ r ∈ numbered, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤
      stage2FrameCap N W archW endOrdinal lo hi := by
  have hfw : ∀ r ∈ numbered, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤
      stage2FrameCap N W archW endOrdinal lo hi := by
    intro r hr
    have h1 := CofinalMainSurveyWidthCm.frame_width r lo hi
    have h2 := hAns r hr
    have h3 : r.1.size ≤ endOrdinal.size := Nat.size_le_size (hIdx r hr)
    unfold stage2FrameCap CofinalReachedMainSurveyWidthCm.envelope
    dsimp only
    omega
  refine ⟨⟨stage2_frameCap_ge_45 N W archW endOrdinal lo hi, fun r hr => ⟨hfw r hr, ?_⟩⟩, hfw⟩
  rcases r with ⟨i, o⟩
  cases o with
  | failed =>
    change 1 ≤ stage2FrameCap N W archW endOrdinal lo hi; unfold stage2FrameCap; omega
  | row rs =>
    change 1 ≤ stage2FrameCap N W archW endOrdinal lo hi; unfold stage2FrameCap; omega
  | factor d prop =>
    have hdl : d.size ≤ N.size := Nat.size_le_size prop.2.1.le
    have hdw := Genus.width_num d
    change width (.pair (T.tag 2) (.pair (num d) .nil)) ≤ stage2FrameCap N W archW endOrdinal lo hi
    have ht : width (T.tag 2) ≤ 5 := by decide
    simp only [TreeIO.pair_width, TreeIO.nil_width, stage2FrameCap]
    omega

/-! #### Pointwise `outPrelude` helpers for `hCompactIn` and `hPrepReady` -/

private theorem main_fromSlot_inr_inr (p : CofinalNarrowWideStageCm.Tape) :
    CofinalWinningDriverCm.main.fromSlot (.inr (.inr p)) = none := by
  apply injection_off
  intro q hq
  unfold CofinalWinningDriverCm.mainPort publicOrPrivate at hq
  split at hq <;> cases hq

private theorem mainPort_nonCompact {p : CofinalWinningDriverCm.Main}
    (h : ¬ ∃ i : Compact.Stack, CofinalWinningDriverCm.mainCompact i = p) :
    CofinalWinningDriverCm.mainPort p = .inr (.inl p) := by
  unfold CofinalWinningDriverCm.mainPort publicOrPrivate
  exact dite_eq_right h

/-- Discharges all 4 `hCompactIn` obligations for the concrete `outMain` from just two
pointwise `outPrelude` equalities (`minimum` and `original` compact ports). -/
theorem compactIn_of_outPrelude
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (N lo hi count : ℕ) (key : T) (signedCells : List Cell)
    (minRows u v : ℕ) (j f clock : List Cell)
    (hMin : outPrelude (capPort (.inr .minimum)) = Compact.bin minRows)
    (hComp : (fun p : Compact.Stack =>
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p))) =
      Compact.setup (Compact.bin (u * v)) j f clock [] []) :
    let outMain := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPrelude N lo hi count key signedCells)
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    mS (.inr CofinalMainReceiptMountCm.historyAt) = [] ∧
    mS (.inr CofinalMainReceiptMountCm.wideAt) = [] ∧
    mS CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows ∧
    CofinalWideFirstMainFactorMountCm.compactProjection mS =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
  intro outMain mS
  have hH : mS (.inr CofinalMainReceiptMountCm.historyAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hW : mS (.inr CofinalMainReceiptMountCm.wideAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hMinPort : CofinalWinningDriverCm.mainPort
      (CofinalMainSignedSchedulerCm.preludePort (capPort (.inr .minimum))) =
      CofinalMainSuccessTallyCm.minimumAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hMinS : mS CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows := by
    have h1 := overlay_at CofinalWinningDriverCm.main (searchStart start) outMain
      (i := CofinalMainSignedSchedulerCm.preludePort (capPort (.inr .minimum)))
      (congrArg some hMinPort)
    exact h1.trans hMin
  have hCompS : CofinalWideFirstMainFactorMountCm.compactProjection mS =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
    funext p
    have h1 := overlay_at CofinalWinningDriverCm.main (searchStart start) outMain
      (i := CofinalWinningDriverCm.mainCompact p)
      (congrArg some (CofinalWinningDriverCm.inputPort p))
    exact h1.trans (congrFun hComp p)
  exact ⟨hH, hW, hMinS, hCompS⟩

/-- Exact initial seed store for the Narrow first-band ledger on `mTrim`: blank everywhere
except `CappedPrivateFirstBandCm.ledger`, which holds `receiptCells`. -/
@[expose] def initialSeedFirst (receiptCells : List Cell) : Store CappedPrivateFirstBandCm.Port Cell :=
  fun p => if p = CappedPrivateFirstBandCm.ledger then receiptCells else []

/-- Extracted grouped auxiliary setup bank stored on `outPrelude`. -/
@[expose] def preludeSetupBank (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell) :
    Store FreshSetupEntryCm.Tape Cell :=
  fun i => outPrelude (.inl (GroupedAuxAfterMainCm.entryPort (CofinalGroupedAuxCm.openPort (.inl i))))

/-- Discharges all 13 `hPrepReady` obligations for `mTrim` from a single pointwise `outPrelude`
equality (`outPrelude groupBands = tape (CofinalAuxInputCm.output pAux).left`), with empty
initial Narrow history and `seedFirst := initialSeedFirst (mTrim driverHistoryAt)`. -/
theorem prepReady_of_outPrelude
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (N lo hi count : ℕ) (key : T)
    (pAux : CofinalAuxInputCm.Plan)
    (jJob : CorrectedRuntimeBandQueueCm.Job) (jsJob : List CorrectedRuntimeBandQueueCm.Job)
    (hBands : outPrelude (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pAux).left)
    (mTrim : Store Tape Cell)
    (hTrimAway : ∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      p ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim p = (overlay CofinalWinningDriverCm.main (searchStart start)
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPrelude N lo hi count key
            (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
          (tape key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p) :
    let sSetup := preludeSetupBank outPrelude
    let seedFirst := initialSeedFirst (mTrim CofinalOversampleMainTrimCm.driverHistoryAt)
    let mRes := CofinalHistoryResidentMountCm.installed
      (CofinalHistoryResidentMountCm.installed mTrim false) true
    let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (jJob :: jsJob) [] [] []
    let historyFirst := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] jJob jsJob [] [] [] [] [] false) [] []
    let mHist := CofinalHistoryJobsMountCm.historyOut
      (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
    let mWide := CofinalWidePortsMountCm.installed mHist N count
    (∀ i, mTrim (CofinalHistoryResidentMountCm.target false i) = []) ∧
    (∀ i, mTrim (CofinalHistoryResidentMountCm.target true i) = []) ∧
    mRes CofinalHistoryJobsMountCm.bandsAt = tape (CofinalAuxInputCm.output pAux).left ∧
    CofinalHistoryJobsMountCm.runtimeView mRes =
      CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] [] [] [] [] ∧
    CofinalHistoryJobsMountCm.historyView (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) =
      NarrowHistoryRollCm.state seedFirst (fun _ => []) sSetup [] (jJob :: jsJob) [] [] [] [] [] false ∧
    mHist CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key count) ∧
    mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = [] ∧
    mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = [] ∧
    mHist CofinalWidePortsMountCm.planAt = [] ∧
    mHist CofinalWidePortsMountCm.stampAt = [] ∧
    mWide CofinalPrepareReceiptsCm.solverSigned = [] ∧
    mWide CofinalPrepareReceiptsCm.stockReceipt = [] ∧
    mWide CofinalPrepareReceiptsCm.solverQuota = [] ∧
    mWide CofinalWinningSurveyMountCm.wideAt = [] ∧
    mWide CofinalWinningSurveyMountCm.maskAt = [] ∧
    mWide CofinalPrepareReceiptsCm.ruleCtxAt = [] ∧
    mWide CofinalPrepareReceiptsCm.certCtxAt = [] ∧
    mWide CofinalPrepareReceiptsCm.scanCtxAt = [] ∧
    mWide CofinalPrepareReceiptsCm.maskWalkCtxAt = [] := by
  intro sSetup seedFirst mRes rQueue historyFirst mHist mWide
  have hTrimBlank : ∀ p : CofinalNarrowWideStageCm.Tape,
      .inr (.inr p) ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      .inr (.inr p) ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim (.inr (.inr p)) = [] := by
    intro p hH hW
    have hS : (Sum.inr (Sum.inr p) : Tape) ≠ CofinalOversampleMainTrimCm.driverSignedAt := by nofun
    exact (hTrimAway _ hS hH hW).trans (overlay_off _ _ _ (main_fromSlot_inr_inr p))
  have hTgtF : ∀ i, mTrim (CofinalHistoryResidentMountCm.target false i) = [] := fun i =>
    hTrimBlank _ (by intro h; cases h) (by intro h; cases h)
  have hTgtT : ∀ i, mTrim (CofinalHistoryResidentMountCm.target true i) = [] := fun i =>
    hTrimBlank _ (by intro h; cases h) (by intro h; cases h)
  have hBandsNeT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ CofinalHistoryJobsMountCm.bandsAt := by
    intro b i; cases b <;> intro h <;> cases h
  let bank := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude N lo hi count key
      (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
    (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
  have hMainPort_ne_inr_inr : ∀ (q : CofinalWinningDriverCm.Main) (p : CofinalNarrowWideStageCm.Tape),
      CofinalWinningDriverCm.mainPort q ≠ .inr (.inr p) := by
    intro q p h
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate at h
    split at h <;> cases h
  have hBandsRes : mRes CofinalHistoryJobsMountCm.bandsAt = tape (CofinalAuxInputCm.output pAux).left := by
    have h1 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false) true
      (hBandsNeT true)
    have h2 := CofinalHistoryResidentMountCm.aside mTrim false (hBandsNeT false)
    have h3 := hTrimAway CofinalHistoryJobsMountCm.bandsAt (by nofun) (by nofun) (by nofun)
    have hport : CofinalWinningDriverCm.mainPort CofinalHistoryJobsMountCm.mainBands =
        CofinalHistoryJobsMountCm.bandsAt :=
      mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
    have h4 := overlay_at CofinalWinningDriverCm.main (searchStart start) bank
      (i := CofinalHistoryJobsMountCm.mainBands) (congrArg some hport)
    exact h1.trans (h2.trans (h3.trans (h4.trans hBands)))
  have hSrcVal : ∀ i, mTrim (CofinalHistoryResidentMountCm.source i) = sSetup i := by
    intro i
    let q : CofinalWinningDriverCm.Main :=
      CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
        (CofinalGroupedAuxCm.openPort (.inl i))))
    have hneS : CofinalHistoryResidentMountCm.source i ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      intro h
      have hms : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
          CofinalOversampleMainTrimCm.driverSignedAt :=
        mainPort_nonCompact (by rintro ⟨k, hk⟩; cases hk)
      have heq : q = CofinalMainSignedContextCm.signedPort := Option.some.inj
        ((CofinalWinningDriverCm.main.forward q _ (congrArg some h)).symm.trans
          (CofinalWinningDriverCm.main.forward _ _ (congrArg some hms)))
      dsimp only [q] at heq
      cases heq
    have h1 := hTrimAway (CofinalHistoryResidentMountCm.source i) hneS
      (hMainPort_ne_inr_inr q _) (hMainPort_ne_inr_inr q _)
    have h2 : overlay CofinalWinningDriverCm.main (searchStart start) bank
        (CofinalHistoryResidentMountCm.source i) = bank q :=
      overlay_at CofinalWinningDriverCm.main (searchStart start) bank (i := q) rfl
    exact h1.trans h2
  have hRtView : CofinalHistoryJobsMountCm.runtimeView mRes =
      CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] [] [] [] [] := by
    funext p
    unfold CofinalHistoryJobsMountCm.runtimeView
    have hOtherBlank : ∀ (q : CofinalHistoryJobsMountCm.Runtime),
        (∀ b i, CofinalHistoryResidentMountCm.target b i ≠ CofinalHistoryJobsMountCm.runtimeAt q) →
        mRes (CofinalHistoryJobsMountCm.runtimeAt q) = [] := by
      intro q hne
      have h1 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (hne true)
      have h2 := CofinalHistoryResidentMountCm.aside mTrim false (hne false)
      have h3 := hTrimBlank (.inl (.inl (.inl (.inl (.inr q))))) (by intro h; cases h) (by intro h; cases h)
      exact h1.trans (h2.trans h3)
    rcases p with (pCore | pExtra)
    · rcases pCore with (pPrev | (pDem | pUnit))
      · rcases pPrev with ((((pS | p1) | p2) | p3) | p4)
        · have h1 := CofinalHistoryResidentMountCm.placed (CofinalHistoryResidentMountCm.installed mTrim false)
            true pS
          have h2 := CofinalHistoryResidentMountCm.saved mTrim false pS
          exact h1.trans (h2.trans (hSrcVal pS))
        · cases p1 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
        · cases p2 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
        · cases p3; exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
        · cases p4 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
      · rcases pDem with (pLow | (pCur | pBand))
        · rcases pLow with (pA | pU)
          · rcases pA with (pA | pA)
            · cases pA <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
            · cases pA; exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
          · cases pU; exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
        · rcases pCur with ((((pS | p1) | p2) | p3) | p4)
          · have hneT : ∀ k, CofinalHistoryResidentMountCm.target true k ≠
                CofinalHistoryResidentMountCm.target false pS := by
              intro k h; cases h
            have h1 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
              true hneT
            have h2 := CofinalHistoryResidentMountCm.placed mTrim false pS
            exact h1.trans (h2.trans (hSrcVal pS))
          · cases p1 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
          · cases p2 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
          · cases p3; exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
          · cases p4 <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
        · cases pBand <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
      · cases pUnit; exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
    · cases pExtra <;> exact hOtherBlank _ (by intro b i; cases b <;> intro h <;> cases h)
  have hHistView : CofinalHistoryJobsMountCm.historyView (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) =
      NarrowHistoryRollCm.state seedFirst (fun _ => []) sSetup [] (jJob :: jsJob) [] [] [] [] [] false := by
    funext p
    unfold CofinalHistoryJobsMountCm.historyView
    rcases p with (((pSeed | pRt) | pExtra) | (pSurv | pUnit))
    · have hneR : ∀ q, CofinalHistoryJobsMountCm.runtimeAt q ≠
          CofinalHistoryJobsMountCm.historyAt (.inl (.inl (.inl pSeed))) := by
        intro q h; cases h
      have hneT : ∀ b k, CofinalHistoryResidentMountCm.target b k ≠
          CofinalHistoryJobsMountCm.historyAt (.inl (.inl (.inl pSeed))) := by
        intro b k; cases b <;> intro h <;> cases h
      have h1 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue
          (CofinalHistoryJobsMountCm.historyAt (.inl (.inl (.inl pSeed)))) =
          mRes (CofinalHistoryJobsMountCm.historyAt (.inl (.inl (.inl pSeed)))) :=
        overlay_off _ _ _ (injection_off _ _ hneR)
      dsimp only [mRes] at h1
      have h2 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (hneT true)
      have h3 := CofinalHistoryResidentMountCm.aside mTrim false (hneT false)
      rw [h1, h2, h3]
      by_cases hL : pSeed = CappedPrivateFirstBandCm.ledger
      · subst hL
        change mTrim CofinalOversampleMainTrimCm.driverHistoryAt =
          initialSeedFirst (mTrim CofinalOversampleMainTrimCm.driverHistoryAt) CappedPrivateFirstBandCm.ledger
        simp [initialSeedFirst]
      · have hneH : CofinalHistoryJobsMountCm.historyAt (.inl (.inl (.inl pSeed))) ≠
            CofinalOversampleMainTrimCm.driverHistoryAt := by
          intro h
          apply hL
          exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))))
        have hblank := hTrimBlank (.inl (.inl (.inl (.inl (.inl pSeed))))) hneH (by intro h; cases h)
        change mTrim (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl pSeed))))))) =
          initialSeedFirst (mTrim CofinalOversampleMainTrimCm.driverHistoryAt) pSeed
        rw [hblank]; simp [initialSeedFirst, hL]
    · exact overlay_at runtime mRes rQueue (i := pRt) rfl
    · have hneR : ∀ q, CofinalHistoryJobsMountCm.runtimeAt q ≠
          CofinalHistoryJobsMountCm.historyAt (.inl (.inr pExtra)) := by
        intro q h; cases h
      have hneT : ∀ b k, CofinalHistoryResidentMountCm.target b k ≠
          CofinalHistoryJobsMountCm.historyAt (.inl (.inr pExtra)) := by
        intro b k; cases b <;> intro h <;> cases h
      have h1 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue
          (CofinalHistoryJobsMountCm.historyAt (.inl (.inr pExtra))) =
          mRes (CofinalHistoryJobsMountCm.historyAt (.inl (.inr pExtra))) :=
        overlay_off _ _ _ (injection_off _ _ hneR)
      dsimp only [mRes] at h1
      have h2 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (hneT true)
      have h3 := CofinalHistoryResidentMountCm.aside mTrim false (hneT false)
      have h4 := hTrimBlank (.inl (.inl (.inl (.inr pExtra)))) (by intro h; cases h) (by intro h; cases h)
      rw [h1, h2, h3]
      dsimp only [CofinalHistoryJobsMountCm.historyAt]
      rw [h4]
      cases pExtra <;> rfl
    · have hneR : ∀ q, CofinalHistoryJobsMountCm.runtimeAt q ≠
          CofinalHistoryJobsMountCm.historyAt (.inr (.inl pSurv)) := by
        intro q h; cases h
      have hneT : ∀ b k, CofinalHistoryResidentMountCm.target b k ≠
          CofinalHistoryJobsMountCm.historyAt (.inr (.inl pSurv)) := by
        intro b k; cases b <;> intro h <;> cases h
      have h1 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue
          (CofinalHistoryJobsMountCm.historyAt (.inr (.inl pSurv))) =
          mRes (CofinalHistoryJobsMountCm.historyAt (.inr (.inl pSurv))) :=
        overlay_off _ _ _ (injection_off _ _ hneR)
      dsimp only [mRes] at h1
      have h2 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (hneT true)
      have h3 := CofinalHistoryResidentMountCm.aside mTrim false (hneT false)
      have h4 := hTrimBlank (.inl (.inl (.inr (.inl pSurv)))) (by intro h; cases h) (by intro h; cases h)
      rw [h1, h2, h3]
      dsimp only [CofinalHistoryJobsMountCm.historyAt]
      rw [h4]
      rcases pSurv with (pS | pS) <;> cases pS <;> rfl
    · cases pUnit
      have hneR : ∀ q, CofinalHistoryJobsMountCm.runtimeAt q ≠
          CofinalHistoryJobsMountCm.historyAt (.inr (.inr ())) := by
        intro q h; cases h
      have hneT : ∀ b k, CofinalHistoryResidentMountCm.target b k ≠
          CofinalHistoryJobsMountCm.historyAt (.inr (.inr ())) := by
        intro b k; cases b <;> intro h <;> cases h
      have h1 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue
          (CofinalHistoryJobsMountCm.historyAt (.inr (.inr ()))) =
          mRes (CofinalHistoryJobsMountCm.historyAt (.inr (.inr ()))) :=
        overlay_off _ _ _ (injection_off _ _ hneR)
      dsimp only [mRes] at h1
      have h2 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (hneT true)
      have h3 := CofinalHistoryResidentMountCm.aside mTrim false (hneT false)
      have h4 := hTrimBlank (.inl (.inl (.inr (.inr ())))) (by intro h; cases h) (by intro h; cases h)
      exact h1.trans (h2.trans (h3.trans h4))
  have hHistPreserve : ∀ p : Tape,
      (∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p) →
      mHist p = mTrim p := by
    intro p hneH
    have hneR : ∀ q, CofinalHistoryJobsMountCm.runtimeAt q ≠ p :=
      fun q => hneH (.inl (.inl (.inr q)))
    have hneT : ∀ b j, CofinalHistoryResidentMountCm.target b j ≠ p :=
      fun b j => hneR (CofinalHistoryResidentMountCm.targetRuntime b j)
    have h1 : mHist p = CofinalHistoryJobsMountCm.loadedWith mRes rQueue p :=
      overlay_off _ _ _ (injection_off _ _ hneH)
    have h2 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue p = mRes p :=
      overlay_off _ _ _ (injection_off _ _ hneR)
    have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
      true (hneT true)
    have h4 := CofinalHistoryResidentMountCm.aside mTrim false (hneT false)
    exact h1.trans (h2.trans (h3.trans h4))
  have hCurHist : mHist CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key count) := by
    have h1 := hHistPreserve CofinalWidePortsMountCm.mainCursor (by intro i h; cases h)
    have h2 := hTrimAway CofinalWidePortsMountCm.mainCursor (by nofun) (by nofun) (by nofun)
    have hport : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.contextPort =
        CofinalWidePortsMountCm.mainCursor :=
      mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
    have h3 := overlay_at CofinalWinningDriverCm.main (searchStart start) bank
      (i := CofinalMainSignedContextCm.contextPort) (congrArg some hport)
    exact h1.trans (h2.trans h3)
  have hGeoF : mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = [] :=
    (hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun))
  have hRowF : mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = [] :=
    (hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun))
  have hPlanF : mHist CofinalWidePortsMountCm.planAt = [] :=
    (hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun))
  have hStampF : mHist CofinalWidePortsMountCm.stampAt = [] :=
    (hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun))
  have hWidePreserve : ∀ p : Tape,
      p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt →
      p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt →
      p ≠ CofinalWidePortsMountCm.planAt →
      p ≠ CofinalWidePortsMountCm.stampAt →
      mWide p = mHist p := by
    intro p h1 h2 h3 h4
    unfold mWide CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
    simp only [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
  have hSgnF : mWide CofinalPrepareReceiptsCm.solverSigned = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hStkF : mWide CofinalPrepareReceiptsCm.stockReceipt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hQtaF : mWide CofinalPrepareReceiptsCm.solverQuota = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoWide : mWide CofinalWinningSurveyMountCm.wideAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoMask : mWide CofinalWinningSurveyMountCm.maskAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoRuleCtx : mWide CofinalPrepareReceiptsCm.ruleCtxAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoCertCtx : mWide CofinalPrepareReceiptsCm.certCtxAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoScanCtx : mWide CofinalPrepareReceiptsCm.scanCtxAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  have hNoMaskWalkCtx : mWide CofinalPrepareReceiptsCm.maskWalkCtxAt = [] :=
    (hWidePreserve _ (by nofun) (by nofun) (by nofun) (by nofun)).trans
      ((hHistPreserve _ (by intro i h; cases h)).trans (hTrimBlank _ (by nofun) (by nofun)))
  exact ⟨hTgtF, hTgtT, hBandsRes, hRtView, hHistView, hCurHist, hGeoF, hRowF, hPlanF, hStampF,
    hSgnF, hStkF, hQtaF, hNoWide, hNoMask, hNoRuleCtx, hNoCertCtx, hNoScanCtx, hNoMaskWalkCtx⟩

/-- Plug-and-play Stage-2 concrete execution theorem taking ONLY pointwise `outPrelude`
equalities (instead of universally quantified `∀ outMain` / `∀ mTrim`), delegating to
`compactIn_of_outPrelude`, `prepReady_of_outPrelude`, `stage2_recFits_of_served`, and
`stage2_pickFits_and_frameWidth_of_served`. -/
theorem stage2_concrete_exec_from_prelude
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k S U W top : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (setupOut : SetupOpened rh grh column x hA afterA)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {cFirst cGrouped cPrelude : List Bool}
    {wFirst wGrouped wPrelude : ℕ}
    (hSetupSplit : afterA = (cFirst ++ cGrouped ++ cPrelude) ++ setupOut.wide.afterWideProbe)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (hBudget : top + fixed W (fuel q.N) ≤ BitReachedDescentCharge.perLaunchBudget q.N)
    {keyWork : ℕ}
    (live : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart (source privateRates k pos)) outPrelude)) = true)
    (lo hi archW minRows : ℕ)
    (key : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart (source privateRates k pos)) outPrelude)
      (CofinalMainSignedContextCm.start outPrelude a.key lo hi []) keyWork)
    (planEq : outPrelude savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {tailMain : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (hRowArch : ∀ row ∈ rows, width row.archive ≤ archW)
    (savedRows : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (fair : Stream) (hCovPost : Draw.Covers fair 0 setupOut.wide.afterWideProbe)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read setupOut.wide.afterWideProbe =
      some (receipts, tailMain))
    (j f clock : List Cell)
    (hMinPrelude : outPrelude (capPort (.inr .minimum)) = Compact.bin minRows)
    (hCompPrelude : (fun p : Compact.Stack =>
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p))) =
      Compact.setup (Compact.bin (u * v)) j f clock [] [])
    (pAux : CofinalAuxInputCm.Plan)
    (jJob : CorrectedRuntimeBandQueueCm.Job) (jsJob : List CorrectedRuntimeBandQueueCm.Job)
    (hJobsSched : ExactAuxJobListCm.jobs pAux.numeric pAux.bands = jJob :: jsJob)
    (hBandsPrelude : outPrelude (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pAux).left)
    (hEarlyBillFits : ∀ (completed : List (ReachedRow q.N)) (numbered : List (Record q.N))
        (d : MainFactorPickCm.Proper (u * v)),
      completed.map ReachedRow.row = rows →
      completed.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numbered.map (frame lo hi) →
      let M := stage2FrameCap q.N W archW rows.length lo hi
      let wMain := Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum
      let wRec := CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hqN ▸ numbered) + 1 +
              (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    let M := stage2FrameCap q.N W archW rows.length lo hi
    ∃ (completed : List (ReachedRow q.N)) (cMain : List Bool) (numbered : List (Record q.N))
      (mRec mPrep : Store Tape Cell) (wMain wRec wPrep : ℕ),
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
          (batch (ReachedRow.output 0 lo hi) completed).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
      let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
      let historyFirst := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state (initialSeedFirst newReceipt) (fun _ => [])
          (preludeSetupBank outPrelude) [] jJob jsJob [] [] [] [] [] false) [] []
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates a.key
        lo hi a.s.Q a.s.r 20 W (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      setupOut.wide.afterWideProbe = cMain ++ tailMain ∧
      Draw.Covers fair 0 cMain ∧
      wMain = Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum ∧
      wRec = CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M ∧
      mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude) outMain cMain wMain ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain)) = true ∧
      (receipt.subcall CofinalMainReceiptMountCm.block).Exec
        (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec ∧
      MainFactorPickCm.Fits lo hi M numbered ∧
      MainFactorPickCm.first numbered = Option.none ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRec mPrep [] wPrep ∧
      Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
  intro M
  obtain ⟨completed, cMain, numbered, hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow,
    hSplit, hMainExec, hCont⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec mounted ready paid inputFits outputFits
      (source privateRates k pos) outPrelude live lo hi [] key planEq fit savedRows observed
  simp only [List.append_nil] at hMainExec hCont
  let outMain := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
      (batch (ReachedRow.output 0 lo hi) completed).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
  have hCovMain : Draw.Covers fair 0 cMain :=
    (Draw.covers_append.mp (hSplit ▸ hCovPost)).1
  have hservW : Served engine a.key q.N W (MainHybridReaderCm.source c a) := by
    have hserv := CofinalMainCallbackOutputRateCm.served ready paid inputFits outputFits hBudget
    intro p prime small coins tail o hit
    obtain ⟨u, hcut, hwo, hrun⟩ := hserv p prime small hit
    exact ⟨u, hcut, hwo.trans outputFits, hrun⟩
  have hCompIdx : ∀ r ∈ completed, r.index ≤ rows.length := by
    intro r hr
    have hmem : r.index ∈ List.range' 0 rows.length := hIdx ▸ List.mem_map_of_mem hr
    rcases List.mem_range'.mp hmem with ⟨i, hi, heq⟩
    omega
  have hCompArch : ∀ r ∈ completed, width r.row.archive ≤ archW := by
    intro r hr
    exact hRowArch r.row (hRows ▸ List.mem_map_of_mem hr)
  have hCompAns : ∀ r ∈ completed, width (BitTape.Private.FactorScan.tree r.answer) ≤
      BitTape.Private.FactorScan.bound q.N W := by
    intro r hr
    obtain ⟨ans, coins, tail, hhit, hfitr, hansEq, _⟩ := hPaidRow r hr
    rw [hansEq]
    exact CofinalReachedMainSurveyWidthCm.returned hservW r.row hfitr hhit
  have hRecFits' := stage2_recFits_of_served (W := W) (archW := archW) (endOrdinal := rows.length)
    (lo := lo) (hi := hi) completed hCompIdx hCompArch hCompAns
  have hNumIdx : ∀ t ∈ numbered, t.1 ≤ rows.length := by
    intro t ht
    have hmem : t.1 ∈ List.range' 0 rows.length := by
      rw [← hIdx, ← hNumOrd]
      exact List.mem_map_of_mem ht
    rcases List.mem_range'.mp hmem with ⟨i, hi, heq⟩
    omega
  have hNumAns : ∀ t ∈ numbered, width (BitTape.Private.FactorScan.tree t.2) ≤
      BitTape.Private.FactorScan.bound q.N W := by
    intro t ht
    have hmem : frame lo hi t ∈ completed.map (ReachedRow.receipt lo hi) := by
      rw [hRecs, hPrinted]
      exact List.mem_map_of_mem ht
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    have hEqOut : BitTape.Private.FactorScan.tree t.2 = BitTape.Private.FactorScan.tree r.answer :=
      congrArg (fun x : T => x.left.right) hreq.symm
    rw [hEqOut]
    exact hCompAns r hr
  obtain ⟨hPickFits', hFrameW'⟩ := stage2_pickFits_and_frameWidth_of_served
    (W := W) (archW := archW) (endOrdinal := rows.length) (lo := lo) (hi := hi)
    numbered hNumIdx hNumAns
  obtain ⟨hEmptyH, hEmptyW, hMinS, hCompS⟩ := compactIn_of_outPrelude
    (source privateRates k pos) outPrelude q.N lo hi rows.length a.key
    (batch (ReachedRow.output 0 lo hi) completed).reverse minRows u v j f clock
    hMinPrelude hCompPrelude
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hSavedS : mS (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completed).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
      (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨hRecExec, hHistRec, hSignedRec, hCompRec⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mS lo hi M completed
      hSavedS hEmptyH hEmptyW hRecFits'
  let mRec := overlay receipt mS
    (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
      (batch (ReachedRow.receipt lo hi) completed).reverse)
  have hHistRecNum : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numbered).reverse := by
    dsimp only [mRec]
    rw [hHistRec]
    congr 1
    have hmap : completed.map (ReachedRow.receipt lo hi) =
        numbered.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecs.trans hPrinted
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  have hCompProjRec : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
    have heq : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
        CofinalWideFirstMainFactorMountCm.compactProjection mS := by
      funext p; exact hCompRec p
    rw [heq]; exact hCompS
  have hCutMain : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain) ++ tailMain := by
    simp only [hSetupSplit, hSplit, List.append_assoc]
  have hNoFactor : MainFactorPickCm.first numbered = Option.none := by
    have hgo : ∀ (N : ℕ) (hN : N = u * v) (nums : List (Record N)),
        MainFactorPickCm.Fits lo hi M nums →
        mRec CofinalWideFirstMainFactorMountCm.historyAt =
          (batch (HistoryDemandSurveyCm.mainFrame lo hi) nums).reverse →
        (∀ d : MainFactorPickCm.Proper (u * v),
          Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
            (wFirst + wGrouped + wPrelude +
              Wave3GConcreteStages23ExecCm.mainRestWork keyWork
                (CofinalMainSignedContextCm.fare q a.key lo hi)
                (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum +
              (CofinalPublicReceiptCostCm.receiptWork
                (batch (ReachedRow.output 0 lo hi) completed).length
                (batch (ReachedRow.receipt lo hi) completed).length completed.length M + 1 +
                (1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hN ▸ nums) + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2)) + 1 +
                  (1 + 2 + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2))) + 2)) ≤
            CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) →
        MainFactorPickCm.first nums = Option.none := by
      rintro _ rfl nums hF hH hB
      exact Wave3GConcreteGoldenStages23Cm.stage2_no_early_main_factor odd pos s x hfault hA
        afterA tailMain hcomp hCutMain hFirst hGrouped hPrelude hMainExec hCont hRecExec
        j f clock lo hi M nums hF hH hCompProjRec hB
    exact hgo q.N hqN numbered hPickFits' hHistRecNum
      (fun d => hEarlyBillFits completed numbered d hRows hRecs hPrinted)
  have hMinRec : mRec CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows := by
    have h1 := overlay_at receipt mS
      (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
      (i := .inl (.inl (.inl (capPort (.inr .minimum))))) rfl
    have hne1 : (Sum.inl (.inl (.inl (capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.historyAt := by nofun
    have hne2 : (Sum.inl (.inl (.inl (capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.wideAt := by nofun
    have h2 : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse
        (.inl (.inl (.inl (capPort (.inr .minimum))))) =
        mS CofinalMainSuccessTallyCm.minimumAt := by
      rw [CofinalMainReceiptMountCm.installed, ite_eq_right (fun h => h.elim hne1 hne2)]
      rfl
    exact h1.trans (h2.trans hMinS)
  let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
  let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
  let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  let mTrim := CofinalOversampleMainTrimCm.installed mRec newSigned newReceipt
  have hTrimSigned : mTrim CofinalOversampleMainTrimCm.driverSignedAt = newSigned := by
    simp [mTrim, CofinalOversampleMainTrimCm.installed]
  have hTrimHist : mTrim CofinalOversampleMainTrimCm.driverHistoryAt = newReceipt := by
    have hne : CofinalOversampleMainTrimCm.driverHistoryAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hTrimAway : ∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      p ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim p = (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
            (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p := by
    rw [hTrimSigned]
    intro p hS' hH' hW'
    have h1 : mTrim p = mRec p := by
      have hneHW : ¬ (p = CofinalOversampleMainTrimCm.driverHistoryAt ∨
          p = CofinalOversampleMainTrimCm.driverWideAt) := fun h => h.elim hH' hW'
      simp only [mTrim, CofinalOversampleMainTrimCm.installed, ite_eq_right hS', ite_eq_right hneHW]
    rw [h1]
    rcases p with pC | pR
    · have h2 := hCompRec pC
      have hcompEq : ∀ z1 z2 : List Cell,
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key z1)
              (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) =
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key z2)
              (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) := by
        intro z1 z2
        cases hf : CofinalWinningDriverCm.main.fromSlot (.inl pC) with
        | none => rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
        | some qM =>
          have hto := CofinalWinningDriverCm.main.backward _ _ hf
          rw [overlay_at _ _ _ hto, overlay_at _ _ _ hto]
          have hne : qM ≠ CofinalMainSignedContextCm.signedPort := by
            intro heq; subst heq
            have := hMainSignedPort.symm.trans (Option.some.inj hto)
            cases this
          rcases qM with ((_ | (q2 | _)) | (q3 | _))
          · rfl
          · cases q2 with
            | rev => exact (hne rfl).elim
            | _ => rfl
          · rfl
          · cases q3 <;> rfl
          · rfl
      exact h2.trans (hcompEq _ _)
    · have h2 : mRec (.inr pR) = mS (.inr pR) := by
        have ha := overlay_at receipt mS
          (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse) (i := pR) rfl
        have hneH : pR ≠ CofinalMainReceiptMountCm.historyAt := fun e => hH' (congrArg Sum.inr e)
        have hneW : pR ≠ CofinalMainReceiptMountCm.wideAt := fun e => hW' (congrArg Sum.inr e)
        have hb : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse pR = mS (.inr pR) := by
          simp [CofinalMainReceiptMountCm.installed, hneH, hneW]
        exact ha.trans hb
      rw [h2]
      dsimp only [mS, outMain]
      cases hf : CofinalWinningDriverCm.main.fromSlot (.inr pR) with
      | none => rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
      | some qM =>
        have hto := CofinalWinningDriverCm.main.backward _ _ hf
        rw [overlay_at _ _ _ hto, overlay_at _ _ _ hto]
        have hne : qM ≠ CofinalMainSignedContextCm.signedPort := by
          intro heq; subst heq
          have := hMainSignedPort.symm.trans (Option.some.inj hto)
          exact hS' this.symm
        rcases qM with ((_ | (q2 | _)) | (q3 | _))
        · rfl
        · cases q2 with
          | rev => exact (hne rfl).elim
          | _ => rfl
        · rfl
        · cases q3 <;> rfl
        · rfl
  obtain ⟨hResF1, hResF2, hBandsRes, hRtRes, hHistView, hCurHist, hGeoF, hRowF, hPlanF, hStampF,
    hSgnF, hStkF, hQtaF, hNoWide, hNoMask, hNoRuleCtx, hNoCertCtx, hNoScanCtx, hNoMaskWalkCtx⟩ :=
    prepReady_of_outPrelude (source privateRates k pos) outPrelude q.N lo hi rows.length a.key
      pAux jJob jsJob hBandsPrelude mTrim hTrimAway
  rw [hTrimHist] at hHistView hCurHist hGeoF hRowF hPlanF hStampF hSgnF hStkF hQtaF hNoWide hNoMask hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  let sSetup := preludeSetupBank outPrelude
  let seedFirst := initialSeedFirst newReceipt
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (jJob :: jsJob) [] [] []
  let historyFirst := HistoryDemandEmitCm.surveyState
    (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] jJob jsJob [] [] [] [] [] false) [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
  let mWide := CofinalWidePortsMountCm.installed mHist q.N rows.length
  let xSurv : CofinalWinningSurveyHeadersCm.Input := ⟨q, lo, hi⟩
  let mPrep := CofinalPrepareReceiptsCm.prepared mWide xSurv
  have hResExec := (CofinalHistoryResidentMountCm.reached mTrim hResF1 hResF2).1
  have hLoadExec := CofinalHistoryJobsMountCm.loaded mRes pAux (fun _ => []) sSetup [] [] [] []
    hBandsRes hRtRes
  dsimp only at hLoadExec
  rw [hJobsSched] at hLoadExec
  have hOpenExec := CofinalHistoryJobsMountCm.opened (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
    (HistoryBandRollCm.opened seedFirst (fun _ => []) sSetup [] jJob jsJob [] [] [] [] [] false)
    hHistView
  have hJobsExec := hLoadExec.seq hOpenExec
  obtain ⟨_, hWidePortsExec⟩ := CofinalWidePortsMountCm.reached mHist q.N lo hi rows.length a.key
    hCurHist hGeoF hRowF hPlanF hStampF
  have hTargetNeOther : ∀ (b : Bool) (i : CofinalHistoryResidentMountCm.Setup),
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverSignedAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverHistoryAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverWideAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalPrepareReceiptsCm.quotaSource ∧
      CofinalHistoryResidentMountCm.target b i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryResidentMountCm.target b i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalWidePortsMountCm.savedAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalWinningSurveyMountCm.firstBoundsAt := by
    intro b i
    cases b <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  have hHistNeNonHist : ∀ (i : CofinalHistoryJobsMountCm.History),
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalOversampleMainTrimCm.driverSignedAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalOversampleMainTrimCm.driverWideAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.quotaSource ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.savedAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWinningSurveyMountCm.firstBoundsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.planAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.stampAt := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  have hPresToWide : ∀ p,
      (p = CofinalOversampleMainTrimCm.driverSignedAt ∨
       p = CofinalOversampleMainTrimCm.driverWideAt ∨
       p = CofinalPrepareReceiptsCm.quotaSource ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
       p = CofinalWidePortsMountCm.savedAt ∨
       p = CofinalWinningSurveyMountCm.firstBoundsAt) →
      mWide p = mTrim p := by
    intro p hp
    have hnotCtx : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        p ≠ CofinalWidePortsMountCm.planAt ∧ p ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by nofun, by nofun, by nofun, by nofun⟩
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
      intro i; have := hHistNeNonHist i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
      intro b i; have := hTargetNeOther b i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
    simp only [ite_eq_right hnotCtx.2.2.2, ite_eq_right hnotCtx.2.2.1,
      ite_eq_right hnotCtx.2.1, ite_eq_right hnotCtx.1]
    have h1 : mHist p = CofinalHistoryJobsMountCm.loadedWith mRes rQueue p :=
      overlay_off _ _ _ (injection_off _ _ hnotH)
    have h2 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue p = mRes p :=
      overlay_off _ _ _ (injection_off _ _ hnotR)
    have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
      true (hnotT true)
    have h4 := CofinalHistoryResidentMountCm.aside mTrim false (hnotT false)
    exact h1.trans (h2.trans (h3.trans h4))
  have hMainPlanPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
      CofinalWidePortsMountCm.savedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hMainBoundsPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
      CofinalWinningSurveyMountCm.firstBoundsAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hRecSaved : mRec CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    have h1 : mRec CofinalWidePortsMountCm.savedAt = mS CofinalWidePortsMountCm.savedAt := by
      change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
      rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]
      rfl
    have h2 : mS CofinalWidePortsMountCm.savedAt = outMain CofinalMainSignedContextCm.planPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.planPort) (congrArg some hMainPlanPort)
    exact h1.trans (h2.trans planEq)
  have hWideSaved : mWide CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have h1 : mTrim CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
      dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact h1.trans hRecSaved
  have hWideBounds : mWide CofinalWinningSurveyMountCm.firstBoundsAt =
      tape (BandLowerDependenciesCm.bounds lo hi) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
    have h1 : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
        mS CofinalWinningSurveyMountCm.firstBoundsAt := by
      have h1a : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
          mRec CofinalWinningSurveyMountCm.firstBoundsAt := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      have h1b : mRec CofinalWinningSurveyMountCm.firstBoundsAt =
          mS CofinalWinningSurveyMountCm.firstBoundsAt := by
        change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
        rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
        dsimp only [CofinalMainReceiptMountCm.installed]
        rw [ite_eq_right (by rintro (h | h) <;> cases h)]
        rfl
      exact h1a.trans h1b
    have h2 : mS CofinalWinningSurveyMountCm.firstBoundsAt =
        outMain CofinalMainSignedContextCm.boundsPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hMainBoundsPort)
    exact h1.trans h2
  have hTrimAndPrep := Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
    mRec lo hi M minRows numbered completed hMinRec hHistRecNum hSignedRec (hRecs.trans hPrinted)
    (stage2_frameCap_ge_30 q.N W archW rows.length lo hi) hFrameW'
    xSurv hResExec hJobsExec hWidePortsExec hSgnF hStkF hQtaF hWideSaved hWideBounds hNoWide hNoMask
    hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  have hPrepPres : ∀ p, p ≠ CofinalPrepareReceiptsCm.solverQuota →
      p ≠ CofinalPrepareReceiptsCm.stockReceipt →
      p ≠ CofinalPrepareReceiptsCm.solverSigned →
      p ≠ CofinalWinningSurveyMountCm.wideAt →
      p ≠ CofinalWinningSurveyMountCm.maskAt →
      p ≠ CofinalPrepareReceiptsCm.ruleCtxAt →
      p ≠ CofinalPrepareReceiptsCm.certCtxAt →
      p ≠ CofinalPrepareReceiptsCm.scanCtxAt →
      p ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt → mPrep p = mWide p := by
    intro p h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact CofinalPrepareReceiptsCm.prepared_other mWide xSurv h3 h2 h1 h4 h5 h6 h7 h8 h9
  have hWideAtTrim : mTrim CofinalOversampleMainTrimCm.driverWideAt = newReceipt := by
    have hne : CofinalOversampleMainTrimCm.driverWideAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hHistEq : ∀ i, mPrep (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i := by
    intro i
    have h1 := hPrepPres (CofinalHistoryJobsMountCm.historyAt i)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    have hnotC := hHistNeNonHist i
    have h2 : mWide (CofinalHistoryJobsMountCm.historyAt i) =
        mHist (CofinalHistoryJobsMountCm.historyAt i) := by
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.2, ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.1,
        ite_eq_right hnotC.2.2.2.2.2.2.2.2.1, ite_eq_right hnotC.2.2.2.2.2.2.2.1]
    have h3 : mHist (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i :=
      overlay_at history (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst (i := i) rfl
    exact h1.trans (h2.trans h3)
  have hPrepPorts := CofinalPrepareReceiptsCm.prepared_ports mWide xSurv
  have hPost : Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
    refine
      { picked_eq := ⟨?_, ?_, ?_⟩
        driver_receipts_eq := ⟨?_, ?_, ?_⟩
        wide_ports_eq := ⟨?_, ?_, ?_, ?_⟩
        history_eq := hHistEq
        compact_eq := ?_
        hWideSurveyAt := ?_
        hMaskSurveyAt := ?_
        hRuleCtxAt := hPrepPorts.2.2.2.2.2.1
        hCertCtxAt := hPrepPorts.2.2.2.2.2.2.1
        hScanCtxAt := hPrepPorts.2.2.2.2.2.2.2.1
        hMaskWalkCtxAt := hPrepPorts.2.2.2.2.2.2.2.2 }
    · exact hPrepPorts.1.trans ((hPresToWide _ (Or.inl rfl)).trans hTrimSigned)
    · exact hPrepPorts.2.1.trans ((hPresToWide _ (Or.inr (Or.inl rfl))).trans hWideAtTrim)
    · have h2 := hPresToWide _ (Or.inr (Or.inr (Or.inl rfl)))
      have h3 : mTrim CofinalPrepareReceiptsCm.quotaSource = mRec CofinalPrepareReceiptsCm.quotaSource := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      exact hPrepPorts.2.2.1.trans (h2.trans (h3.trans hMinRec))
    · exact (hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans
        ((hPresToWide _ (Or.inl rfl)).trans hTrimSigned)
    · have h1 := hHistEq (.inl HistoryDemandLiveInputCm.mainLedger)
      exact h1.trans (by simp [historyFirst, seedFirst, initialSeedFirst, HistoryDemandEmitCm.surveyState,
        HistoryOpenedBandCm.state, HistoryDemandLiveInputCm.bank, HistoryDemandLiveInputCm.mainLedger,
        PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank]; rfl)
    · exact (hPrepPres CofinalOversampleMainTrimCm.driverWideAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans
        ((hPresToWide _ (Or.inr (Or.inl rfl))).trans hWideAtTrim)
    · have h1 := hPrepPres (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have hGeoNeRow : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ≠
          CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt := by
        intro h
        dsimp only [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
          WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
          CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
        cases h
      have h2 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right hGeoNeRow, ite_eq_left rfl]
      have h3 : mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
          mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        have h4 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
            mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have h6 : mTrim (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
            mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
      have h3 : mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
          mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        have h4 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
            mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        have h6 : mTrim (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
            mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres CofinalWidePortsMountCm.planAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide CofinalWidePortsMountCm.planAt = mHist CofinalWidePortsMountCm.savedAt := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_left rfl]
      have h3 : mHist CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
        have h4 : mWide CofinalWidePortsMountCm.savedAt = mHist CofinalWidePortsMountCm.savedAt := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        have h6 : mTrim CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres CofinalWidePortsMountCm.stampAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide CofinalWidePortsMountCm.stampAt =
          tape (WideDirectStampCm.stamps rows.length q.N) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_left rfl]
      exact h1.trans h2
    · intro pC
      have h1 := hPrepPres (.inl pC) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide (.inl pC) = mHist (.inl pC) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        simp only [ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.stampAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.planAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠
            CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠
            CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)]
      have h3 : mHist (.inl pC) = CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ (fun _ h => by cases h))
      have h4 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) = mRes (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ (fun _ h => by cases h))
      have h5 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (p := .inl pC) (fun _ h => by cases h)
      have h6 := CofinalHistoryResidentMountCm.aside mTrim false (p := .inl pC) (fun _ h => by cases h)
      have h7 : mTrim (.inl pC) = mRec (.inl pC) := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
    · intro q' hq'
      have hqEq : saved q = saved q' :=
        Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).1)
    · intro q' hq'
      have hqEq : saved q = saved q' :=
        Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).2)
  exact ⟨completed, cMain, numbered, mRec, mPrep, _, _, _,
    hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow, hSplit, hCovMain, rfl, rfl,
    hMainExec, hCont, hRecExec, hPickFits', hNoFactor, hTrimAndPrep, hPost⟩

/-! #### `clearSourceD`-aware Stage-2 variants (automatic `.d = []` discharge via `clearSourceD_d`) -/

/-- `clearSourceD` leaves every `preludeSetupBank` port untouched (since `FreshAuxAfterMainCm.entryPort`
never targets `original .d`). -/
theorem preludeSetupBank_clearSourceD (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell) :
    preludeSetupBank (CofinalMainResidentFeedCm.clearSourceD outPrelude) = preludeSetupBank outPrelude := by
  funext i
  apply CofinalMainResidentFeedCm.clearSourceD_other
  intro h
  rcases i with ((c | ph) | ex)
  · cases c <;>
    · dsimp only [CofinalGroupedAuxCm.openPort, CofinalFreshAuxCm.port, GroupedAuxAfterMainCm.entryPort,
        FreshAuxAfterMainCm.entryPort, CofinalMainResidentFeedCm.sourceDPort,
        CofinalMainSignedMountCm.mainPort, GroupedAuxAfterMainCm.mainPort] at h
      cases h
  · rcases ph with ph | ob
    · dsimp only [CofinalGroupedAuxCm.openPort, CofinalFreshAuxCm.port, GroupedAuxAfterMainCm.entryPort,
        FreshAuxAfterMainCm.entryPort, CofinalMainResidentFeedCm.sourceDPort,
        CofinalMainSignedMountCm.mainPort, GroupedAuxAfterMainCm.mainPort] at h
      cases h
    · cases ob with
      | none =>
        dsimp only [CofinalGroupedAuxCm.openPort, CofinalFreshAuxCm.port, GroupedAuxAfterMainCm.entryPort,
          FreshAuxAfterMainCm.entryPort, CofinalMainResidentFeedCm.sourceDPort,
          CofinalMainSignedMountCm.mainPort, GroupedAuxAfterMainCm.mainPort] at h
        cases h
      | some b =>
        cases b <;>
        · dsimp only [CofinalGroupedAuxCm.openPort, CofinalFreshAuxCm.port, GroupedAuxAfterMainCm.entryPort,
            FreshAuxAfterMainCm.entryPort, CofinalMainResidentFeedCm.sourceDPort,
            CofinalMainSignedMountCm.mainPort, GroupedAuxAfterMainCm.mainPort] at h
          cases h
  · dsimp only [CofinalGroupedAuxCm.openPort, CofinalFreshAuxCm.port, GroupedAuxAfterMainCm.entryPort,
      FreshAuxAfterMainCm.entryPort, CofinalMainResidentFeedCm.sourceDPort,
      CofinalMainSignedMountCm.mainPort, GroupedAuxAfterMainCm.mainPort] at h
    cases h

/-- Discharges all 4 `hCompactIn` obligations on `outMain` over `clearSourceD outPrelude`
from `hMin` and `hCompNonD` (only requiring the 5 non-`.d` stack registers on `outPrelude`;
`.d = []` is discharged automatically via `CofinalMainResidentFeedCm.clearSourceD_d`). -/
theorem compactIn_of_outPrelude_clearD
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (N lo hi count : ℕ) (key : T) (signedCells : List Cell)
    (minRows u v : ℕ) (j f clock : List Cell)
    (hMin : outPrelude (capPort (.inr .minimum)) = Compact.bin minRows)
    (hCompNonD : ∀ p : Compact.Stack, p ≠ .d →
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)) =
        Compact.setup (Compact.bin (u * v)) j f clock [] [] p) :
    let outPrelude' := CofinalMainResidentFeedCm.clearSourceD outPrelude
    let outMain := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPrelude' N lo hi count key signedCells)
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    mS (.inr CofinalMainReceiptMountCm.historyAt) = [] ∧
    mS (.inr CofinalMainReceiptMountCm.wideAt) = [] ∧
    mS CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows ∧
    CofinalWideFirstMainFactorMountCm.compactProjection mS =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
  let outPrelude' := CofinalMainResidentFeedCm.clearSourceD outPrelude
  have hMin' : outPrelude' (capPort (.inr .minimum)) = Compact.bin minRows :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans hMin
  have hComp' : (fun p : Compact.Stack =>
      outPrelude' (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p))) =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
    funext p
    cases p with
    | d =>
      exact CofinalMainResidentFeedCm.clearSourceD_d outPrelude
    | x =>
      exact (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans
        (hCompNonD .x (by nofun))
    | j =>
      exact (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans
        (hCompNonD .j (by nofun))
    | f =>
      exact (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans
        (hCompNonD .f (by nofun))
    | clock =>
      exact (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans
        (hCompNonD .clock (by nofun))
    | flag =>
      exact (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans
        (hCompNonD .flag (by nofun))
  exact compactIn_of_outPrelude start outPrelude' N lo hi count key signedCells
    minRows u v j f clock hMin' hComp'

/-- Plug-and-play `clearSourceD` Stage-2 concrete execution theorem: takes `outPrelude` BEFORE
`CofinalMainResidentFeedCm.block` and `clearSourceD outPrelude` AFTER `CofinalMainResidentFeedCm.block`,
automatically discharging `(clearSourceD outPrelude) (mainPort (original .d)) = []` via `clearSourceD_d`. -/
theorem stage2_concrete_exec_from_prelude_clearD
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k S U W top : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (setupOut : SetupOpened rh grh column x hA afterA)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {cFirst cGrouped cPrelude : List Bool}
    {wFirst wGrouped wPrelude : ℕ}
    (hSetupSplit : afterA = (cFirst ++ cGrouped ++ cPrelude) ++ setupOut.wide.afterWideProbe)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (hBudget : top + fixed W (fuel q.N) ≤ BitReachedDescentCharge.perLaunchBudget q.N)
    {keyWork : ℕ}
    (live : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart (source privateRates k pos)) outPrelude)) = true)
    (lo hi archW minRows : ℕ)
    (key : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart (source privateRates k pos)) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        a.key lo hi []) keyWork)
    (planEq : outPrelude savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {tailMain : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (hRowArch : ∀ row ∈ rows, width row.archive ≤ archW)
    (savedRows : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (fair : Stream) (hCovPost : Draw.Covers fair 0 setupOut.wide.afterWideProbe)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read setupOut.wide.afterWideProbe =
      some (receipts, tailMain))
    (j f clock : List Cell)
    (hMinPrelude : outPrelude (capPort (.inr .minimum)) = Compact.bin minRows)
    (hCompPreludeNonD : ∀ p : Compact.Stack, p ≠ .d →
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)) =
        Compact.setup (Compact.bin (u * v)) j f clock [] [] p)
    (pAux : CofinalAuxInputCm.Plan)
    (jJob : CorrectedRuntimeBandQueueCm.Job) (jsJob : List CorrectedRuntimeBandQueueCm.Job)
    (hJobsSched : ExactAuxJobListCm.jobs pAux.numeric pAux.bands = jJob :: jsJob)
    (hBandsPrelude : outPrelude (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pAux).left)
    (hEarlyBillFits : ∀ (completed : List (ReachedRow q.N)) (numbered : List (Record q.N))
        (d : MainFactorPickCm.Proper (u * v)),
      completed.map ReachedRow.row = rows →
      completed.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numbered.map (frame lo hi) →
      let M := stage2FrameCap q.N W archW rows.length lo hi
      let wMain := Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum
      let wRec := CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hqN ▸ numbered) + 1 +
              (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    let M := stage2FrameCap q.N W archW rows.length lo hi
    let outPrelude' := CofinalMainResidentFeedCm.clearSourceD outPrelude
    ∃ (completed : List (ReachedRow q.N)) (cMain : List Bool) (numbered : List (Record q.N))
      (mRec mPrep : Store Tape Cell) (wMain wRec wPrep : ℕ),
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
          (batch (ReachedRow.output 0 lo hi) completed).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
      let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
      let historyFirst := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state (initialSeedFirst newReceipt) (fun _ => [])
          (preludeSetupBank outPrelude) [] jJob jsJob [] [] [] [] [] false) [] []
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates a.key
        lo hi a.s.Q a.s.r 20 W (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      setupOut.wide.afterWideProbe = cMain ++ tailMain ∧
      Draw.Covers fair 0 cMain ∧
      wMain = Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum ∧
      wRec = CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M ∧
      mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude) outMain cMain wMain ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain)) = true ∧
      (receipt.subcall CofinalMainReceiptMountCm.block).Exec
        (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec ∧
      MainFactorPickCm.Fits lo hi M numbered ∧
      MainFactorPickCm.first numbered = Option.none ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRec mPrep [] wPrep ∧
      Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
  intro M outPrelude'
  obtain ⟨completed, cMain, numbered, hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow,
    hSplit, hMainExec, hCont⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD mounted ready paid inputFits outputFits
      (source privateRates k pos) outPrelude live lo hi [] key planEq fit savedRows observed
  simp only [List.append_nil] at hMainExec hCont
  let outMain := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
      (batch (ReachedRow.output 0 lo hi) completed).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
  have hCovMain : Draw.Covers fair 0 cMain :=
    (Draw.covers_append.mp (hSplit ▸ hCovPost)).1
  have hservW : Served engine a.key q.N W (MainHybridReaderCm.source c a) := by
    have hserv := CofinalMainCallbackOutputRateCm.served ready paid inputFits outputFits hBudget
    intro p prime small coins tail o hit
    obtain ⟨u, hcut, hwo, hrun⟩ := hserv p prime small hit
    exact ⟨u, hcut, hwo.trans outputFits, hrun⟩
  have hCompIdx : ∀ r ∈ completed, r.index ≤ rows.length := by
    intro r hr
    have hmem : r.index ∈ List.range' 0 rows.length := hIdx ▸ List.mem_map_of_mem hr
    rcases List.mem_range'.mp hmem with ⟨i, hi, heq⟩
    omega
  have hCompArch : ∀ r ∈ completed, width r.row.archive ≤ archW := by
    intro r hr
    exact hRowArch r.row (hRows ▸ List.mem_map_of_mem hr)
  have hCompAns : ∀ r ∈ completed, width (BitTape.Private.FactorScan.tree r.answer) ≤
      BitTape.Private.FactorScan.bound q.N W := by
    intro r hr
    obtain ⟨ans, coins, tail, hhit, hfitr, hansEq, _⟩ := hPaidRow r hr
    rw [hansEq]
    exact CofinalReachedMainSurveyWidthCm.returned hservW r.row hfitr hhit
  have hRecFits' := stage2_recFits_of_served (W := W) (archW := archW) (endOrdinal := rows.length)
    (lo := lo) (hi := hi) completed hCompIdx hCompArch hCompAns
  have hNumIdx : ∀ t ∈ numbered, t.1 ≤ rows.length := by
    intro t ht
    have hmem : t.1 ∈ List.range' 0 rows.length := by
      rw [← hIdx, ← hNumOrd]
      exact List.mem_map_of_mem ht
    rcases List.mem_range'.mp hmem with ⟨i, hi, heq⟩
    omega
  have hNumAns : ∀ t ∈ numbered, width (BitTape.Private.FactorScan.tree t.2) ≤
      BitTape.Private.FactorScan.bound q.N W := by
    intro t ht
    have hmem : frame lo hi t ∈ completed.map (ReachedRow.receipt lo hi) := by
      rw [hRecs, hPrinted]
      exact List.mem_map_of_mem ht
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    have hEqOut : BitTape.Private.FactorScan.tree t.2 = BitTape.Private.FactorScan.tree r.answer :=
      congrArg (fun x : T => x.left.right) hreq.symm
    rw [hEqOut]
    exact hCompAns r hr
  obtain ⟨hPickFits', hFrameW'⟩ := stage2_pickFits_and_frameWidth_of_served
    (W := W) (archW := archW) (endOrdinal := rows.length) (lo := lo) (hi := hi)
    numbered hNumIdx hNumAns
  obtain ⟨hEmptyH, hEmptyW, hMinS, hCompS⟩ := compactIn_of_outPrelude_clearD
    (source privateRates k pos) outPrelude q.N lo hi rows.length a.key
    (batch (ReachedRow.output 0 lo hi) completed).reverse minRows u v j f clock
    hMinPrelude hCompPreludeNonD
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hSavedS : mS (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completed).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
      (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨hRecExec, hHistRec, hSignedRec, hCompRec⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mS lo hi M completed
      hSavedS hEmptyH hEmptyW hRecFits'
  let mRec := overlay receipt mS
    (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
      (batch (ReachedRow.receipt lo hi) completed).reverse)
  have hHistRecNum : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numbered).reverse := by
    dsimp only [mRec]
    rw [hHistRec]
    congr 1
    have hmap : completed.map (ReachedRow.receipt lo hi) =
        numbered.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecs.trans hPrinted
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  have hCompProjRec : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
    have heq : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
        CofinalWideFirstMainFactorMountCm.compactProjection mS := by
      funext p; exact hCompRec p
    rw [heq]; exact hCompS
  have hCutMain : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain) ++ tailMain := by
    simp only [hSetupSplit, hSplit, List.append_assoc]
  have hNoFactor : MainFactorPickCm.first numbered = Option.none := by
    have hgo : ∀ (N : ℕ) (hN : N = u * v) (nums : List (Record N)),
        MainFactorPickCm.Fits lo hi M nums →
        mRec CofinalWideFirstMainFactorMountCm.historyAt =
          (batch (HistoryDemandSurveyCm.mainFrame lo hi) nums).reverse →
        (∀ d : MainFactorPickCm.Proper (u * v),
          Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
            (wFirst + wGrouped + wPrelude +
              Wave3GConcreteStages23ExecCm.mainRestWork keyWork
                (CofinalMainSignedContextCm.fare q a.key lo hi)
                (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum +
              (CofinalPublicReceiptCostCm.receiptWork
                (batch (ReachedRow.output 0 lo hi) completed).length
                (batch (ReachedRow.receipt lo hi) completed).length completed.length M + 1 +
                (1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hN ▸ nums) + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2)) + 1 +
                  (1 + 2 + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2))) + 2)) ≤
            CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) →
        MainFactorPickCm.first nums = Option.none := by
      rintro _ rfl nums hF hH hB
      exact Wave3GConcreteGoldenStages23Cm.stage2_no_early_main_factor odd pos s x hfault hA
        afterA tailMain hcomp hCutMain hFirst hGrouped hPrelude hMainExec hCont hRecExec
        j f clock lo hi M nums hF hH hCompProjRec hB
    exact hgo q.N hqN numbered hPickFits' hHistRecNum
      (fun d => hEarlyBillFits completed numbered d hRows hRecs hPrinted)
  have hMinRec : mRec CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows := by
    have h1 := overlay_at receipt mS
      (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
      (i := .inl (.inl (.inl (capPort (.inr .minimum))))) rfl
    have hne1 : (Sum.inl (.inl (.inl (capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.historyAt := by nofun
    have hne2 : (Sum.inl (.inl (.inl (capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.wideAt := by nofun
    have h2 : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse
        (.inl (.inl (.inl (capPort (.inr .minimum))))) =
        mS CofinalMainSuccessTallyCm.minimumAt := by
      rw [CofinalMainReceiptMountCm.installed, ite_eq_right (fun h => h.elim hne1 hne2)]
      rfl
    exact h1.trans (h2.trans hMinS)
  let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
  let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
  let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  let mTrim := CofinalOversampleMainTrimCm.installed mRec newSigned newReceipt
  have hTrimSigned : mTrim CofinalOversampleMainTrimCm.driverSignedAt = newSigned := by
    simp [mTrim, CofinalOversampleMainTrimCm.installed]
  have hTrimHist : mTrim CofinalOversampleMainTrimCm.driverHistoryAt = newReceipt := by
    have hne : CofinalOversampleMainTrimCm.driverHistoryAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hTrimAway : ∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      p ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim p = (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
            (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p := by
    rw [hTrimSigned]
    intro p hS' hH' hW'
    have h1 : mTrim p = mRec p := by
      have hneHW : ¬ (p = CofinalOversampleMainTrimCm.driverHistoryAt ∨
          p = CofinalOversampleMainTrimCm.driverWideAt) := fun h => h.elim hH' hW'
      simp only [mTrim, CofinalOversampleMainTrimCm.installed, ite_eq_right hS', ite_eq_right hneHW]
    rw [h1]
    rcases p with pC | pR
    · have h2 := hCompRec pC
      have hcompEq : ∀ z1 z2 : List Cell,
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key z1)
              (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) =
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key z2)
              (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) := by
        intro z1 z2
        cases hf : CofinalWinningDriverCm.main.fromSlot (.inl pC) with
        | none => rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
        | some qM =>
          have hto := CofinalWinningDriverCm.main.backward _ _ hf
          rw [overlay_at _ _ _ hto, overlay_at _ _ _ hto]
          have hne : qM ≠ CofinalMainSignedContextCm.signedPort := by
            intro heq; subst heq
            have := hMainSignedPort.symm.trans (Option.some.inj hto)
            cases this
          rcases qM with ((_ | (q2 | _)) | (q3 | _))
          · rfl
          · cases q2 with
            | rev => exact (hne rfl).elim
            | _ => rfl
          · rfl
          · cases q3 <;> rfl
          · rfl
      exact h2.trans (hcompEq _ _)
    · have h2 : mRec (.inr pR) = mS (.inr pR) := by
        have ha := overlay_at receipt mS
          (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse) (i := pR) rfl
        have hneH : pR ≠ CofinalMainReceiptMountCm.historyAt := fun e => hH' (congrArg Sum.inr e)
        have hneW : pR ≠ CofinalMainReceiptMountCm.wideAt := fun e => hW' (congrArg Sum.inr e)
        have hb : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse pR = mS (.inr pR) := by
          simp [CofinalMainReceiptMountCm.installed, hneH, hneW]
        exact ha.trans hb
      rw [h2]
      dsimp only [mS, outMain]
      cases hf : CofinalWinningDriverCm.main.fromSlot (.inr pR) with
      | none => rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
      | some qM =>
        have hto := CofinalWinningDriverCm.main.backward _ _ hf
        rw [overlay_at _ _ _ hto, overlay_at _ _ _ hto]
        have hne : qM ≠ CofinalMainSignedContextCm.signedPort := by
          intro heq; subst heq
          have := hMainSignedPort.symm.trans (Option.some.inj hto)
          exact hS' this.symm
        rcases qM with ((_ | (q2 | _)) | (q3 | _))
        · rfl
        · cases q2 with
          | rev => exact (hne rfl).elim
          | _ => rfl
        · rfl
        · cases q3 <;> rfl
        · rfl
  have hBandsPrelude' : outPrelude' (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pAux).left :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans hBandsPrelude
  obtain ⟨hResF1, hResF2, hBandsRes, hRtRes, hHistView, hCurHist, hGeoF, hRowF, hPlanF, hStampF,
    hSgnF, hStkF, hQtaF, hNoWide, hNoMask, hNoRuleCtx, hNoCertCtx, hNoScanCtx, hNoMaskWalkCtx⟩ :=
    prepReady_of_outPrelude (source privateRates k pos) outPrelude' q.N lo hi rows.length a.key
      pAux jJob jsJob hBandsPrelude' mTrim hTrimAway
  have hSetupEq : preludeSetupBank outPrelude' = preludeSetupBank outPrelude :=
    preludeSetupBank_clearSourceD outPrelude
  rw [hSetupEq] at hRtRes
  rw [hTrimHist, hSetupEq] at hHistView hCurHist hGeoF hRowF hPlanF hStampF hSgnF hStkF hQtaF hNoWide hNoMask hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  let sSetup := preludeSetupBank outPrelude
  let seedFirst := initialSeedFirst newReceipt
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (jJob :: jsJob) [] [] []
  let historyFirst := HistoryDemandEmitCm.surveyState
    (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] jJob jsJob [] [] [] [] [] false) [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
  let mWide := CofinalWidePortsMountCm.installed mHist q.N rows.length
  let xSurv : CofinalWinningSurveyHeadersCm.Input := ⟨q, lo, hi⟩
  let mPrep := CofinalPrepareReceiptsCm.prepared mWide xSurv
  have hResExec := (CofinalHistoryResidentMountCm.reached mTrim hResF1 hResF2).1
  have hLoadExec := CofinalHistoryJobsMountCm.loaded mRes pAux (fun _ => []) sSetup [] [] [] []
    hBandsRes hRtRes
  dsimp only at hLoadExec
  rw [hJobsSched] at hLoadExec
  have hOpenExec := CofinalHistoryJobsMountCm.opened (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
    (HistoryBandRollCm.opened seedFirst (fun _ => []) sSetup [] jJob jsJob [] [] [] [] [] false)
    hHistView
  have hJobsExec := hLoadExec.seq hOpenExec
  obtain ⟨_, hWidePortsExec⟩ := CofinalWidePortsMountCm.reached mHist q.N lo hi rows.length a.key
    hCurHist hGeoF hRowF hPlanF hStampF
  have hTargetNeOther : ∀ (b : Bool) (i : CofinalHistoryResidentMountCm.Setup),
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverSignedAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverHistoryAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalOversampleMainTrimCm.driverWideAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalPrepareReceiptsCm.quotaSource ∧
      CofinalHistoryResidentMountCm.target b i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryResidentMountCm.target b i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalWidePortsMountCm.savedAt ∧
      CofinalHistoryResidentMountCm.target b i ≠ CofinalWinningSurveyMountCm.firstBoundsAt := by
    intro b i
    cases b <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  have hHistNeNonHist : ∀ (i : CofinalHistoryJobsMountCm.History),
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalOversampleMainTrimCm.driverSignedAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalOversampleMainTrimCm.driverWideAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.quotaSource ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.savedAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWinningSurveyMountCm.firstBoundsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠
        CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.planAt ∧
      CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWidePortsMountCm.stampAt := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  have hPresToWide : ∀ p,
      (p = CofinalOversampleMainTrimCm.driverSignedAt ∨
       p = CofinalOversampleMainTrimCm.driverWideAt ∨
       p = CofinalPrepareReceiptsCm.quotaSource ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
       p = CofinalWidePortsMountCm.savedAt ∨
       p = CofinalWinningSurveyMountCm.firstBoundsAt) →
      mWide p = mTrim p := by
    intro p hp
    have hnotCtx : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        p ≠ CofinalWidePortsMountCm.planAt ∧ p ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by nofun, by nofun, by nofun, by nofun⟩
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
      intro i; have := hHistNeNonHist i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
      intro b i; have := hTargetNeOther b i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
    simp only [ite_eq_right hnotCtx.2.2.2, ite_eq_right hnotCtx.2.2.1,
      ite_eq_right hnotCtx.2.1, ite_eq_right hnotCtx.1]
    have h1 : mHist p = CofinalHistoryJobsMountCm.loadedWith mRes rQueue p :=
      overlay_off _ _ _ (injection_off _ _ hnotH)
    have h2 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue p = mRes p :=
      overlay_off _ _ _ (injection_off _ _ hnotR)
    have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
      true (hnotT true)
    have h4 := CofinalHistoryResidentMountCm.aside mTrim false (hnotT false)
    exact h1.trans (h2.trans (h3.trans h4))
  have hMainPlanPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
      CofinalWidePortsMountCm.savedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hMainBoundsPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
      CofinalWinningSurveyMountCm.firstBoundsAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hPlanEq' : outPrelude' savedPlanPort = tape (saved q) :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans planEq
  have hRecSaved : mRec CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    have h1 : mRec CofinalWidePortsMountCm.savedAt = mS CofinalWidePortsMountCm.savedAt := by
      change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
      rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]
      rfl
    have h2 : mS CofinalWidePortsMountCm.savedAt = outMain CofinalMainSignedContextCm.planPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.planPort) (congrArg some hMainPlanPort)
    exact h1.trans (h2.trans hPlanEq')
  have hWideSaved : mWide CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have h1 : mTrim CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
      dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact h1.trans hRecSaved
  have hWideBounds : mWide CofinalWinningSurveyMountCm.firstBoundsAt =
      tape (BandLowerDependenciesCm.bounds lo hi) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
    have h1 : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
        mS CofinalWinningSurveyMountCm.firstBoundsAt := by
      have h1a : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
          mRec CofinalWinningSurveyMountCm.firstBoundsAt := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      have h1b : mRec CofinalWinningSurveyMountCm.firstBoundsAt =
          mS CofinalWinningSurveyMountCm.firstBoundsAt := by
        change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
        rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
        dsimp only [CofinalMainReceiptMountCm.installed]
        rw [ite_eq_right (by rintro (h | h) <;> cases h)]
        rfl
      exact h1a.trans h1b
    have h2 : mS CofinalWinningSurveyMountCm.firstBoundsAt =
        outMain CofinalMainSignedContextCm.boundsPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hMainBoundsPort)
    exact h1.trans h2
  have hTrimAndPrep := Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
    mRec lo hi M minRows numbered completed hMinRec hHistRecNum hSignedRec (hRecs.trans hPrinted)
    (stage2_frameCap_ge_30 q.N W archW rows.length lo hi) hFrameW'
    xSurv hResExec hJobsExec hWidePortsExec hSgnF hStkF hQtaF hWideSaved hWideBounds hNoWide hNoMask
    hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  have hPrepPres : ∀ p, p ≠ CofinalPrepareReceiptsCm.solverQuota →
      p ≠ CofinalPrepareReceiptsCm.stockReceipt →
      p ≠ CofinalPrepareReceiptsCm.solverSigned →
      p ≠ CofinalWinningSurveyMountCm.wideAt →
      p ≠ CofinalWinningSurveyMountCm.maskAt →
      p ≠ CofinalPrepareReceiptsCm.ruleCtxAt →
      p ≠ CofinalPrepareReceiptsCm.certCtxAt →
      p ≠ CofinalPrepareReceiptsCm.scanCtxAt →
      p ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt → mPrep p = mWide p := by
    intro p h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact CofinalPrepareReceiptsCm.prepared_other mWide xSurv h3 h2 h1 h4 h5 h6 h7 h8 h9
  have hWideAtTrim : mTrim CofinalOversampleMainTrimCm.driverWideAt = newReceipt := by
    have hne : CofinalOversampleMainTrimCm.driverWideAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hHistEq : ∀ i, mPrep (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i := by
    intro i
    have h1 := hPrepPres (CofinalHistoryJobsMountCm.historyAt i)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    have hnotC := hHistNeNonHist i
    have h2 : mWide (CofinalHistoryJobsMountCm.historyAt i) =
        mHist (CofinalHistoryJobsMountCm.historyAt i) := by
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.2, ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.1,
        ite_eq_right hnotC.2.2.2.2.2.2.2.2.1, ite_eq_right hnotC.2.2.2.2.2.2.2.1]
    have h3 : mHist (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i :=
      overlay_at history (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst (i := i) rfl
    exact h1.trans (h2.trans h3)
  have hPrepPorts := CofinalPrepareReceiptsCm.prepared_ports mWide xSurv
  have hPost : Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
    refine
      { picked_eq := ⟨?_, ?_, ?_⟩
        driver_receipts_eq := ⟨?_, ?_, ?_⟩
        wide_ports_eq := ⟨?_, ?_, ?_, ?_⟩
        history_eq := hHistEq
        compact_eq := ?_
        hWideSurveyAt := ?_
        hMaskSurveyAt := ?_
        hRuleCtxAt := hPrepPorts.2.2.2.2.2.1
        hCertCtxAt := hPrepPorts.2.2.2.2.2.2.1
        hScanCtxAt := hPrepPorts.2.2.2.2.2.2.2.1
        hMaskWalkCtxAt := hPrepPorts.2.2.2.2.2.2.2.2 }
    · exact hPrepPorts.1.trans ((hPresToWide _ (Or.inl rfl)).trans hTrimSigned)
    · exact hPrepPorts.2.1.trans ((hPresToWide _ (Or.inr (Or.inl rfl))).trans hWideAtTrim)
    · have h2 := hPresToWide _ (Or.inr (Or.inr (Or.inl rfl)))
      have h3 : mTrim CofinalPrepareReceiptsCm.quotaSource = mRec CofinalPrepareReceiptsCm.quotaSource := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      exact hPrepPorts.2.2.1.trans (h2.trans (h3.trans hMinRec))
    · exact (hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans
        ((hPresToWide _ (Or.inl rfl)).trans hTrimSigned)
    · have h1 := hHistEq (.inl HistoryDemandLiveInputCm.mainLedger)
      exact h1.trans (by simp [historyFirst, seedFirst, initialSeedFirst, HistoryDemandEmitCm.surveyState,
        HistoryOpenedBandCm.state, HistoryDemandLiveInputCm.bank, HistoryDemandLiveInputCm.mainLedger,
        PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank]; rfl)
    · exact (hPrepPres CofinalOversampleMainTrimCm.driverWideAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans
        ((hPresToWide _ (Or.inr (Or.inl rfl))).trans hWideAtTrim)
    · have h1 := hPrepPres (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have hGeoNeRow : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ≠
          CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt := by
        intro h
        dsimp only [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
          WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
          CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
        cases h
      have h2 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right hGeoNeRow, ite_eq_left rfl]
      have h3 : mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
          mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        have h4 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
            mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have h6 : mTrim (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
            mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
      have h3 : mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
          mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        have h4 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
            mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        have h6 : mTrim (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
            mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres CofinalWidePortsMountCm.planAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide CofinalWidePortsMountCm.planAt = mHist CofinalWidePortsMountCm.savedAt := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_left rfl]
      have h3 : mHist CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
        have h4 : mWide CofinalWidePortsMountCm.savedAt = mHist CofinalWidePortsMountCm.savedAt := by
          dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
        have h5 := hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        have h6 : mTrim CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
          dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
          rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        exact h4.symm.trans (h5.trans h6)
      exact h1.trans (h2.trans h3)
    · have h1 := hPrepPres CofinalWidePortsMountCm.stampAt
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide CofinalWidePortsMountCm.stampAt =
          tape (WideDirectStampCm.stamps rows.length q.N) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_left rfl]
      exact h1.trans h2
    · intro pC
      have h1 := hPrepPres (.inl pC) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      have h2 : mWide (.inl pC) = mHist (.inl pC) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        simp only [ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.stampAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.planAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠
            CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt),
          ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠
            CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)]
      have h3 : mHist (.inl pC) = CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ (fun _ h => by cases h))
      have h4 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) = mRes (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ (fun _ h => by cases h))
      have h5 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim false)
        true (p := .inl pC) (fun _ h => by cases h)
      have h6 := CofinalHistoryResidentMountCm.aside mTrim false (p := .inl pC) (fun _ h => by cases h)
      have h7 : mTrim (.inl pC) = mRec (.inl pC) := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
    · intro q' hq'
      have hqEq : saved q = saved q' :=
        Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).1)
    · intro q' hq'
      have hqEq : saved q = saved q' :=
        Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).2)
  exact ⟨completed, cMain, numbered, mRec, mPrep, _, _, _,
    hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow, hSplit, hCovMain, rfl, rfl,
    hMainExec, hCont, hRecExec, hPickFits', hNoFactor, hTrimAndPrep, hPost⟩

/-- `clearSourceD`-aware Stage-2 fibre replay corollary: takes `outPreludeT` BEFORE
`CofinalMainResidentFeedCm.block` and `clearSourceD outPreludeT` AFTER
`CofinalMainResidentFeedCm.block`, replaying `mainRest` + `receipt` + `trim` +
`prepareReceipts` with identical `cMain`, identical Wide/Narrow demand ports, and
aligned trimmed rows (`PreTrimSource`). -/
theorem stage2_fibre_replay_clearD
    {u v rawLen k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v) (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
      (classEquiv.symm startClass) (fun i => classEquiv.symm (draws i))
      CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : RamifiedTranslation.A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ)
    (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (t : Fibre startClass (endpointClasses startClass draws)) :
    ∃ hT,
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm startClass) (fun i => classEquiv.symm (t i).val)
        CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hT, afterA) ∧
      ReachedNarrowCRTPrivatePrefixCm.observed hT = ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
      ∀ (rowsT : List (Row q.N)),
        (hqN ▸ rowsT : List (Row (u * v))).map
          (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
        (∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N) →
        ∀ (startStore : Store Compact.Stack Cell)
          (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
          (keyWorkT : ℕ),
          let outPreludeT' := CofinalMainResidentFeedCm.clearSourceD outPreludeT
          CofinalMainSignedSchedulerCm.admitted
            (peek (overlay link (mainStart startStore) outPreludeT)) = true →
          CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart startStore) outPreludeT)
            (CofinalMainSignedContextCm.start outPreludeT' a.key lo hi []) keyWorkT →
          outPreludeT savedPlanPort = tape (saved q) →
          outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
            (PrivateArchiveCapCm.stream (rowsT.map fun row =>
              FullPrivateParityCm.augmented row.retained)).reverse →
          (∀ completedT : List (ReachedRow q.N),
              completedT.map ReachedRow.row = rowsT →
              completedT.map ReachedRow.index = List.range' 0 rowsT.length →
              completedT.map (ReachedRow.receipt lo hi) = receipts →
              MainReceiptProjectionCm.fits lo hi M completedT) →
          ∀ (mPrepT : Store Tape Cell)
            (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell),
            (∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
              completedT.map ReachedRow.row = rowsT →
              completedT.map (ReachedRow.receipt lo hi) = receipts →
              receipts = numberedT.map (frame lo hi) →
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT' q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
              let mRecT := overlay receipt mST
                (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
                  (batch (ReachedRow.receipt lo hi) completedT).reverse)
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
              mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
              (∃ wPrepT,
                (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                  mRecT mPrepT [] wPrepT ∧
                Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)) →
            ∃ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N))
              (mRecT : Store Tape Cell) (wMainT wRecT wPrepT : ℕ),
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT' q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              mainRest.Exec (overlay link (mainStart startStore) outPreludeT) outMainT cMain wMainT ∧
              canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT)) = true ∧
              (receipt.subcall CofinalMainReceiptMountCm.block).Exec
                (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT) mRecT wRecT ∧
              (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                mRecT mPrepT [] wPrepT ∧
              completedT.map (ReachedRow.receipt lo hi) = receipts ∧
              MainOutcomeBitsCm.flags numberedT = MainOutcomeBitsCm.flags numberedA ∧
              MainFactorPickCm.first numberedT = none ∧
              mPrepT CofinalOversampleMainTrimCm.driverHistoryAt =
                mPrepA CofinalOversampleMainTrimCm.driverHistoryAt ∧
              mPrepT CofinalOversampleMainTrimCm.driverWideAt =
                mPrepA CofinalOversampleMainTrimCm.driverWideAt ∧
              mPrepT CofinalPrepareReceiptsCm.stockReceipt =
                mPrepA CofinalPrepareReceiptsCm.stockReceipt ∧
              mPrepT CofinalPrepareReceiptsCm.solverQuota =
                mPrepA CofinalPrepareReceiptsCm.solverQuota ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) ∧
              mPrepT CofinalWidePortsMountCm.planAt = mPrepA CofinalWidePortsMountCm.planAt ∧
              mPrepT CofinalWidePortsMountCm.stampAt = mPrepA CofinalWidePortsMountCm.stampAt ∧
              ((((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take
                (2 * minRows)).map Prod.fst).Sublist completedT ∧
              (∀ (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap (hqN ▸ completedT))
                  (l : PrivateMixedDriverTailCm.Ledger (u * v)),
                l.original.Sublist
                  ((((((hqN ▸ completedT : List (ReachedRow (u * v))).zip
                    (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows)).map Prod.fst)) →
                Nonempty (ReachedNarrowCRTSelectionCm.Aligned startClass t
                  (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap src.flags) l)) := by
  rcases q with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  revert hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hCapA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA
  revert qN
  rintro _ rfl hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA hCapA
  obtain ⟨hT, hreadT, hobsT, _, hAgree⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
      rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot cap lo hi c a rowsA hCapA t
  refine ⟨hT, hreadT, hobsT, ?_⟩
  intro rowsT hCapT hFitT startStore outPreludeT keyWorkT outPreludeT' hLiveT hKeyT hPlanT hSavedRowsT
    hRecFitsT mPrepT historyFirstT hPrepStepT
  obtain ⟨hPubRows, hReaderEq⟩ := hAgree rowsT hCapT
  have hLenRows : rowsT.length = rowsA.length := hPubRows.length_eq.symm
  have hObsT : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsT).read afterWideProbe =
      some (receipts, tailMain) := by
    rw [← hReaderEq]; exact hObsA
  obtain ⟨completedT, cMainT, numberedT, hRowsT, hIdxT, hRecsT, hPrintedT, _, _, _,
    hSplitT, hMainExecT, hContT⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD mounted ready paid inputFits outputFits
      startStore outPreludeT hLiveT lo hi [] hKeyT hPlanT hFitT hSavedRowsT hObsT
  simp only [List.append_nil] at hMainExecT hContT
  have hcMainEq : cMainT = cMain := by
    have h := hSplitT.symm.trans hSplitA
    simpa using h
  subst hcMainEq
  obtain ⟨hFlagsEq, hNoFacImpl⟩ := flags_and_no_factor_of_map_frame_eq lo hi numberedA numberedT
    (hPrintedA.symm.trans hPrintedT)
  have hNoFacT : MainFactorPickCm.first numberedT = none := hNoFacImpl hNoFactorA
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeT' (u * v) lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
  have hEmptyHT : mST (.inr CofinalMainReceiptMountCm.historyAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hEmptyWT : mST (.inr CofinalMainReceiptMountCm.wideAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hSavedST : mST (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completedT).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart startStore)
      outMainT (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨hRecExecT, _, _, _⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mST lo hi M completedT
      hSavedST hEmptyHT hEmptyWT (hRecFitsT completedT hRowsT hIdxT hRecsT)
  let mRecT := overlay receipt mST
    (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
      (batch (ReachedRow.receipt lo hi) completedT).reverse)
  obtain ⟨hGeoEq, hRowEq, hSavEq, wPrepT, hPrepExecT, hPostT⟩ :=
    hPrepStepT completedT numberedT hRowsT hRecsT hPrintedT
  have hRecPairEq : completedA.map (ReachedRow.receipt lo hi) =
      completedT.map (ReachedRow.receipt lo hi) := hRecsA.trans hRecsT.symm
  have hBatchRecEq :
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows))).reverse =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows))).reverse := by
    rw [← hFlagsEq]
    exact congrArg List.reverse
      (batch_picked_receipt_eq lo hi (2 * minRows) completedT completedA
        (MainOutcomeBitsCm.flags numberedA) hRecPairEq.symm)
  refine ⟨completedT, numberedT, mRecT, _, _, wPrepT,
    hMainExecT, hContT, hRecExecT, hPrepExecT, hRecsT, hFlagsEq.symm, hNoFacT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows),
    ?_⟩
  · rw [hPostT.driver_receipts_eq.2.1, hPostA.driver_receipts_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.driver_receipts_eq.2.2, hPostA.driver_receipts_eq.2.2]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.1, hPostA.picked_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.2, hPostA.picked_eq.2.2]
  · rw [hPostT.wide_ports_eq.1, hPostA.wide_ports_eq.1]; exact hGeoEq
  · rw [hPostT.wide_ports_eq.2.1, hPostA.wide_ports_eq.2.1]; exact hRowEq
  · rw [hPostT.wide_ports_eq.2.2.1, hPostA.wide_ports_eq.2.2.1]; exact hSavEq
  · rw [hPostT.wide_ports_eq.2.2.2, hPostA.wide_ports_eq.2.2.2, hLenRows]
  · intro src l hlsub
    have hsub := hlsub.trans
      (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows))
    exact ⟨Wave3GConcreteTrimmedAlignmentCm.aligned_of_sublist src src.flags rfl l hsub⟩

end Stage2EntryHelpers

end Wave3GConcreteGoldenStage2ReadyCm

#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2FrameCap_rate
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_frameCap_ge_30
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_frameCap_ge_45
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_recFits_of_served
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_pickFits_and_frameWidth_of_served
#print axioms Wave3GConcreteGoldenStage2ReadyCm.compactIn_of_outPrelude
#print axioms Wave3GConcreteGoldenStage2ReadyCm.prepReady_of_outPrelude
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_concrete_exec_from_prelude
#print axioms Wave3GConcreteGoldenStage2ReadyCm.preludeSetupBank_clearSourceD
#print axioms Wave3GConcreteGoldenStage2ReadyCm.compactIn_of_outPrelude_clearD
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_concrete_exec_from_prelude_clearD
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_fibre_replay_clearD
