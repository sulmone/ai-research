/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseMidCm
public import Wave3GConcreteGoldenStage1LiteralCm
public import Wave3GConcreteGoldenSingleBandWorkCm
public import Wave3GConcreteGoldenPostScan2WorkCm
public import Wave3GConcreteGoldenDriverWorkCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenPostScan2WorkCm
public import CofinalWinningMixedCm
public import MixedExpandedResidentMountCm
public import HistoryDemandSurveyCm
public import NarrowBandWindowRequestsCm
import all NarrowBandWindowRequestsCm
public import CofinalMeasuredRadixWidthCm
import all CofinalMeasuredRadixWidthCm
public import Wave3GConcreteMainSetupBoundsCm
import all Wave3GConcreteMainSetupBoundsCm
public import PrivateMixedErasureDriverCm
public import BandArchiveIdealParityCm
import all BandArchiveIdealParityCm
public import MainTerminalSurveyFormatCm
import all MainTerminalSurveyFormatCm
public import CascadeTerminalWireCm
import all CascadeTerminalWireCm
import all Wave3GConcreteGoldenMasterCloseBridgeCm
import all CorrectedArchiveFrameCm
import all BandArchiveRationalParityCm
import all CompactSourceTemplateCm
import all RetimedMainSigmaNumbersCm
import all BulkMarkedReportBatchCm

public section

/-! Deterministic Stage-3/Stage-4 work-cap builders, `Rate` proofs, and `publicBudget`
closure supporting `Wave3GConcreteGoldenMasterCloseCm`:
1. `fieldFamilyWork_rate_eta` & `mixWorkCap_rate_eta`: sharp `Rate (max (3 * η) b)` proof
   for `PostScan2WorkCm.mixWorkCap` (handling `Rate η` on GroupedAux family/book/packet
   and linear `Rate b` on `archiveWork` without editing `PostScan2WorkCm`).
2. `concreteRecipeSlots` `columns`-independence (`concreteRecipeSlots_ready_eq`,
   `concreteRecipeSlots_waiting_eq`, `concreteRecipeSlots_chosen_eq`,
   `driver_continued_bounded_any_columns`) + explicit `Rate (13 / 100)` `concreteColsExplicit`.
3. Concrete `SingleBandWorkParams` + `OddNarrowTotalWorkParams` builders & `Rate` proofs
   for Stage-3 Odd-Narrow (`singleBand_exec_of_shifted_bundle_bounded`,
   `buildTwoPass_of_guardedAdaptiveRead_bounded`).
4. Master Stage-1/2/3/4 `stage1234_total_work_fits_publicBudget_eventual` closing
   `landingBill ≤ publicBudget k (u * v)` for all fibre histories! -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseWorkCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair)
open RamifiedTranslation
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source privateOut)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands bandFailure erasureBand compactAt tagAt)
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot snapshotInput)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupOpened)
open Wave3GConcreteGoldenStage3InstCm (wideColumns)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteMergedBook
   concreteRecipeSlots concreteRecipeSlots_batch_eq_recipeTokens)
open Wave3GConcreteGoldenStage4ExecPackCm
  (projectedPayload project_call_exact proposalBoundCap proposalBounds_of_cap
   coreReady_mono concreteBodyOfOpened)
open Wave3GConcreteGoldenSingleBandWorkBaseCm
open Wave3GConcreteGoldenSingleBandWorkStepCm
open Wave3GConcreteGoldenSingleBandWorkCm
open Wave3GConcreteGoldenPostScan2WorkCm
open Wave3GConcreteGoldenDriverWorkCm
open Wave3GConcreteGoldenMasterCloseCm

open CofinalWinningMixedCm (ordinalProgram)
open MixedExpandedResidentMountCm (choose)
open HistoryDemandSurveyCm (mainCode)
open private emitter from NarrowBandWindowRequestsCm
open private fast from CofinalMeasuredRadixWidthCm
open private timeBits_rate from Wave3GConcreteMainSetupBoundsCm
open private rowsFee_le width_rows_reverse hRatCutSz_rate0 pair_cost_rate0 from Wave3GConcreteGoldenPostScan2WorkCm
open PrivateMixedErasureDriverCm (start)
open private input_fast from BandArchiveIdealParityCm
open private frameFast from MainTerminalSurveyFormatCm
open private zerosFast from CascadeTerminalWireCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section W1. Sharp `Rate (max (3 * η) b)` for `PostScan2WorkCm.mixWorkCap` -/

private theorem width_left_le_w (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width a ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

private theorem width_right_le_w (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width b ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

private theorem width_follow_le_w (path : List Bool) (t : T) :
    width (RunBandPlanCm.follow path t) ≤ width t := by
  induction path generalizing t with
  | nil => exact le_rfl
  | cons b path ih =>
    cases b
    · exact (ih t.left).trans (width_left_le_w t)
    · exact (ih t.right).trans (width_right_le_w t)

private theorem width_pair_rate_w {X : ℕ → Type} {a : ℝ} {f g : ∀ N, X N → T}
    (hf : Rate a (fun N x => width (f N x)))
    (hg : Rate a (fun N x => width (g N x))) :
    Rate a (fun N x => width (.pair (f N x) (g N x))) := by
  simpa only [TreeIO.pair_width] using (hf.add hg).add ((Rate.c 1).widen hf.sign)

private theorem width_num_rate_w {X : ℕ → Type} {k : Cost X}
    (hk : Rate 0 (fun N x => (k N x).size)) :
    Rate 0 (fun N x => width (num (k N x))) :=
  (((Rate.c 4).left hk).add (Rate.c 1)).mono (Eventually.of_forall fun N x => Genus.width_num (k N x))

private theorem treeIO_bill_rate_w {X : ℕ → Type} {a : ℝ}
    (p : T) (x y : ∀ N, X N → T) (b : ∀ N, X N → Bool) (n : Cost X)
    (hx : Rate a (fun N i => width (x N i)))
    (hy : Rate a (fun N i => width (y N i)))
    (hn : Rate a n) :
    Rate (3 * a) (fun N i => TreeIO.bill p (x N i) (y N i) (b N i) (n N i)) := by
  let w : Cost X := fun N i => TreeIO.visits (x N i) (y N i) (n N i)
  have hw : Rate a w :=
    ((((Rate.c 40).left hx).add ((Rate.c 40).left hy)).add hn).add ((Rate.c 40).widen hx.sign)
  exact ((TreeIO.cubic_rate p hw).widen (by linarith)).mono
    (Eventually.of_forall fun N i => TreeIO.cubic_bound p (x N i) (y N i) (b N i) (n N i) (w N i) le_rfl)

private theorem resident_proj_rate_eta {X : ℕ → Type} {η : ℝ} (path : List Bool) {t : ∀ N, X N → T}
    (ht : Rate η (fun N x => width (t N x))) :
    Rate (3 * η) (fun N x => ResidentTreeProjectionCm.fee path (t N x)) := by
  have hSign : 0 ≤ η := ht.sign
  have h13 : η ≤ 3 * η := by linarith
  have hy : Rate η (fun N x => width (RunBandPlanCm.follow path (t N x))) :=
    ht.mono (Eventually.of_forall fun N x => width_follow_le_w path (t N x))
  have bill := treeIO_bill_rate_w (RunBandPlanCm.select path) t
    (fun N x => RunBandPlanCm.follow path (t N x)) (fun _ _ => false)
    (fun _ _ => RunBandPlanCm.selectFee path) ht hy ((Rate.c _).widen hSign)
  unfold ResidentTreeProjectionCm.fee
  exact (((((Rate.c 3).left ht).widen h13).add (((Rate.c 4).left hy).widen h13)).add bill).add
    ((Rate.c 20).widen (by linarith)) |>.mono (Eventually.of_forall fun _ _ => by dsimp only; omega)

private theorem treeTapePair_rate_w {X : ℕ → Type} {a : ℝ} {t : ∀ N, X N → T}
    (ht : Rate a (fun N x => width (t N x))) :
    Rate a (fun N x => TreeTapePairCm.fee (t N x)) := by
  have h1 := ((Rate.c 3).left ht).add ((Rate.c 10).widen ht.sign)
  exact h1.mono (Eventually.of_forall fun N x => by unfold TreeTapePairCm.fee; omega)

/-- `Rate (3 * η)` generalization of `fieldFamilyWork_rate0` supporting GroupedAux (`η = 13/100`)! -/
theorem fieldFamilyWork_rate_eta {X : ℕ → Type} {η : ℝ}
    (n : ℕ → ℕ)
    (hdrLen archLen cap σ Q r : Cost X)
    (seed : ∀ N, X N → T)
    (outs : ∀ N, X N → List (Outcome N (Accepted (n N))))
    (rows : ∀ N, X N → List T)
    (hHdr : Rate η hdrLen)
    (hArch : Rate η archLen)
    (hCap : Rate η cap)
    (hRowsLen : Rate η (fun N x => (rows N x).length))
    (hInW : Rate η (fun N x => width (CofinalNativeFieldFamilyCm.inputWith (σ N x) N (n N) (Q N x) (r N x) (seed N x) (rows N x))))
    (hOutW : Rate η (fun N x => width (ResidentAcceptedFamilyCm.output N (n N) (projectedPayload (outs N x) (rows N x)) (seed N x))))
    (hListW : Rate η (fun N x => width (FieldArchiveDecodeCm.listTree ((rows N x).map fun y => T.pair y .nil)))) :
    Rate (3 * η) (fun N x => fieldFamilyWork (hdrLen N x) (archLen N x) (cap N x) (σ N x) (Q N x) (r N x) (seed N x) (outs N x) (rows N x)) := by
  have hSign : 0 ≤ η := hHdr.sign
  have h13 : η ≤ 3 * η := by linarith
  have hDec : Rate η (fun N x => CompactSourcePlanCm.decodeFee ((rows N x).map fun y => T.pair y .nil)) := by
    have h1 := (((Rate.c 2).left hListW).add hRowsLen).add ((Rate.c 10).widen hSign)
    exact h1.mono (Eventually.of_forall fun N x => by
      unfold CompactSourcePlanCm.decodeFee
      simp only [List.length_map]
      omega)
  have hVis : Rate η (fun N x => CofinalNativeFieldFamilyCm.visits (rows N x).length (cap N x)) := by
    have hLap : Rate 0 (fun N x => AcceptedFieldArchiveCm.lapFee (cap N x)) := by
      unfold AcceptedFieldArchiveCm.lapFee
      exact ((Rate.c 15).left hCap.size).add (Rate.c 75)
    unfold CofinalNativeFieldFamilyCm.visits
    exact (hRowsLen.right hLap).add ((Rate.c 160).widen hSign)
  have hBill := treeIO_bill_rate_w CofinalNativeFieldFamilyCm.program
    (fun N x => CofinalNativeFieldFamilyCm.inputWith (σ N x) N (n N) (Q N x) (r N x) (seed N x) (rows N x))
    (fun N x => ResidentAcceptedFamilyCm.output N (n N) (projectedPayload (outs N x) (rows N x)) (seed N x))
    (fun _ _ => true)
    (fun N x => CofinalNativeFieldFamilyCm.visits (rows N x).length (cap N x))
    hInW hOutW hVis
  have hSum := ((((((Rate.c 8).left hHdr).add ((Rate.c 6).left hArch)).add hDec).widen h13).add hBill).add
    ((Rate.c 30).widen (by linarith))
  exact hSum.mono (Eventually.of_forall fun N x => by unfold fieldFamilyWork; dsimp only; omega)

/-- Sharp `Rate (max (3 * η) b)` theorem for `PostScan2WorkCm.mixWorkCap`:
- `η ≥ 0` bounds GroupedAux family/book/packet widths (`η = 13 / 100`, `3 * η = 39 / 100`),
- `b ≥ 0` bounds Narrow archive `past ++ frontier` (now LINEAR after 1-tick `PairedArchiveParityOrdinalCm`)
  AND Main trimmed stock `records` (`b = B privateRates`),
so `max (3 * η) b = B privateRates << 2 * B privateRates + z / 2`! -/
theorem mixWorkCap_rate_eta {X : ℕ → Type} {η b : ℝ}
    (limit σM σW σN : Cost X)
    (mMir : ∀ N, X N → Store Tape Cell)
    (snap : ∀ N (x : X N), Snapshot N (mMir N x))
    (ma : ∀ N (x : X N), FieldTrace N (mMir N x) .main)
    (wi : ∀ N (x : X N), FieldTrace N (mMir N x) .wide)
    (na : ∀ N (x : X N), FieldTrace N (mMir N x) .narrow)
    (hLimit : Rate 0 limit)
    (hMainFam : Rate (3 * η) (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
      (ma N x).cap (σM N x) (ma N x).Q (ma N x).r (ma N x).seed (ma N x).outs (ma N x).rows))
    (hWideFam : Rate (3 * η) (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
      (wi N x).cap (σW N x) (wi N x).Q (wi N x).r (wi N x).seed (wi N x).outs (wi N x).rows))
    (hNarFam : Rate (3 * η) (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
      (na N x).cap (σN N x) (na N x).Q (na N x).r (na N x).seed (na N x).outs (na N x).rows))
    (hBooks : Rate η (fun N x => width (snap N x).M + width (snap N x).W + width (snap N x).A))
    (hFamsOut : Rate η (fun N x =>
      width (ResidentAcceptedFamilyCm.output N (ma N x).degree (projectedPayload (ma N x).outs (ma N x).rows) (ma N x).seed) +
      width (ResidentAcceptedFamilyCm.output N (wi N x).degree (projectedPayload (wi N x).outs (wi N x).rows) (wi N x).seed) +
      width (ResidentAcceptedFamilyCm.output N (na N x).degree (projectedPayload (na N x).outs (na N x).rows) (na N x).seed)))
    (hNarAcc : Rate η (fun N x => (AcceptedFieldArchiveCm.accepted (na N x).outs).length))
    (hSeedModel : Rate 0 (fun N x => width (snap N x).seedModel))
    (hSeedA : Rate 0 (fun N x => (snap N x).seedA.size))
    (hScalarParams : Rate 0 (fun N x =>
      (snap N x).commonLo.size + (snap N x).firstLo.size + (snap N x).firstHi.size +
      (snap N x).privateCount.size + width (snap N x).key +
      width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
      (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d))
    (hPastStream : Rate b (fun N x => (CorrectedArchiveLedgerAppendCm.stream (snap N x).past).length))
    (hFrontStream : Rate b (fun N x => (CorrectedArchiveLedgerAppendCm.stream (snap N x).frontier).length))
    (hArcLen : Rate b (fun N x => ((snap N x).past ++ (snap N x).frontier).length))
    (hArcRowsW : Rate b (fun N x => width (ReversePublicFrontierTreeCm.rows ((snap N x).past ++ (snap N x).frontier))))
    (hArcTblW : Rate b (fun N x => width (PairedArchiveParityOrdinalCm.table 0 ((snap N x).past ++ (snap N x).frontier))))
    (hRecLen : Rate b (fun N x => (snap N x).records.length))
    (hRecData : Rate b (fun N x => (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length))
    (hReqLen : Rate b (fun N x => (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
      (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length))
    (hResCountsW : Rate η (fun N x =>
      let aE := projectedPayload (ma N x).outs (ma N x).rows
      let bE := projectedPayload (wi N x).outs (wi N x).rows
      let cE := projectedPayload (na N x).outs (na N x).rows
      let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
      width (snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE cpE).resident.mixed.counts))
    (hPktW : Rate η (fun N x =>
      let aE := projectedPayload (ma N x).outs (ma N x).rows
      let bE := projectedPayload (wi N x).outs (wi N x).rows
      let cE := projectedPayload (na N x).outs (na N x).rows
      let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
      width (snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE cpE).packet)) :
    Rate (max (3 * η) b) (fun N x => mixWorkCap (limit N x) (snap N x) (ma N x) (wi N x) (na N x) (σM N x) (σW N x) (σN N x)) := by
  let r := max (3 * η) b
  have hη : 0 ≤ η := hBooks.sign
  have hb : 0 ≤ b := hRecLen.sign
  have h3η_le : 3 * η ≤ r := le_max_left _ _
  have hη_le3 : η ≤ 3 * η := by linarith
  have hη_le : η ≤ r := hη_le3.trans h3η_le
  have hb_le : b ≤ r := le_max_right _ _
  have hr : 0 ≤ r := hb.trans hb_le
  let inp : ∀ N, X N → CofinalMixedInstallExecCm.Input := fun N x =>
    let aE := projectedPayload (ma N x).outs (ma N x).rows
    let bE := projectedPayload (wi N x).outs (wi N x).rows
    let cE := projectedPayload (na N x).outs (na N x).rows
    snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE
      (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
  have hwFams : Rate (3 * η) (fun N x =>
      (fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
        (ma N x).cap (σM N x) (ma N x).Q (ma N x).r (ma N x).seed (ma N x).outs (ma N x).rows + 1 +
       fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
        (wi N x).cap (σW N x) (wi N x).Q (wi N x).r (wi N x).seed (wi N x).outs (wi N x).rows) + 1 +
       fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
        (na N x).cap (σN N x) (na N x).Q (na N x).r (na N x).seed (na N x).outs (na N x).rows) :=
    ((hMainFam.add ((Rate.c 1).widen (by linarith))).add hWideFam).add ((Rate.c 1).widen (by linarith)) |>.add hNarFam
  have hRevFee : Rate b (fun N x => ReversePublicFrontierTreeCm.fee ((snap N x).past ++ (snap N x).frontier)) := by
    have hBound := (hArcRowsW.add ((Rate.c 2).left hArcLen)).add ((Rate.c 2).widen hb)
    exact hBound.mono (Eventually.of_forall fun N x => by
      unfold ReversePublicFrontierTreeCm.fee
      have h1 := rowsFee_le ((snap N x).past ++ (snap N x).frontier).reverse
      rw [width_rows_reverse, List.length_reverse] at h1
      omega)
  have hwArc : Rate b (fun N x => archiveWork (inp N x).past (inp N x).frontier) := by
    have hSum := ((((Rate.c 3).left hPastStream).add ((Rate.c 5).left hFrontStream)).add hRevFee).add
      ((Rate.c 4).left hArcTblW) |>.add ((Rate.c 36).widen hb)
    exact hSum.mono (Eventually.of_forall fun N x => by
      change archiveWork (snap N x).past (snap N x).frontier ≤ _
      unfold archiveWork
      dsimp only
      simp only [List.length_reverse, TreeIO.tape_len]
      omega)
  have hBM : Rate η (fun N x => width (snap N x).M) := hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBW : Rate η (fun N x => width (snap N x).W) := hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBA : Rate η (fun N x => width (snap N x).A) := hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBooksInW : Rate η (fun N x => width (MixedProbeBooksCm.input (snap N x).M (snap N x).W (snap N x).A)) :=
    width_pair_rate_w hBM (width_pair_rate_w hBW hBA)
  have hwBooks : Rate η (fun N x => booksWork (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hSum := (((((Rate.c 3).left hBW).add ((Rate.c 3).left hBA)).add (treeTapePair_rate_w hBW)).add
      ((Rate.c 3).left hBM)).add (treeTapePair_rate_w hBM) |>.add ((Rate.c 4).left hBooksInW) |>.add ((Rate.c 30).widen hη)
    exact hSum.mono (Eventually.of_forall fun N x => by
      change booksWork (snap N x).M (snap N x).W (snap N x).A ≤ _
      unfold booksWork; simp only [TreeIO.tape_len]; omega)
  have hFM : Rate η (fun N x => width (inp N x).main) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.main]; omega)
  have hFW : Rate η (fun N x => width (inp N x).wideFamily) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by dsimp only [inp, snapshotInput]; omega)
  have hFN : Rate η (fun N x => width (inp N x).narrow) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.narrow]; omega)
  have hMeasInW : Rate η (fun N x => width (CofinalMeasuredMixedInputsCm.input (inp N x).main (inp N x).wideFamily
      (inp N x).narrow (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)) :=
    width_pair_rate_w hFM (width_pair_rate_w hFW (width_pair_rate_w hFN hBooksInW))
  have hwFamIn : Rate η (fun N x => familyInputWork (inp N x).main (inp N x).wideFamily (inp N x).narrow
      (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hSum := ((((((Rate.c 3).left hBooksInW).add ((Rate.c 3).left hFN)).add (treeTapePair_rate_w hFN)).add
      (((Rate.c 3).left hFW).add (treeTapePair_rate_w hFW))).add
      (((Rate.c 3).left hFM).add (treeTapePair_rate_w hFM))).add ((Rate.c 4).left hMeasInW) |>.add ((Rate.c 35).widen hη)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold familyInputWork; dsimp only [inp, snapshotInput]; simp only [TreeIO.tape_len]; omega)
  have hwMeas : Rate (3 * η) (fun N x => TreeIO.bill CofinalMeasuredMixedInputsCm.program
      (CofinalMeasuredMixedInputsCm.input (inp N x).main (inp N x).wideFamily (inp N x).narrow
        (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (inp N x).packet false
      (CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length +
        15 * (inp N x).narrowAccepted.length.size + 38 * (inp N x).N.size + 460)) := by
    have hCnt : Rate η (fun N x => CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length +
        15 * (inp N x).narrowAccepted.length.size + 38 * (inp N x).N.size + 460) := by
      have h1 : Rate η (fun N x => CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length) := by
        have hSz := hNarAcc.size
        have hB := ((Rate.c 48).left (hNarAcc.right hSz)).add ((Rate.c 100).left hNarAcc) |>.add ((Rate.c 20).widen hη)
        refine hB.mono (Eventually.of_forall fun N x => ?_)
        have hCF : ∀ m, CofinalMeasuredMixedInputsCm.countFee m ≤ 48 * (m * m.size) + 100 * m + 20 := by
          intro m
          induction m with
          | zero => unfold CofinalMeasuredMixedInputsCm.countFee; omega
          | succ m ih =>
            unfold CofinalMeasuredMixedInputsCm.countFee
            have hLe : m.size ≤ (m + 1).size := Nat.size_le_size (Nat.le_succ m)
            have hStep : (m + 1) * (m + 1).size = m * (m + 1).size + (m + 1).size := by ring
            have hMul2 : m * m.size ≤ m * (m + 1).size := Nat.mul_le_mul_left m hLe
            omega
        exact hCF (AcceptedFieldArchiveCm.accepted (na N x).outs).length
      exact ((h1.add (((Rate.c 15).left hNarAcc.size).widen hη)).add
        (((Rate.c 38).left (Rate.bits (X := X))).widen hη)).add ((Rate.c 460).widen hη)
    exact treeIO_bill_rate_w CofinalMeasuredMixedInputsCm.program _ (fun N x => (inp N x).packet) _ _
      hMeasInW hPktW hCnt
  have hwCtx : Rate (3 * η) (fun N x => contextsWork (inp N x).packet) := by
    have hSum := ((resident_proj_rate_eta [false, false] hPktW).add (resident_proj_rate_eta [false, true] hPktW)).add
      (resident_proj_rate_eta [true, false] hPktW) |>.add ((Rate.c 4).widen (by linarith))
    exact hSum.mono (Eventually.of_forall fun N x => by unfold contextsWork; dsimp only [inp, snapshotInput]; omega)
  have hComLo : Rate 0 (fun N x => (snap N x).commonLo.size) := hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hFstLo : Rate 0 (fun N x => (snap N x).firstLo.size) := hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hFstHi : Rate 0 (fun N x => (snap N x).firstHi.size) := hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hPrivCnt : Rate 0 (fun N x => (snap N x).privateCount.size) := hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hKeyW : Rate 0 (fun N x => width (snap N x).key) := hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hInfoH : Rate 0 (fun N x =>
      width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hInfoD : Rate 0 (fun N x =>
      (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hRatCutSz : Rate 0 (fun N (_ : X N) => (FifthOwnRationalPopulation.rationalCutoff N).size) := hRatCutSz_rate0
  have hHdrSurvW : Rate 0 (fun N x =>
      width (Survey.state (BandLowerDependenciesCm.bounds (snap N x).commonLo
        (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)) := by
    unfold Survey.state BandLowerDependenciesCm.bounds
    exact width_pair_rate_w (Rate.c _) (width_pair_rate_w (Rate.c _)
      (width_pair_rate_w (width_num_rate_w hComLo) (width_num_rate_w hRatCutSz)))
  have hChosen : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo) :=
    (hInfoD.add (Rate.bits (X := X))).mono (Eventually.of_forall fun N x => by
      change max (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d N.size ≤ _
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hRadixInW : Rate 0 (fun N x => width (CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)) :=
    width_pair_rate_w hInfoH (width_num_rate_w (Rate.bits (X := X)).size)
  have hRadixOutW : Rate 0 (fun N x => width (CofinalMeasuredRadixWidthCm.output (inp N x).widthInfo)) := by
    unfold CofinalMeasuredRadixWidthCm.output
    have hCellsW : Rate 0 (fun N x => width (Walk.cells (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo))) :=
      (((Rate.c 10).left hChosen).add (Rate.c 1)).mono (Eventually.of_forall fun N x => by
        have h1 := Walk.cells_length (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo)
        have hZ : (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length =
            CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo := by simp [CofinalMeasuredRadixWidthCm.zeros]
        omega)
    exact width_pair_rate_w hCellsW (width_num_rate_w hChosen.size)
  have hRadixBill : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.bill (inp N x).widthInfo) := by
    have hRoomR : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.room (inp N x).widthInfo) := hRadixInW.add hChosen
    have hVis : Rate 0 (fun N x => (CofinalMeasuredRadixWidthCm.room (inp N x).widthInfo + 2) ^ BitYSeed.exp fast + 2) :=
      ((hRoomR.add (Rate.c 2)).pow _).add (Rate.c 2)
    unfold CofinalMeasuredRadixWidthCm.bill
    simpa only [mul_zero] using treeIO_bill_rate_w CofinalMeasuredRadixWidthCm.program
      (fun N x => CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)
      (fun N x => CofinalMeasuredRadixWidthCm.output (inp N x).widthInfo)
      (fun _ _ => false) _ hRadixInW hRadixOutW hVis
  have hMainSurvPrice : Rate b (fun N x => HistoryDemandSurveyCm.mainPrice (limit N x) (snap N x).records.length) := by
    have hSurveyCap : Rate 0 (fun N x => Survey.cap (limit N x)) := by
      unfold Survey.cap; exact ((Rate.c 30).left hLimit).add (Rate.c 30)
    unfold HistoryDemandSurveyCm.mainPrice
    exact Walk.price_rate (Survey.solver mainCode).code ((Survey.solver mainCode).fee_rate hSurveyCap) hRecLen
  have hProjPkt : Rate (3 * η) (fun N x => ResidentTreeProjectionCm.fee [false, true, false] (inp N x).packet) :=
    resident_proj_rate_eta [false, true, false] hPktW
  have hwRadix : Rate r (fun N x => radixBootWork (inp N x).commonLo (inp N x).firstLo (inp N x).firstHi
      (limit N x) (inp N x).k (inp N x).family (inp N x).receipts) := by
    have hSetup : Rate (3 * η) (fun N x =>
        ((((((((ResidentTreeProjectionCm.fee [false, true, false] (inp N x).packet + 1 +
          (3 * (tape (inp N x).widthInfo.survey.h).length + 4)) + 1 +
          TreeTapePairCm.fee (inp N x).widthInfo.survey.h) + 1 +
          (4 * (tape (CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)).length + 7)) + 1 + 1) + 1 +
          CofinalMeasuredRadixWidthCm.bill (inp N x).widthInfo) + 1 +
          (10 * CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo + 2)) + 1 +
          (3 * (tape (num (CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo))).length + 4)) + 1 +
          (3 * (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length + 4))) := by
      have hRest0 : Rate 0 (fun N x =>
          3 * width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
          TreeTapePairCm.fee (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
          4 * width (CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo) +
          CofinalMeasuredRadixWidthCm.bill (inp N x).widthInfo +
          13 * CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo +
          3 * width (num (CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo)) + 40) :=
        (((((((Rate.c 3).left hInfoH).add (treeTapePair_rate_w hInfoH)).add ((Rate.c 4).left hRadixInW)).add hRadixBill).add
          ((Rate.c 13).left hChosen)).add ((Rate.c 3).left (width_num_rate_w hChosen.size))).add (Rate.c 40)
      exact (hProjPkt.add (hRest0.widen (by linarith))).mono (Eventually.of_forall fun N x => by
        have hZ : (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length =
            CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo := by simp [CofinalMeasuredRadixWidthCm.zeros]
        simp only [TreeIO.tape_len, hZ]
        dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.widthInfo, CofinalMixedInstallExecCm.Input.packet]
        omega)
    have hSum := (((((Rate.c 3).left hHdrSurvW).widen hr).add (((Rate.c 8).left hRecData).widen hb_le)).add
      (hMainSurvPrice.widen hb_le)).add (hSetup.widen h3η_le) |>.add (hInfoH.widen hr) |>.add (hReqLen.widen hb_le) |>.add
      ((Rate.c 35).widen hr)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold radixBootWork MainStockErasureRequestsCm.fee
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.widthInfo, CofinalMixedInstallExecCm.Input.packet]
      simp only [List.length_reverse, TreeIO.tape_len]
      have hMax : max (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length
          (max (width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h)
            (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
              (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length) ≤
          (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length +
          width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
          (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
            (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length := by omega
      omega)
  have hwScalar : Rate (3 * η) (fun N x => scalarBootWork (inp N x).N (inp N x).k (inp N x).family
      (inp N x).seedModel (inp N x).seedA) := by
    have hSeedW := width_num_rate_w hSeedA
    have hTokSz : Rate 0 (fun N x => (TreeIO.token (num (snap N x).seedA)).size) :=
      hSeedW.mono (Eventually.of_forall fun N x => by rw [TreeIO.size])
    have hVisDec : Rate 0 (fun N x => TreeNumericPortCm.visits (num (snap N x).seedA)) :=
      (((Rate.c 40).left hSeedW).add (Rate.c 40)).mono (Eventually.of_forall fun N x => by unfold TreeNumericPortCm.visits; omega)
    have hDec := pair_cost_rate0 (TreeNumericPortCm.code false)
      (fun N x => TreeIO.token (num (snap N x).seedA)) (fun _ _ => 0)
      (fun N x => TreeNumericPortCm.visits (num (snap N x).seedA))
      (fun N x => (snap N x).seedA) (fun _ _ => 0)
      hTokSz (Rate.c 0) hVisDec hSeedA (Rate.c 0)
    have hSeedProj : Rate 0 (fun N x => ResidentTreeProjectionCm.fee [false, true, false, false] (snap N x).seedModel) := by
      simpa only [mul_zero] using resident_proj_rate_eta [false, true, false, false] hSeedModel
    have hRest0 := (((hSeedProj.add ((Rate.c 5).left hSeedW)).add hDec).add
      ((Rate.c 17).left (Rate.bits (X := X)))).add (Rate.c (constantBootWork + 55))
    exact (hProjPkt.add (hRest0.widen (by linarith))).mono (Eventually.of_forall fun N x => by
      unfold scalarBootWork; dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.packet]
      simp only [TreeIO.tape_len, Compact.bin_len]; omega)
  have hwClear : Rate η (fun N x => (tape (inp N x).packet).length + 2) := by
    simpa only [TreeIO.tape_len] using hPktW.add ((Rate.c 2).widen hη)
  have hHighSz : Rate 0 (fun N x => (inp N x).high.size) :=
    ((hPrivCnt.add (Rate.bits (X := X))).add (Rate.c 4)).mono (Eventually.of_forall fun N x => by
      change (WideAuxJobInputCm.origin (snap N x).privateCount N).size ≤ _
      unfold WideAuxJobInputCm.origin
      have h2eq : 2 * N = N + N := by omega
      rw [h2eq]
      have h1 := BitYArithmetic.size_add (snap N x).privateCount (N + N)
      have h2 := BitYArithmetic.size_add N N
      omega)
  have hCurW : Rate 0 (fun N x => width (inp N x).cursor) := by
    change Rate 0 (fun N x => width (CappedPrivateDescendantWalkCm.context N
      (snap N x).firstLo (snap N x).firstHi (snap N x).key (snap N x).privateCount))
    unfold CappedPrivateDescendantWalkCm.context BandLowerDependenciesCm.bounds
    exact width_pair_rate_w (width_num_rate_w (Rate.bits (X := X)))
      (width_pair_rate_w (width_pair_rate_w (width_num_rate_w hPrivCnt) hKeyW)
        (width_pair_rate_w (width_num_rate_w hFstLo) (width_num_rate_w hFstHi)))
  have hStmW : Rate 0 (fun N x => width (inp N x).stamp) := width_pair_rate_w (Rate.c _) (width_num_rate_w hHighSz)
  have hDataW : Rate 0 (fun N x => width (T.pair (num (inp N x).privateCount) (num (inp N x).high))) :=
    width_pair_rate_w (width_num_rate_w hPrivCnt) (width_num_rate_w hHighSz)
  have hwOrd : Rate 0 (fun N x => ordinalsWork (inp N x).N (inp N x).firstLo (inp N x).firstHi
      (inp N x).privateCount (inp N x).high (inp N x).mainKey) := by
    have hBill : Rate 0 (fun N x => TreeIO.bill ordinalProgram (T.pair (inp N x).cursor (inp N x).stamp)
        (T.pair (num (inp N x).privateCount) (num (inp N x).high)) false 13) := by
      simpa only [mul_zero] using treeIO_bill_rate_w ordinalProgram
        (fun N x => T.pair (inp N x).cursor (inp N x).stamp)
        (fun N x => T.pair (num (inp N x).privateCount) (num (inp N x).high))
        (fun _ _ => false) (fun _ _ => 13) (width_pair_rate_w hCurW hStmW) hDataW (Rate.c 13)
    have hSum := (((((Rate.c 3).left hCurW).add ((Rate.c 3).left hStmW)).add (treeTapePair_rate_w hCurW)).add
      ((Rate.c 4).left (width_pair_rate_w hCurW hStmW))).add hBill |>.add ((Rate.c 4).left hDataW) |>.add (Rate.c 35)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold ordinalsWork
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.cursor,
        CofinalMixedInstallExecCm.Input.stamp, CofinalMixedInstallExecCm.Input.high]
      simp only [TreeIO.tape_len]; omega)
  have hMergedW : Rate η (fun N x => width (MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)) := by
    have hB := (hBM.add hBW).add ((Rate.c 2).left hBA) |>.add
      ((Rate.c (width BitTape.Probe.Cache.choose + 2 * width BitTape.Probe.Cache.dispatch + 20)).widen hη)
    exact hB.mono (Eventually.of_forall fun N x => by
      change width (MixedProbeBooksCm.merged (snap N x).M (snap N x).W (snap N x).A) ≤ _
      unfold MixedProbeBooksCm.merged MixedProbeBooksCm.packet BitTape.Probe.Cache.cons
      dsimp only; simp only [TreeIO.pair_width]
      have h1 := width_left_le_w (snap N x).M
      have h2 := width_right_le_w (snap N x).M.left.left
      have h3 := width_left_le_w (snap N x).M.left
      have h4 := width_left_le_w (snap N x).M.left.left.right
      have h5 := width_left_le_w (snap N x).W
      have h6 := width_left_le_w (snap N x).W.left
      have h7 := width_right_le_w (snap N x).W.left.left
      have h8 := width_left_le_w (snap N x).W.left.left.right
      have h9 := width_left_le_w (snap N x).A
      have h10 := width_left_le_w (snap N x).A.left
      have h11 := width_right_le_w (snap N x).A.left.left
      have h12 := width_left_le_w (snap N x).A.left.left.right
      have h13 := width_right_le_w (snap N x).A.left.left.right
      have hNil : width T.nil = 1 := rfl
      omega)
  have hBookW : Rate η (fun N x => width (inp N x).resident.mixed.book) :=
    hMergedW.mono (Eventually.of_forall fun N x => by
      change width ((MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook).left.left) ≤ _
      exact (width_left_le_w _).trans (width_left_le_w _))
  have hMixedTreeW : Rate η (fun N x => width (inp N x).resident.mixed.tree) :=
    width_pair_rate_w hBookW hResCountsW
  have hResTreeW : Rate r (fun N x => width (inp N x).resident.tree) :=
    width_pair_rate_w (hDataW.widen hr) (width_pair_rate_w (hArcTblW.widen hb_le) (hMixedTreeW.widen hη_le))
  have hwPar : Rate r (fun N x => parityWork (inp N x).resident (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hBill1 := treeIO_bill_rate_w MixedProbeBooksCm.program
      (fun N x => MixedProbeBooksCm.input (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun N x => MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun _ _ => true) (fun _ _ => 64) hBooksInW hMergedW ((Rate.c 64).widen hη)
    have hBill2 := treeIO_bill_rate_w choose
      (fun N x => MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun N x => (inp N x).resident.mixed.book)
      (fun _ _ => false) (fun _ _ => 6) hMergedW hBookW ((Rate.c 6).widen hη)
    have hPart1 : Rate (3 * η) (fun N x =>
        TreeIO.bill MixedProbeBooksCm.program (MixedProbeBooksCm.input (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
          (MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) true 64 +
        TreeIO.bill choose (MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
          (inp N x).resident.mixed.book false 6 +
        3 * width (inp N x).resident.mixed.counts + TreeTapePairCm.fee (inp N x).resident.mixed.book +
        4 * width (inp N x).resident.mixed.tree + 3 * width (T.pair (num (inp N x).privateCount) (num (inp N x).high)) +
        TreeTapePairCm.fee (T.pair (num (inp N x).privateCount) (num (inp N x).high)) + 60) :=
      (((((((hBill1.add hBill2).add (((Rate.c 3).left hResCountsW).widen hη_le3)).add
        ((treeTapePair_rate_w hBookW).widen hη_le3)).add (((Rate.c 4).left hMixedTreeW).widen hη_le3)).add
        (((Rate.c 3).left hDataW).widen (by linarith))).add
        ((treeTapePair_rate_w hDataW).widen (by linarith))).add
        ((Rate.c 60).widen (by linarith)))
    have hSum := (((hPart1.widen h3η_le).add (((Rate.c 3).left hArcTblW).widen hb_le)).add
      ((treeTapePair_rate_w hArcTblW).widen hb_le)).add ((Rate.c 4).left hResTreeW)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold parityWork
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.resident, CofinalMixedInstallExecCm.Input.high]
      simp only [TreeIO.tape_len]; omega)
  have hAll :=
    ((((((((((hwFams.widen h3η_le).add (hwArc.widen hb_le)).add (hwBooks.widen hη_le)).add
      (hwFamIn.widen hη_le)).add (hwMeas.widen h3η_le)).add (hwCtx.widen h3η_le)).add
      hwRadix).add (hwScalar.widen h3η_le)).add (hwClear.widen hη_le)).add
      (hwOrd.widen hr)).add hwPar |>.add ((Rate.c 25).widen hr)
  exact hAll.mono (Eventually.of_forall fun N x => by unfold mixWorkCap; dsimp only [inp]; omega)

/-! ### Section W2. `concreteRecipeSlots` `columns`-Independence & Explicit `Rate (13/100)` `cols0` -/

/-- `ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body columns ready)` depends ONLY on
`(F, m)` and is completely independent of `(columns, ready)`. -/
theorem concreteRecipeSlots_ready_eq {N m : ℕ} (F : Family N (m + 2)) (body : T)
    (c₁ c₂ : ℕ) (r₁ : BitYFlag.Ready F body c₁) (r₂ : BitYFlag.Ready F body c₂) :
    ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₁ r₁) =
      ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₂ r₂) := by
  simp only [ResidentRecipeRecoveryMountCm.ready, concreteRecipeSlots,
    List.map_map, Function.comp_def]

/-- `PrivateMixedLiveEchoCm.waiting p c seed (concreteRecipeSlots F body columns ready)` is
completely independent of `(columns, ready)`. -/
theorem concreteRecipeSlots_waiting_eq {N m : ℕ} (F : Family N (m + 2)) (body : T)
    (p : PrivateMixedRationalTailCm.Caps) (c : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (c₁ c₂ : ℕ) (r₁ : BitYFlag.Ready F body c₁) (r₂ : BitYFlag.Ready F body c₂) :
    PrivateMixedLiveEchoCm.waiting p c seed (concreteRecipeSlots F body c₁ r₁) =
      PrivateMixedLiveEchoCm.waiting p c seed (concreteRecipeSlots F body c₂ r₂) := by
  unfold PrivateMixedLiveEchoCm.waiting PrivateMixedLiveEchoCm.localState
    PrivateMixedLiveEchoCm.recipeState
  rw [concreteRecipeSlots_batch_eq_recipeTokens F body c₁ r₁,
    concreteRecipeSlots_batch_eq_recipeTokens F body c₂ r₂]

/-- `PrivateMixedDriverTailCm.chosen` on `concreteRecipeSlots` is completely independent of
`(columns, ready)`. -/
theorem concreteRecipeSlots_chosen_eq {N m : ℕ} [NeZero N] (F : Family N (m + 2)) (body : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (A q : ℕ) (qPos : 0 < q) (seed : ZMod N) (fair : Stream) (cursor : ℕ)
    (c₁ c₂ : ℕ) (r₁ : BitYFlag.Ready F body c₁) (r₂ : BitYFlag.Ready F body c₂) :
    chosen l p A q qPos seed (concreteRecipeSlots F body c₁ r₁) fair cursor =
      chosen l p A q qPos seed (concreteRecipeSlots F body c₂ r₂) fair cursor := by
  unfold chosen
  split_ifs with hq
  · dsimp only
    split_ifs with hok
    · rw [concreteRecipeSlots_ready_eq F body c₁ c₂ r₁ r₂]
    · rfl
  · rfl

/-- Bounded Stage-4 driver execution independent of the caller-supplied `(columns, ready)`:
runs `DriverWorkCm.continued_bounded` at our explicit small `(cols0, ready0)` and transports
the exact `ReachedNarrowDriverCm.fixedBlock.Exec`, `paid ≤ driverWorkCap (m + 2) l D`,
`Draw.Covers`, `tagAt`, `compactAt`, `out (.inl i) = band i`, and `BitXHeap.Safe` to ANY
`(columns, ready)`! -/
theorem driver_continued_bounded_any_columns {N m : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N (m + 2)) (body : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready F body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready F body columns)
    (A q solverLimit M0 : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List PrivateCompletionMaskCm.Certificate) {eraseCost : ℕ}
    (clear : band bandFailure = [])
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort) = (PrivateCompletionDictionaryCm.frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort) = (PrivateCompletionDictionaryCm.frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i)) = band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i) = band (.inl i))
    (erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
      (WideCompletionGateCm.bank wide (PrivateCompletionDictionaryCm.frames (first ++ later)).reverse firstMiss [] []) [])
      l.resident.erasure eraseCost)
    (solveFits : SolveFit l solverLimit)
    (recoverFits0 : RecoverFit l p (concreteRecipeSlots F body cols0 ready0) big M0)
    (D : DriverWorkBounds)
    (hFit : DriverWorkFit cols0 big F body l p c (concreteRecipeSlots F body cols0 ready0)
      A q solverLimit qPos fair cursor first later eraseCost D) :
    let slots := concreteRecipeSlots F body columns ready
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let driver := start l s q (fun _ => []) (fun _ => [])
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    ∃ out paid, ReachedNarrowDriverCm.fixedBlock.Exec
        (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) out coins paid ∧
      paid ≤ driverWorkCap (m + 2) l D ∧
      Draw.Covers fair cursor coins ∧ out tagAt = [outcome.tag] ∧
      (∀ i, out (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ i, out (.inl i) = band i) ∧
      ∀ d, outcome.answer = some d → BitXHeap.Safe N d := by
  intro slots s driver outcome coins
  have hWaitEq : s = PrivateMixedLiveEchoCm.waiting p c seed (concreteRecipeSlots F body cols0 ready0) :=
    concreteRecipeSlots_waiting_eq F body p c seed columns cols0 ready ready0
  have hChEq : outcome = chosen l p A q qPos seed (concreteRecipeSlots F body cols0 ready0) fair cursor :=
    concreteRecipeSlots_chosen_eq F body l p A q qPos seed fair cursor columns cols0 ready ready0
  obtain ⟨out, paid, hExec, hPaid, hCov, hTag, hComp, hBand, hSafe⟩ :=
    Wave3GConcreteGoldenDriverWorkCm.continued_bounded big F body l p seed c
      (concreteRecipeSlots F body cols0 ready0) A q solverLimit M0 qPos fair cursor
      band mask requests wide firstMiss first later clear readFirst readLater
      sameBand keptBand erased ready0 solveFits recoverFits0 D hFit
  refine ⟨out, paid, ?_, hPaid, hCov, ?_, ?_, hBand, ?_⟩
  · simpa only [driver, hWaitEq] using hExec
  · simpa only [hChEq] using hTag
  · intro i; simpa only [hChEq] using hComp i
  · intro d hd; rw [hChEq] at hd; exact hSafe d hd

/-- Explicit closed-form `columns` witness matching `Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready`,
so we can prove `Rate (13 / 100)` directly on `cols0` without opening `Classical.choose`! -/
@[expose] def concreteColsExplicit
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) : ℕ :=
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  let VMain := BitYBaseCalls.initCost N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r
  let KMain := proposalBoundCap (setupOut.main.PMain none)
    (BitYBaseCalls.fee N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60)
  let VWide := BitYBaseCalls.initCost N (nWide (B column) N)
    setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
  let KWide := proposalBoundCap (setupOut.wide.PWide none)
    (BitYBaseCalls.fee N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60)
  let recGrp := fun i : FieldSlot m =>
    SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
  let VGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    BitYBaseCalls.initCost N (nGrp N) (recGrp i).Q (recGrp i).r
  let KGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    proposalBoundCap (setupOut.groupedProbe.PGrp i)
      (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60)
  let CMain := SharedProbeTablesCm.visit N (nMain N) 0 N.size
    (BitYProbeCount.access (nMain N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VMain + KMain
  let CWide := SharedProbeTablesCm.visit N (nWide (B column) N) 0 N.size
    (BitYProbeCount.access (nWide (B column) N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VWide + KWide
  let CGrp := SharedProbeTablesCm.visit N (nGrp N) m N.size
    (BitYProbeCount.access (nGrp N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee m 1 VGrp + KGrp
  let CAll := max CMain (max CWide CGrp)
  let BAll := max (NativeProbeIdealField.count (setupOut.main.PMain none))
    (max (NativeProbeIdealField.count (setupOut.wide.PWide none))
      ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
        NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i)))
  MixedFamilyRouteCm.routeFee m CAll +
    (BitYProbeCount.access (m + 2) + 15 + BitYProbeCount.access BAll)

/-- `concreteColsExplicit setupOut` satisfies `BitYFlag.Ready (concreteFamilyOfOpened setupOut) body`! -/
theorem concreteColsExplicit_ready
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (MMainSeed MWideSeed MGrpSeed : ℕ)
    {outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))} {rowsMain : List T}
    {outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))} {rowsWide : List T}
    {outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))} {rowsGrp : List T}
    (hTypedMain : List.Forall₂ (OutcomeR (u * v) (Strong (nMain (u * v)))) outsMain rowsMain)
    (hAccMain : AcceptedFieldArchiveCm.accepted outsMain = [setupOut.main.leafMain])
    (hTypedWide : List.Forall₂ (OutcomeR (u * v) (Strong (nWide (B column) (u * v)))) outsWide rowsWide)
    (hAccWide : AcceptedFieldArchiveCm.accepted outsWide = [setupOut.wide.leafWide])
    (hTypedGrp : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v)))) outsGrp rowsGrp)
    (hAccGrp : AcceptedFieldArchiveCm.accepted outsGrp =
      setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) :
    BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
        outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
      (concreteColsExplicit setupOut) := by
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  have hRLMain := by
    have h := (project_call_exact hTypedMain le_rfl).2.1
    rw [hAccMain] at h
    exact h
  let VMain := BitYBaseCalls.initCost N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r
  let KMain := proposalBoundCap (setupOut.main.PMain none)
    (BitYBaseCalls.fee N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60)
  have hCoreMain0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VMain) (K := KMain) (B := N.size)
    setupOut.main.PMain setupOut.main.bookMain (records := (setupOut.main.leafMain, []))
    (rows := projectedPayload outsMain rowsMain)
    (init := WideActualFreshSetupGeometryCm.closure N (nMain N) MMainSeed)
    rfl hRLMain
    (fun i => by cases i with | none => exact (setupOut.main.hPMainForm none).symm | some idx => exact Fin.elim0 idx)
    (fun i => by cases i with | none => exact hMatch.main | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.main.leafMain.field j).natAbs.size ≤ N.size
        rw [← setupOut.main.hPMainForm none]
        exact Nat.size_le_size (setupOut.main.hPMainCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N (nMain N) MMainSeed).1
          setupOut.main.leafMain.Q setupOut.main.leafMain.r
        have hBaseEq : (setupOut.main.PMain none).base =
            BitYSetup.Field.baseForm N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r := by
          rw [setupOut.main.hPMainBase none, setupOut.main.hleafMainQ, setupOut.main.hleafMainR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]; exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).1
      | some idx => exact Fin.elim0 idx)
  have hRLWide := by
    have h := (project_call_exact hTypedWide le_rfl).2.1
    rw [hAccWide] at h
    exact h
  let VWide := BitYBaseCalls.initCost N (nWide (B column) N)
    setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
  let KWide := proposalBoundCap (setupOut.wide.PWide none)
    (BitYBaseCalls.fee N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60)
  have hCoreWide0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VWide) (K := KWide) (B := N.size)
    setupOut.wide.PWide setupOut.wide.bookWide (records := (setupOut.wide.leafWide, []))
    (rows := projectedPayload outsWide rowsWide)
    (init := WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) MWideSeed)
    rfl hRLWide
    (fun i => by cases i with | none => exact (setupOut.wide.hPWideForm none).symm | some idx => exact Fin.elim0 idx)
    (fun i => by cases i with | none => exact hMatch.wide | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.wide.leafWide.field j).natAbs.size ≤ N.size
        rw [← setupOut.wide.hPWideForm none]
        exact Nat.size_le_size (setupOut.wide.hPWideCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N (nWide (B column) N) MWideSeed).1
          setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        have hBaseEq : (setupOut.wide.PWide none).base =
            BitYSetup.Field.baseForm N (nWide (B column) N)
              setupOut.wide.leafWide.Q setupOut.wide.leafWide.r := by
          rw [setupOut.wide.hPWideBase none, setupOut.wide.hleafWideQ, setupOut.wide.hleafWideR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]; exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).1
      | some idx => exact Fin.elim0 idx)
  have hRLGrp := by
    have h := (project_call_exact hTypedGrp le_rfl).2.1
    rw [hAccGrp] at h
    exact h
  let recGrp := fun i : FieldSlot m =>
    SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
  let VGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    BitYBaseCalls.initCost N (nGrp N) (recGrp i).Q (recGrp i).r
  let KGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    proposalBoundCap (setupOut.groupedProbe.PGrp i)
      (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60)
  have hCoreGrp0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VGrp) (K := KGrp) (B := N.size)
    setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
    (records := (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp))
    (rows := projectedPayload outsGrp rowsGrp)
    (init := WideActualFreshSetupGeometryCm.closure N (nGrp N) MGrpSeed)
    rfl hRLGrp
    (fun i => setupOut.groupedProbe.hPGrpForm i)
    (fun i => (hMatch.grp i).1)
    (fun i j => by
      have hForm : (recGrp i).field = (setupOut.groupedProbe.PGrp i).form :=
        setupOut.groupedProbe.hPGrpForm i
      change ((recGrp i).field j).natAbs.size ≤ N.size
      rw [hForm]; exact Nat.size_le_size (setupOut.groupedProbe.hPGrpCoeff i j))
    (fun i => by
      obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
        (WideLiteralFreshSeedCm.build N (nGrp N) MGrpSeed).1 (recGrp i).Q (recGrp i).r
      have hVLe : BitYBaseCalls.initCost N (nGrp N) (recGrp i).Q (recGrp i).r ≤ VGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          BitYBaseCalls.initCost N (nGrp N) (recGrp s).Q (recGrp s).r) (Finset.mem_univ i)
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (nGrp N) (recGrp s).Q (recGrp s).r + 60)) (Finset.mem_univ i)
      have hFeeLe := (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).2
      refine ⟨first, final, hC1, hC2.mono hVLe, fun j => ?_⟩
      rw [(hMatch.grp i).2]; exact (hC3 j).mono hFeeLe)
    (fun i => by
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (nGrp N) (recGrp s).Q (recGrp s).r + 60)) (Finset.mem_univ i)
      exact (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).1)
  exact MixedResidentFamilyCm.ready
    setupOut.main.PMain setupOut.wide.PWide setupOut.groupedProbe.PGrp
    setupOut.main.bookMain setupOut.wide.bookWide setupOut.groupedProbe.bookGrp
    _ _ _ (concreteMergedBook setupOut)
    (coreReady_mono hCoreMain0 (le_max_left _ _))
    (coreReady_mono hCoreWide0 ((le_max_left _ _).trans (le_max_right _ _)))
    (coreReady_mono hCoreGrp0 ((le_max_right _ _).trans (le_max_right _ _)))
    rfl (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (fun i => (Finset.le_sup
      (f := fun s : FieldSlot m => NativeProbeIdealField.count (setupOut.groupedProbe.PGrp s))
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-! ### Section W3. Concrete `Rate (13 / 100)` Bounds for `surveyOneFee`, `frameW`, `MainTerminalCharacterCm`, & `concreteColsExplicit` -/

/-- Monotone upper bound on `CompactProbeSlotGuardCm.walkPrice i`. -/
theorem walkPrice_le (i : ℕ) :
    CompactProbeSlotGuardCm.walkPrice i ≤ i * (15 * i.size + 80) + 30 := by
  induction i with
  | zero => simp [CompactProbeSlotGuardCm.walkPrice]
  | succ i ih =>
    unfold CompactProbeSlotGuardCm.walkPrice
    have hSz : i.size ≤ (i + 1).size := Nat.size_le_size (Nat.le_succ i)
    have hMul : i * (15 * i.size + 80) ≤ i * (15 * (i + 1).size + 80) :=
      Nat.mul_le_mul_left i (by omega)
    have hStep : (i + 1) * (15 * (i + 1).size + 80) = i * (15 * (i + 1).size + 80) + (15 * (i + 1).size + 80) :=
      Nat.succ_mul _ _
    omega

/-- Monotone upper bound on `CorrectedArchiveBookMountCm.countFee n`. -/
theorem countFee_le (n : ℕ) :
    CorrectedArchiveBookMountCm.countFee n ≤ n * (15 * n.size + 24) + 8 := by
  induction n with
  | zero => simp [CorrectedArchiveBookMountCm.countFee]
  | succ n ih =>
    unfold CorrectedArchiveBookMountCm.countFee
    have hSz : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
    have hMul : n * (15 * n.size + 24) ≤ n * (15 * (n + 1).size + 24) :=
      Nat.mul_le_mul_left n (by omega)
    have hStep : (n + 1) * (15 * (n + 1).size + 24) = n * (15 * (n + 1).size + 24) + (15 * (n + 1).size + 24) :=
      Nat.succ_mul _ _
    omega

/-- Upper bound on `width (BitYFlag.pack code entries)` in terms of list length and max code size. -/
theorem width_flagPack_le {α : Type} (code : α → ℕ) (xs : List (SparseParityRuns.Entry α)) (C : ℕ)
    (hC : ∀ e ∈ xs, (code e.1).size ≤ C) :
    width (BitYFlag.pack code xs) ≤ xs.length * (4 * C + 10) + 1 := by
  induction xs with
  | nil => simp [BitYFlag.pack, BitYProbeCount.packList, TreeIO.nil_width]
  | cons e tl ih =>
    have he := hC e List.mem_cons_self
    have htl := ih (fun y hy => hC y (List.mem_cons_of_mem _ hy))
    have hNum := BitTape.Genus.width_num (code e.1)
    have hCons : width (BitYFlag.pack code (e :: tl)) =
        width (BitYFlag.entry (code e.1) e.2) + width (BitYFlag.pack code tl) + 1 := by
      simp [BitYFlag.pack, BitYProbeCount.packList, TreeIO.pair_width]
    have hEnt : width (BitYFlag.entry (code e.1) e.2) ≤ 4 * C + 9 := by
      unfold BitYFlag.entry
      simp only [TreeIO.pair_width]
      have hB2 : width (BitXCode.residue 2 e.2) ≤ 5 := by
        change width (num e.2.val) ≤ 5
        have hlt : e.2.val < 2 := e.2.val_lt
        have hnw := BitTape.Genus.width_num e.2.val
        have hsz : e.2.val.size ≤ 1 := Nat.size_le.mpr (by omega)
        omega
      omega
    rw [hCons, List.length_cons, Nat.succ_mul]
    omega

/-- Explicit `Rate 0` cap on `width (CorrectedArchiveFrameCm.frame r)` from archive width `archW`,
probe count cap `probeCntCap`, and max lifted column code size `codeSzCap`! -/
theorem width_correctedArchiveFrame_le (r : CorrectedArchiveFrameCm.Request)
    (archW probeCntCap codeSzCap : ℕ)
    (hArchW : width r.archive.tree ≤ archW)
    (hCnt : r.count ≤ probeCntCap)
    (hCode : ∀ e ∈ Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original r),
      (Wave3GCRTParityLabels.code e.1).size ≤ codeSzCap) :
    width (CorrectedArchiveFrameCm.frame r) ≤
      archW + (archW + 1 + probeCntCap) * (4 * codeSzCap + 10) + 20 := by
  obtain ⟨_, _, _, _, _, _, _, hAlgLen⟩ := archive_components_le r.archive
  have hOrigLen : (CorrectedArchiveFrameCm.original r).length ≤ archW + 1 + probeCntCap := by
    unfold CorrectedArchiveFrameCm.original BandArchiveIdealParityCm.prepared
      BandArchiveIdealParityCm.ideals BandArchiveIdealParityCm.factors
      BandArchiveCharacterParityCm.prepared BandArchiveCharacterParityCm.characters
    cases r.archive.bulk <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_map, List.length_ofFn, List.length_cons] <;> omega
  have hLiftLen : (Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original r)).length ≤
      archW + 1 + probeCntCap :=
    (List.length_filterMap_le _ _).trans hOrigLen
  have hPack := width_flagPack_le Wave3GCRTParityLabels.code
    (Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original r)) codeSzCap hCode
  have hPackLe := hPack.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLiftLen) 1)
  unfold CorrectedArchiveFrameCm.frame Wave3GCRTParityRow.input CorrectedArchiveFrameCm.request
  simp only [TreeIO.pair_width]
  have hT : width (T.bit true) ≤ 3 := by decide
  have hF : width (T.bit false) ≤ 3 := by decide
  omega

def bandInputFastExp : ℕ := BitYSeed.exp input_fast

/-- Explicit `Rate η` (`η = 13 / 100`) cap on `NarrowOddCertificateSurveyCm.oneFee it`:
depends linearly on `BitYProbeCount.access it.job.slots` + `CompactProbeSlotGuardCm.walkPrice it.job.archive.field`,
and polynomially ONLY on `Rate 0` quantities (`archW`, `probeCntCap`, `probePrimeSzCap`, `frameWCap`)! -/
theorem survey_oneFee_le_explicit (it : NarrowOddCertificateSurveyCm.Item)
    (slotsCap archW probeCntCap probePrimeSzCap codeSzCap frameWCap : ℕ)
    (hSlots : it.job.slots ≤ slotsCap)
    (hField : it.job.archive.field ≤ slotsCap + 2)
    (hArchW : width it.job.archive.tree ≤ archW)
    (hCnt : it.job.count ≤ probeCntCap)
    (hPrimes : ∀ j : Fin it.job.count, (BandArchiveCharacterParityCm.prime it.job j).size ≤ probePrimeSzCap)
    (hCode : ∀ e ∈ CorrectedArchiveFrameCm.original it.job, e.1.code.size ≤ codeSzCap)
    (hFrameW : width (CorrectedArchiveFrameCm.frame it.job) ≤ frameWCap) :
    NarrowOddCertificateSurveyCm.oneFee it ≤
      (slotsCap + 2) * (15 * (slotsCap + 2).size + 80) + 15 * (slotsCap + 2).size +
        BitYProbeCount.access slotsCap + 15 * archW +
        probeCntCap * (15 * probeCntCap.size + 24) +
        (3 * archW + probeCntCap + probeCntCap * probePrimeSzCap + 3) ^
          BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected +
        (7 * archW + 4) ^ bandInputFastExp +
        (archW + 1 + probeCntCap) * (15 * codeSzCap + 35) +
        88 * frameWCap + 400 := by
  obtain ⟨hFld, hP1, hP2, hParSz, _, _, hAlgW, hAlgLen⟩ := archive_components_le it.job.archive
  have hWalk := walkPrice_le it.job.archive.field
  have hWalkLe : CompactProbeSlotGuardCm.walkPrice it.job.archive.field ≤
      (slotsCap + 2) * (15 * (slotsCap + 2).size + 80) + 30 := by
    have hSz := Nat.size_le_size hField
    have hMul := Nat.mul_le_mul hField (show 15 * it.job.archive.field.size + 80 ≤ 15 * (slotsCap + 2).size + 80 by omega)
    omega
  have hGuardFee : CompactProbeSlotGuardCm.fee it.job.archive.field ≤
      (slotsCap + 2) * (15 * (slotsCap + 2).size + 80) + 15 * (slotsCap + 2).size + 100 := by
    unfold CompactProbeSlotGuardCm.fee
    have hSz := Nat.size_le_size hField
    omega
  have hCntFee : CorrectedArchiveBookMountCm.countFee it.job.count ≤
      probeCntCap * (15 * probeCntCap.size + 24) + 8 := by
    have h1 := countFee_le it.job.count
    have hSz := Nat.size_le_size hCnt
    have hMul := Nat.mul_le_mul hCnt (show 15 * it.job.count.size + 24 ≤ 15 * probeCntCap.size + 24 by omega)
    omega
  have hSumPrimes : (List.ofFn fun j : Fin it.job.count =>
      (BandArchiveCharacterParityCm.prime it.job j).size).sum ≤ probeCntCap * probePrimeSzCap := by
    have hAll : ∀ x ∈ List.ofFn (fun j : Fin it.job.count =>
        (BandArchiveCharacterParityCm.prime it.job j).size), x ≤ probePrimeSzCap := by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hPrimes j
    have hGen : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ probePrimeSzCap) → xs.sum ≤ xs.length * probePrimeSzCap := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hxs a List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        omega
    have hL := hGen _ hAll
    rw [List.length_ofFn] at hL
    exact hL.trans (Nat.mul_le_mul_right _ hCnt)
  have hSelRoom : BandArchiveCharacterParityCm.selectedRoom it.job + 2 ≤
      3 * archW + probeCntCap + probeCntCap * probePrimeSzCap + 3 := by
    unfold BandArchiveCharacterParityCm.selectedRoom
    omega
  have hPrepFee : BandArchiveCharacterParityCm.prepareFee it.job ≤
      BitYProbeCount.access slotsCap + 15 * archW +
        (3 * archW + probeCntCap + probeCntCap * probePrimeSzCap + 3) ^
          BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected + 70 := by
    have h1 := BandArchiveCharacterParityCm.prepareFee_le it.job
    have hAcc := BitTape.Probe.Cache.access_mono hSlots
    have hPow := Nat.pow_le_pow_left hSelRoom (BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected)
    omega
  have hIdealRoom : BandArchiveIdealParityCm.room (BandArchiveCharacterParityCm.prepared it.job) + 2 ≤
      7 * archW + 4 := by
    unfold BandArchiveIdealParityCm.room BandArchiveCharacterParityCm.prepared
    dsimp only
    have hScan := bitFlagScan_factors_bits_le it.job.archive.algebraic.factors
    omega
  have hShiftFee : CorrectedArchiveFrameCm.shiftFee (CorrectedArchiveFrameCm.original it.job) ≤
      (archW + 1 + probeCntCap) * (15 * codeSzCap + 35) + 8 := by
    have hGen : ∀ xs : List (SparseParityRuns.Entry MultiFieldAlignmentCm.Column),
        (∀ e ∈ xs, e.1.code.size ≤ codeSzCap) →
        CorrectedArchiveFrameCm.shiftFee xs ≤ xs.length * (15 * codeSzCap + 35) + 8 := by
      intro xs hxs
      induction xs with
      | nil => simp [CorrectedArchiveFrameCm.shiftFee]
      | cons e tl ih =>
        have h1 := hxs e List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [CorrectedArchiveFrameCm.shiftFee, List.foldr_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
        omega
    have hOrigLen : (CorrectedArchiveFrameCm.original it.job).length ≤ archW + 1 + probeCntCap := by
      unfold CorrectedArchiveFrameCm.original BandArchiveIdealParityCm.prepared
        BandArchiveIdealParityCm.ideals BandArchiveIdealParityCm.factors
        BandArchiveCharacterParityCm.prepared BandArchiveCharacterParityCm.characters
      cases it.job.archive.bulk <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_map, List.length_ofFn, List.length_cons] <;> omega
    exact (hGen _ hCode).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hOrigLen) 8)
  have hPowIdeal := Nat.pow_le_pow_left hIdealRoom (BitYSeed.exp input_fast)
  unfold bandInputFastExp NarrowOddCertificateSurveyCm.oneFee CorrectedArchiveBookMountCm.visits CorrectedArchiveFrameCm.visits
  dsimp only
  have hFrmW88 : 88 * width (CorrectedArchiveFrameCm.frame it.job) ≤ 88 * frameWCap := Nat.mul_le_mul_left 88 hFrameW
  have hArch15 : 15 * it.job.archive.field.size ≤ 15 * archW := by omega
  omega

/-- Master Stage-1/2/3/4 `publicBudget` eventual theorem at sharp rate
`a := 2 * (B privateRates : ℝ) + (z : ℝ) / 2 < CofinalScheduledWinsCm.coefficient k`:
discharges `landingBill (u * v) (startMaxLen ...) (privMaxLen ...) (stage4TotalStagesWork ...) ≤ publicBudget k (u * v)`
for EVERY fibre history `h` from `Rate (15 / 8)` on Stage 1 and `Rate a` on all Stage 2–4 caps! -/
theorem stage1234_total_work_fits_publicBudget_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    {X : ℕ → Type}
    (lo hi M : Cost X)
    (rows : ∀ N, X N → List (Record N))
    (wFirst wGrouped wPrelude wMain wRec wPrep : Cost X)
    (wWide wScan1 wMir wInst wNar wScan2 : Cost X)
    (sourceStore : ∀ N, X N → Store Tape Cell)
    (firstWork mixWork : Cost X)
    (baseStore : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    (copyCap driverWork : Cost X)
    (hWFirst : Rate (15 / 8) wFirst)
    (hWGrouped : Rate (15 / 8) wGrouped)
    (hWPrelude : Rate (15 / 8) wPrelude)
    (hWMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wMain)
    (hWRec : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wRec)
    (hWScanMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N w => MainReachedFactorReturnCm.scanFee (lo N w) (hi N w) (M N w) (rows N w)))
    (hWPrep : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wPrep)
    (hWWide : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wWide)
    (hWScan1 : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wScan1)
    (hWMir : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wMir)
    (hWInst : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wInst)
    (hWNar : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wNar)
    (hWScan2 : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wScan2)
    (hFirstRate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) firstWork)
    (hWideLenRate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N w => ((sourceStore N w) CofinalPostNarrowRulesCm.wideSource).length))
    (hMixRate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) mixWork)
    (hCopyCapRate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) copyCap)
    (hDriverRate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ copyCap N w) :
    ∀ᶠ N : ℕ in atTop, ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (_huv : u * v = N) (pos : 0 < u * v)
      (w : X (u * v))
      (seed : Classes u v)
      (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
      (coins afterH : List Bool) (h : History),
      (screens rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm seed) (fun i => classEquiv.symm (draws i)) empty).read coins =
          some (.complete h, afterH) →
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm seed) h))
        (stage4TotalStagesWork (lo (u * v) w) (hi (u * v) w) (M (u * v) w) (rows (u * v) w)
          (wFirst (u * v) w) (wGrouped (u * v) w) (wPrelude (u * v) w) (wMain (u * v) w)
          (wRec (u * v) w) (wPrep (u * v) w) (wWide (u * v) w) (wScan1 (u * v) w)
          (wMir (u * v) w) (wInst (u * v) w) (wNar (u * v) w) (wScan2 (u * v) w)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (sourceStore (u * v) w) (firstWork (u * v) w) (mixWork (u * v) w))
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort (baseStore (u * v) w) + 1 + driverWork (u * v) w)) ≤
        publicBudget k (u * v) := by
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
    change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
  have hBase1920 : (19 / 20 : ℝ) ≤ B privateRates := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  obtain ⟨hPrivClock, hPrivHalfLt, _, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds
      room column privateRates z margin k zp mp mr genEq colEq hclock
  have hRateWiden : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hStage123Rate : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N w =>
        wFirst N w + wGrouped N w + wPrelude N w + wMain N w + wRec N w +
          MainReachedFactorReturnCm.scanFee (lo N w) (hi N w) (M N w) (rows N w) +
          wPrep N w + wWide N w + wScan1 N w + wMir N w + wInst N w +
          wNar N w + wScan2 N w) :=
    ((((((((((((hWFirst.widen hRateWiden).add (hWGrouped.widen hRateWiden)).add
      (hWPrelude.widen hRateWiden)).add hWMain).add hWRec).add hWScanMain).add
      hWPrep).add hWWide).add hWScan1).add hWMir).add hWInst).add hWNar).add hWScan2
  filter_upwards [
    Wave3GConcreteGoldenStage4ExecPackCm.golden_stage4_work_fits_publicBudget_at_rate
      column privateRates margin k lo hi M rows wFirst wGrouped wPrelude wMain wRec wPrep
      wWide wScan1 wMir wInst wNar wScan2 sourceStore firstWork mixWork baseStore copyCap driverWork
      hStage123Rate hPrivHalfLt hFirstRate hWideLenRate hMixRate hCopyCapRate hDriverRate hCopies
      hBase1920 hZetaPos hZetaSmall hPrivClock,
    eventually_ge_atTop (4 : ℕ)] with N hBillEv hN4
  intro u v hu hv huv pos w seed draws coins afterH h hcomp
  subst huv
  have hStartLe : Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos) ≤
      Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) :=
    Wave3GConcretePrivMaxRateCm.source_startMaxLen_le privateRates k pos
  have hStreamLe : (PrivateArchiveCapCm.stream h.rows).length ≤
      raw (u * v) (B privateRates) (ζ privateRates) * NumericPrivateOuterRateCm.recordBound (u * v) :=
    Wave3GConcretePrivMaxRateCm.screens_empty_stream_len rh
      (Link1AcceptedClosure.production_character_grh grh) hN4 (classEquiv.symm seed)
      (fun i => classEquiv.symm (draws i)) h coins afterH hcomp
  have hPrivLe : Wave3GConcreteRunsFromLandingCm.privMaxLen
      (privateOut column privateRates margin k pos (classEquiv.symm seed) h) ≤
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) :=
    Wave3GConcretePrivMaxRateCm.privMaxLen_le column privateRates margin k pos
      (classEquiv.symm seed) h hStreamLe
  have hBillMono : Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm seed) h))
        (stage4TotalStagesWork (lo (u * v) w) (hi (u * v) w) (M (u * v) w) (rows (u * v) w)
          (wFirst (u * v) w) (wGrouped (u * v) w) (wPrelude (u * v) w) (wMain (u * v) w)
          (wRec (u * v) w) (wPrep (u * v) w) (wWide (u * v) w) (wScan1 (u * v) w)
          (wMir (u * v) w) (wInst (u * v) w) (wNar (u * v) w) (wScan2 (u * v) w)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (sourceStore (u * v) w) (firstWork (u * v) w) (mixWork (u * v) w))
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort (baseStore (u * v) w) + 1 + driverWork (u * v) w)) ≤
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v))
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v))
        (stage4TotalStagesWork (lo (u * v) w) (hi (u * v) w) (M (u * v) w) (rows (u * v) w)
          (wFirst (u * v) w) (wGrouped (u * v) w) (wPrelude (u * v) w) (wMain (u * v) w)
          (wRec (u * v) w) (wPrep (u * v) w) (wWide (u * v) w) (wScan1 (u * v) w)
          (wMir (u * v) w) (wInst (u * v) w) (wNar (u * v) w) (wScan2 (u * v) w)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (sourceStore (u * v) w) (firstWork (u * v) w) (mixWork (u * v) w))
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort (baseStore (u * v) w) + 1 + driverWork (u * v) w)) := by
    unfold Wave3GConcreteRunsFromLandingCm.landingBill; omega
  exact hBillMono.trans (hBillEv w)

/-! ### Section W4. `Rate` Bounds for `BitYBaseCalls`, `concreteColsExplicit`, `MainExpandedAtomParityCm`, Stage-2 Caps, & General `landingBill` -/

/-- General `landingBill ≤ publicBudget k N` eventual lemma for ANY `Rate (2 * B privateRates + z / 2)`
total work cost `total : Cost X` (directly matching `ConcreteFibreReplayData.hBillFits`!). -/
theorem landingBill_total_fits_publicBudget_eventual
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    {X : ℕ → Type} (total : Cost X)
    (hTotal : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) total) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
        (total N x) ≤ publicBudget k N := by
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
    change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
  have hBase1920 : (19 / 20 : ℝ) ≤ B privateRates := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  obtain ⟨hPrivClock, hPrivHalfLt, _, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds
      room column privateRates z margin k zp mp mr genEq colEq hclock
  exact Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget
    column privateRates margin k total hTotal hPrivHalfLt hBase1920 hZetaPos hZetaSmall hPrivClock

private structure BaseCallRec where
  N : ℕ
  n : ℕ
  q : ℕ
  r : ℕ

private def BaseCallRec.weight (x : BaseCallRec) : ℕ :=
  x.N.size + x.n + x.q.size + x.r.size

/-- Both `BitYBaseCalls.initCost N n q r` and `BitYBaseCalls.fee N n q r` are polynomially bounded
in `N.size + n + q.size + r.size` (hence `Rate 0` whenever `n, q.size, r.size` are `Rate 0`). -/
theorem baseCalls_poly_bound :
    ∃ deg : ℕ, ∀ N n q r : ℕ,
      BitYBaseCalls.initCost N n q r ≤ (N.size + n + q.size + r.size + 2) ^ deg ∧
      BitYBaseCalls.fee N n q r ≤ (N.size + n + q.size + r.size + 2) ^ deg := by
  have hN : BitYFeasible.Small BaseCallRec.weight (fun s => s.N.size) :=
    BitYFeasible.Small.scale.mono (fun s => by unfold BaseCallRec.weight; omega)
  have hn : BitYFeasible.Small BaseCallRec.weight BaseCallRec.n :=
    BitYFeasible.Small.scale.mono (fun s => by unfold BaseCallRec.weight; omega)
  have hq : BitYFeasible.Small BaseCallRec.weight (fun s => s.q.size) :=
    BitYFeasible.Small.scale.mono (fun s => by unfold BaseCallRec.weight; omega)
  have hr : BitYFeasible.Small BaseCallRec.weight (fun s => s.r.size) :=
    BitYFeasible.Small.scale.mono (fun s => by unfold BaseCallRec.weight; omega)
  obtain ⟨hC, hE⟩ := BitYBaseCalls.polynomial (N := BaseCallRec.N) (n := BaseCallRec.n)
    (q := BaseCallRec.q) (r := BaseCallRec.r) hN hn hq hr
  have hSpan : BitYFeasible.Small BaseCallRec.weight (fun s => BitYDigit.span s.q s.r (s.n + 2) s.N) := by
    have hd := hn.add (.const 2)
    have hZ : BitYFeasible.Small BaseCallRec.weight (fun s => (s.N : ℤ).natAbs.size) := by
      simpa only [Int.natAbs_natCast] using hN
    exact (((((hq.add hr).add hd).add hZ).add hd).add (.const 2))
  have hBits : BitYFeasible.Small BaseCallRec.weight (fun s => BitYDigit.bits s.q s.r (s.n + 2) s.N) :=
    hSpan.pow (Classical.choose BitYDigit.widths.width)
  have hSetup : BitYFeasible.Small BaseCallRec.weight (fun s => BitYBaseCalls.setup s.n) :=
    ((BitYFeasible.Small.const 15).mul (hn.add (.const 2)).bits).add (.const 250)
  have hInit : BitYFeasible.Small BaseCallRec.weight (fun s => BitYBaseCalls.initCost s.N s.n s.q s.r) :=
    ((hSetup.add hE).add (.const 150)).mono (fun s => by
      unfold BitYBaseCalls.initCost BitYBaseCalls.eCharge; omega)
  have hFee : BitYFeasible.Small BaseCallRec.weight (fun s => BitYBaseCalls.fee s.N s.n s.q s.r) := by
    have hLin := ((hq.add hr).add hBits).add (hn.add (.const 3))
    exact (hC.add ((BitYFeasible.Small.const 2).mul hE)).add ((BitYFeasible.Small.const 1000).mul hLin)
  obtain ⟨d, hd⟩ := hInit.add hFee
  exact ⟨d, fun N n q r => by
    have h := hd ⟨N, n, q, r⟩
    dsimp only [BaseCallRec.weight] at h
    exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩⟩

/-- Monotone polynomial cap for `BitYBaseCalls.initCost` and `BitYBaseCalls.fee`. -/
@[expose] def baseCallsDeg : ℕ := Classical.choose baseCalls_poly_bound

theorem baseCalls_initCost_le (N n q r : ℕ) :
    BitYBaseCalls.initCost N n q r ≤ (N.size + n + q.size + r.size + 2) ^ baseCallsDeg :=
  (Classical.choose_spec baseCalls_poly_bound N n q r).1

theorem baseCalls_fee_le (N n q r : ℕ) :
    BitYBaseCalls.fee N n q r ≤ (N.size + n + q.size + r.size + 2) ^ baseCallsDeg :=
  (Classical.choose_spec baseCalls_poly_bound N n q r).2

/-- Monotone `Rate (13 / 100)` envelope for `concreteColsExplicit setupOut`. -/
@[expose] def colsExplicitCap (N nMax mCap qSzCap tapeLenCap tapeBitsCap probeCntCap : ℕ) : ℕ :=
  let VCap := (N.size + nMax + 2 * qSzCap + 2) ^ baseCallsDeg
  let formBitsCap := (2 * qSzCap + 2 * (nMax + 2) + N.size + 2) ^
    Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4
  let KCap := max (VCap + 60) (max qSzCap (max tapeLenCap (max formBitsCap tapeBitsCap)))
  let CAll := SharedProbeTablesCm.visit N nMax mCap N.size (BitYProbeCount.access (nMax + 3) + 20) +
    15 + AcceptedProposalAccessCm.fee mCap 1 VCap + KCap
  MixedFamilyRouteCm.routeFee mCap CAll +
    (BitYProbeCount.access (mCap + 2) + 15 + BitYProbeCount.access probeCntCap)

theorem bitYProbeCount_access_mono {a b : ℕ} (h : a ≤ b) :
    BitYProbeCount.access a ≤ BitYProbeCount.access b := by
  unfold BitYProbeCount.access
  exact Nat.mul_le_mul h (by have := Nat.size_le_size h; omega)

theorem bitYProbeCount_access_rate {X : ℕ → Type} {r : ℝ} {f : Cost X} (hf : Rate r f) :
    Rate r (fun N x => BitYProbeCount.access (f N x)) := by
  unfold BitYProbeCount.access
  exact hf.right (((Rate.c 15).left hf.size).add (Rate.c 30))

theorem colsExplicitCap_rate {X : ℕ → Type} {η : ℝ}
    {nMax mCap qSzCap tapeLenCap tapeBitsCap probeCntCap : Cost X}
    (hn : Rate 0 nMax) (hm : Rate η mCap)
    (hq : Rate 0 qSzCap) (htl : Rate 0 tapeLenCap) (htb : Rate 0 tapeBitsCap)
    (hpc : Rate 0 probeCntCap) :
    Rate η (fun N x => colsExplicitCap N (nMax N x) (mCap N x) (qSzCap N x)
      (tapeLenCap N x) (tapeBitsCap N x) (probeCntCap N x)) := by
  have hη : 0 ≤ η := hm.sign
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hVCap : Rate 0 (fun N x => (N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg) :=
    (((bits.add hn).add ((c 2).left hq)).add (c 2)).pow baseCallsDeg
  have hFB : Rate 0 (fun N x => (2 * qSzCap N x + 2 * (nMax N x + 2) + N.size + 2) ^
      Classical.choose BitYDigit.widths.width + 2 * qSzCap N x + 4) :=
    (((((((c 2).left hq).add ((c 2).left (hn.add (c 2)))).add bits).add (c 2)).pow _).add
      ((c 2).left hq)).add (c 4)
  have hKCap : Rate 0 (fun N x => max ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg + 60)
      (max (qSzCap N x) (max (tapeLenCap N x)
        (max ((2 * qSzCap N x + 2 * (nMax N x + 2) + N.size + 2) ^
          Classical.choose BitYDigit.widths.width + 2 * qSzCap N x + 4) (tapeBitsCap N x))))) := by
    exact ((((hVCap.add (c 60)).add hq).add htl).add (hFB.add htb)).mono
      (Eventually.of_forall fun _ _ => by omega)
  have hWProbe : Rate (X := X) 0 (fun N _ => (LateUniformProbeFamily.width N).size) :=
    (((c 2).left bits).add (c 1)).mono (Eventually.of_forall fun N _ => by
      unfold LateUniformProbeFamily.width; rw [Nat.size_pow])
  have hAccN : Rate 0 (fun N x => BitYProbeCount.access (nMax N x + 3) + 20) :=
    (bitYProbeCount_access_rate (hn.add (c 3))).add (c 20)
  have hAccM : Rate η (fun N x => BitYProbeCount.access (mCap N x)) := bitYProbeCount_access_rate hm
  have hVis : Rate η (fun N x => SharedProbeTablesCm.visit N (nMax N x) (mCap N x) N.size
      (BitYProbeCount.access (nMax N x + 3) + 20)) := by
    unfold SharedProbeTablesCm.visit
    have hP2 : Rate 0 (fun N x => (N.size + nMax N x + (LateUniformProbeFamily.width N).size +
        N.size + (BitYProbeCount.access (nMax N x + 3) + 20) + 2) ^ BitYMetadata.exponent) :=
      (((((bits.add hn).add hWProbe).add bits).add hAccN).add (c 2)).pow _
    exact ((hAccM.add (((bits.add (c 2)).pow _).widen hη)).add (hP2.widen hη)).add ((c 150).widen hη)
  have hAccProp : Rate η (fun N x => AcceptedProposalAccessCm.fee (mCap N x) 1
      ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg)) := by
    unfold AcceptedProposalAccessCm.fee
    exact ((hAccM.add ((c 1).widen hη)).add (hVCap.widen hη)).add ((c 85).widen hη)
  have hCAll : Rate η (fun N x => SharedProbeTablesCm.visit N (nMax N x) (mCap N x) N.size
      (BitYProbeCount.access (nMax N x + 3) + 20) + 15 +
      AcceptedProposalAccessCm.fee (mCap N x) 1 ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg) +
      max ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg + 60)
        (max (qSzCap N x) (max (tapeLenCap N x)
          (max ((2 * qSzCap N x + 2 * (nMax N x + 2) + N.size + 2) ^
            Classical.choose BitYDigit.widths.width + 2 * qSzCap N x + 4) (tapeBitsCap N x))))) :=
    ((hVis.add ((c 15).widen hη)).add hAccProp).add (hKCap.widen hη)
  have hRoute : Rate η (fun N x => MixedFamilyRouteCm.routeFee (mCap N x)
      (SharedProbeTablesCm.visit N (nMax N x) (mCap N x) N.size
        (BitYProbeCount.access (nMax N x + 3) + 20) + 15 +
        AcceptedProposalAccessCm.fee (mCap N x) 1 ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg) +
        max ((N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg + 60)
          (max (qSzCap N x) (max (tapeLenCap N x)
            (max ((2 * qSzCap N x + 2 * (nMax N x + 2) + N.size + 2) ^
              Classical.choose BitYDigit.widths.width + 2 * qSzCap N x + 4) (tapeBitsCap N x)))))) := by
    unfold MixedFamilyRouteCm.routeFee
    have hSzM : Rate 0 (fun N x => (mCap N x + 2).size) := (hm.add ((c 2).widen hη)).size
    exact (hCAll.add (((c 45).left hSzM).widen hη)).add ((c 65).widen hη)
  have hTail : Rate η (fun N x => BitYProbeCount.access (mCap N x + 2) + 15 +
      BitYProbeCount.access (probeCntCap N x)) :=
    ((bitYProbeCount_access_rate (hm.add ((c 2).widen hη))).add ((c 15).widen hη)).add
      ((bitYProbeCount_access_rate hpc).widen hη)
  exact hRoute.add hTail

/-- Monotone bound `concreteColsExplicit setupOut ≤ colsExplicitCap ...`! -/
theorem concreteColsExplicit_le_cap
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (nMax mCap qSzCap tapeLenCap tapeBitsCap probeCntCap : ℕ)
    (hnM : nMain (u * v) ≤ nMax) (hnW : nWide (B column) (u * v) ≤ nMax) (hnG : nGrp (u * v) ≤ nMax)
    (hm : setupOut.groupedPool.aTailGrp.length ≤ mCap)
    (hQM : setupOut.main.leafMain.Q.size ≤ qSzCap) (hRM : setupOut.main.leafMain.r.size ≤ qSzCap)
    (hQW : setupOut.wide.leafWide.Q.size ≤ qSzCap) (hRW : setupOut.wide.leafWide.r.size ≤ qSzCap)
    (hQG : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q.size ≤ qSzCap)
    (hRG : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r.size ≤ qSzCap)
    (hPMQ : (setupOut.main.PMain none).Q.size ≤ qSzCap) (hPMR : (setupOut.main.PMain none).r.size ≤ qSzCap)
    (hPWQ : (setupOut.wide.PWide none).Q.size ≤ qSzCap) (hPWR : (setupOut.wide.PWide none).r.size ≤ qSzCap)
    (hPGQ : ∀ i, (setupOut.groupedProbe.PGrp i).Q.size ≤ qSzCap)
    (hPGR : ∀ i, (setupOut.groupedProbe.PGrp i).r.size ≤ qSzCap)
    (hLenM : (setupOut.main.PMain none).tape.length ≤ tapeLenCap)
    (hLenW : (setupOut.wide.PWide none).tape.length ≤ tapeLenCap)
    (hLenG : ∀ i, (setupOut.groupedProbe.PGrp i).tape.length ≤ tapeLenCap)
    (hBitsM : ∀ z ∈ (setupOut.main.PMain none).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBitsW : ∀ z ∈ (setupOut.wide.PWide none).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBitsG : ∀ i, ∀ z ∈ (setupOut.groupedProbe.PGrp i).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBaseM : ∀ j, ((setupOut.main.PMain none).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4)
    (hBaseW : ∀ j, ((setupOut.wide.PWide none).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4)
    (hBaseG : ∀ i j, ((setupOut.groupedProbe.PGrp i).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4)
    (hCntM : NativeProbeIdealField.count (setupOut.main.PMain none) ≤ probeCntCap)
    (hCntW : NativeProbeIdealField.count (setupOut.wide.PWide none) ≤ probeCntCap)
    (hCntG : ∀ i, NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ probeCntCap) :
    concreteColsExplicit setupOut ≤
      colsExplicitCap (u * v) nMax mCap qSzCap tapeLenCap tapeBitsCap probeCntCap := by
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  let VCap := (N.size + nMax + 2 * qSzCap + 2) ^ baseCallsDeg
  let formBitsCap := (2 * qSzCap + 2 * (nMax + 2) + N.size + 2) ^
    Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4
  let KCap := max (VCap + 60) (max qSzCap (max tapeLenCap (max formBitsCap tapeBitsCap)))
  have hFoldr : ∀ (xs : List (Option ℤ)), (∀ z ∈ xs, (z.getD 0).natAbs.size ≤ tapeBitsCap) →
      xs.foldr (fun opt acc => max ((opt.getD 0).natAbs.size) acc) 0 ≤ tapeBitsCap := by
    intro xs hxs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      exact max_le (hxs a List.mem_cons_self) (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
  have hPropCap : ∀ {n : ℕ} (P : Proposal N n) (Q r : ℕ),
      n ≤ nMax → Q.size ≤ qSzCap → r.size ≤ qSzCap →
      P.Q.size ≤ qSzCap → P.r.size ≤ qSzCap → P.tape.length ≤ tapeLenCap →
      (∀ z ∈ P.tape, (z.getD 0).natAbs.size ≤ tapeBitsCap) →
      (∀ j, (P.base j).natAbs.size ≤ formBitsCap) →
      proposalBoundCap P (BitYBaseCalls.fee N n Q r + 60) ≤ KCap := by
    intro n P Q r hn hQ hR hPQ hPR hLen hBits hBase
    have hFee : BitYBaseCalls.fee N n Q r ≤ VCap :=
      (baseCalls_fee_le N n Q r).trans (Nat.pow_le_pow_left (by omega) _)
    unfold proposalBoundCap
    refine max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le ?_ ?_))))
    · exact (Finset.sup_le fun j _ => hBase j).trans (by omega)
    · exact (hFoldr P.tape hBits).trans (by omega)
  have hVMain : BitYBaseCalls.initCost N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r ≤ VCap :=
    (baseCalls_initCost_le _ _ _ _).trans (Nat.pow_le_pow_left (by dsimp only [N]; omega) _)
  have hVWide : BitYBaseCalls.initCost N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r ≤ VCap :=
    (baseCalls_initCost_le _ _ _ _).trans (Nat.pow_le_pow_left (by dsimp only [N]; omega) _)
  have hVGrp : ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
      BitYBaseCalls.initCost N (nGrp N)
        (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q
        (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r) ≤ VCap :=
    Finset.sup_le fun i _ => (baseCalls_initCost_le _ _ _ _).trans
      (Nat.pow_le_pow_left (by dsimp only [N]; have := hQG i; have := hRG i; omega) _)
  have hKMain := hPropCap (setupOut.main.PMain none) setupOut.main.leafMain.Q setupOut.main.leafMain.r
    hnM hQM hRM hPMQ hPMR hLenM hBitsM hBaseM
  have hKWide := hPropCap (setupOut.wide.PWide none) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
    hnW hQW hRW hPWQ hPWR hLenW hBitsW hBaseW
  have hKGrp : ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
      proposalBoundCap (setupOut.groupedProbe.PGrp i)
        (BitYBaseCalls.fee N (nGrp N)
          (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q
          (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r + 60)) ≤ KCap :=
    Finset.sup_le fun i _ => hPropCap (setupOut.groupedProbe.PGrp i) _ _ hnG (hQG i) (hRG i)
      (hPGQ i) (hPGR i) (hLenG i) (hBitsG i) (hBaseG i)
  have hVisMono : ∀ (n m0 : ℕ), n ≤ nMax → m0 ≤ mCap →
      SharedProbeTablesCm.visit N n m0 N.size (BitYProbeCount.access (n + 3) + 20) ≤
        SharedProbeTablesCm.visit N nMax mCap N.size (BitYProbeCount.access (nMax + 3) + 20) := by
    intro n m0 hn hm0
    unfold SharedProbeTablesCm.visit
    have h1 := bitYProbeCount_access_mono hm0
    have h2 := bitYProbeCount_access_mono (show n + 3 ≤ nMax + 3 by omega)
    have h3 := Nat.pow_le_pow_left (show N.size + n + (LateUniformProbeFamily.width N).size + N.size +
      (BitYProbeCount.access (n + 3) + 20) + 2 ≤
      N.size + nMax + (LateUniformProbeFamily.width N).size + N.size +
      (BitYProbeCount.access (nMax + 3) + 20) + 2 by omega) BitYMetadata.exponent
    omega
  have hFeeMono : ∀ (m0 V0 : ℕ), m0 ≤ mCap → V0 ≤ VCap →
      AcceptedProposalAccessCm.fee m0 1 V0 ≤ AcceptedProposalAccessCm.fee mCap 1 VCap := by
    intro m0 V0 hm0 hV0
    unfold AcceptedProposalAccessCm.fee
    have := bitYProbeCount_access_mono hm0
    omega
  have hCAllLe : max (SharedProbeTablesCm.visit N (nMain N) 0 N.size (BitYProbeCount.access (nMain N + 3) + 20) + 15 +
        AcceptedProposalAccessCm.fee 0 1 (BitYBaseCalls.initCost N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r) +
        proposalBoundCap (setupOut.main.PMain none) (BitYBaseCalls.fee N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60))
      (max (SharedProbeTablesCm.visit N (nWide (B column) N) 0 N.size (BitYProbeCount.access (nWide (B column) N + 3) + 20) + 15 +
          AcceptedProposalAccessCm.fee 0 1 (BitYBaseCalls.initCost N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r) +
          proposalBoundCap (setupOut.wide.PWide none) (BitYBaseCalls.fee N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60))
        (SharedProbeTablesCm.visit N (nGrp N) m N.size (BitYProbeCount.access (nGrp N + 3) + 20) + 15 +
          AcceptedProposalAccessCm.fee m 1 ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
            BitYBaseCalls.initCost N (nGrp N)
              (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q
              (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r) +
          ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
            proposalBoundCap (setupOut.groupedProbe.PGrp i)
              (BitYBaseCalls.fee N (nGrp N)
                (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q
                (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r + 60)))) ≤
      SharedProbeTablesCm.visit N nMax mCap N.size (BitYProbeCount.access (nMax + 3) + 20) +
        15 + AcceptedProposalAccessCm.fee mCap 1 VCap + KCap := by
    refine max_le ?_ (max_le ?_ ?_)
    · have h1 := hVisMono (nMain N) 0 hnM (Nat.zero_le _)
      have h2 := hFeeMono 0 _ (Nat.zero_le _) hVMain
      dsimp only [N] at h1 h2 hKMain ⊢; omega
    · have h1 := hVisMono (nWide (B column) N) 0 hnW (Nat.zero_le _)
      have h2 := hFeeMono 0 _ (Nat.zero_le _) hVWide
      dsimp only [N] at h1 h2 hKWide ⊢; omega
    · have h1 := hVisMono (nGrp N) m hnG hm
      have h2 := hFeeMono m _ hm hVGrp
      dsimp only [N, m] at h1 h2 hKGrp ⊢; omega
  have hBAllLe : max (NativeProbeIdealField.count (setupOut.main.PMain none))
      (max (NativeProbeIdealField.count (setupOut.wide.PWide none))
        ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
          NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i))) ≤ probeCntCap :=
    max_le hCntM (max_le hCntW (Finset.sup_le fun i _ => hCntG i))
  unfold concreteColsExplicit colsExplicitCap MixedFamilyRouteCm.routeFee
  dsimp only [N, m, VCap, formBitsCap, KCap] at hCAllLe hBAllLe ⊢
  have hSzM : (setupOut.groupedPool.aTailGrp.length + 2).size ≤ (mCap + 2).size := Nat.size_le_size (by omega)
  have hAccM2 := bitYProbeCount_access_mono (show setupOut.groupedPool.aTailGrp.length + 2 ≤ mCap + 2 by omega)
  have hAccB := bitYProbeCount_access_mono hBAllLe
  omega

def mainFrameFastExp : ℕ := BitYSeed.exp frameFast

/-- Explicit `Rate (13 / 100)` upper bound on `MainExpandedAtomParityCm.steps x` using the Bug #24
`MainTerminalCharacterCm.visits_le` fix (linear in `BitYProbeCount.access x.source.slots` and
polynomial ONLY in `Rate 0` scalar caps!). -/
theorem mainTerminalSteps_le_explicit (x : MainExpandedAtomParityCm.Input)
    (slotsCap occSzCap wordBitsCap probeCntCap probePrimeSzCap expSzCap : ℕ)
    (hSlots : x.source.slots ≤ slotsCap)
    (hOcc : x.atom.field.size ≤ occSzCap)
    (hWord : (BitFlagScan.walk BitFlagScan.atom [x.atom.atom]).bits ≤ wordBitsCap)
    (hCnt : x.source.count ≤ probeCntCap)
    (hPrimes : ∀ j : Fin (MainExpandedAtomParityCm.reader x).source.count, (MainTerminalCharacterCm.prime (MainExpandedAtomParityCm.reader x) j).size ≤ probePrimeSzCap)
    (hExp : x.exponent.natAbs.size ≤ expSzCap) :
    MainExpandedAtomParityCm.steps x ≤
      BitYProbeCount.access slotsCap + 15 * occSzCap +
        (occSzCap + wordBitsCap + probeCntCap + probeCntCap * probePrimeSzCap + 3) ^
          MainTerminalCharacterCm.selectedOutExp +
        (wordBitsCap + occSzCap + probeCntCap + 3) ^
          mainFrameFastExp +
        525 * expSzCap + 220 := by
  let r := MainExpandedAtomParityCm.reader x
  have hSumPrimes : (List.ofFn fun j : Fin r.source.count =>
      (MainTerminalCharacterCm.prime r j).size).sum ≤ probeCntCap * probePrimeSzCap := by
    have hGen : ∀ xs : List ℕ, (∀ v ∈ xs, v ≤ probePrimeSzCap) → xs.sum ≤ xs.length * probePrimeSzCap := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hxs a List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        omega
    have h1 := hGen (List.ofFn fun j : Fin r.source.count => (MainTerminalCharacterCm.prime r j).size) (by
      intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hPrimes j)
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hCnt)
  have hSelW : MainTerminalCharacterCm.selectedWeight r + 2 ≤
      occSzCap + wordBitsCap + probeCntCap + probeCntCap * probePrimeSzCap + 3 := by
    unfold MainTerminalCharacterCm.selectedWeight
    change x.atom.field.size + (BitFlagScan.walk BitFlagScan.atom [x.atom.atom]).bits +
      x.source.count + (List.ofFn fun j : Fin r.source.count => (MainTerminalCharacterCm.prime r j).size).sum + 1 + 2 ≤ _
    omega
  have hVisLe := MainTerminalCharacterCm.visits_le r
  have hAccSlots : BitYProbeCount.access r.source.slots ≤ BitYProbeCount.access slotsCap :=
    bitYProbeCount_access_mono hSlots
  have hPow1 := Nat.pow_le_pow_left hSelW MainTerminalCharacterCm.selectedOutExp
  have hFmtSz : MainTerminalSurveyFormatCm.size (MainTerminalCharacterCm.formatted r) + 2 ≤
      wordBitsCap + occSzCap + probeCntCap + 3 := by
    unfold MainTerminalSurveyFormatCm.size MainTerminalCharacterCm.formatted MainTerminalCharacterCm.characters
    simp only [List.length_ofFn]
    change (BitFlagScan.walk BitFlagScan.atom [x.atom.atom]).bits + x.atom.field.size + x.source.count + 1 + 2 ≤ _
    omega
  have hPow2 := Nat.pow_le_pow_left hFmtSz (BitYSeed.exp frameFast)
  have hDivLe : BitYArithmetic.divCost x.exponent.natAbs 2 ≤ 510 * expSzCap := by
    unfold BitYArithmetic.divCost
    have h2 : (2 : ℕ).size = 2 := by decide
    have hMin : min x.exponent.natAbs.size (2 : ℕ).size ≤ 2 := by rw [h2]; exact min_le_right _ _
    have h1 : x.exponent.natAbs.size * (159 * min x.exponent.natAbs.size (2 : ℕ).size + 192) ≤
        x.exponent.natAbs.size * 510 := Nat.mul_le_mul_left _ (by omega)
    have h2' : x.exponent.natAbs.size * 510 ≤ expSzCap * 510 := Nat.mul_le_mul_right _ hExp
    omega
  unfold mainFrameFastExp MainExpandedAtomParityCm.steps MainTerminalSurveyFormatCm.visits
  change MainTerminalCharacterCm.visits r +
    (MainTerminalSurveyFormatCm.size (MainTerminalCharacterCm.formatted r) + 2) ^
      BitYSeed.exp frameFast +
    15 * x.exponent.natAbs.size + BitYArithmetic.divCost x.exponent.natAbs 2 + 140 ≤ _
  change MainTerminalCharacterCm.visits r ≤
    BitYProbeCount.access r.source.slots + 15 * x.atom.field.size +
      (MainTerminalCharacterCm.selectedWeight r + 2) ^ MainTerminalCharacterCm.selectedOutExp + 80 at hVisLe
  omega

/-- `Rate b` for `stage2RecWorkCap rowsLen M` whenever `rowsLen` has `Rate b` and `M` has `Rate 0`. -/
theorem stage2RecWorkCap_rate {X : ℕ → Type} {b : ℝ} {rowsLen M : Cost X}
    (hRows : Rate b rowsLen) (hM : Rate 0 M) :
    Rate b (fun N x => stage2RecWorkCap (rowsLen N x) (M N x)) := by
  let c := Rate.c (X := X)
  have hb : 0 ≤ b := hRows.sign
  have hOut : Rate b (fun N x => rowsLen N x * (M N x + 1)) := hRows.right (hM.add (c 1))
  have hRcp : Rate b (fun N x => rowsLen N x * M N x) := hRows.right hM
  have hWalk : Rate b (fun N x => Walk.price MainReceiptProjectionCm.program (M N x) (rowsLen N x)) :=
    Walk.price_rate MainReceiptProjectionCm.program hM hRows
  unfold stage2RecWorkCap CofinalPublicReceiptCostCm.receiptWork
  exact ((((((c 4).left hOut).add ((c 7).left hRcp)).add hWalk).add ((c 100).widen hb)).mono
    (Eventually.of_forall fun _ _ => by unfold Walk.price; omega))

/-- `Rate a` for `stage2MainWorkCap` whenever `keyWork`, `fare`, `overhead`, `W`, `fuel` are `Rate 0`,
`loadPrice` is `Rate b`, `rowsLen` is `Rate b`, and `top + fixed W (fuel N)` is `Rate b_top` with
`b + b_top ≤ a`! -/
theorem stage2MainWorkCap_rate {X : ℕ → Type} {a b b_top : ℝ}
    {keyWork fare loadPrice rowsLen overhead top W fuelC : Cost X}
    (hba : b ≤ a) (hbb : b + b_top ≤ a)
    (hKey : Rate 0 keyWork) (hFare : Rate 0 fare) (hLoad : Rate b loadPrice)
    (hRows : Rate b rowsLen) (hOv : Rate 0 overhead)
    (hTopFixed : Rate b_top (fun N x => top N x + MainResidentFloorWorkCm.fixed (W N x) (fuelC N x))) :
    Rate a (fun N x =>
      stage2MainWorkCap (N := N) (keyWork N x) (fare N x) (loadPrice N x)
        (rowsLen N x) (overhead N x) (top N x) (W N x) (fuelC N x)) := by
  have hb : 0 ≤ b := hRows.sign
  have hbt : 0 ≤ b_top := hTopFixed.sign
  have ha : 0 ≤ a := by linarith
  let c := Rate.c (X := X)
  have hTerm1 : Rate a (fun N x => keyWork N x + 1 + (fare N x + 1 + loadPrice N x)) :=
    (((hKey.widen ha).add ((c 1).widen ha)).add (((hFare.widen ha).add ((c 1).widen ha)).add (hLoad.widen hba)))
  have hTerm2 : Rate a (fun N x => rowsLen N x * overhead N x) := (hRows.right hOv).widen hba
  have hTerm3 : Rate a (fun N x => rowsLen N x * (N.size * (top N x + MainResidentFloorWorkCm.fixed (W N x) (fuelC N x)))) :=
    (hRows.mul (Rate.bits.left hTopFixed)).widen hbb
  exact ((hTerm1.add hTerm2).add hTerm3).add ((c 10).widen ha) |>.mono (Eventually.of_forall fun N x => by
    unfold stage2MainWorkCap Wave3GConcreteStages23ExecCm.mainRestWork
    have hDist : rowsLen N x * (overhead N x + N.size * (top N x + MainResidentFloorWorkCm.fixed (W N x) (fuelC N x))) =
        rowsLen N x * overhead N x + rowsLen N x * (N.size * (top N x + MainResidentFloorWorkCm.fixed (W N x) (fuelC N x))) :=
      Nat.mul_add _ _ _
    rw [hDist]; omega)

/-! ### Section W5a. Odd-Narrow `SingleBandWorkParams` & `OddNarrowTotalWorkParams` Builders + `Rate` Proofs -/

theorem shiftedFrameWCap_rate0 {X : ℕ → Type} {n m B U W : Cost X}
    (hn : Rate 0 n) (hm : Rate 0 (fun N x => (m N x + 3).size))
    (hB : Rate 0 B) (hU : Rate 0 U) (hW : Rate 0 W) :
    Rate 0 (fun N x =>
      Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x)) := by
  let c := Rate.c (X := X)
  have hAcc : Rate 0 (fun N x => BitYProbeCount.access (n N x + 3)) :=
    bitYProbeCount_access_rate (hn.add (c 3))
  have hLim : Rate 0 (fun N x =>
      Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (n N x) (m N x) (B N x) (U N x) (W N x)) := by
    unfold Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit
    exact ((((((c 200).left (((hW.add hm).add hU).add (c 1))).add hn).add hB).add
      (hAcc.add (c 20))).add (c 30))
  unfold Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap
  exact (((c 2).left hLim).add ((c 8).left hW)).add (c 60)

theorem shiftedRowFeeCap_rate0 {X : ℕ → Type} {frameW : Cost X} (hF : Rate 0 frameW) :
    Rate 0 (fun N x => Wave3GConcreteGoldenMasterCloseCm.shiftedRowFeeCap (frameW N x)) := by
  let c := Rate.c (X := X)
  have hG1 : Rate 0 (fun N x => 80 * frameW N x + 200) := ((c 80).left hF).add (c 200)
  have hG2 : Rate 0 (fun N x => 80 * frameW N x + 300) := ((c 80).left hF).add (c 300)
  have hC1 : Rate 0 (fun N x =>
      TreeIO.cubic (T.pair (T.arg.fst.fst.mk (.literal (.bit true))) .nil) (80 * frameW N x + 200)) :=
    (TreeIO.cubic_rate _ hG1).widen (by norm_num)
  have hC2 : Rate 0 (fun N x =>
      TreeIO.cubic (T.pair ((T.arg.fst.snd.snd.mk T.arg.fst.snd.fst.snd).mk (.literal (.bit true))) .nil)
        (80 * frameW N x + 200)) :=
    (TreeIO.cubic_rate _ hG1).widen (by norm_num)
  have hC3 : Rate 0 (fun N x => TreeIO.cubic (NarrowBulkParityTemplateCm.program false) (80 * frameW N x + 300)) :=
    (TreeIO.cubic_rate _ hG2).widen (by norm_num)
  have hC4 : Rate 0 (fun N x => TreeIO.cubic (NarrowBulkParityTemplateCm.program true) (80 * frameW N x + 300)) :=
    (TreeIO.cubic_rate _ hG2).widen (by norm_num)
  exact ((((((c 20).left hF).add hC1).add hC2).add hC3).add hC4).add (c 100) |>.mono
    (Eventually.of_forall fun N x => by unfold Wave3GConcreteGoldenMasterCloseCm.shiftedRowFeeCap; omega)

theorem shiftedWalkPriceCap_rate {X : ℕ → Type} {η : ℝ}
    {n m B U W winW hdrW bookW rowsLen : Cost X}
    (hη : 0 ≤ η)
    (hn : Rate 0 n) (hm : Rate η m) (hB : Rate 0 B) (hU : Rate 0 U) (hW : Rate 0 W)
    (hWin : Rate 0 winW) (hHdr : Rate 0 hdrW) (hBook : Rate η bookW) (hRows : Rate η rowsLen) :
    Rate (4 * η) (fun N x =>
      Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap
        (n N x) (m N x) (B N x) (U N x) (W N x) (winW N x) (hdrW N x) (bookW N x) (rowsLen N x)) := by
  let c := Rate.c (X := X)
  have hM3Sz : Rate 0 (fun N x => (m N x + 3).size) := (hm.add ((c 3).widen hη)).size
  have hM1Sz : Rate 0 (fun N x => (m N x + 1).size) := (hm.add ((c 1).widen hη)).size
  have hMSz : Rate 0 (fun N x => (m N x).size) := hm.size
  have hFrameW : Rate 0 (fun N x =>
      Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x)) :=
    shiftedFrameWCap_rate0 hn hM3Sz hB hU hW
  have hArchLen : Rate η (fun N x => rowsLen N x * (U N x + 3) + 1) :=
    (hRows.right (hU.add (c 3))).add ((c 1).widen hη)
  have hDecFee : Rate η (fun N x => 2 * (rowsLen N x * (U N x + 3) + 1) + rowsLen N x + 10) :=
    (((c 2).left hArchLen).add hRows).add ((c 10).widen hη)
  have hInW : Rate η (fun N x =>
      4 * (m N x + 1).size + winW N x + hdrW N x + bookW N x + (rowsLen N x * (U N x + 3) + 1) + 20) :=
    (((((((c 4).left hM1Sz).add hWin).add hHdr).widen hη).add hBook).add hArchLen).add ((c 20).widen hη)
  have hLap : Rate 0 (fun N x => AcceptedFieldArchiveCm.lapFee (rowsLen N x)) :=
    ((c 15).left hRows.size).add (c 75)
  have hAccM : Rate η (fun N x => BitYProbeCount.access (m N x)) := bitYProbeCount_access_rate hm
  have hGuard : Rate η (fun N x => CompactProbeSlotGuardCm.fee (m N x)) := by
    have hW : Rate η (fun N x => m N x * (15 * (m N x).size + 80) + 30) :=
      (hm.right (((c 15).left hMSz).add (c 80))).add ((c 30).widen hη)
    exact ((hW.add (((c 15).left hMSz).widen hη)).add ((c 70).widen hη)).mono
      (Eventually.of_forall fun N x => by
        unfold CompactProbeSlotGuardCm.fee
        have := walkPrice_le (m N x)
        omega)
  have hScanP : Rate η (fun N x =>
      rowsLen N x * AcceptedFieldArchiveCm.lapFee (rowsLen N x) +
        BitYProbeCount.access (m N x) + CompactProbeSlotGuardCm.fee (m N x) + 38 * (m N x).size + 700) :=
    (((((hRows.right hLap).add hAccM).add hGuard).add (((c 38).left hMSz).widen hη)).add ((c 700).widen hη))
  have hOutPow : Rate 0 (fun N x =>
      (W N x + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) :=
    (hW.add (c 2)).pow _
  have hVis : Rate η (fun N x =>
      (rowsLen N x * AcceptedFieldArchiveCm.lapFee (rowsLen N x) +
        BitYProbeCount.access (m N x) + CompactProbeSlotGuardCm.fee (m N x) + 38 * (m N x).size + 700) +
      2 * BitYProbeCount.access (m N x) + 15 * (m N x).size + 320 +
      (W N x + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) :=
    ((((hScanP.add ((c 2).left hAccM)).add (((c 15).left hMSz).widen hη)).add ((c 320).widen hη)).add (hOutPow.widen hη))
  have hGas : Rate η (fun N x =>
      40 * (4 * (m N x + 1).size + winW N x + hdrW N x + bookW N x + (rowsLen N x * (U N x + 3) + 1) + 20) +
      40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x) +
      ((rowsLen N x * AcceptedFieldArchiveCm.lapFee (rowsLen N x) +
          BitYProbeCount.access (m N x) + CompactProbeSlotGuardCm.fee (m N x) + 38 * (m N x).size + 700) +
        2 * BitYProbeCount.access (m N x) + 15 * (m N x).size + 320 +
        (W N x + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40) :=
    ((((c 40).left hInW).add (((c 40).left hFrameW).widen hη)).add hVis).add ((c 40).widen hη)
  have hBill : Rate (3 * η) (fun N x =>
      TreeIO.cubic NarrowIndexedArchivePlanCm.program
        (40 * (4 * (m N x + 1).size + winW N x + hdrW N x + bookW N x + (rowsLen N x * (U N x + 3) + 1) + 20) +
        40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x) +
        ((rowsLen N x * AcceptedFieldArchiveCm.lapFee (rowsLen N x) +
            BitYProbeCount.access (m N x) + CompactProbeSlotGuardCm.fee (m N x) + 38 * (m N x).size + 700) +
          2 * BitYProbeCount.access (m N x) + 15 * (m N x).size + 320 +
          (W N x + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40)) :=
    (TreeIO.cubic_rate NarrowIndexedArchivePlanCm.program hGas).widen (by linarith)
  have hIdxWin : Rate 0 (fun N x => 4 * (m N x).size + winW N x + 3) :=
    (((c 4).left hMSz).add hWin).add (c 3)
  have hLoad0 : Rate 0 (fun N x =>
      2 * (4 * (m N x).size + 1) + 2 * winW N x + 4 + 1 +
        TreeIO.cubic (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
          (80 * (winW N x + 4 * (m N x).size + 2) + 120) + 1 +
        (4 * (4 * (m N x).size + winW N x + 3) + 7)) := by
    have hLG : Rate 0 (fun N x => 80 * (winW N x + 4 * (m N x).size + 2) + 120) :=
      ((c 80).left ((hWin.add ((c 4).left hMSz)).add (c 2))).add (c 120)
    have hLC : Rate 0 (fun N x =>
        TreeIO.cubic (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
          (80 * (winW N x + 4 * (m N x).size + 2) + 120)) :=
      (TreeIO.cubic_rate _ hLG).widen (by norm_num)
    exact ((((c 2).left (((c 4).left hMSz).add (c 1))).add ((c 2).left hWin)).add hLC).add
      (((c 4).left hIdxWin).add (c 20)) |>.mono (Eventually.of_forall fun _ _ => by omega)
  have hStep : Rate (3 * η) (fun N x =>
      let frameW := Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x)
      let archLen := rowsLen N x * (U N x + 3) + 1
      let decFee := 2 * (rowsLen N x * (U N x + 3) + 1) + rowsLen N x + 10
      let inW := 4 * (m N x + 1).size + winW N x + hdrW N x + bookW N x + archLen + 20
      let scanP := rowsLen N x * AcceptedFieldArchiveCm.lapFee (rowsLen N x) +
        BitYProbeCount.access (m N x) + CompactProbeSlotGuardCm.fee (m N x) + 38 * (m N x).size + 700
      let vis := scanP + 2 * BitYProbeCount.access (m N x) + 15 * (m N x).size + 320 +
        (W N x + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp
      let billCap := TreeIO.cubic NarrowIndexedArchivePlanCm.program (40 * inW + 40 * frameW + vis + 40)
      let idxWinW := 4 * (m N x).size + winW N x + 3
      let prepCap := 5 * bookW N x + 9 + 1 + (5 * hdrW N x + 9) + 1 + (2 * idxWinW + 4) + 1 + 1 + 1 + billCap
      let perWork := 3 * archLen + 4 + 1 + decFee + 1 + (prepCap + 2)
      let loadCap := 2 * (4 * (m N x).size + 1) + 2 * winW N x + 4 + 1 +
        TreeIO.cubic (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
          (80 * (winW N x + 4 * (m N x).size + 2) + 120) + 1 +
        (4 * idxWinW + 7)
      loadCap + 1 + perWork + 1 + (frameW + 4) + 1 + 4 + 1 + 1 + 2) := by
    have h3η : η ≤ 3 * η := by linarith
    have h03η : (0 : ℝ) ≤ 3 * η := by linarith
    exact (((((((hLoad0.widen h03η).add ((c 3).left (hArchLen.widen h3η))).add (hDecFee.widen h3η)).add
      ((c 5).left (hBook.widen h3η))).add (((c 5).left hHdr).widen h03η)).add
      ((((c 2).left hIdxWin).add hFrameW).widen h03η)).add hBill).add ((c 60).widen h03η) |>.mono
      (Eventually.of_forall fun N x => by dsimp only; omega)
  have hM1 : Rate η (fun N x => m N x + 1) := hm.add ((c 1).widen hη)
  have hProd : Rate (4 * η) (fun N x =>
      (m N x + 1) * _ ) := (hM1.mul hStep).widen (by linarith)
  have hTail : Rate (4 * η) (fun N x =>
      (m N x + 1) * (Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (n N x) (m N x) (B N x) (U N x) (W N x) + 1) + 3) :=
    ((hM1.right (hFrameW.add (c 1))).add ((c 3).widen hη)).widen (by linarith)
  exact (hProd.add hTail).mono (Eventually.of_forall fun N x => by
    unfold Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap; dsimp only; omega)

/-- Closed-form `Rate b` upper bound on `NarrowHistoryDenseSearchCm.dispatchPrice` for a single
Odd-Narrow band (replacing `HistoryOpenedBandCm.dispatchFee` + `NarrowBandWindowRequestMountCm.price`). -/
def bandPrepWorkCap (ctxW mainLen mainFrameW pastLen frontLen pubFrameW M wTarget pairsLen tasksCap winW MReq : ℕ) : ℕ :=
  let mainStreamL := mainLen * (mainFrameW + 1)
  let pastStreamL := pastLen * (pubFrameW + 1)
  let frontStreamL := frontLen * (pubFrameW + 1)
  let liveFee := 4 * (frontStreamL + pastStreamL + mainStreamL) + 3 * ctxW + 40
  let numberedFee :=
    HistoryDemandSurveyCm.mainPrice M mainLen +
    HistoryDemandSurveyCm.publicPrice M (pastLen + frontLen) +
    4 * (8 * M + 4 * mainLen.size + 4 * wTarget.size + ctxW + 20) +
    2 * (mainLen * (4 * mainLen.size + 2 * M + 20) + 10) + 20
  let totalRows := mainLen + pastLen + frontLen
  let hdrSz := 4 * totalRows.size + 4 * M.size + ctxW + 20
  let emitStreamL := pairsLen * (2 * wTarget + 10) + totalRows * (2 * wTarget + 10) + 10
  let emitFee :=
    Survey.Before.cost false hdrSz +
    Walk.price BitTape.Packing.Emit.fast.code (BitTape.Packing.Emit.fast.fee (BitTape.Packing.Emit.cap wTarget)) totalRows +
    4 * emitStreamL + 4 * hdrSz + 30
  let targetMountFee :=
    3 * emitStreamL + CascadeTerminalWireCm.widthPrice wTarget +
    BitTape.Packing.Demand.Dictionary.cost wTarget pairsLen +
    TerminalKeyFramesCm.price wTarget tasksCap +
    BandTargetWindowFramesCm.fee ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩ wTarget [] +
    tasksCap * (80 * (winW + wTarget + 10) ^ 3 + 200) + 100
  let reqMountFee :=
    3 * (tasksCap * (winW + 1)) + 15 * wTarget.size +
    NarrowBandWindowRequestsCm.price MReq tasksCap +
    4 * (tasksCap * (2 * wTarget + 3)) + 50
  liveFee + numberedFee + emitFee + targetMountFee + reqMountFee + 100

theorem bandPrepWorkCap_rate {X : ℕ → Type} {b : ℝ}
    {ctxW mainLen mainFrameW pastLen frontLen pubFrameW M wTarget pairsLen tasksCap winW MReq : Cost X}
    (hb : 0 ≤ b)
    (hCtx : Rate 0 ctxW) (hMainL : Rate b mainLen) (hMainW : Rate 0 mainFrameW)
    (hPastL : Rate b pastLen) (hFrontL : Rate b frontLen) (hPubW : Rate 0 pubFrameW)
    (hM : Rate 0 M) (hWT : Rate 0 wTarget) (hPairs : Rate b pairsLen)
    (hTasks : Rate b tasksCap) (hWinW : Rate 0 winW) (hMReq : Rate 0 MReq) :
    Rate b (fun N x =>
      bandPrepWorkCap (ctxW N x) (mainLen N x) (mainFrameW N x) (pastLen N x) (frontLen N x)
        (pubFrameW N x) (M N x) (wTarget N x) (pairsLen N x) (tasksCap N x) (winW N x) (MReq N x)) := by
  let c := Rate.c (X := X)
  have hMainS : Rate b (fun N x => mainLen N x * (mainFrameW N x + 1)) := hMainL.right (hMainW.add (c 1))
  have hPastS : Rate b (fun N x => pastLen N x * (pubFrameW N x + 1)) := hPastL.right (hPubW.add (c 1))
  have hFrontS : Rate b (fun N x => frontLen N x * (pubFrameW N x + 1)) := hFrontL.right (hPubW.add (c 1))
  have hLive : Rate b (fun N x =>
      4 * (frontLen N x * (pubFrameW N x + 1) + pastLen N x * (pubFrameW N x + 1) + mainLen N x * (mainFrameW N x + 1)) +
        3 * ctxW N x + 40) :=
    (((c 4).left ((hFrontS.add hPastS).add hMainS)).add (((c 3).left hCtx).widen hb)).add ((c 40).widen hb)
  have hTotalRows : Rate b (fun N x => mainLen N x + pastLen N x + frontLen N x) := (hMainL.add hPastL).add hFrontL
  have hCapM : Rate 0 (fun N x => Survey.cap (M N x)) := by
    unfold Survey.cap; exact ((c 30).left hM).add (c 30)
  have hMainP : Rate b (fun N x => HistoryDemandSurveyCm.mainPrice (M N x) (mainLen N x)) := by
    unfold HistoryDemandSurveyCm.mainPrice
    have hF0 : Rate 0 (fun N x => (Survey.solver mainCode).fee (Survey.cap (M N x))) :=
      (Survey.solver mainCode).fee_rate hCapM
    exact Walk.price_rate _ hF0 hMainL
  have hPubP : Rate b (fun N x => HistoryDemandSurveyCm.publicPrice (M N x) (pastLen N x + frontLen N x)) := by
    unfold HistoryDemandSurveyCm.publicPrice
    have hF0 : Rate 0 (fun N x => (Survey.solver CorrectedPublicLowerDemandCm.program).fee (Survey.cap (M N x))) :=
      (Survey.solver CorrectedPublicLowerDemandCm.program).fee_rate hCapM
    exact Walk.price_rate _ hF0 (hPastL.add hFrontL)
  have hNum : Rate b (fun N x =>
      HistoryDemandSurveyCm.mainPrice (M N x) (mainLen N x) +
      HistoryDemandSurveyCm.publicPrice (M N x) (pastLen N x + frontLen N x) +
      4 * (8 * M N x + 4 * (mainLen N x).size + 4 * (wTarget N x).size + ctxW N x + 20) +
      2 * (mainLen N x * (4 * (mainLen N x).size + 2 * M N x + 20) + 10) + 20) := by
    have hA0 : Rate 0 (fun N x => 4 * (8 * M N x + 4 * (mainLen N x).size + 4 * (wTarget N x).size + ctxW N x + 20)) :=
      (c 4).left ((((((c 8).left hM).add ((c 4).left hMainL.size)).add ((c 4).left hWT.size)).add hCtx).add (c 20))
    have hB0 : Rate b (fun N x => 2 * (mainLen N x * (4 * (mainLen N x).size + 2 * M N x + 20) + 10)) :=
      (c 2).left ((hMainL.right ((((c 4).left hMainL.size).add ((c 2).left hM)).add (c 20))).add ((c 10).widen hb))
    exact (((hMainP.add hPubP).add (hA0.widen hb)).add hB0).add ((c 20).widen hb)
  have hHdrSz : Rate 0 (fun N x => 4 * (mainLen N x + pastLen N x + frontLen N x).size + 4 * (M N x).size + ctxW N x + 20) :=
    ((((c 4).left hTotalRows.size).add ((c 4).left hM.size)).add hCtx).add (c 20)
  have hEmitS : Rate b (fun N x =>
      pairsLen N x * (2 * wTarget N x + 10) + (mainLen N x + pastLen N x + frontLen N x) * (2 * wTarget N x + 10) + 10) :=
    ((hPairs.right (((c 2).left hWT).add (c 10))).add
      (hTotalRows.right (((c 2).left hWT).add (c 10)))).add ((c 10).widen hb)
  have hEmit : Rate b (fun N x =>
      Survey.Before.cost false (4 * (mainLen N x + pastLen N x + frontLen N x).size + 4 * (M N x).size + ctxW N x + 20) +
      Walk.price BitTape.Packing.Emit.fast.code
        (BitTape.Packing.Emit.fast.fee (BitTape.Packing.Emit.cap (wTarget N x)))
        (mainLen N x + pastLen N x + frontLen N x) +
      4 * (pairsLen N x * (2 * wTarget N x + 10) +
        (mainLen N x + pastLen N x + frontLen N x) * (2 * wTarget N x + 10) + 10) +
      4 * (4 * (mainLen N x + pastLen N x + frontLen N x).size + 4 * (M N x).size + ctxW N x + 20) + 30) := by
    have hBef : Rate 0 (fun N x => Survey.Before.cost false
        (4 * (mainLen N x + pastLen N x + frontLen N x).size + 4 * (M N x).size + ctxW N x + 20)) :=
      Survey.Before.rate false hHdrSz
    have hCap : Rate 0 (fun N x => BitTape.Packing.Emit.cap (wTarget N x)) := by
      unfold BitTape.Packing.Emit.cap; exact ((c 100).left (hWT.add (c 1))).pow 2 |>.mono
        (Eventually.of_forall fun _ _ => by ring_nf; omega)
    have hWk := Walk.price_rate BitTape.Packing.Emit.fast.code (BitTape.Packing.Emit.fast.fee_rate hCap) hTotalRows
    exact ((((hBef.widen hb).add hWk).add ((c 4).left hEmitS)).add (((c 4).left hHdrSz).widen hb)).add ((c 30).widen hb)
  have hTarg : Rate b (fun N x =>
      3 * (pairsLen N x * (2 * wTarget N x + 10) +
          (mainLen N x + pastLen N x + frontLen N x) * (2 * wTarget N x + 10) + 10) +
        CascadeTerminalWireCm.widthPrice (wTarget N x) +
        BitTape.Packing.Demand.Dictionary.cost (wTarget N x) (pairsLen N x) +
        TerminalKeyFramesCm.price (wTarget N x) (tasksCap N x) +
        BandTargetWindowFramesCm.fee ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩ (wTarget N x) [] +
        tasksCap N x * (80 * (winW N x + wTarget N x + 10) ^ 3 + 200) + 100) := by
    have hWP : Rate 0 (fun N x => CascadeTerminalWireCm.widthPrice (wTarget N x)) := by
      unfold CascadeTerminalWireCm.widthPrice
      exact BitTape.Packing.Once.price_rate _ (zerosFast.fee_rate (((c 5).left hWT).add (c 1)))
    have hDict : Rate b (fun N x => BitTape.Packing.Demand.Dictionary.cost (wTarget N x) (pairsLen N x)) :=
      BitTape.Packing.Demand.Dictionary.rate hWT hPairs
    have hTerm : Rate b (fun N x => TerminalKeyFramesCm.price (wTarget N x) (tasksCap N x)) := by
      unfold TerminalKeyFramesCm.price
      exact ((hTasks.right (((c 12).left hWT).add (c 24))).add ((c 1).widen hb)).add
        ((hTasks.right (((c 5).left hWT).add (c 7))).add ((c 1).widen hb))
    have hFee0 : Rate 0 (fun N x => BandTargetWindowFramesCm.fee ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩ (wTarget N x) []) := by
      unfold BandTargetWindowFramesCm.fee
      exact ((c 20).left hWT).add (c 200) |>.mono (Eventually.of_forall fun _ _ => by
        simp [BandTargetWindowFramesCm.windows, BandTargetWindowFramesCm.stageFee, batch])
    have hCubT : Rate b (fun N x => tasksCap N x * (80 * (winW N x + wTarget N x + 10) ^ 3 + 200)) :=
      hTasks.right (((c 80).left (((hWinW.add hWT).add (c 10)).pow 3)).add (c 200))
    exact (((((((c 3).left hEmitS).add (hWP.widen hb)).add hDict).add hTerm).add (hFee0.widen hb)).add hCubT).add
      ((c 100).widen hb)
  have hReqM : Rate b (fun N x =>
      3 * (tasksCap N x * (winW N x + 1)) + 15 * (wTarget N x).size +
        NarrowBandWindowRequestsCm.price (MReq N x) (tasksCap N x) +
        4 * (tasksCap N x * (2 * wTarget N x + 3)) + 50) := by
    have hReqP : Rate b (fun N x => NarrowBandWindowRequestsCm.price (MReq N x) (tasksCap N x)) := by
      unfold NarrowBandWindowRequestsCm.price
      exact Walk.price_rate emitter.code (emitter.fee_rate hMReq) hTasks
    exact (((((c 3).left (hTasks.right (hWinW.add (c 1)))).add (((c 15).left hWT.size).widen hb)).add hReqP).add
      ((c 4).left (hTasks.right (((c 2).left hWT).add (c 3))))).add ((c 50).widen hb)
  unfold bandPrepWorkCap
  exact ((((hLive.add hNum).add hEmit).add hTarg).add hReqM).add ((c 100).widen hb)

/-- Concrete `SingleBandWorkParams` constructed from deterministic `(column, bandJob)` +
Stage-1/2 caps (zero dependence on random coins!). -/
@[expose] def concreteBandWorkParams {N : ℕ} (column : Parameters)
    (bandJob : Job) (mCap rowsLenCap UCap hdrWCap bookWCap ordRowWCap ordMCap
      tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap : ℕ) :
    Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams :=
  let blk := NarrowBandContextWireCm.bulk bandJob.band
  let Wcap := (max (bandJob.band.width + bandJob.upper.size) blk.width) +
    N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4
  let Lcap := Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) mCap N.size UCap Wcap
  let rawSrcCap := NarrowCarrierRankWalkCm.rawBudget bandJob.band.sourceSpan (max 1 bandJob.lower)
  let CsrcCap := (NarrowGroupedStripTranscriptCm.scheduledCap N .source).size + rawSrcCap.size
  let CevCap := NarrowOrderedPlanInstallCm.counters N blk .evenBulk
  let rawEvCap := NarrowOrderedPlanInstallCm.raw blk .evenBulk
  let CodCap := NarrowOrderedPlanInstallCm.counters N blk .oddBulk
  let rawOdCap := NarrowOrderedPlanInstallCm.raw blk .oddBulk
  let winWCap := 4 * (bandJob.band.width + bandJob.upper.size) + 60
  let bulkWinWCap := 4 * blk.width + 60
  let frameW := Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (nGrp N) mCap N.size UCap Wcap
  let rowFee := Wave3GConcreteGoldenMasterCloseCm.shiftedRowFeeCap frameW
  let srcWalk := Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap (nGrp N) mCap N.size UCap Wcap
    winWCap hdrWCap bookWCap rowsLenCap
  let blkWalk := Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap (nGrp N) mCap N.size UCap Wcap
    bulkWinWCap hdrWCap bookWCap rowsLenCap
  let fieldsCap := auxGroups N * auxCount column N
  let groupsCap := auxGroups N
  { N := N
    lo := bandJob.band.lower
    hi := bandJob.band.upper
    headerW := hdrWCap
    bandW := width bandJob.band.tree
    winW := winWCap
    bulkWinW := bulkWinWCap
    bookW := bookWCap
    Lsrc := Lcap
    Csrc := CsrcCap
    rawSrc := rawSrcCap
    maxSrcFields := fieldsCap
    srcGroupsCap := groupsCap
    srcJsLenCap := mCap + 1
    srcJsRowFeeCap := rowFee
    srcJsFrameCap := frameW
    srcWalkPriceCap := srcWalk
    Lev := Lcap
    Cev := CevCap
    rawEv := rawEvCap
    maxEvFields := fieldsCap
    evGroupsCap := groupsCap
    evJsLenCap := mCap + 1
    evJsRowFeeCap := rowFee
    evJsFrameCap := frameW
    evWalkPriceCap := blkWalk
    Lod := Lcap
    Cod := CodCap
    rawOd := rawOdCap
    maxOdFields := fieldsCap
    odGroupsCap := groupsCap
    odJsLenCap := mCap + 1
    odJsRowFeeCap := rowFee
    odJsFrameCap := frameW
    odWalkPriceCap := blkWalk
    ordRowsLen := rowsLenCap
    ordCount := mCap + 1
    ordRowW := ordRowWCap
    ordM := ordMCap
    tasksCap := tasksCap
    prepWorkCap := prepWorkCap
    wTargetCap := wTargetCap
    itemsPerSlotCap := Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N Lcap + 1
    frameWCap := frameWCap
    surveyOneFeeCap := surveyOneFeeCap }

/-- Width bound for any `BandTargetWindowFramesCm.atKey band p` with `p ≤ band.upper`:
`width (atKey band p).tree ≤ 4 * (band.width + hi.size) + 60` (and same for `bulk band`). -/
theorem window_tree_width_le (w : CompactSourceTemplateCm.Window) :
    width w.tree ≤ 4 * w.width + 60 := by
  unfold CompactSourceTemplateCm.Window.tree CompactSourceTemplateCm.Window.width
  simp only [TreeIO.pair_width]
  have h1 := BitTape.Genus.width_num w.prime
  have h2 := BitTape.Genus.width_num w.height
  have h3 := BitTape.Genus.width_num w.sourceSpan
  have h4 := BitTape.Genus.width_num w.bulkSpan
  have h5 := BitTape.Genus.width_num w.rational
  have h6 := BitTape.Genus.width_num w.lower
  have h7 := BitTape.Genus.width_num w.upper
  have h8 := BitTape.Genus.width_num w.base
  have h9 : width (T.bit w.fast) ≤ 3 := by cases w.fast <;> decide
  omega

/-- Monotonicity of `shiftedWalkPriceCap` in `winW` (so `atKey` window width bounds `srcWalkPriceCap`). -/
theorem shiftedWalkPriceCap_mono_winW {n m B U W w₁ w₂ hdrW bookW rowsLen : ℕ} (hw : w₁ ≤ w₂) :
    Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap n m B U W w₁ hdrW bookW rowsLen ≤
    Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap n m B U W w₂ hdrW bookW rowsLen := by
  unfold Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap
  dsimp only
  have h1 := Wave3GConcreteGoldenSingleBandWorkBaseCm.treeIO_cubic_mono
    NarrowIndexedArchivePlanCm.program (show
      40 * (4 * (m + 1).size + w₁ + hdrW + bookW + (rowsLen * (U + 3) + 1) + 20) +
        40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W +
        (rowsLen * AcceptedFieldArchiveCm.lapFee rowsLen + BitYProbeCount.access m +
          CompactProbeSlotGuardCm.fee m + 38 * m.size + 700 +
          2 * BitYProbeCount.access m + 15 * m.size + 320 +
          (W + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40 ≤
      40 * (4 * (m + 1).size + w₂ + hdrW + bookW + (rowsLen * (U + 3) + 1) + 20) +
        40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W +
        (rowsLen * AcceptedFieldArchiveCm.lapFee rowsLen + BitYProbeCount.access m +
          CompactProbeSlotGuardCm.fee m + 38 * m.size + 700 +
          2 * BitYProbeCount.access m + 15 * m.size + 320 +
          (W + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40 by omega)
  have h2 := Wave3GConcreteGoldenSingleBandWorkBaseCm.treeIO_cubic_mono
    (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
    (show 80 * (w₁ + 4 * m.size + 2) + 120 ≤ 80 * (w₂ + 4 * m.size + 2) + 120 by omega)
  have hStep :
      (2 * (4 * m.size + 1) + 2 * w₁ + 4 + 1 +
        TreeIO.cubic (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
          (80 * (w₁ + 4 * m.size + 2) + 120) + 1 + (4 * (4 * m.size + w₁ + 3) + 7)) + 1 +
      (3 * (rowsLen * (U + 3) + 1) + 4 + 1 + (2 * (rowsLen * (U + 3) + 1) + rowsLen + 10) + 1 +
        (5 * bookW + 9 + 1 + (5 * hdrW + 9) + 1 + (2 * (4 * m.size + w₁ + 3) + 4) + 1 + 1 + 1 +
          TreeIO.cubic NarrowIndexedArchivePlanCm.program
            (40 * (4 * (m + 1).size + w₁ + hdrW + bookW + (rowsLen * (U + 3) + 1) + 20) +
              40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W +
              (rowsLen * AcceptedFieldArchiveCm.lapFee rowsLen + BitYProbeCount.access m +
                CompactProbeSlotGuardCm.fee m + 38 * m.size + 700 +
                2 * BitYProbeCount.access m + 15 * m.size + 320 +
                (W + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40) + 2)) + 1 +
      (Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W + 4) + 1 + 4 + 1 + 1 + 2 ≤
      (2 * (4 * m.size + 1) + 2 * w₂ + 4 + 1 +
        TreeIO.cubic (T.pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil)
          (80 * (w₂ + 4 * m.size + 2) + 120) + 1 + (4 * (4 * m.size + w₂ + 3) + 7)) + 1 +
      (3 * (rowsLen * (U + 3) + 1) + 4 + 1 + (2 * (rowsLen * (U + 3) + 1) + rowsLen + 10) + 1 +
        (5 * bookW + 9 + 1 + (5 * hdrW + 9) + 1 + (2 * (4 * m.size + w₂ + 3) + 4) + 1 + 1 + 1 +
          TreeIO.cubic NarrowIndexedArchivePlanCm.program
            (40 * (4 * (m + 1).size + w₂ + hdrW + bookW + (rowsLen * (U + 3) + 1) + 20) +
              40 * Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W +
              (rowsLen * AcceptedFieldArchiveCm.lapFee rowsLen + BitYProbeCount.access m +
                CompactProbeSlotGuardCm.fee m + 38 * m.size + 700 +
                2 * BitYProbeCount.access m + 15 * m.size + 320 +
                (W + 2) ^ Wave3GConcreteGoldenMasterCloseCm.compactTemplateOutputExp) + 40) + 2)) + 1 +
      (Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap n m B U W + 4) + 1 + 4 + 1 + 1 + 2 := by
    omega
  have hMul := Nat.mul_le_mul_left (m + 1) hStep
  omega

/-- Automatic discharge of `SingleBandParamsFit` (with Bug #25 `List.Forall₂` `hSrcPerWin`)
directly from `CanonicalBandBundlePred`! -/
theorem concreteBandParamsFit_of_pred {N m : ℕ} [NeZero N] (column : Parameters)
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    {PGrp : FieldSlot m → Proposal N (nGrp N)}
    {bookGrp : LateUniformProbeFamily.Tuple PGrp}
    {bandJob : Job} {mainAll : List (Record N)}
    {past front : List CorrectedPrivateSurveyCm.Public}
    (firstLo firstHi : ℕ)
    {b : Wave3GConcreteGoldenNarrowPlanBridgeCm.ShiftedBandPlanBundle PGrp bookGrp
      (Wave3GConcreteGoldenMasterCloseCm.canonicalLiteralGrpStore gs PGrp bookGrp) bandJob mainAll past front}
    (hPred : Wave3GConcreteGoldenMasterCloseCm.CanonicalBandBundlePred column gs PGrp bookGrp bandJob mainAll past front b)
    (hKeysLe : ∀ p ∈ BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front),
      p ≤ bandJob.upper)
    (ordRowWCap ordMCap tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap : ℕ)
    (hOrdRowW : ∀ r ∈ b.rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ ordRowWCap)
    (hOrdFit : NarrowOrdinalPlanMountCm.fits ordMCap (AcceptedFieldArchiveCm.accepted b.outsGrp).length b.rowsGrp)
    (hTasksLe : (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)).length ≤ tasksCap)
    (hWTarget : AnchorBandBody.codeWidth (HistoryOpenedBandCm.requests bandJob mainAll past front) ≤ wTargetCap)
    (hPrepWork :
      let req := HistoryOpenedBandCm.requests bandJob mainAll past front
      let ps := BandDemandTargetMountCm.keys req
      let M := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi mainAll past front
      let MReq := Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req
      NarrowHistoryDenseSearchCm.dispatchPrice
        (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M mainAll past front)
        (AnchorBandBody.codeWidth req) MReq (BandTargetWindowFramesCm.windows bandJob.band ps) ≤ prepWorkCap) :
    let outsGrp := (gs.flatMap (Wave3GConcreteOpeningWiringCm.groupOutcomes N (nGrp N))).reverse
    let rowsGrp := outsGrp.map Wave3GConcreteGoldenStage1LiteralCm.literalOutcomeTree
    let Ucap := rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
    let hdrW := width (CompactSourceArchivePlanCm.savedHeader N (nGrp N) 0 0
      (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N)))
    let bookW := width (Wave3GCompactProbeMount.encoded PGrp (some bookGrp))
    Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstLo firstHi b
      (concreteBandWorkParams (N := N) column bandJob m rowsGrp.length Ucap hdrW bookW
        ordRowWCap ordMCap tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap) := by
  intro outsGrp rowsGrp Ucap hdrW bookW
  obtain ⟨hbOuts, hbRows, hbMF1, hbMF2, hbMF3, hbL1, hbL2, hbL3, hbRawS, hbCS, hbCE, hbRE, hbCO, hbRO,
    hbSLen, hbSMem, hbEG, hbEF, hbOG, hbOF, hbSrcC, hbEvC, hbOdC, hbEvW, hbOdW⟩ := hPred
  have hWinLe : ∀ w ∈ BandTargetWindowFramesCm.windows bandJob.band
      (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)),
      width w.tree ≤ 4 * (bandJob.band.width + bandJob.upper.size) + 60 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have hpLe := Nat.size_le_size (hKeysLe p hp)
    have h1 := window_tree_width_le (BandTargetWindowFramesCm.atKey bandJob.band p)
    have hW : (BandTargetWindowFramesCm.atKey bandJob.band p).width ≤ bandJob.band.width + bandJob.upper.size := by
      unfold BandTargetWindowFramesCm.atKey CompactSourceTemplateCm.Window.width; dsimp only; omega
    omega
  have hBlkWinLe : width (NarrowBandContextWireCm.bulk bandJob.band).tree ≤
      4 * (NarrowBandContextWireCm.bulk bandJob.band).width + 60 :=
    window_tree_width_le (NarrowBandContextWireCm.bulk bandJob.band)
  have hSrcForall₂ :
      List.Forall₂ (fun w ps =>
        ∃ pl : Wave3GConcreteGoldenNarrowPlanBridgeCm.ShiftedWindowPlan N m
            (AcceptedFieldArchiveCm.accepted b.outsGrp)
            (Wave3GConcreteGoldenMasterCloseCm.canonicalLiteralGrpStore gs PGrp bookGrp)
            w .source b.Lsrc b.Csrc b.rawSrc,
          pl.ps = ps ∧
          (NarrowAddressRunsCm.joined (pl.ps.map NarrowOrderedGroupReaderCm.Plan.group)).length ≤ b.maxSrcFields ∧
          pl.ps.length ≤ auxGroups N ∧
          pl.js.length ≤ m + 1 ∧
          (∀ j ∈ pl.js, NarrowFieldPacketRequestsCm.rowFee j ≤
            Wave3GConcreteGoldenMasterCloseCm.shiftedRowFeeCap
              (Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (nGrp N) m N.size Ucap
                ((max (bandJob.band.width + bandJob.upper.size) (NarrowBandContextWireCm.bulk bandJob.band).width) +
                  N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4))) ∧
          (∀ j ∈ pl.js,
            width j.packet ≤ Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (nGrp N) m N.size Ucap
              ((max (bandJob.band.width + bandJob.upper.size) (NarrowBandContextWireCm.bulk bandJob.band).width) +
                N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4) ∧
            ∀ k', width (j.request k') ≤ Wave3GConcreteGoldenMasterCloseCm.shiftedFrameWCap (nGrp N) m N.size Ucap
              ((max (bandJob.band.width + bandJob.upper.size) (NarrowBandContextWireCm.bulk bandJob.band).width) +
                N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4)) ∧
          NarrowFieldPlanWalkCm.price w pl.rs ≤
            Wave3GConcreteGoldenMasterCloseCm.shiftedWalkPriceCap (nGrp N) m N.size Ucap
              ((max (bandJob.band.width + bandJob.upper.size) (NarrowBandContextWireCm.bulk bandJob.band).width) +
                N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4)
              (4 * (bandJob.band.width + bandJob.upper.size) + 60) hdrW bookW rowsGrp.length ∧
          width w.tree ≤ 4 * (bandJob.band.width + bandJob.upper.size) + 60)
        (BandTargetWindowFramesCm.windows bandJob.band
          (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)))
        b.srcPlans := by
    refine List.forall₂_iff_get.mpr ⟨hbSLen.symm, fun idx h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    obtain ⟨pl, hPlPs, _, hPlW⟩ := hbSrcC idx h1 h2
    have hMemPs := hbSMem (b.srcPlans[idx]'h2) (List.getElem_mem h2)
    have hWinW := hWinLe _ (List.getElem_mem h1)
    refine ⟨pl, hPlPs, ?_, ?_, hPlW.jsLen, hPlW.jsRowFee, hPlW.jsFrame,
      hPlW.walkPrice.trans (shiftedWalkPriceCap_mono_winW hWinW), hWinW⟩
    · rw [hPlPs, hbMF1]; exact hMemPs.2
    · rw [hPlPs]; exact hMemPs.1
  have hArchRoomEq :
      (concreteBandWorkParams (N := N) column bandJob m rowsGrp.length Ucap hdrW bookW
        ordRowWCap ordMCap tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap).archiveRoom =
      Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N
        (Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) m N.size Ucap
          ((max (bandJob.band.width + bandJob.upper.size) (NarrowBandContextWireCm.bulk bandJob.band).width) +
            N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4)) := by
    unfold Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom concreteBandWorkParams
    simp only [max_self]
  have hHdrLe : width (CompactSourceArchivePlanCm.savedHeader N (nGrp N) b.QGrp b.rGrp b.seedGrp) ≤ hdrW := by
    have hH := b.hHeader
    have hS : Wave3GConcreteGoldenMasterCloseCm.canonicalLiteralGrpStore gs PGrp bookGrp
        CompactSourcePlanCm.headerPort =
        tape (CompactSourceArchivePlanCm.savedHeader N (nGrp N) 0 0
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))) := by
      simp [Wave3GConcreteGoldenMasterCloseCm.canonicalLiteralGrpStore,
        show CompactSourcePlanCm.headerPort ≠ CompactSourcePlanCm.archivePort by nofun]
    have hEq := congrArg List.length (hH.symm.trans hS)
    simp only [TreeIO.tape_len] at hEq
    exact hEq.le
  refine {
    hN := rfl
    hLo := rfl
    hHi := rfl
    hLsrc := hbL1.symm
    hCsrc := hbCS.symm
    hRawSrc := hbRawS.symm
    hMaxSrc := hbMF1.symm
    hLev := hbL2.symm
    hCev := hbCE.symm
    hRawEv := hbRE.symm
    hMaxEv := hbMF2.symm
    hLod := hbL3.symm
    hCod := hbCO.symm
    hRawOd := hbRO.symm
    hMaxOd := hbMF3.symm
    hOrdRowsLen := congrArg List.length hbRows.symm
    hOrdCount := b.hAccLen.symm
    hHeaderW := hHdrLe
    hBandW := le_rfl
    hBulkWinW := hBlkWinLe
    hBookW := le_rfl
    hOrdRowW := hOrdRowW
    hOrdFit := hOrdFit
    hTasksLe := hTasksLe
    hWinW := hWinLe
    hWTarget := hWTarget
    hPrepWork := hPrepWork
    hSrcPerWin := hSrcForall₂
    hEvGroups := hbEG
    hEvJsLen := hbEvW.jsLen
    hEvJsRowFee := hbEvW.jsRowFee
    hEvJsFrame := hbEvW.jsFrame
    hEvWalkPrice := hbEvW.walkPrice.trans (shiftedWalkPriceCap_mono_winW hBlkWinLe)
    hOdGroups := hbOG
    hOdJsLen := hbOdW.jsLen
    hOdJsRowFee := hbOdW.jsRowFee
    hOdJsFrame := hbOdW.jsFrame
    hOdWalkPrice := hbOdW.walkPrice.trans (shiftedWalkPriceCap_mono_winW hBlkWinLe)
    hItemsPerSlot := by rw [hArchRoomEq]; exact le_rfl
  }

/-! ### Section W6. Band-Potential Peeling Bounds (`Rate 0` for `concretePeelLimit`, `outEntries`, `atomExpCap`, `ratExpCap`) -/

/-- Potential weight for single-band peeling at lower cutoff `lo`: rational primes `> lo` carry
weight `maxLen`, while all other keys (primes `≤ lo`, `.sign`, `.denominator`, and atoms) carry
weight `1`. -/
@[expose] def peelBandWeight {Atom : Type} (lo maxLen : ℕ)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom)) : ℕ :=
  (es.map fun e =>
    match e.1 with
    | .inl (.prime p) => if lo < p then maxLen else 1
    | _ => 1).sum

/-- Exponent potential for single-band peeling at lower cutoff `lo`: rational primes `> lo`
carry `e.2.natAbs * maxExp`, while all other keys carry `e.2.natAbs`. -/
@[expose] def peelExpWeight {Atom : Type} (lo maxExp : ℕ)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom)) : ℕ :=
  es.foldr (fun e acc =>
    max (match e.1 with
      | .inl (.prime p) => if lo < p then e.2.natAbs * maxExp else e.2.natAbs
      | _ => e.2.natAbs) acc) 0

theorem length_le_peelBandWeight {Atom : Type} (lo maxLen : ℕ) (hPos : 1 ≤ maxLen)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom)) :
    es.length ≤ peelBandWeight lo maxLen es := by
  induction es with
  | nil => simp [peelBandWeight]
  | cons e tl ih =>
    simp only [List.length_cons, peelBandWeight, List.map_cons, List.sum_cons] at ih ⊢
    rcases e with ⟨(k | a), exp⟩
    · cases k with
      | sign => dsimp only; omega
      | denominator _ => dsimp only; omega
      | prime p => dsimp only; split_ifs <;> omega
    · dsimp only; omega

theorem peelBandWeight_le_mul {Atom : Type} (lo maxLen : ℕ) (hPos : 1 ≤ maxLen)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom)) :
    peelBandWeight lo maxLen es ≤ maxLen * es.length := by
  induction es with
  | nil => simp [peelBandWeight]
  | cons e tl ih =>
    simp only [List.length_cons, peelBandWeight, List.map_cons, List.sum_cons, Nat.mul_succ] at ih ⊢
    rcases e with ⟨(k | a), exp⟩
    · cases k with
      | sign => dsimp only; omega
      | denominator _ => dsimp only; omega
      | prime p => dsimp only; split_ifs <;> omega
    · dsimp only; omega

theorem natAbs_le_peelExpWeight {Atom : Type} (lo maxExp : ℕ) (hPos : 1 ≤ maxExp)
    {es : List (SignedPeelingSubstitutionCm.Entry Atom)} {e : SignedPeelingSubstitutionCm.Entry Atom}
    (he : e ∈ es) :
    e.2.natAbs ≤ peelExpWeight lo maxExp es := by
  induction es with
  | nil => cases he
  | cons hd tl ih =>
    rcases List.mem_cons.mp he with rfl | htl
    · unfold peelExpWeight; simp only [List.foldr_cons]
      refine le_trans ?_ (le_max_left _ _)
      rcases e with ⟨(k | a), exp⟩
      · cases k with
        | sign => exact le_rfl
        | denominator _ => exact le_rfl
        | prime p =>
          dsimp only
          split_ifs
          · exact Nat.le_mul_of_pos_right _ hPos
          · exact le_rfl
      · exact le_rfl
    · exact (ih htl).trans (le_max_right _ _)

theorem peelExpWeight_le_mul {Atom : Type} (lo maxExp M : ℕ) (hPos : 1 ≤ maxExp)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom))
    (hAll : ∀ e ∈ es, e.2.natAbs ≤ M) :
    peelExpWeight lo maxExp es ≤ M * maxExp := by
  induction es with
  | nil => simp [peelExpWeight]
  | cons hd tl ih =>
    unfold peelExpWeight; simp only [List.foldr_cons]
    refine max_le ?_ (ih fun e he => hAll e (List.mem_cons_of_mem _ he))
    have h1 := hAll hd List.mem_cons_self
    rcases hd with ⟨(k | a), exp⟩
    · cases k with
      | sign => exact h1.trans (Nat.le_mul_of_pos_right _ hPos)
      | denominator _ => exact h1.trans (Nat.le_mul_of_pos_right _ hPos)
      | prime p =>
        dsimp only
        split_ifs
        · exact Nat.mul_le_mul_right maxExp h1
        · exact h1.trans (Nat.le_mul_of_pos_right _ hPos)
    · exact h1.trans (Nat.le_mul_of_pos_right _ hPos)

/-- Single substitution step preserves BOTH `peelBandWeight` and `peelExpWeight` whenever the rule
replaces `.prime p` (`lo < p`) with a word of length `≤ maxLen`, exponents `≤ maxExp`, and all
rational primes `≤ lo`! -/
theorem peel_single_rule_weights_le {Atom : Type} (lo maxLen maxExp p : ℕ)
    (hp : lo < p) (word es : List (SignedPeelingSubstitutionCm.Entry Atom))
    (hLen : word.length ≤ maxLen)
    (hExp : ∀ w ∈ word, w.2.natAbs ≤ maxExp)
    (hPrimes : ∀ w ∈ word, ∀ q, w.1 = .inl (.prime q) → q ≤ lo) :
    peelBandWeight lo maxLen (SignedPeelingSubstitutionCm.substitute (.prime p) word es) ≤
      peelBandWeight lo maxLen es ∧
    peelExpWeight lo maxExp (SignedPeelingSubstitutionCm.substitute (.prime p) word es) ≤
      peelExpWeight lo maxExp es := by
  have hScaleW : ∀ (c : ℤ),
      peelBandWeight lo maxLen (SignedPeelingSubstitutionCm.scale c word) = word.length := by
    intro c
    induction word with
    | nil => simp [SignedPeelingSubstitutionCm.scale, peelBandWeight]
    | cons w tl ih =>
      have hW := hPrimes w List.mem_cons_self
      have hTl := ih (Nat.le_of_succ_le hLen) (fun x hx => hExp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hPrimes x (List.mem_cons_of_mem _ hx))
      simp only [SignedPeelingSubstitutionCm.scale, peelBandWeight, List.map_cons, List.sum_cons,
        List.length_cons] at hTl ⊢
      rcases w with ⟨(k | a), e⟩
      · cases k with
        | sign => dsimp only; omega
        | denominator _ => dsimp only; omega
        | prime q =>
          have hq : q ≤ lo := hW q rfl
          have hNot : ¬ lo < q := by omega
          dsimp only; simp only [hNot, ite_false]; omega
      · dsimp only; omega
  have hScaleE : ∀ (c : ℤ),
      peelExpWeight lo maxExp (SignedPeelingSubstitutionCm.scale c word) ≤ c.natAbs * maxExp := by
    intro c
    clear hScaleW
    induction word with
    | nil => simp [SignedPeelingSubstitutionCm.scale, peelExpWeight]
    | cons w tl ih =>
      have hW := hPrimes w List.mem_cons_self
      have hWE := hExp w List.mem_cons_self
      have hTl := ih (Nat.le_of_succ_le hLen) (fun x hx => hExp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hPrimes x (List.mem_cons_of_mem _ hx))
      simp only [SignedPeelingSubstitutionCm.scale, peelExpWeight, List.map_cons, List.foldr_cons] at hTl ⊢
      refine max_le ?_ hTl
      have hMul : (w.2 * c).natAbs ≤ c.natAbs * maxExp := by
        rw [Int.natAbs_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hWE
      rcases w with ⟨(k | a), e⟩
      · cases k with
        | sign => exact hMul
        | denominator _ => exact hMul
        | prime q =>
          have hq : q ≤ lo := hW q rfl
          have hNot : ¬ lo < q := by omega
          dsimp only; simp only [hNot, ite_false]; exact hMul
      · exact hMul
  have hAppendW : ∀ xs ys : List (SignedPeelingSubstitutionCm.Entry Atom),
      peelBandWeight lo maxLen (xs ++ ys) = peelBandWeight lo maxLen xs + peelBandWeight lo maxLen ys := by
    intro xs ys; simp [peelBandWeight, List.map_append, List.sum_append]
  have hAppendE : ∀ xs ys : List (SignedPeelingSubstitutionCm.Entry Atom),
      peelExpWeight lo maxExp (xs ++ ys) = max (peelExpWeight lo maxExp xs) (peelExpWeight lo maxExp ys) := by
    intro xs ys
    induction xs with
    | nil => simp [peelExpWeight]
    | cons a tl ih =>
      simp only [List.cons_append, peelExpWeight, List.foldr_cons] at ih ⊢
      rw [ih, max_assoc]
  induction es with
  | nil => simp [SignedPeelingSubstitutionCm.substitute, peelBandWeight, peelExpWeight]
  | cons e tl ih =>
    change peelBandWeight lo maxLen (SignedPeelingSubstitutionCm.replace (.prime p) word e ++
        SignedPeelingSubstitutionCm.substitute (.prime p) word tl) ≤ _ ∧
      peelExpWeight lo maxExp (SignedPeelingSubstitutionCm.replace (.prime p) word e ++
        SignedPeelingSubstitutionCm.substitute (.prime p) word tl) ≤ _
    rw [hAppendW, hAppendE]
    rcases e with ⟨(k | a), c⟩
    · by_cases hEq : FifthSignedSourceWord.RationalKey.prime p = k
      · subst hEq
        simp only [SignedPeelingSubstitutionCm.replace, ite_true, hScaleW]
        simp only [peelBandWeight, peelExpWeight, List.map_cons, List.sum_cons, List.foldr_cons, hp, ite_true]
        exact ⟨Nat.add_le_add hLen ih.1, max_le ((hScaleE c).trans (le_max_left _ _)) (ih.2.trans (le_max_right _ _))⟩
      · simp only [SignedPeelingSubstitutionCm.replace, hEq, ite_false]
        simp only [peelBandWeight, peelExpWeight, List.map_cons, List.sum_cons, List.foldr_cons,
          List.map_nil, List.sum_nil, List.foldr_nil, Nat.add_zero, Nat.max_zero]
        exact ⟨Nat.add_le_add_left ih.1 _, max_le (le_max_left _ _) (ih.2.trans (le_max_right _ _))⟩
    · simp only [SignedPeelingSubstitutionCm.replace, peelBandWeight, peelExpWeight,
        List.map_cons, List.sum_cons, List.foldr_cons, List.map_nil, List.sum_nil, List.foldr_nil,
        Nat.add_zero, Nat.max_zero]
      exact ⟨Nat.add_le_add_left ih.1 _, max_le (le_max_left _ _) (ih.2.trans (le_max_right _ _))⟩

/-- Entire single-band peeling list `rs` (all rules replacing primes `> lo` with words of length
`≤ maxLen`, exponents `≤ maxExp`, and rational primes `≤ lo`) preserves `peelBandWeight` and
`peelExpWeight` at EVERY intermediate prefix AND at the final peeled list! -/
theorem peel_band_list_weights_le {Atom : Type} (lo maxLen maxExp : ℕ)
    (rs : List (OrderedPhysicalPeelCm.Rule Atom))
    (hRules : ∀ r ∈ rs, (∃ p, r.1 = .prime p ∧ lo < p) ∧
      r.2.length ≤ maxLen ∧
      (∀ w ∈ r.2, w.2.natAbs ≤ maxExp) ∧
      (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ lo))
    (es : List (SignedPeelingSubstitutionCm.Entry Atom)) :
    peelBandWeight lo maxLen (SignedPeelingSubstitutionCm.peel rs es) ≤ peelBandWeight lo maxLen es ∧
    peelExpWeight lo maxExp (SignedPeelingSubstitutionCm.peel rs es) ≤ peelExpWeight lo maxExp es := by
  induction rs generalizing es with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons r tl ih =>
    obtain ⟨⟨p, hpEq, hpGt⟩, hLen, hExp, hPr⟩ := hRules r List.mem_cons_self
    have hStep := peel_single_rule_weights_le lo maxLen maxExp p hpGt r.2 es hLen hExp hPr
    have hRest := ih (fun r' hr' => hRules r' (List.mem_cons_of_mem _ hr'))
      (SignedPeelingSubstitutionCm.substitute r.1 r.2 es)
    rw [hpEq] at hRest
    change peelBandWeight lo maxLen (SignedPeelingSubstitutionCm.peel tl (SignedPeelingSubstitutionCm.substitute r.1 r.2 es)) ≤ _ ∧
      peelExpWeight lo maxExp (SignedPeelingSubstitutionCm.peel tl (SignedPeelingSubstitutionCm.substitute r.1 r.2 es)) ≤ _
    rw [hpEq]
    exact ⟨hRest.1.trans hStep.1, hRest.2.trans hStep.2⟩

/-- Multi-band prefix peeling bound: across `K` band blocks `(lo_k, rs_k)`, EVERY prefix
`pfx` of `bands.flatMap Prod.snd` (including the full list!) satisfies
`(peel pfx es).length ≤ maxLen ^ bands.length * es.length` and
`∀ e ∈ peel pfx es, e.2.natAbs ≤ maxExp ^ bands.length * initExp`! -/
theorem peel_multi_band_prefix_bound {Atom : Type} (maxLen maxExp : ℕ)
    (hLenPos : 1 ≤ maxLen) (hExpPos : 1 ≤ maxExp)
    (bands : List (ℕ × List (OrderedPhysicalPeelCm.Rule Atom)))
    (hBands : ∀ b ∈ bands, ∀ r ∈ b.2,
      (∃ p, r.1 = .prime p ∧ b.1 < p) ∧
      r.2.length ≤ maxLen ∧
      (∀ w ∈ r.2, w.2.natAbs ≤ maxExp) ∧
      (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1)) :
    ∀ (es : List (SignedPeelingSubstitutionCm.Entry Atom)) (initExp : ℕ),
      (∀ e ∈ es, e.2.natAbs ≤ initExp) →
      ∀ (k : ℕ),
        let pfx := (bands.flatMap Prod.snd).take k
        (SignedPeelingSubstitutionCm.peel pfx es).length ≤ maxLen ^ bands.length * es.length ∧
        ∀ e ∈ SignedPeelingSubstitutionCm.peel pfx es, e.2.natAbs ≤ maxExp ^ bands.length * initExp := by
  have hPeelAppend : ∀ (rs₁ rs₂ : List (OrderedPhysicalPeelCm.Rule Atom))
      (es : List (SignedPeelingSubstitutionCm.Entry Atom)),
      SignedPeelingSubstitutionCm.peel (rs₁ ++ rs₂) es =
      SignedPeelingSubstitutionCm.peel rs₂ (SignedPeelingSubstitutionCm.peel rs₁ es) := by
    intro rs₁ rs₂
    induction rs₁ with
    | nil => intro _; rfl
    | cons r tl ih => intro es; exact ih _
  induction bands with
  | nil =>
    intro es initExp hInit k
    simp only [List.flatMap_nil, List.take_nil, List.length_nil, pow_zero, Nat.one_mul]
    exact ⟨le_rfl, hInit⟩
  | cons b rest ih =>
    intro es initExp hInit k
    have hB := hBands b List.mem_cons_self
    have hRest := ih (fun b' hb' => hBands b' (List.mem_cons_of_mem _ hb'))
    simp only [List.flatMap_cons, List.length_cons, pow_succ']
    by_cases hk : k ≤ b.2.length
    · have hTake : (b.2 ++ rest.flatMap Prod.snd).take k = b.2.take k := by
        rw [List.take_append_of_le_length hk]
      rw [hTake]
      have hSub : ∀ r ∈ b.2.take k, (∃ p, r.1 = .prime p ∧ b.1 < p) ∧ r.2.length ≤ maxLen ∧
          (∀ w ∈ r.2, w.2.natAbs ≤ maxExp) ∧ (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) :=
        fun r hr => hB r (List.mem_of_mem_take hr)
      have hW := peel_band_list_weights_le b.1 maxLen maxExp (b.2.take k) hSub es
      have hL1 : (SignedPeelingSubstitutionCm.peel (b.2.take k) es).length ≤ maxLen * es.length :=
        (length_le_peelBandWeight b.1 maxLen hLenPos _).trans
          (hW.1.trans (peelBandWeight_le_mul b.1 maxLen hLenPos es))
      have hE1 : ∀ e ∈ SignedPeelingSubstitutionCm.peel (b.2.take k) es, e.2.natAbs ≤ maxExp * initExp := by
        intro e he
        have h1 := (natAbs_le_peelExpWeight b.1 maxExp hExpPos he).trans
          (hW.2.trans (peelExpWeight_le_mul b.1 maxExp initExp hExpPos es hInit))
        simpa [Nat.mul_comm] using h1
      have hPowL : 1 ≤ maxLen ^ rest.length := Nat.one_le_pow _ _ hLenPos
      have hPowE : 1 ≤ maxExp ^ rest.length := Nat.one_le_pow _ _ hExpPos
      refine ⟨hL1.trans ?_, fun e he => (hE1 e he).trans ?_⟩
      · calc maxLen * es.length = maxLen * (1 * es.length) := by simp
          _ ≤ maxLen * (maxLen ^ rest.length * es.length) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPowL)
          _ = (maxLen * maxLen ^ rest.length) * es.length := by rw [Nat.mul_assoc]
      · calc maxExp * initExp = maxExp * (1 * initExp) := by simp
          _ ≤ maxExp * (maxExp ^ rest.length * initExp) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPowE)
          _ = (maxExp * maxExp ^ rest.length) * initExp := by rw [Nat.mul_assoc]
    · have hTake : (b.2 ++ rest.flatMap Prod.snd).take k = b.2 ++ (rest.flatMap Prod.snd).take (k - b.2.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [hTake, hPeelAppend]
      have hW := peel_band_list_weights_le b.1 maxLen maxExp b.2 hB es
      have hMidL : (SignedPeelingSubstitutionCm.peel b.2 es).length ≤ maxLen * es.length :=
        (length_le_peelBandWeight b.1 maxLen hLenPos _).trans
          (hW.1.trans (peelBandWeight_le_mul b.1 maxLen hLenPos es))
      have hMidE : ∀ e ∈ SignedPeelingSubstitutionCm.peel b.2 es, e.2.natAbs ≤ maxExp * initExp := by
        intro e he
        have h1 := (natAbs_le_peelExpWeight b.1 maxExp hExpPos he).trans
          (hW.2.trans (peelExpWeight_le_mul b.1 maxExp initExp hExpPos es hInit))
        simpa [Nat.mul_comm] using h1
      have hNext := hRest (SignedPeelingSubstitutionCm.peel b.2 es) (maxExp * initExp) hMidE (k - b.2.length)
      refine ⟨hNext.1.trans ?_, fun e he => (hNext.2 e he).trans ?_⟩
      · calc maxLen ^ rest.length * (SignedPeelingSubstitutionCm.peel b.2 es).length
            ≤ maxLen ^ rest.length * (maxLen * es.length) := Nat.mul_le_mul_left _ hMidL
          _ = maxLen * maxLen ^ rest.length * es.length := by ring
      · exact le_of_eq (by ring)

/-- Master `Rate a` proof for `singleBandWorkCap (concreteBandWorkParams ...)` directly via
`Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap_rate` and `commitSlotFeeCap_rate`! -/
theorem concreteBandWorkParams_rate {X : ℕ → Type} {a b η : ℝ}
    (column : Parameters)
    (bandJob : ∀ N, X N → Job)
    (mCap rowsLenCap UCap hdrWCap bookWCap ordRowWCap ordMCap
      tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap : Cost X)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hba : b ≤ a) (h2b : 2 * b ≤ a) (hb4η : b + 4 * η ≤ a)
    (hAuxGrp : Rate 0 (fun N (_ : X N) => auxGroups N))
    (hAuxCnt : Rate η (fun N (_ : X N) => auxCount column N))
    (hSrcCap : Rate 0 (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .source))
    (hBlkCap : Rate 0 (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .evenBulk))
    (hTasks : Rate b tasksCap)
    (hPrep : Rate b prepWorkCap)
    (hMCap : Rate η mCap) (hRowsLen : Rate η rowsLenCap)
    (hU : Rate 0 UCap) (hHdrW : Rate 0 hdrWCap) (hBookW : Rate η bookWCap)
    (hOrdRowW : Rate 0 ordRowWCap) (hOrdM : Rate 0 ordMCap)
    (hWT : Rate 0 wTargetCap) (hOneFee : Rate η surveyOneFeeCap) (hFrmW : Rate 0 frameWCap)
    (hBandW : Rate 0 (fun N x => (bandJob N x).band.width))
    (hBandUpSz : Rate 0 (fun N x => (bandJob N x).upper.size))
    (hBandLoSz : Rate 0 (fun N x => (bandJob N x).band.lower.size))
    (hBandHiSz : Rate 0 (fun N x => (bandJob N x).band.upper.size))
    (hRawSrc : Rate a (fun N x =>
      tasksCap N x * (auxGroups N *
        NarrowCarrierRankWalkCm.rawBudget (bandJob N x).band.sourceSpan (max 1 (bandJob N x).lower))))
    (hRawEv : Rate a (fun N x =>
      auxGroups N * NarrowOrderedPlanInstallCm.raw (NarrowBandContextWireCm.bulk (bandJob N x).band) .evenBulk))
    (hRawOd : Rate a (fun N x =>
      auxGroups N * NarrowOrderedPlanInstallCm.raw (NarrowBandContextWireCm.bulk (bandJob N x).band) .oddBulk))
    (hRawSrcSz : Rate 0 (fun N x =>
      (NarrowCarrierRankWalkCm.rawBudget (bandJob N x).band.sourceSpan (max 1 (bandJob N x).lower)).size))
    (hRawEvSz : Rate 0 (fun N x =>
      (NarrowOrderedPlanInstallCm.raw (NarrowBandContextWireCm.bulk (bandJob N x).band) .evenBulk).size))
    (hRawOdSz : Rate 0 (fun N x =>
      (NarrowOrderedPlanInstallCm.raw (NarrowBandContextWireCm.bulk (bandJob N x).band) .oddBulk).size)) :
    Rate a (fun N x =>
      Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap
        (concreteBandWorkParams (N := N) column (bandJob N x)
          (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x)
          (ordRowWCap N x) (ordMCap N x) (tasksCap N x) (prepWorkCap N x)
          (wTargetCap N x) (surveyOneFeeCap N x) (frameWCap N x))) := by
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have ha : 0 ≤ a := by linarith
  have h3η : 3 * η ≤ a := by linarith
  have h4η : 4 * η ≤ a := by linarith
  have hηa : η ≤ a := by linarith
  have hNGrp : Rate 0 (fun N (_ : X N) => nGrp N) := by
    refine bits.mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      NativeProbeActualMetadata.degree_half_eventually Coppersmith.kappa_u_pos.le] with N hPos hHalf _
    have hEx := Wave3GExactAuxDegree.exact N hPos
    unfold nGrp; omega
  have hMGrpSz : Rate 0 (fun N (_ : X N) => (MGrp N).size) := by
    refine bits.mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
    apply Nat.size_le_size
    have d3 : 3 ≤ ActualFieldDegree.degree Coppersmith.kappa_u N := (ActualFieldDegree.rounding _).2.1
    have dp : (0 : ℝ) < ActualFieldDegree.degree Coppersmith.kappa_u N := Nat.cast_pos.mpr (by omega)
    have e : (1 : ℝ) / (ActualFieldDegree.degree Coppersmith.kappa_u N : ℝ) ≤ 1 :=
      (div_le_one dp).mpr (Nat.one_le_cast.mpr (by omega))
    have n1 : (1 : ℝ) ≤ (N : ℕ) := Nat.one_le_cast.mpr hPos
    have hi := Real.rpow_le_rpow_of_exponent_le n1 e
    rw [Real.rpow_one] at hi
    unfold MGrp AuxiliaryPrintedScales.height
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hi
  have hBlkW : Rate 0 (fun N x => (NarrowBandContextWireCm.bulk (bandJob N x).band).width) := by
    exact hBandW.add (c 10) |>.mono (Eventually.of_forall fun N x => by
      unfold NarrowBandContextWireCm.bulk CompactSourceTemplateCm.Window.width
      dsimp only [BandTargetWindowFramesCm.atKey]
      have h2 : (2 : ℕ).size = 2 := by decide
      omega)
  have hWCap : Rate 0 (fun N x =>
      (max ((bandJob N x).band.width + (bandJob N x).upper.size)
        (NarrowBandContextWireCm.bulk (bandJob N x).band).width) +
      N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4) := by
    exact (((((hBandW.add hBandUpSz).add hBlkW).add bits).add hNGrp.size).add ((c 2).left hMGrpSz)).add (c 4) |>.mono
      (Eventually.of_forall fun N x => by omega)
  have hM3Sz : Rate 0 (fun N x => (mCap N x + 3).size) := (hMCap.add ((c 3).widen hη)).size
  have hLcap : Rate 0 (fun N x =>
      Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) (mCap N x) N.size (UCap N x)
        ((max ((bandJob N x).band.width + (bandJob N x).upper.size)
          (NarrowBandContextWireCm.bulk (bandJob N x).band).width) +
        N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4)) := by
    have hAcc := bitYProbeCount_access_rate (hNGrp.add (c 3))
    unfold Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit
    exact ((((((c 200).left (((hWCap.add hM3Sz).add hU).add (c 1))).add hNGrp).add bits).add
      (hAcc.add (c 20))).add (c 30))
  have hBandTreeW : Rate 0 (fun N x => width (bandJob N x).band.tree) :=
    (((c 4).left hBandW).add (c 60)).mono (Eventually.of_forall fun N x => window_tree_width_le _)
  have hWinW : Rate 0 (fun N x => 4 * ((bandJob N x).band.width + (bandJob N x).upper.size) + 60) :=
    ((c 4).left (hBandW.add hBandUpSz)).add (c 60)
  have hBulkWinW : Rate 0 (fun N x => 4 * (NarrowBandContextWireCm.bulk (bandJob N x).band).width + 60) :=
    ((c 4).left hBlkW).add (c 60)
  have hCsrc : Rate 0 (fun N x =>
      (NarrowGroupedStripTranscriptCm.scheduledCap N .source).size +
        (NarrowCarrierRankWalkCm.rawBudget (bandJob N x).band.sourceSpan (max 1 (bandJob N x).lower)).size) :=
    hSrcCap.size.add hRawSrcSz
  have hCev : Rate 0 (fun N x => NarrowOrderedPlanInstallCm.counters N (NarrowBandContextWireCm.bulk (bandJob N x).band) .evenBulk) :=
    hRawEvSz.add hBlkCap.size
  have hCod : Rate 0 (fun N x => NarrowOrderedPlanInstallCm.counters N (NarrowBandContextWireCm.bulk (bandJob N x).band) .oddBulk) := by
    have hCapOd : Rate 0 (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .oddBulk) := hBlkCap
    exact hRawOdSz.add hCapOd.size
  have hShFrame := shiftedFrameWCap_rate0 hNGrp hM3Sz bits hU hWCap
  have hShRow := shiftedRowFeeCap_rate0 hShFrame
  have hSrcWalk := shiftedWalkPriceCap_rate hη hNGrp hMCap bits hU hWCap hWinW hHdrW hBookW hRowsLen
  have hBlkWalk := shiftedWalkPriceCap_rate hη hNGrp hMCap bits hU hWCap hBulkWinW hHdrW hBookW hRowsLen
  have hFields : Rate η (fun N (_ : X N) => auxGroups N * auxCount column N) := hAuxGrp.left hAuxCnt
  have hCommit : Rate a (fun N x =>
      let P := concreteBandWorkParams (N := N) column (bandJob N x)
        (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x)
        (ordRowWCap N x) (ordMCap N x) (tasksCap N x) (prepWorkCap N x)
        (wTargetCap N x) (surveyOneFeeCap N x) (frameWCap N x)
      P.tasksCap *
        (Wave3GConcreteGoldenSingleBandWorkBaseCm.commitSlotFeeCap
          (Wave3GConcreteGoldenSingleBandWorkBaseCm.certRecordRoomCap P.archiveRoom (NarrowHistoryWidthMountCm.width N))
          P.bookW (P.itemsPerSlotCap * (P.frameWCap + 1))
          (Wave3GConcreteGoldenSingleBandWorkBaseCm.slotSurveyVisitsCap P.itemsPerSlotCap P.surveyOneFeeCap P.frameWCap) + 22)) := by
    let Lval : Cost X := fun N x =>
      Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) (mCap N x) N.size (UCap N x)
        ((max ((bandJob N x).band.width + (bandJob N x).upper.size)
          (NarrowBandContextWireCm.bulk (bandJob N x).band).width) +
        N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4)
    have hArch : Rate 0 (fun N x => Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N (Lval N x)) :=
      Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom_rate hLcap
    have hWNum : Rate 0 (fun N (_ : X N) => NarrowHistoryWidthMountCm.width N) := (c 32).left (bits.add (c 1))
    have hCertR := Wave3GConcreteGoldenSingleBandWorkBaseCm.certRecordRoomCap_rate hArch hWNum
    have hItemsPer : Rate 0 (fun N x => Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N (Lval N x) + 1) :=
      hArch.add (c 1)
    have hDisp : Rate 0 (fun N x => (Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N (Lval N x) + 1) * (frameWCap N x + 1)) :=
      hItemsPer.left (hFrmW.add (c 1))
    have hVis : Rate η (fun N x => Wave3GConcreteGoldenSingleBandWorkBaseCm.slotSurveyVisitsCap
        (Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N (Lval N x) + 1) (surveyOneFeeCap N x) (frameWCap N x)) := by
      unfold Wave3GConcreteGoldenSingleBandWorkBaseCm.slotSurveyVisitsCap
      exact (hItemsPer.left ((hOneFee.add (((c 48).left (hFrmW.add (c 2))).widen hη)).add ((c 50).widen hη))).add ((c 23).widen hη)
    have hSlot := Wave3GConcreteGoldenSingleBandWorkBaseCm.commitSlotFeeCap_rate hCertR hBookW hDisp hVis le_rfl le_rfl
    have hSlotAdd : Rate (3 * η) (fun N x => Wave3GConcreteGoldenSingleBandWorkBaseCm.commitSlotFeeCap _ _ _ _ + 22) :=
      hSlot.add ((c 22).widen (by linarith))
    exact (hTasks.mul hSlotAdd).widen (by linarith) |>.mono (Eventually.of_forall fun N x => by
      have hAr : (concreteBandWorkParams (N := N) column (bandJob N x)
          (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x)
          (ordRowWCap N x) (ordMCap N x) (tasksCap N x) (prepWorkCap N x)
          (wTargetCap N x) (surveyOneFeeCap N x) (frameWCap N x)).archiveRoom =
        Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N (Lval N x) := by
        unfold Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom concreteBandWorkParams
        simp only [max_self]; rfl
      dsimp only; rw [hAr]; exact le_rfl)
  exact Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap_rate
    (fun N x => concreteBandWorkParams (N := N) column (bandJob N x)
      (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x)
      (ordRowWCap N x) (ordMCap N x) (tasksCap N x) (prepWorkCap N x)
      (wTargetCap N x) (surveyOneFeeCap N x) (frameWCap N x))
    (Eventually.of_forall fun _ _ => rfl) ha h3η
    hBandLoSz hBandHiSz hHdrW hBandTreeW hWinW hBulkWinW
    hLcap hCsrc hLcap hCev hLcap hCod
    hShRow hShFrame hShRow hShFrame hShRow hShFrame
    hOrdRowW hOrdM hWT hSrcCap hBlkCap
    (hTasks.widen hba) (hPrep.widen hba)
    (((hTasks.mul hFields).right hSrcCap).widen (by linarith))
    hRawSrc
    ((hTasks.right (hAuxGrp.left hSrcCap)).widen hba)
    ((hTasks.right hAuxGrp).widen hba)
    ((hTasks.mul hFields).widen (by linarith))
    ((hTasks.mul (hMCap.add ((c 1).widen hη))).widen (by linarith))
    ((hTasks.mul hRowsLen).widen (by linarith))
    ((hTasks.mul (hMCap.add ((c 1).widen hη))).widen (by linarith))
    ((hTasks.mul hSrcWalk).widen hb4η)
    hRawEv
    ((hAuxGrp.left hBlkCap).widen ha)
    (hAuxGrp.widen ha)
    ((hFields.right hBlkCap).widen hηa)
    (hFields.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    (hBlkWalk.widen h4η)
    hRawOd
    ((hAuxGrp.left hBlkCap).widen ha)
    (hAuxGrp.widen ha)
    ((hFields.right hBlkCap).widen hηa)
    (hFields.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    (hBlkWalk.widen h4η)
    (hRowsLen.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    hBookW hCommit

end Wave3GConcreteGoldenMasterCloseWorkCm

#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.fieldFamilyWork_rate_eta
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.mixWorkCap_rate_eta
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteRecipeSlots_ready_eq
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteRecipeSlots_waiting_eq
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteRecipeSlots_chosen_eq
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.driver_continued_bounded_any_columns
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteColsExplicit_ready
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.survey_oneFee_le_explicit
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.stage1234_total_work_fits_publicBudget_eventual
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.landingBill_total_fits_publicBudget_eventual
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.colsExplicitCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteColsExplicit_le_cap
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.mainTerminalSteps_le_explicit
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.stage2RecWorkCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.stage2MainWorkCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.shiftedFrameWCap_rate0
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.shiftedRowFeeCap_rate0
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.shiftedWalkPriceCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.bandPrepWorkCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteBandParamsFit_of_pred
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.peel_multi_band_prefix_bound
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.concreteBandWorkParams_rate
