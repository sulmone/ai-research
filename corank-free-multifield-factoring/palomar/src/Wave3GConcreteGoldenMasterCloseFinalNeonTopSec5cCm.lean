/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5bCm
public import Batteries.Tactic.OpenPrivate
public import CofinalNativePrivateLandingCm
import all CofinalWinningDriverCm
import all CofinalDriverLayoutCm
import all PhysicalSignedPeelingCm
import all Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
import all CofinalHistoryJobsMountCm
import all CofinalGroupedAndWideCm
import all CofinalHistoryResidentMountCm
import all CompactFactorReturnCm

@[expose] public section

/-! Section 5c of `TopHelperCm`:
1. `mPrepExplicit_main_and_compact_ports`: exact Stage-2/3/4 port values on `mPrepExplicit`
   (`mainCursor`, `contextSource`, `groupedArchive`, `compact`, `original`, `wideGeom`,
   `wideRows`, `maskAt`, and exact-sigma `headerPort` for `.main`, `.wide`, `.narrow`).
2. `multi_archives_caps_of_forall2`: derives `m.archives.length ≤ narArchCap`,
   `width m.source.tree ≤ narArchCap`, and `∀ a ∈ m.archives, width a.tree ≤ narArchCap`
   from `List.Forall₂ BandCertEvidence` + `∀ it ∈ items, width it.job.archive.tree ≤ narArchCap`.
3. `FibreAnchorData` & `buildFibreReplayAndMemberPackage`: constructs per-fibre
   `ConcreteFibreReplayDataFixedSplit` + `FibreBillWitness`, discharges `hBillFits` via the
   eventual `publicBudget` theorem, proves `ledgerT = ref` at `selfFibre`, and returns
   `buildMemberOfAndAnchorEqFixedSplit`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm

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
open Wave3GRealizedCRTViewCm (selfFibre)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source privateOut failed)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands compactAt bandFailure erasureBand)
open ReachedNarrowCRTPublicCm (Common)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainResidentFeedCm (clearSourceD)
open CofinalWinningDriverCm (Tape finishPort receipt)
open NativeMixedLedger (Family FieldSlot slotID)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage1LiteralCm (literalOutcomeTree)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2FrameCap stage2_frameCap_ge_30 preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns PostStage2Stage3Inputs
   afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenWideExecBridgeCm
  (bookOfAfterMain mWideOfPrep mWideOfPrep_end mWideOfPrep_other
   widePickCap widePickCap_fits receiptOfWideItem wideNarrowRoomCap wideNarrowRoomCap_fits
   wideDemandCap wideDemandCap_fits WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (adaptiveNarrowReader ContiguousBandJobs)
open Wave3GConcreteGoldenNarrowPlanBridgeCm
  (BandCertEvidence ShiftedBandPlanBundle)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots concreteMergedBook)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload concreteBodyOfOpened concreteCaps concreteSolverLimit)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   buildStage4ConcreteLedger)
open Wave3GConcreteGoldenFibreMemberCm (narrowScan2Store stage4TotalStagesWorkCap)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore buildPostScan2SnapshotAndTraces
   nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (stage1_seed_properties installedWrittenPorts signedTapePort resumeCopyWorkCap wideCertPort)
open Wave3GConcreteGoldenStage34InstCloseCm (RoomSubdivided rawBadGroupedCleanShell)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5bCm

open CofinalNativePrivateLandingCm (searchStart)
open private publicOrPrivate from CofinalWinningDriverCm
open private shared from CofinalDriverLayoutCm
open private config from PhysicalSignedPeelingCm
open private factorsTree_len_and_width rationalKey_code_size_le wordTree_width_le_l
  entryTree_width_le_l main_records_entries_len_le wide_word_exp_and_code_le
  from Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 5c.1. Exact Stage-2/3/4 Port Readouts on `mPrepExplicit` -/

theorem mPrepExplicit_main_and_compact_ports
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k wFirst wGrouped wPrelude wFeed : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (hQSplitEq : st1.qSplit = splitQuery column privateRates margin (u * v) pos)
    (hSeedsEq : st1.MMainSeed = MMain (u * v) ∧ st1.MWideSeed = MWide (B column) (u * v) ∧
      st1.MGrpSeed = MGrp (u * v) ∧ st1.QN = 0 ∧ st1.rN = 0 ∧ st1.QW = 0 ∧ st1.rW = 0)
    (h : History)
    (lo hi minRows rowCount : ℕ)
    (numbered : List (Record st1.qSplit.N)) (completed : List (ReachedRow st1.qSplit.N)) :
    let outMain := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (clearSourceD (st1.outPreludeOf h))
        st1.qSplit.N lo hi rowCount st1.aKey.key (batch (ReachedRow.output 0 lo hi) completed).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
    let mRec := overlay receipt mS
      (CofinalMainReceiptMountCm.installed (fun q' => mS (.inr q'))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
    let mPrep := mPrepExplicit mRec (st1.outPreludeOf h) st1.qSplit
      lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed
    let scratch : ReachedRecoverStageCm.Scratch :=
      ⟨Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)),
       Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)), []⟩
    mPrep CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context (u * v) lo hi st1.aKey.key rowCount) ∧
    mPrep CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw) ∧
    (∀ i : Compact.Stack, mPrep (.inl i) = ReachedRecoverStageCm.initial (u * v) scratch i) ∧
    mPrep CofinalWinningRecoveryBootCm.original = Compact.bin (u * v) ∧
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
      st1.outWide WideDirectContextWireCm.geometryAt ∧
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
      FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => T.pair y .nil) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header (RetimedMainExactSetupCm.sigma (u * v) (B column))
        (u * v) (nMain (u * v)) setupOut.main.QMain setupOut.main.rMain
        (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v)))) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header (AuxiliaryPrintedScales.noise (u * v))
        (u * v) (nWide (B column) (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header (AuxiliaryPrintedScales.noise (u * v))
        (u * v) (nGrp (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))) ∧
    outMain (.inl (.inl savedPlanPort)) = tape (ProbePlanNumbersCm.saved st1.qSplit) ∧
    mRec CofinalWidePortsMountCm.savedAt = tape (ProbePlanNumbersCm.saved st1.qSplit) ∧
    mPrep CofinalWinningSurveyMountCm.maskAt =
      tape (Survey.state (BandLowerDependenciesCm.bounds (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v))) 0 0) := by
  intro outMain mS mRec mPrep scratch
  have hMain : ∀ p,
      (¬ ∃ k', CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original k') = p) →
      p ≠ CofinalMainResidentFeedCm.sourceDPort →
      mPrep (.inr (.inl (.inl (.inl p)))) = st1.outPreludeOf h p ∧
      mPrep (CofinalWinningDriverCm.mainPort (.inl (.inl p))) = st1.outPreludeOf h p :=
    fun p hNC hND => mPrepExplicit_of_outPrelude (source privateRates k pos) (st1.outPreludeOf h)
      st1.qSplit st1.aKey.key lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed p hNC hND
  have hMRecAt : ∀ (p : CofinalWinningDriverCm.Main),
      (Sum.inr (.inl p) : Tape) ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      (¬ ∃ k', CofinalWinningDriverCm.mainCompact k' = p) →
      mPrep (.inr (.inl p)) = outMain p := by
    intro p hNeS hNotC
    have h1 := mPrepExplicit_preserves_inr_inl mRec (st1.outPreludeOf h) st1.qSplit
      lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed p hNeS
    have h2 : mRec (.inr (.inl p)) = mS (.inr (.inl p)) := by
      dsimp only [mRec]
      rw [overlay_at receipt mS _ (i := .inl p) rfl]
      unfold CofinalMainReceiptMountCm.installed
      rw [ite_eq_right (by rintro (hEq | hEq) <;> cases hEq)]
    have h3 : mS (.inr (.inl p)) = outMain p := by
      dsimp only [mS]
      have hPort : CofinalWinningDriverCm.mainPort p = .inr (.inl p) := by
        unfold CofinalWinningDriverCm.mainPort publicOrPrivate
        rw [dite_eq_right hNotC]
      exact overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := p) (congrArg some hPort)
    exact h1.trans (h2.trans h3)
  have hMainCompactInj : Function.Injective CofinalWinningDriverCm.mainCompact := by
    intro a b hEq
    cases a <;> cases b <;> first | rfl | cases hEq
  have hCompactEq : ∀ i : Compact.Stack, mPrep (.inl i) = ReachedRecoverStageCm.initial (u * v) scratch i := by
    intro i
    have hPrepInl : mPrep (.inl i) = mRec (.inl i) := by
      dsimp only [mPrep]; unfold mPrepExplicit
      rw [CofinalPrepareReceiptsCm.prepared_other _ _ (by nofun) (by nofun) (by nofun) (by nofun)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
      rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
      rw [show ∀ m h', CofinalHistoryJobsMountCm.historyOut m h' (.inl i) = m (.inl i) from
            fun m h' => overlay_off _ m h' (injection_off CofinalHistoryJobsMountCm.historyAt _ (fun _ h => by cases h)),
          show ∀ m r', CofinalHistoryJobsMountCm.loadedWith m r' (.inl i) = m (.inl i) from
            fun m r' => overlay_off _ m r' (injection_off CofinalHistoryJobsMountCm.runtimeAt _ (fun _ h => by cases h)),
          CofinalHistoryResidentMountCm.aside _ true (fun _ h => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at h; cases h),
          CofinalHistoryResidentMountCm.aside _ false (fun _ h => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at h; cases h)]
      unfold CofinalOversampleMainTrimCm.installed
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    have hRecInl : mRec (.inl i) = mS (.inl i) := by
      dsimp only [mRec]
      exact overlay_off receipt mS _ (by
        cases hf : receipt.fromSlot (.inl i) with
        | none => rfl
        | some j => have hb := receipt.backward _ _ hf; cases hb)
    have hSInl : mS (.inl i) = outMain (CofinalWinningDriverCm.mainCompact i) := by
      dsimp only [mS]
      have hPort : CofinalWinningDriverCm.mainPort (CofinalWinningDriverCm.mainCompact i) = .inl i := by
        unfold CofinalWinningDriverCm.mainPort publicOrPrivate
        rw [dite_eq_left ⟨i, rfl⟩]
        exact congrArg Sum.inl (hMainCompactInj (Classical.choose_spec
          (⟨i, rfl⟩ : ∃ k', CofinalWinningDriverCm.mainCompact k' = CofinalWinningDriverCm.mainCompact i)))
      exact overlay_at CofinalWinningDriverCm.main _ outMain (i := CofinalWinningDriverCm.mainCompact i)
        (congrArg some hPort)
    rw [hPrepInl, hRecInl, hSInl]
    change (clearSourceD (st1.outPreludeOf h))
      (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original i)) =
      ReachedRecoverStageCm.initial (u * v) scratch i
    by_cases hD : i = .d
    · subst hD
      unfold clearSourceD ReachedRecoverStageCm.initial Compact.setup
      exact ite_eq_left rfl
    · rw [CofinalMainResidentFeedCm.clearSourceD_other (st1.outPreludeOf h)
            (fun hEq => hD (by cases hEq; rfl))]
      exact (st1.hExecH h).2.2.2.2.2.2.2.2.2 i hD
  have hSavedOut : outMain (.inl (.inl savedPlanPort)) = tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    change (clearSourceD (st1.outPreludeOf h)) savedPlanPort = tape (ProbePlanNumbersCm.saved st1.qSplit)
    rw [CofinalMainResidentFeedCm.clearSourceD_other _ (by nofun)]
    exact (st1.hExecH h).2.2.2.2.2.1
  have hSavedRec : mRec CofinalWidePortsMountCm.savedAt = tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    change mRec (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
    have h2 : mRec (.inr (.inl CofinalMainSignedContextCm.planPort)) =
        mS (.inr (.inl CofinalMainSignedContextCm.planPort)) := by
      dsimp only [mRec]
      rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      unfold CofinalMainReceiptMountCm.installed
      rw [ite_eq_right (by rintro (hEq | hEq) <;> cases hEq)]
    have h3 : mS (.inr (.inl CofinalMainSignedContextCm.planPort)) = outMain CofinalMainSignedContextCm.planPort := by
      dsimp only [mS]
      have hPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
          .inr (.inl CofinalMainSignedContextCm.planPort) := by
        unfold CofinalWinningDriverCm.mainPort publicOrPrivate
        rw [dite_eq_right (by rintro ⟨k', hk'⟩; cases hk')]
      exact overlay_at CofinalWinningDriverCm.main _ outMain (i := CofinalMainSignedContextCm.planPort)
        (congrArg some hPort)
    exact h2.trans (h3.trans hSavedOut)
  have hOutPreAt : ∀ (p : CofinalMainSignedMountCm.Cofinal),
      (¬ ∃ k', CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original k') = p) →
      p ≠ CofinalMainResidentFeedCm.sourceDPort →
      mRec (.inr (.inl (.inl (.inl p)))) = st1.outPreludeOf h p := by
    intro p hNC hND
    have h1 := (hMain p hNC hND).1
    have h2 := mPrepExplicit_preserves_inr_inl mRec (st1.outPreludeOf h) st1.qSplit
      lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed (.inl (.inl p)) (by nofun)
    exact h2.symm.trans h1
  refine ⟨?_, ?_, hCompactEq, ?_, ?_, ?_, ?_, ?_, ?_, hSavedOut, hSavedRec, ?_⟩
  · -- mainCursor
    have h1 := hMRecAt CofinalMainSignedContextCm.contextPort (by nofun) (by rintro ⟨k', hk'⟩; cases hk')
    change mPrep (.inr (.inl CofinalMainSignedContextCm.contextPort)) = _
    rw [h1]
    exact congrArg (fun n => tape (CappedPrivateDescendantWalkCm.context n lo hi st1.aKey.key rowCount)) st1.hqN
  · -- groupedArchive
    have hGrpPort : CofinalPostNarrowRecipeSlotsCm.groupedArchive =
        .inr (.inl (.inl (.inl (.inl (GroupedAuxAfterMainCm.entryPort
          (CofinalGroupedAuxCm.openPort (.inl CompactSourcePlanCm.archivePort))))))) := by
      unfold CofinalPostNarrowRecipeSlotsCm.groupedArchive CofinalHistoryResidentMountCm.source
        CofinalDriverLayoutCm.mainPort shared
      have hNotC : ¬ ∃ k' : Compact.Stack,
          CofinalDriverLayoutCm.mainCompact k' =
            CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
              (CofinalGroupedAuxCm.openPort (.inl CompactSourcePlanCm.archivePort)))) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNotC]; rfl
    rw [hGrpPort]
    have h1 := (hMain (.inl (GroupedAuxAfterMainCm.entryPort
        (CofinalGroupedAuxCm.openPort (.inl CompactSourcePlanCm.archivePort))))
      (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).1
    exact h1.trans ((st1.hGrpTapePortH h (GroupedAuxProbeMountCm.basePort (.inr none))).trans st1.hGrpArchiveTape)
  · -- original = .inl .x
    exact hCompactEq .x
  · -- fieldAt geometryAt
    dsimp only [mPrep]; unfold mPrepExplicit
    rw [CofinalPrepareReceiptsCm.prepared_other _ _ (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
    have hPres : ∀ (m : Store Tape Cell)
        (r' : Store CofinalHistoryJobsMountCm.Runtime Cell)
        (h' : Store CofinalHistoryJobsMountCm.History Cell),
        CofinalHistoryJobsMountCm.historyOut
          (CofinalHistoryJobsMountCm.loadedWith
            (CofinalHistoryResidentMountCm.installed
              (CofinalHistoryResidentMountCm.installed m false) true) r') h'
          (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
          m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
      intro m r' h'
      rw [show ∀ m' h0, CofinalHistoryJobsMountCm.historyOut m' h0 _ = m' _ from
            fun m' h0 => overlay_off _ m' h0 (injection_off CofinalHistoryJobsMountCm.historyAt _ (fun _ hEq => by cases hEq)),
          show ∀ m' r0, CofinalHistoryJobsMountCm.loadedWith m' r0 _ = m' _ from
            fun m' r0 => overlay_off _ m' r0 (injection_off CofinalHistoryJobsMountCm.runtimeAt _ (fun _ hEq => by cases hEq)),
          CofinalHistoryResidentMountCm.aside _ true (fun _ hEq => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at hEq; cases hEq),
          CofinalHistoryResidentMountCm.aside _ false (fun _ hEq => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at hEq; cases hEq)]
    rw [hPres]
    unfold CofinalOversampleMainTrimCm.installed
    rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact (hOutPreAt _ (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans (st1.hWideGeomPortH h)
  · -- fieldAt rowsAt
    dsimp only [mPrep]; unfold mPrepExplicit
    rw [CofinalPrepareReceiptsCm.prepared_other _ _ (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
    have hPres : ∀ (m : Store Tape Cell)
        (r' : Store CofinalHistoryJobsMountCm.Runtime Cell)
        (h' : Store CofinalHistoryJobsMountCm.History Cell),
        CofinalHistoryJobsMountCm.historyOut
          (CofinalHistoryJobsMountCm.loadedWith
            (CofinalHistoryResidentMountCm.installed
              (CofinalHistoryResidentMountCm.installed m false) true) r') h'
          (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
          m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
      intro m r' h'
      rw [show ∀ m' h0, CofinalHistoryJobsMountCm.historyOut m' h0 _ = m' _ from
            fun m' h0 => overlay_off _ m' h0 (injection_off CofinalHistoryJobsMountCm.historyAt _ (fun _ hEq => by cases hEq)),
          show ∀ m' r0, CofinalHistoryJobsMountCm.loadedWith m' r0 _ = m' _ from
            fun m' r0 => overlay_off _ m' r0 (injection_off CofinalHistoryJobsMountCm.runtimeAt _ (fun _ hEq => by cases hEq)),
          CofinalHistoryResidentMountCm.aside _ true (fun _ hEq => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at hEq; cases hEq),
          CofinalHistoryResidentMountCm.aside _ false (fun _ hEq => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at hEq; cases hEq)]
    rw [hPres]
    unfold CofinalOversampleMainTrimCm.installed
    rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact (hOutPreAt _ (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans
      ((st1.hWideTapePortH h (.inl (.inr none))).trans st1.hWideArchiveTape)
  · -- header .main
    exact ((hMain (CofinalMainSignedMountCm.phasePort (.inl (.inr (some false))))
      (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).2).trans
      ((st1.hPhasePortH h (.inl (.inr (some false)))).trans st1.hMainHdr)
  · -- header .wide
    have h1 := ((hMain _ (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).1).trans
      ((st1.hWideTapePortH h (.inl (.inl (.inr (some false))))).trans st1.hWideHdr)
    rw [hSeedsEq.2.2.2.2.2.1, hSeedsEq.2.2.2.2.2.2] at h1
    exact h1
  · -- header .narrow
    have h1 := ((hMain _ (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).2).trans
      ((st1.hGrpTapePortH h (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false))))).trans st1.hGrpHdr)
    rw [hSeedsEq.2.2.2.1, hSeedsEq.2.2.2.2.1] at h1
    exact h1
  · -- maskAt
    dsimp only [mPrep]; unfold mPrepExplicit CofinalPrepareReceiptsCm.prepared
      CofinalPrepareReceiptsCm.seeded CofinalWinningSurveyMountCm.installed
      CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_left rfl, hQSplitEq]
    unfold CofinalWinningSurveyHeadersCm.mask CofinalWinningSurveyHeadersCm.stock
      ProbePlanNumbersCm.cutoff
    rw [ScheduledThresholdCm.cutoff_eq _ _ _ (splitQuery column privateRates margin (u * v) pos).denominator]
    rfl

/-! ### Section 5c.2. `multi_archives_caps_of_forall2` -/

theorem multi_archives_caps_of_forall2 {N nGrp m : ℕ}
    {acc : List (Accepted nGrp)} {book : T}
    {jobs : List Job} {outs : List BandReadOut}
    (narArchCap : ℕ)
    (hF2 : List.Forall₂ (BandCertEvidence (N := N) (m := m) acc book) jobs outs)
    (hItemArchW : ∀ it ∈ outs.flatMap BandReadOut.items, width it.job.archive.tree ≤ narArchCap) :
    ∀ mu ∈ outs.flatMap BandReadOut.multis,
      mu.archives.length ≤ narArchCap ∧
      width mu.source.tree ≤ narArchCap ∧
      ∀ a ∈ mu.archives, width a.tree ≤ narArchCap := by
  have hArchMemItem : ∀ (js : List Job) (bs : List BandReadOut),
      List.Forall₂ (BandCertEvidence (N := N) (m := m) acc book) js bs →
      ∀ mu ∈ bs.flatMap BandReadOut.multis,
        (∃ j ∈ js, CofinalOddIndexedColumnRunCm.Raw j.band.lower mu) ∧
        ∀ a ∈ mu.archives, ∃ it ∈ bs.flatMap BandReadOut.items, it.job.archive = a := by
    intro js bs hF
    induction hF with
    | nil => intro _ h; cases h
    | @cons j b0 js' bs' hEv hR ih =>
      intro mu hmu
      rw [List.flatMap_cons] at hmu
      rcases List.mem_append.mp hmu with h0 | h1
      · refine ⟨⟨j, List.mem_cons_self, hEv.raw mu h0⟩, fun a ha => ?_⟩
        have hIn : a ∈ b0.multis.flatMap Multi.archives := List.mem_flatMap.mpr ⟨mu, h0, ha⟩
        rw [← hEv.itemsRawEq] at hIn
        obtain ⟨it, hit, hEq⟩ := List.mem_map.mp hIn
        exact ⟨it, by rw [List.flatMap_cons]; exact List.mem_append_left _ hit, hEq⟩
      · obtain ⟨⟨j', hj', hRaw⟩, hIts⟩ := ih mu h1
        exact ⟨⟨j', List.mem_cons_of_mem _ hj', hRaw⟩, fun a ha => by
          obtain ⟨it, hit, hEq⟩ := hIts a ha
          exact ⟨it, by rw [List.flatMap_cons]; exact List.mem_append_right _ hit, hEq⟩⟩
  intro mu hmu
  obtain ⟨⟨j, _, hRaw⟩, hIts⟩ := hArchMemItem jobs outs hF2 mu hmu
  have hEachW : ∀ a ∈ mu.archives, width a.tree ≤ narArchCap := fun a ha => by
    obtain ⟨it, hit, hEq⟩ := hIts a ha
    exact hEq ▸ hItemArchW it hit
  have hSrcW : width mu.source.tree ≤ narArchCap := hEachW mu.source List.mem_cons_self
  have hLenCard : mu.bulk.length = (NarrowOddShellParityCm.odd j.band.lower mu.source).card := by
    rw [← hRaw.chosen, List.toFinset_card_of_nodup hRaw.once, List.length_map]
  have hCardLe : (NarrowOddShellParityCm.odd j.band.lower mu.source).card ≤
      mu.source.algebraic.factors.length := by
    have hSub : NarrowOddShellParityCm.odd j.band.lower mu.source ⊆
        (mu.source.algebraic.factors.map Prod.fst).toFinset :=
      fun q hq => (Finset.mem_filter.mp hq).1
    exact (Finset.card_le_card hSub).trans
      ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have hAlgLe : mu.source.algebraic.factors.length + 1 ≤ width mu.source.tree := by
    have hFL := (factorsTree_len_and_width mu.source.algebraic.factors).1
    unfold BandArchiveRationalParityCm.Archive.tree BandCandidateArchiveCm.row at *
    simp only [TreeIO.pair_width] at *
    omega
  have hArchLen : mu.archives.length ≤ narArchCap := by
    change mu.bulk.length + 1 ≤ narArchCap
    omega
  exact ⟨hArchLen, hSrcW, hEachW⟩

/-! ### Section 5c.2b. `hPeelBands_of_outs` (Directly from `List.Forall₂ BandCertEvidence`) -/

theorem hPeelBands_of_outs
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (M rowCount mGrp narArchCap wideWordCap : ℕ)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    {acc : List (Accepted (nGrp (u * v)))} {book : T}
    (firstJob : Job) (restJobs : List Job) (outs : List BandReadOut)
    (ms : List Multi) (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hN1 : 1 ≤ (u * v).size) (hM4 : 4 ≤ M)
    (hMExp : 3 * (u * v).size ^ 2 ≤ M)
    (hIdxM : 8 * rowCount.size + 20 ≤ M)
    (hWideLenCap : 2 * (u * v).size ≤ wideWordCap)
    (hJobsLen : (firstJob :: restJobs).length = column.descending.length)
    (hMsEq : ms = outs.flatMap BandReadOut.multis)
    (hF2 : List.Forall₂ (BandCertEvidence (N := u * v) (m := mGrp) acc book) (firstJob :: restJobs) outs)
    (hAddr : ∀ a ∈ acc,
      a.Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)) ∧ a.r ∈ FifthIncoming.offsets (MGrp (u * v)))
    (hJobs : ∀ j ∈ firstJob :: restJobs,
      j.band.height = MGrp (u * v) ∧
      16 ≤ j.band.height * j.band.sourceSpan ∧
      16 ≤ j.band.height * j.band.bulkSpan ∧
      max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
      j.band.height ≤ u * v ∧
      j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      j.lower ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))
    (hItemArchW : ∀ it ∈ outs.flatMap BandReadOut.items, TreeIO.width it.job.archive.tree ≤ narArchCap)
    (hNarCountOrigin : rowCount + ReachedNarrowMultiRuleFramesCm.count ms ≤
      WideAuxJobInputCm.origin rowCount (u * v))
    (hWideProps : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
      wideTop (u * v) < it.prime ∧
      it.occurrence = 1 ∧
      it.ordinal ≤ WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length ∧
      it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      TreeIO.width (BitTape.Private.Log.wordTree w) ≤ wideWordCap ∧
      (∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
        q ≤ wideTop (u * v)) ∧
      ∀ a ∈ w, ∀ pe ∈ a.rational,
        pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size)
    (hOrigRow : ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      raw.index < rowCount ∧
      ∀ row, raw.sparse 0 = some row →
        ∃ recs, raw.answer = .row recs ∧
          row = InitialMainSignedRowCm.signedRow 0 raw.index recs ∧
          TreeIO.width (BitTape.Private.Log.recordsTree recs) ≤ M ∧
          (∀ line ∈ recs, line.1.2 ≤ (u * v).size ∧
            ∀ a ∈ line.2, ∀ pe ∈ a.rational,
              pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size)) :
    let allRules := WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
      ReachedNarrowMultiRuleFramesCm.rules rowCount ms
    let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size (mGrp + 3).size) + 40
    let atomW := 4 * max M (max wideWordCap narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
      8 * (mGrp + 3).size + 100
    let ruleMaxW := max
      ((wideWordCap + 1) * (wideWordCap + 4) *
        (20 * wideWordCap + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
        8 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 22)
      (((narArchCap + 1) * (narArchCap + 4) + 1) * (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) + 16 * codeSz + 200)
    let maxRuleLen := max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))
    let maxRuleExp := max (u * v).size (max wideWordCap narArchCap) + (u * v).size + 4
    ∃ peelBands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)),
      peelBands.length = 1 + column.descending.length ∧
      allRules = peelBands.flatMap Prod.snd ∧
      (∀ b ∈ peelBands, ∀ r ∈ b.2,
        (∃ p, r.1 = .prime p ∧ b.1 < p) ∧
        TreeIO.width (OrderedPhysicalPeelCm.ruleTree atomTree r) ≤ ruleMaxW ∧
        r.2.length ≤ maxRuleLen ∧
        (∀ w ∈ r.2, w.2.natAbs ≤ maxRuleExp) ∧
        (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) ∧
        (LiteralPublicRational.code r.1).size ≤ codeSz ∧
        (∀ w ∈ r.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, w.1 = .inr a → TreeIO.width (atomTree a) ≤ atomW))) ∧
      (∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
        ∀ row, raw.sparse 0 = some row →
          TreeIO.width row.identity ≤ M ∧
          row.entries.length ≤ (M + 1) * (M + 4) ∧
          (∀ e ∈ row.entries, e.2.natAbs ≤ (u * v).size + M + 4 ∧
            (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
            (∀ a, e.1 = .inr a → TreeIO.width (atomTree a) ≤ atomW))) := by
  intro allRules codeSz atomW ruleMaxW maxRuleLen maxRuleExp
  cases outs with
  | nil => cases hF2
  | cons b0 bs =>
    have hArchCaps := multi_archives_caps_of_forall2 narArchCap hF2 hItemArchW
    have hNB := narBands_of_forall2 rowCount narArchCap hF2 hAddr hJobs
      (fun mu hmu => hArchCaps mu (by simpa only [List.flatMap_cons] using hmu))
    obtain ⟨hNarTotal, hNarFirst, bandsLater, hBLen, hBFlat, hBProps⟩ := hNB
    have hMsSplit : ms = b0.multis ++ bs.flatMap BandReadOut.multis := by
      simpa only [List.flatMap_cons] using hMsEq
    have hCountSplit : ReachedNarrowMultiRuleFramesCm.count ms =
        ReachedNarrowMultiRuleFramesCm.count b0.multis +
          ReachedNarrowMultiRuleFramesCm.count (bs.flatMap BandReadOut.multis) := by
      rw [hMsSplit]; simp [ReachedNarrowMultiRuleFramesCm.count, List.map_append, List.sum_append]
    -- Use `hPeelBands_of_concrete`'s wide & orig clauses via an empty-narrow call for orig/wide, and `narrow_words_props` for bands!
    -- Even cleaner: build the bands directly!
    refine ⟨(wideTop (u * v), WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems)) ::
        (firstJob.lower, ReachedNarrowMultiRuleFramesCm.rules rowCount b0.multis) :: bandsLater,
      by simp only [List.length_cons, hBLen] at hJobsLen ⊢; omega,
      by dsimp only [allRules]; rw [hMsSplit, CofinalOddLiveRationalOrderCm.rules_append, hBFlat]; rfl,
      ?_, ?_⟩
    · intro b hb r hr
      rcases List.mem_cons.mp hb with rfl | hb2
      · have hrW : r ∈ WideReachedQueueArchiveCm.rules wideItems := by
          unfold WideCompletionGateCm.eligible at hr; split at hr
          · cases hr
          · exact hr
        obtain ⟨it, hit, hEqR⟩ := List.mem_filterMap.mp hrW
        cases hRep : it.reply with
        | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hEqR
        | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hEqR
        | row w =>
          have hrEq : WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w = r :=
            Option.some.inj (by simpa only [WideReachedQueueArchiveCm.Item.rule, hRep] using hEqR)
          subst hrEq
          obtain ⟨hTopP, hOcc, hOrd, hCut, hWordW, hCeilQ, hPeP⟩ := hWideProps it hit w hRep
          have hWRR := wideItem_raw_rule_room_le it 0 0
            (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size
            (FifthOwnRationalPopulation.rationalCutoff (u * v)).size wideWordCap
            hOcc (Nat.size_le_size hOrd) (Nat.size_le_size hCut)
            (fun w' hw' => by rw [hRep] at hw'; injection hw' with hwEq; exact hwEq ▸ hWordW)
          obtain ⟨hLenR, hWidthR⟩ := hWRR.1 w hRep
          have hWC := wide_word_exp_and_code_le rowCount wideItems.length wideWordCap atomW codeSz maxRuleExp
            it w hOcc hOrd hCut hWordW
            (fun a ha pe hpe => ⟨(hPeP a ha pe hpe).1, (hPeP a ha pe hpe).2.1,
              (hPeP a ha pe hpe).2.2.trans (by dsimp only [maxRuleExp]; omega)⟩)
            (by dsimp only [codeSz]; omega)
            (by dsimp only [atomW]; omega)
            (by dsimp only [maxRuleExp]; omega)
          refine ⟨⟨it.prime, rfl, hTopP⟩, hWidthR.trans (le_max_left _ _), hLenR.trans (le_max_left _ _),
            fun e he => (hWC.1 e he).1,
            fun e he q hq => hCeilQ q e.2 (by rw [← hq, Prod.mk.eta]; exact he),
            hWC.2, fun e he => (hWC.1 e he).2⟩
      · have hRulesLoop : ∀ (ms0 : List Multi) (idx0 bLower : ℕ),
            (∀ m ∈ ms0, m ∈ b0.multis ++ bs.flatMap BandReadOut.multis) →
            (∀ m ∈ ms0, bLower < m.source.parent ∧ ∀ a ∈ m.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ bLower) →
            idx0 + ReachedNarrowMultiRuleFramesCm.count ms0 ≤
              WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length →
            ∀ r0 ∈ ReachedNarrowMultiRuleFramesCm.rules idx0 ms0,
              (∃ p, r0.1 = .prime p ∧ bLower < p) ∧
              TreeIO.width (OrderedPhysicalPeelCm.ruleTree atomTree r0) ≤ ruleMaxW ∧
              r0.2.length ≤ maxRuleLen ∧
              (∀ w ∈ r0.2, w.2.natAbs ≤ maxRuleExp) ∧
              (∀ w ∈ r0.2, ∀ q, w.1 = .inl (.prime q) → q ≤ bLower) ∧
              (LiteralPublicRational.code r0.1).size ≤ codeSz ∧
              (∀ w ∈ r0.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
                (∀ a, w.1 = .inr a → TreeIO.width (atomTree a) ≤ atomW)) := by
          intro ms0 idx0 bLower hSub hLow hIdxB r0 hr0
          induction ms0 generalizing idx0 with
          | nil => simp [ReachedNarrowMultiRuleFramesCm.rules] at hr0
          | cons m tl ih =>
            obtain ⟨hParCut, hArchL, _, hArchEach⟩ := hNarTotal m (hSub m List.mem_cons_self)
            obtain ⟨hParLo, hFstLow⟩ := hLow m List.mem_cons_self
            have hCountStep : ReachedNarrowMultiRuleFramesCm.count (m :: tl) =
                m.archives.length + ReachedNarrowMultiRuleFramesCm.count tl := by
              simp [ReachedNarrowMultiRuleFramesCm.count, Multi.archives]
            rw [ReachedNarrowMultiRuleFramesCm.rules, List.mem_cons] at hr0
            cases hr0 with
            | inl h0 =>
              subst h0
              have hIdxM2 : idx0 + m.archives.length ≤
                  WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length := by
                rw [hCountStep] at hIdxB; omega
              have hNW := narrow_words_props (N := u * v) (mGrp := mGrp) (narArchCap := narArchCap)
                (rowCount := rowCount) (wideLen := wideItems.length) (M := M) (wideWordCap := wideWordCap)
                m.archives (fun a ha => (hArchEach a ha).1) (fun a ha => (hArchEach a ha).2.1)
                (fun a ha pe hpe => ⟨((hArchEach a ha).2.2 pe hpe).1, ((hArchEach a ha).2.2 pe hpe).2.1⟩)
                (fun a ha pe hpe => ((hArchEach a ha).2.2 pe hpe).2.2) idx0 hIdxM2
              have hRuleLen : (m.rule idx0).2.length ≤ (narArchCap + 1) * (narArchCap + 4) := by
                change (NarrowOddRuleWordsCm.words idx0 m.archives).length ≤ _
                exact hNW.1.trans (Nat.mul_le_mul_right _ hArchL |>.trans (Nat.mul_le_mul_right _ (by omega)))
              have hKeyW : (LiteralPublicRational.code (m.rule idx0).1).size ≤ codeSz :=
                (rationalKey_code_size_le (m := mGrp + 3) (.prime m.source.parent)
                  (fun _ h => by injection h with hp; exact hp ▸ hParCut) (fun _ h => by cases h)).trans
                  (by dsimp only [codeSz]; omega)
              let E_nar := max (16 * codeSz + 40) (atomW + 5) + 4 * ((u * v).size + 2) + 12
              have hWT : TreeIO.width (PhysicalSignedPeelingCm.wordTree atomTree (m.rule idx0).2) ≤
                  (narArchCap + 1) * (narArchCap + 4) * (E_nar + 1) + 1 := by
                refine (wordTree_width_le_l atomTree E_nar (m.rule idx0).2 fun e he => ?_).trans
                  (Nat.add_le_add_right (Nat.mul_le_mul_right (E_nar + 1) hRuleLen) 1)
                obtain ⟨hExpE, hKE, hAE⟩ := hNW.2 e he
                have hS : e.2.natAbs.size ≤ (u * v).size + 2 := by
                  have h1 := Nat.size_le_size hExpE
                  have h3Lt : ∀ k : ℕ, 3 * k + 1 < 2 ^ (k + 2) := fun k => by
                    induction k with
                    | zero => decide
                    | succ k ih =>
                      have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                      have hPow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
                        rw [Nat.add_right_comm, Nat.pow_succ]; ring
                      omega
                  exact h1.trans (Nat.size_le.mpr (h3Lt _))
                exact entryTree_width_le_l atomTree codeSz atomW ((u * v).size + 2) e
                  (fun k hk => (hKE k hk).1) (fun p hp => (hKE (.prime p) hp).2.1 p rfl)
                  (fun j hj => (hKE (.denominator j) hj).2.2 j rfl) hAE hS
              have hRuleW : TreeIO.width (OrderedPhysicalPeelCm.ruleTree atomTree (m.rule idx0)) ≤ ruleMaxW := by
                unfold OrderedPhysicalPeelCm.ruleTree config
                rw [TreeIO.pair_width]
                have hKN : TreeIO.width (num (LiteralPublicRational.code (m.rule idx0).1)) ≤ 4 * codeSz + 1 :=
                  (BitTape.Genus.width_num _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hKeyW) 1)
                have hNSzM : (u * v).size ≤ M :=
                  (show (u * v).size ≤ (u * v).size ^ 2 by simpa only [Nat.pow_two] using Nat.le_mul_self _).trans
                    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hMExp)
                have h4NSzAtom : 4 * (u * v).size + 100 ≤ atomW := by
                  have h1 : 4 * (u * v).size ≤ 4 * max M (max wideWordCap narArchCap) :=
                    Nat.mul_le_mul_left 4 (hNSzM.trans (le_max_left _ _))
                  dsimp only [atomW]
                  exact Nat.add_le_add_right (h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) 100
                have hM1 : E_nar + 1 ≤ 16 * codeSz + 2 * atomW + 4 * narArchCap + 100 := by
                  have hMx := max_le (Nat.le_add_right (16 * codeSz + 40) (atomW + 5))
                    (Nat.le_add_left (atomW + 5) (16 * codeSz + 40))
                  dsimp only [E_nar]; omega
                have hWT2 := hWT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hM1) 1)
                have hAr : ∀ (P0 Q0 K0 w1 w2 : ℕ), w1 ≤ 4 * K0 + 1 → w2 ≤ P0 * Q0 + 1 →
                    w1 + w2 + 1 ≤ (P0 + 1) * Q0 + 16 * K0 + 200 := fun P0 Q0 K0 w1 w2 hw1 hw2 => by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                exact (hAr _ _ codeSz _ _ hKN hWT2).trans (le_max_right _ _)
              refine ⟨⟨m.source.parent, rfl, hParLo⟩, hRuleW, hRuleLen.trans (le_max_right _ _),
                fun w hw => (hNW.2 w hw).1.trans (by dsimp only [maxRuleExp]; omega),
                fun w hw q hq => ?_, hKeyW, fun w hw => ⟨fun k hk => ((hNW.2 w hw).2.1 k hk).1, (hNW.2 w hw).2.2⟩⟩
              obtain ⟨a0, ha0, e0, he0⟩ := NarrowOddRuleWordsCm.rational_origin m.archives idx0 q w.2 (by
                have hW : (Sum.inl (.prime q), w.2) = w := by rw [← hq, Prod.mk.eta]
                rw [hW]; exact hw)
              exact hFstLow a0 ha0 (q, e0) he0
            | inr htl =>
              exact ih (idx0 + m.archives.length) (fun m' hm' => hSub m' (List.mem_cons_of_mem _ hm'))
                (fun m' hm' => hLow m' (List.mem_cons_of_mem _ hm'))
                (by rw [hCountStep] at hIdxB; omega) htl
        rcases List.mem_cons.mp hb2 with rfl | hbL
        · exact hRulesLoop b0.multis rowCount firstJob.lower (fun _ hm => List.mem_append_left _ hm)
            hNarFirst (by rw [hCountSplit] at hNarCountOrigin; omega) r hr
        · obtain ⟨idx0, ms0, hms0, hIdx0, hb2Eq, hLow0⟩ := hBProps b hbL
          rw [hb2Eq] at hr
          exact hRulesLoop ms0 (rowCount + ReachedNarrowMultiRuleFramesCm.count b0.multis + idx0) b.1
            (fun _ hm => List.mem_append_right _ (hms0 _ hm)) hLow0
            (by rw [hCountSplit] at hNarCountOrigin; omega) r hr
    · intro raw hrSel row hSp
      obtain ⟨hIdxLt, hRawP⟩ := hOrigRow raw hrSel
      obtain ⟨recs, _, hRowEq, hRecW, hRecP⟩ := hRawP row hSp
      have hIdW : TreeIO.width row.identity ≤ M := by
        rw [hRowEq]; unfold PhysicalSignedPeelingCm.Row.identity InitialMainSignedRowCm.signedRow
        dsimp only; rw [TreeIO.pair_width]
        have h1 := BitTape.Genus.width_num raw.index
        have h2 := Nat.size_le_size hIdxLt.le
        omega
      have hEntL : row.entries.length ≤ (M + 1) * (M + 4) := by
        rw [hRowEq]; exact main_records_entries_len_le M rowCount raw.index recs hRecW hM4
      refine ⟨hIdW, hEntL, fun e he => ?_⟩
      rw [hRowEq] at he
      unfold InitialMainSignedRowCm.signedRow InitialMainSignedRowCm.entries at he
      obtain ⟨line, hLine, heW⟩ := List.mem_flatMap.mp he
      obtain ⟨hLineE, hAtomP⟩ := hRecP line hLine
      unfold InitialMainSignedRowCm.words at heW
      obtain ⟨a, ha, heT⟩ := List.mem_flatMap.mp heW
      unfold InitialMainSignedRowCm.terms at heT
      rcases List.mem_cons.mp heT with rfl | h1
      · refine ⟨by simpa using (by omega : line.1.2 ≤ (u * v).size + M + 4),
          ⟨fun k hk => ?_, fun _ h => by cases h⟩⟩
        injection hk with hkEq; subst hkEq
        exact (show (LiteralPublicRational.code .sign).size ≤ 4 by decide).trans (by omega)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · refine ⟨by simpa using (by omega : line.1.2 ≤ (u * v).size + M + 4),
            ⟨fun k hk => ?_, fun _ h => by cases h⟩⟩
          injection hk with hkEq; subst hkEq
          exact (show (LiteralPublicRational.code (.denominator 0)).size ≤ 8 by decide).trans (by omega)
        · rcases List.mem_append.mp h2 with hF | hS
          · unfold InitialMainSignedRowCm.factors at hF
            obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hF
            obtain ⟨_, hCutP, hExpP⟩ := hAtomP a ha pe hpe
            have hProdLe : line.1.2 * pe.2 ≤ 3 * (u * v).size ^ 2 := by
              have h1 := Nat.mul_le_mul hLineE hExpP; nlinarith
            refine ⟨by simpa [Int.natAbs_mul] using hProdLe.trans (by omega),
              ⟨fun k hk => ?_, fun _ h => by cases h⟩⟩
            injection hk with hkEq; subst hkEq
            exact (rationalKey_code_size_le (m := mGrp + 3) (.prime pe.1)
              (fun _ h => by injection h with hp; exact hp ▸ hCutP) (fun _ h => by cases h)).trans
              (by dsimp only [codeSz]; omega)
          · rw [List.mem_singleton.mp hS]
            refine ⟨by simpa using (by omega : line.1.2 ≤ (u * v).size + M + 4),
              ⟨fun _ h => by simp at h, fun sa hsa => ?_⟩⟩
            injection hsa with hEq; subst hEq
            have hAW : TreeIO.width (BitTape.Private.Log.atomTree a) ≤ M := by
              have hR1 := listTree_elem_width_le BitTape.Private.Log.recordTree recs line hLine
              have hW1 : TreeIO.width (BitTape.Private.Log.wordTree line.2) ≤
                  TreeIO.width (BitTape.Private.Log.recordTree line) := by
                unfold BitTape.Private.Log.recordTree BitYPrivate.pairTree; rw [TreeIO.pair_width]; omega
              have hA1 := listTree_elem_width_le BitTape.Private.Log.atomTree line.2 a ha
              change TreeIO.width (BitYPrivate.listTree BitTape.Private.Log.atomTree line.2) ≤ _ at hW1
              change TreeIO.width (BitYPrivate.listTree BitTape.Private.Log.recordTree recs) ≤ M at hRecW
              omega
            unfold atomTree; simp only [TreeIO.pair_width]
            have h0 : TreeIO.width (num 0) ≤ 6 := by decide
            have hI : TreeIO.width (num raw.index) ≤ 4 * rowCount.size + 1 :=
              (BitTape.Genus.width_num _).trans (by have := Nat.size_le_size hIdxLt.le; omega)
            have hOrdLe : 4 * rowCount.size ≤ 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size :=
              Nat.mul_le_mul_left 4 (Nat.size_le_size (Nat.le_trans (Nat.le_add_right rowCount _) (Nat.le_add_right _ _)))
            dsimp only [atomW]; omega

/-! ### Section 5c.3. Per-Fibre Replay & `buildFibreReplayAndMemberPackage` -/

/-- Anchor Stage 1–4 execution data bundled cleanly for `buildFibreReplayAndMemberPackage`. -/
structure FibreAnchorData
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (hSc : SetupScales rh grh column kClock (u * v))
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (st1 :
      let pt : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
        (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)) where
  -- Stage 1 invariants
  hreadA : (screens rh (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
      some (.complete hA, afterA)
  hunit : IsUnit ((canonical x.1).norm : A u v)
  hnoEarlySlot : ∀ i, ∀ T : Classes u v,
    x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v)
  hQSplitEq : st1.qSplit = splitQuery column privateRates margin (u * v) pos
  hPStockEq : st1.pStock = stockAuxPlan column margin (u * v) pos
  hKeyW : width st1.aKey.key ≤ stage2KeyW column kClock (u * v)
  hSeedsEq : st1.MMainSeed = MMain (u * v) ∧ st1.MWideSeed = MWide (B column) (u * v) ∧
    st1.MGrpSeed = MGrp (u * v) ∧ st1.QN = 0 ∧ st1.rN = 0 ∧ st1.QW = 0 ∧ st1.rW = 0
  hRowsMainEq : st1.rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q
    setupOut.main.leafMain.r setupOut.main.leafMain.coefficients setupOut.main.leafMain.field]
  hRowsWideEq : st1.rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q
    setupOut.wide.leafWide.r setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field]
  hRowsGrpEq : st1.rowsGrp = ((setupOut.groupedPool.gs.flatMap
    (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map literalOutcomeTree
  hOutsEq : st1.outsMain = [.row setupOut.main.leafMain] ∧
    st1.outsWide = [.row setupOut.wide.leafWide] ∧
    st1.outsGrp = (setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
  hGrpCountLe : setupOut.groupedPool.aTailGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) ∧
    st1.rowsGrp.length ≤ auxGroups (u * v) * auxCount column (u * v)
  hGrpAddr : ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
    a.Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)) ∧ a.r ∈ FifthIncoming.offsets (MGrp (u * v))
  hGrpCoeff : ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
    ∀ j, (a.field j).natAbs ≤ u * v
  hMainCoeff : ∀ j, (setupOut.main.leafMain.field j).natAbs ≤ u * v
  hWideCoeff : ∀ j, (setupOut.wide.leafWide.field j).natAbs ≤ u * v
  hProposalTape :
    let nMax := max (nMain (u * v)) (max (nWide (B column) (u * v)) (nGrp (u * v)))
    let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v).size).size
      (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (u * v)) (u * v).size).size + 10
    let formBits := (2 * (u * v).size + 2 * (nMax + 2) + (u * v).size + 2) ^
      Classical.choose BitYDigit.widths.width + 2 * (u * v).size + 4
    let rowWCap := 32 * (u * v).size + (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) + 200 + width BitYSetup.Field.fetch
    (setupOut.main.PMain none).tape.length ≤ nMax + 2 ∧
    (setupOut.wide.PWide none).tape.length ≤ nMax + 2 ∧
    (∀ i, (setupOut.groupedProbe.PGrp i).tape.length ≤ nMax + 2) ∧
    (∀ z ∈ (setupOut.main.PMain none).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ z ∈ (setupOut.wide.PWide none).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ i, ∀ z ∈ (setupOut.groupedProbe.PGrp i).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ j, ((setupOut.main.PMain none).base j).natAbs.size ≤ formBits) ∧
    (∀ j, ((setupOut.wide.PWide none).base j).natAbs.size ≤ formBits) ∧
    (∀ i j, ((setupOut.groupedProbe.PGrp i).base j).natAbs.size ≤ formBits) ∧
    (∀ y ∈ st1.rowsMain, width y ≤ rowWCap) ∧
    (∀ y ∈ st1.rowsWide, width y ≤ rowWCap) ∧
    (∀ y ∈ st1.rowsGrp, width y ≤ rowWCap) ∧
    (∀ j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2),
      2 ≤ (LiteralPhysicalFieldData.low ((concreteFamilyOfOpened setupOut).proposal j)).length ∧
      (LiteralPhysicalFieldData.low ((concreteFamilyOfOpened setupOut).proposal j)).length ≤ nMax + 2 ∧
      (BitArchiveProductCost.mass (LiteralPhysicalFieldData.low ((concreteFamilyOfOpened setupOut).proposal j))).size ≤
        (nMax + 3) * (u * v).size + 20 ∧
      ((concreteFamilyOfOpened setupOut).proposal j).A.natAbs.size ≤ (u * v).size) ∧
    width (Wave3GCompactProbeMount.encoded setupOut.main.PMain (some setupOut.main.bookMain)) ≤
      encBookSlotW (u * v) ∧
    width (Wave3GCompactProbeMount.encoded setupOut.wide.PWide (some setupOut.wide.bookWide)) ≤
      encBookSlotW (u * v) ∧
    width (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)) ≤
      (setupOut.groupedPool.aTailGrp.length + 1) * encBookSlotW (u * v)
  hMainPB : NativeProbeIdealField.count (setupOut.main.PMain none) ≤ (u * v).size ^ 8 ∧
    ∀ q : Fin (NativeProbeIdealField.count (setupOut.main.PMain none)),
      (setupOut.main.bookMain none q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1
  hWidePB : NativeProbeIdealField.count (setupOut.wide.PWide none) ≤ (u * v).size ^ 8 ∧
    ∀ q : Fin (NativeProbeIdealField.count (setupOut.wide.PWide none)),
      (setupOut.wide.bookWide none q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1
  hGrpPB : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
    NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ (u * v).size ^ 8 ∧
    ∀ q : Fin (NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i)),
      (setupOut.groupedProbe.bookGrp i q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1
  hSameMain :
    (setupOut.main.PMain none).Q = (st1.hqN ▸ st1.aKey).s.Q ∧
    (setupOut.main.PMain none).r = (st1.hqN ▸ st1.aKey).s.r ∧
    (st1.hqN ▸ st1.aKey).s.n + 2 = nMain (u * v) + 2 ∧
    HEq (BitYSetup.Field.Guard.F (st1.hqN ▸ st1.aKey).s) (setupOut.main.PMain none).form
  hRoughCut : ∀ pr : ℕ, pr.Prime → pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v
  hRLeN : st1.aKey.s.r ≤ u * v
  -- Stage 2 invariants
  cost : ℕ → ℕ → ℕ
  readyRun : Ready st1.cPlan st1.aKey S U W
  paidRun : Paid st1.cPlan st1.aKey S U W cost top
  inputFits : st1.qSplit.N.size + 1 ≤ W
  outputFits : BitTape.Private.Source.output st1.qSplit.N (desk st1.qSplit.N U) (fuel st1.qSplit.N) ≤ W
  hGeo : MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey
  hFloorCut : RetimedMainFloorOverrideCm.rational st1.qSplit.N ≤ FifthOwnRationalPopulation.rationalCutoff st1.qSplit.N
  hTopV : ∀ p, (st1.cPlan.first st1.aKey p).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N
  hLaterV : ∀ h j q (sZ : ZMod q),
    (st1.cPlan.later st1.aKey q sZ h j).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N
  hFloorV : RetimedMainFloorOverrideCm.search st1.qSplit.N st1.cPlan.floor ≤
    LateUniformProbeFamily.width st1.qSplit.N
  archW : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  minRows : ℕ
  rowCount : ℕ
  hCapEq : cap = PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)
  hWEq : W = stage2ConcreteW column privateRates margin kClock (u * v) pos
  hTopEq :
    let sLvl := MainCofinalLevelMountCm.query (splitQuery column privateRates margin (u * v) pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
    top = Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl (stage2FieldM column (u * v))
      (stage2KeyW column kClock (u * v))
  hArchWEq : archW = stage2ArchWCap (u * v)
  hLoEq : lo = st1.firstJob.lower
  hHiEq : hi = st1.firstJob.upper
  hHiTop : hi = wideTop (u * v)
  hLoLeHi : lo ≤ hi
  hMinEq : minRows = Wave3GPrivateTenRows32.target (u * v)
    (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))
  rowsA : List (Row st1.qSplit.N)
  hRowCntEq : rowCount = rowsA.length
  hRowsLenLe : rowsA.length ≤ cap
  hCapA : (st1.hqN ▸ rowsA : List (Row (u * v))).map
    (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap
  hMEq : M = stage2FrameCap st1.qSplit.N W archW rowsA.length lo hi
  afterWideProbe : List Bool
  cMainRef : List Bool
  tailMain : List Bool
  receipts : List T
  completedA : List (ReachedRow st1.qSplit.N)
  numberedA : List (Record st1.qSplit.N)
  hObsA : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey lo hi 0 rowsA).read afterWideProbe =
    some (receipts, tailMain)
  hSplitA : afterWideProbe = cMainRef ++ tailMain
  hRowsA : completedA.map ReachedRow.row = rowsA
  hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts
  hPrintedA : receipts = numberedA.map (frame lo hi)
  hNumIdxA : numberedA.map Prod.fst = List.range' 0 rowsA.length
  hFitsFactorA : MainFactorPickCm.Fits lo hi M numberedA
  hNoFactorA : MainFactorPickCm.first numberedA = none
  hFrameW : ∀ r ∈ numberedA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M
  hNumAns : ∀ t ∈ numberedA, width (BitTape.Private.FactorScan.tree t.2) ≤
    BitTape.Private.FactorScan.bound st1.qSplit.N W
  hMainQRLe : st1.aKey.s.Q ≤ MMain (u * v) ∧ st1.aKey.s.r ≤ MMain (u * v)
  hLoHiCut : lo ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
    hi ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)
  hMExp : 3 * (u * v).size ^ 2 ≤ M
  hIdxM : 8 * rowCount.size + 20 ≤ M
  hLocalFitsOf : ∀ (rowsT : List (Row st1.qSplit.N)) (completedT : List (ReachedRow st1.qSplit.N)),
    rowsT.length = rowsA.length →
    (∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N ∧ width row.archive ≤ archW) →
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    ∀ data ∈ completedT, ∀ {answer coins tail},
      BitDirectPrivateSlots.primes (MainHybridReaderCm.source st1.cPlan st1.aKey) data.row.factors coins =
        some (answer, tail) →
      MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates st1.aKey.key lo hi
        data.index st1.aKey.s.Q st1.aKey.s.r 20 W 0 data.row answer + 2 ≤
      Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
        MainSettledSettingCm.coordinates st1.qSplit.N W (width st1.aKey.key)
        archW lo hi rowsT.length st1.aKey.s.Q st1.aKey.s.r 20
  -- Stage 3 invariants
  xWide : WideReachedContextCodecCm.Input
  hxN : xWide.row.N = st1.qSplit.N
  hXWideProps :
    xWide.row.N = u * v ∧
    xWide.row.occurrence = 1 ∧
    xWide.row.ordinal = WideAuxJobInputCm.origin rowCount (u * v) ∧
    (CofinalWideResidentGeometryCm.resident ⟨xWide, rfl⟩).d =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) (u * v) ∧
    (CofinalWideResidentGeometryCm.resident ⟨xWide, rfl⟩).S.height =
      AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) (u * v) ∧
    (WideReachedResidentRowCm.bad xWide.row).natAbs.size ≤ (u * v).size ^ 3 + 1 ∧
    xWide.row.raw = WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
      setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field ∧
    xWide.row.B = (u * v).size ∧
    xWide.row.height = MWide (B column) (u * v) ∧
    xWide.row.n = nWide (B column) (u * v)
  hWideReady : WideDirectCoefficientCm.Ready
    (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
    (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩)
  hWidePaid : ∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xWide).field.Active R →
    WideDirectDescentCm.reportUnit
      (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) *
      LateInternalGatePrices.genus R.child ≤
    CofinalWideResidentGeometryCm.reports (wideRates column margin) ⟨xWide, rfl⟩
  fairWide : Stream
  midN : List Bool
  midS : List Bool
  cWideRef : List Bool
  cNarRef : List Bool
  wideOuts : List (Outcome xWide.row.N Word)
  hAfterAll : afterA =
    (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS
  hTailMainSplit : tailMain = cWideRef ++ midN
  hMidNSplit : midN = cNarRef ++ midS
  hCovTailMain : Draw.Covers fairWide 0 tailMain
  hWideDepthLe :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let mainWide : List (Record xWide.row.N) := (hxN.trans st1.hqN) ▸ mainRecs0
    (WideReachedQueueBookCm.reader (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainWide)).depth ≤
      tailMain.length
  hWideRead :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let mainWide : List (Record xWide.row.N) := (hxN.trans st1.hqN) ▸ mainRecs0
    (WideReachedQueueBookCm.reader (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainWide)).read
      tailMain = some (wideOuts, midN)
  hWideNoFac :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (hXWideProps.1 ▸ wideOuts)
    WideReachedFactorPickCm.first wideItems0 = none
  hWideWordCap :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (hXWideProps.1 ▸ wideOuts)
    2 * (u * v).size ≤ wideWordCap (u * v) ∧
    wideItems0.length ≤ mainRecs0.length * M ∧
    ∀ it ∈ wideItems0,
      it.occurrence = 1 ∧
      it.ordinal ≤ WideAuxJobInputCm.origin rowCount (u * v) + wideItems0.length ∧
      it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      (∀ w, it.reply = .row w →
        wideTop (u * v) < it.prime ∧
        width (BitTape.Private.Log.wordTree w) ≤ wideWordCap (u * v) ∧
        (∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
          q ≤ wideTop (u * v)) ∧
        ∀ a ∈ w, ∀ pe ∈ a.rational,
          pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size)
  -- Odd-Narrow Stage 3 data & per-`mInst` execution callback
  narSum : NarrowAfterWideOut
  hNoMiss : missed narSum.report = false
  hNarReportLen : narSum.report.length = (narSum.firstMulti ++ narSum.laterMulti).length
  hNarCountOrigin : rowCount + ReachedNarrowMultiRuleFramesCm.count (narSum.firstMulti ++ narSum.laterMulti) ≤
    WideAuxJobInputCm.origin rowCount (u * v)
  hJobsLen : (st1.firstJob :: st1.restJobs).length = column.descending.length
  hSideJobs : ∀ j ∈ st1.firstJob :: st1.restJobs,
    j.band.height = MGrp (u * v) ∧
    16 ≤ j.band.height * j.band.sourceSpan ∧
    16 ≤ j.band.height * j.band.bulkSpan ∧
    max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
    j.band.height ≤ u * v ∧
    j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
    j.lower ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)
  hNarExecOf :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (hXWideProps.1 ▸ wideOuts)
    let rsInst0 := wideItems0.map receiptOfWideItem
    let hdrW := width (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
      (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
    let bookW := width (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
    let Ucap := st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
    let narArchCap := oddNarrowItemArchWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
    let narFrmCap := oddNarrowItemFrameWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
    let T := oddNarrowTotalParamsOf column privateRates margin
      (stage2MCap column privateRates margin kClock) wideWordCap
      (stage23MainAllFrameWCap column privateRates margin kClock wideWordCap) (u * v) pos
      setupOut.groupedPool.aTailGrp.length st1.rowsGrp.length Ucap hdrW bookW
    ∀ (hT : History) (mInst : Store Tape Cell),
      (∀ p, NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state
            (initialSeedFirst (batch (HistoryDemandSurveyCm.mainFrame lo hi)
              (mainRecs0 ++ rsInst0.map WideNarrowReceiptCm.Receipt.record)).reverse)
            (fun _ => []) (preludeSetupBank (st1.outPreludeOf hT)) [] st1.firstJob st1.restJobs
            [] [] [] [] [] false) [] []) [] p = mInst (CofinalOddNarrowRunCm.historyPort p)) →
      (∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
        (i : NarrowHistoryResultTransferCm.Item),
        CofinalOddNarrowRunCm.resident
          (CofinalOddNarrowRunCm.afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad)))
          (NarrowHistoryResultTransferCm.target i) = []) →
      ∃ (d : TwoPassOddNarrowData (u * v)) (outs : List BandReadOut),
        d.mInst = mInst ∧ d.j = st1.firstJob ∧ d.js = st1.restJobs ∧
        midN = (d.front ++ d.back) ++ midS ∧
        d.firstMulti = narSum.firstMulti ∧ d.laterMulti = narSum.laterMulti ∧
        d.pastEnd = NarrowOddCertificateSurveyCm.rows narSum.pastItems ∧
        d.frontEnd = NarrowOddCertificateSurveyCm.rows narSum.frontItems ∧
        d.firstBad = false ∧ d.endBad = false ∧
        narSum.pastItems ++ narSum.frontItems = outs.flatMap BandReadOut.items ∧
        narSum.firstMulti ++ narSum.laterMulti = outs.flatMap BandReadOut.multis ∧
        List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
          (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
          (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)))
          (st1.firstJob :: st1.restJobs) outs ∧
        CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d) ≤
          Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap T ∧
        ((narSum.pastItems ++ narSum.frontItems).length ≤
          bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap (u * v)
            column.descending.length ∧
          ∀ it ∈ narSum.pastItems ++ narSum.frontItems,
            width it.job.archive.tree ≤ narArchCap ∧
            width (CorrectedArchiveFrameCm.frame it.job) ≤ narFrmCap)
  -- Stage 4 erasure, certificates, columns, quota, scratch & bill eventual
  colsRef : ℕ
  readyRef : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
    (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) colsRef
  cols0 : ℕ
  K_prop : ℕ
  ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
    (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0
  readySplit : ReadySplit (concreteFamilyOfOpened setupOut)
    (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0 K_prop
  hCols0Eq : cols0 = concreteColsExplicit setupOut
  hKPropEq : K_prop = concretePropExplicit setupOut
  hColsRefLe : colsRef ≤ cols0
  countCall : ℕ
  hCountCallRef : concreteCountCall setupOut.groupedPool.aTailGrp.length colsRef ≤ countCall
  hCountCall0 : countCall ≤ concreteCountCall setupOut.groupedPool.aTailGrp.length cols0
  hErCaps :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (hXWideProps.1 ▸ wideOuts)
    let wRad := CofinalMeasuredRadixWidthCm.chosen
      ⟨WideMainDemandCm.info (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0,
        (u * v).size⟩
    let M_er := erasureMCap (wideLower column (u * v)) lo hi wRad mainRecs0
      (WideReachedQueueArchiveCm.certificates wideItems0)
      ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate) narSum.report
    1 ≤ mainRecs0.length ∧
    width (BandLowerDependenciesCm.bounds (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))) ≤ M_er ∧
    mainRecs0.length.size ≤ M_er ∧
    (∀ r ∈ mainRecs0, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M_er ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) r) ≤ M_er ∧
      HistoryDemandSurveyCm.mainFee (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) r ≤ M_er) ∧
    30 ≤ M_er ∧
    Survey.largest (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) ≤ wRad ∧
    wRad ≤ M_er ∧
    (∀ k ∈ PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) 0, k < 2 ^ wRad) ∧
    (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) 0).length ≤ 2 ^ wRad ∧
    (∀ c ∈ WideCompletionGateCm.qualified narSum.report
        (WideReachedQueueArchiveCm.certificates wideItems0)
        ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate),
      PrivateRadixQueriesCm.primeKey c.1 < 2 ^ wRad ∧ width (PrivateCompletionDictionaryCm.record c) ≤ M_er)
  hScratchLen :
    (Compact.bin (ScheduledNativeClockCm.packedIndex kClock (u * v))).length +
      (Compact.bin (ScheduledNativeClockCm.cutoff kClock (u * v))).length +
      ([] : List Cell).length ≤ 12 * (u * v).size + 40
  wideCert :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (hXWideProps.1 ▸ wideOuts)
    ConcreteWideItemsCert setupOut rowCount wideItems0
  narrowCert : ConcreteNarrowMultiCert setupOut rowCount (narSum.firstMulti ++ narSum.laterMulti)
    narSum.pastItems narSum.frontItems
  hBillEventual :
    let ptOf : ∀ (w : FibreBillWitness rh grh room column privateRates z margin kClock
        wFirst wGrouped wPrelude wFeed wideWordCap (u * v)),
        Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (w.u * w.v) :=
      fun w => ⟨w.u, w.v, w.hu, w.hv, rfl, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
        w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
    ∀ w : FibreBillWitness rh grh room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap (u * v),
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      let accCount := (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length
      let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (w.u * w.v) w.lo w.hi
        w.rowCount w.roomRules w.st1.aKey.key w.dT.firstMulti w.dT.laterMulti w.st1.rowsGrp accCount
      let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit w.snap)
        w.snap w.ma w.wi w.na w.σM w.σW w.σN
      let F := concreteFamilyOfOpened w.setupOut
      let body := concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
        w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp
      let slots := concreteRecipeSlots F body w.cols0 w.ready0
      let solverLim := concreteSolverLimit w.ledgerT
      let pCaps := concreteCaps F w.ref
      let D := exactDriverWorkBoundsSplit w.cols0 w.K_prop F body w.ledgerT pCaps w.scratch slots
        (w.u * w.v).size w.qQuota solverLim w.qPos (Wave3GSparseFiniteLossCm.streamOfBits w.midS) 0
        (w.dT.firstMulti.map Multi.certificate)
        (w.dT.laterMulti.map Multi.certificate)
        w.eraseCost w.erasureMaxCap w.inputMaxCap w.mixedStepsCap w.maxFlagCap
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
        (stage4TotalStagesWorkCap w.M w.receipts.length
          (wFirst (w.u * w.v) (ptOf w)) (wGrouped (w.u * w.v) (ptOf w)) (wPrelude (w.u * w.v) (ptOf w))
          (Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := w.st1.qSplit.N)
            (wFeed (w.u * w.v) (ptOf w)) (CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi)
            (CappedPrivateDescendantBatchCm.loadPrice w.rowsT) w.rowsT.length w.overheadT w.top w.W (fuel w.st1.qSplit.N))
          (Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap w.rowsT.length w.M)
          (@fibreWPrepCap rh grh column privateRates margin kClock
            (wFirst (w.u * w.v) (ptOf w)) (wGrouped (w.u * w.v) (ptOf w))
            (wPrelude (w.u * w.v) (ptOf w)) (wFeed (w.u * w.v) (ptOf w))
            w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut w.st1
            w.lo w.hi w.M w.minRows w.rowsT w.numberedA w.hT)
          (CofinalWideSharpPrefixRateCm.price (wideRates column margin)
            w.inpT.qWide ⟨w.inpT.xWide, rfl⟩ w.inpT.uWide w.inpT.loWide w.inpT.hiWide
            w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide w.inpT.mainWide)
          (WideReachedFactorReturnCm.inspectFee w.inpT.xs1 w.inpT.B1 + 1 + 3)
          (3 * (w.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4)
          (CofinalWideUniformDemandAppendCm.cost w.inpT.loInst w.inpT.hiInst w.inpT.roomInst w.inpT.rsInst)
          (CofinalOddNarrowReachedClockCm.work w.inpT.narrow)
          (WideReachedFactorReturnCm.inspectFee w.inpT.xs2 w.inpT.B2 + 1 + 3)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound w.src firstCap mixCap)
          (resumeCopyWorkCap w.dT w.rowCount accCount + 1 +
            Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (w.setupOut.groupedPool.aTailGrp.length + 2) w.ledgerT D)) ≤
        publicBudget kClock (u * v)

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm
