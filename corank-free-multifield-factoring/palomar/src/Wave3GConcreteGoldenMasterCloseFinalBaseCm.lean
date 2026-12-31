/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseCm
public import MixedMainFrameCallbackCm
public import PrivateMixedLedgersCm
import all PrivateMixedLedgersCm
public import RetainedScalarViewCm
public import ExpandedSignedParityCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import CofinalHistoryJobsMountCm
import all CofinalHistoryJobsMountCm
public import CofinalDriverLayoutCm
import all CofinalDriverLayoutCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import Wave3GConcreteGoldenFibreCloseBridgeCm
import all Wave3GConcreteGoldenFibreCloseBridgeCm
public import Wave3GConcreteGoldenFibreMemberCm
import all Wave3GConcreteGoldenFibreMemberCm
public import ReachedMixedLedgerCm
import all ReachedMixedLedgerCm
public import FullExpandedFrameLedgerCm
import all FullExpandedFrameLedgerCm
public import RetainedMainPeelCm
import all RetainedMainPeelCm
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm
public import ResidentRecipeRecoveryMountCm
import all ResidentRecipeRecoveryMountCm
public import Wave3GConcreteGoldenDriverWorkCm
import all Wave3GConcreteGoldenDriverWorkCm
public import PrivateMixedDriverTailCm
import all PrivateMixedDriverTailCm
public import PrivateMixedSparsePortCm
import all PrivateMixedSparsePortCm
public import PrivateMixedErasureDriverCm
import all PrivateMixedErasureDriverCm
public import ReachedBandPrivateDriverCm
import all ReachedBandPrivateDriverCm
import all Wave3GConcreteGoldenNarrowPlanBridgeCm
import all CofinalGroupedAndWideCm
import all CofinalHistoryResidentMountCm

public section

/-! Final end-to-end conditional Coppersmith closure:
assembles `Stage34ConcreteInstFullPackage`, `SubdividedGoldenIdealFloorData`,
and `ChallengeShapeAudit.CoppersmithGoal` from the Stage 1--4 concrete master
bridge modules. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalBaseCm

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
open MainInternalRequestLoop (Word)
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
open ReachedNarrowCRTSelectionCm (Aligned)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainResidentFeedCm (clearSourceD)
open CofinalWinningDriverCm (Tape finishPort receipt)
open CofinalWinningMixedCm (Full FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open PostPeelSignedArchiveCm (SignedRow)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open PrivateVirtualUniform (indicator)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups setupCoinsCap
   SetupScales SetupOpened pfxScreens pfxWidePool pfxAfterSetup pfxOfTail tailAfterSetup
   rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData stage1_clearD_and_archives_eventual)
open Wave3GConcreteGoldenStage1LiteralCm
  (literalMainBase literalMainData literalMainKey st1_literal_rows_and_key)
open Wave3GConcreteGoldenStages23Cm
  (SetupOut WidePoolOut cleanExcl admitOnTail Stage23Executed
   goldenCascadeBad not_goldenCascadeBad_unpack)
open Wave3GConcreteGoldenStage2InstCm
  (concreteMainJobOf concreteMainJobOf_eventual Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2_hybrid_ready_paid stage2_SUW_rates stage2Top_rate stage2Top_within_launch
   stage2_row_work_sum_le stage2_total_work_rate_oversampled_full
   stage2FrameCap stage2FrameCap_rate stage2_frameCap_ge_30 stage2_recFits_of_served
   stage2_pickFits_and_frameWidth_of_served compactIn_of_outPrelude_clearD
   prepReady_of_outPrelude preludeSetupBank initialSeedFirst
   stage2_concrete_exec_from_prelude_clearD stage2_fibre_replay_clearD)
open Wave3GConcreteGoldenStage24EventualCm
  (stage2_mainOrigin_geometry_eventual concreteMainOriginCert_of_stage12
   stage2_earlyBillFits_eventual binding_of_buildStage4ConcreteLedger)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   concreteWideGood wideBudgetThird narrowTailBudget narrowBandBudget narrowBandThreshold
   PostStage2Stage3Inputs stage3_exec_from_mPrep
   afterNarrowRules afterNarrowRecipes stage3_fibre_invariance)
open Wave3GConcreteGoldenWideExecBridgeCm
  (encodeMainRecords decodeMainRecords embedRecordsInWidePoolOut extractRecordsFromWidePoolOut
   wide_ready_and_paid_eventual wide_prefix_work_rate bookOfAfterMain bookOfAfterMain_spec
   mWideOfPrep mWideOfPrep_end mWideOfPrep_other widePickCap widePickCap_fits
   receiptOfWideItem wideNarrowRoomCap wideNarrowRoomCap_fits wideDemandCap wideDemandCap_fits
   scan1_first_eq_none_of_nativeFault WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenOddNarrowLossCm
  (SingleBandPlanSpec singleBandShellReader)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (AdaptiveBandSpecFn AdaptivePhysReadersConfig adaptivePhysReaders
   adaptiveNarrowReader adaptiveBandReaders adaptiveSummaryReader adaptiveNarrowLeafReader
   adaptiveBandAllowance_and_cutoffs_eventual adaptiveBandReaders_mean_eventual
   hTailNDepth_of_adaptivePhys hTailSDepth_of_adaptivePhys hNLen_of_adaptivePhys
   not_missed_of_anyBandMiss_false_adaptive ContiguousBandJobs)
open Wave3GConcreteGoldenNarrowPlanBridgeCm
  (ShiftedWindowPlan ShiftedBandPlanBundle ShiftedAdaptiveExec)
open Wave3GConcreteGoldenStage3ExecPackCm
  (Stage34RawReaders PhysicalStage34Readers concreteStage34RawReaders concreteTailN concreteTailS
   concreteWideMidStep Stage12ToStage3Bridge build_postStage2Stage3Inputs stage3_exec_from_stage12
   stage3_aux_to_count_and_no_miss)
open Wave3GConcreteGoldenPhysReadersCm
  (concreteWideRawOf canonicalDecodeRec canonicalTrimmedMainOf
   rWideProbe_concreteWideRawOf_read_of_setupOpened hWideMidStepDepth_of_phys
   hMainRead_of_phys hWideRead_of_phys hNarRead_of_phys hWideMidStep_read_of_phys)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots
   concreteRecipeSlots_batch_eq_recipeTokens)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload project_call_exact concreteBodyOfOpened concreteCaps
   concreteFamily_ready concreteSolverLimit concreteSolveFit
   concreteRecoveryLimit concreteRecoverFit drawBits_eq_take_streamOfBits)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   wideItemsCert_of_book buildStage4ConcreteLedger Stage34ExecInstBundle)
open Wave3GConcreteGoldenFibreMemberCm
  (narrowScan2Store concretePresents_of_stage2 stage2ScanFeeCap stage4TotalStagesWorkCap
   scanFee_le_stage2ScanFeeCap landingBill_stage4TotalStagesWork_le_cap)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore stage3_postNarrow_preserves_inr_inl stage3_postNarrow_preserves_compact
   stage3_postNarrow_preserves_stage1_ports returned_other mirrored_other
   buildPostScan2SnapshotAndTraces
   scanScratchOfMix nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix
   maskStoreOfMix_sameBand nStoreOfMix_certs_of_oddNarrow driverExec_of_wire_uniform_bounded)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (reduced_a_lt_mul stage1_seed_properties installedWrittenPorts installed_raw_other
   installed_raw_radix signedTapePort viewEqExact_of_mMix resumeCopyWorkCap
   concreteRecipeSlots_chosen_eq)
open Wave3GConcreteGoldenStage34InstCloseCm
  (RoomSubdivided SameMainField rawBadGroupedCleanShell grouped_clean_shell_all_bands_eventual
   narrowBandThreshold40 concreteAuxBadFull not_concreteAuxBadFull_unpack
   overrideRawReadersMainBounds readRows_congr_of_field_eq concreteWideInput concreteWideEligible
   Stage1ClearDBundle Stage34ConcreteInstFullPackage stage12_clearD_to_stage34_exec
   SubdividedGoldenIdealFloorData subdivided_ideal_floor_data_of_stage34_inst_full
   coppersmithGoal_of_stage34_inst_full)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm

open MixedMainFrameCallbackCm (unwrap)
open private fstOnly marksAndCountProgram countArchiveProgram computeWProgram
  formatTableProgram requestsProgram fastParityProgram walk_price_rate_gen
  from PrivateMixedLedgersCm
open RetainedScalarViewCm (fast)
open ExpandedSignedParityCm (keyFee)
open private publicOrPrivate from CofinalWinningDriverCm
open private history from CofinalHistoryJobsMountCm
open private shared from CofinalDriverLayoutCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open private copyWorkBound_preResumeBase_le_cap wireOfMixedStore_input_eq_slots
  snapshotInput_buildPostScan2_fields afterNarrowRules_groupedArchive_eq
  afterNarrowRules_recipeSource_eq mirrored_afterNarrowRecipes_eq_postScan2 map_eqRec_rows
  from Wave3GConcreteGoldenFibreCloseBridgeCm
open private list_cut_eq mkExactMemberWithScan2
  from Wave3GConcreteGoldenFibreMemberCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 1. Narrow-Base `stage3_oddNarrow_exec_narrowBase` & Ordered Coverage -/

theorem requests_mono_lo {N lo₁ lo₂ hi : ℕ} (hLe : lo₁ ≤ lo₂)
    (recs : List (Record N)) {p : ℕ}
    (hp : p ∈ (CappedPrivateDescendantDemandCm.requests lo₂ hi recs).flatten) :
    p ∈ (CappedPrivateDescendantDemandCm.requests lo₁ hi recs).flatten := by
  unfold CappedPrivateDescendantDemandCm.requests at hp ⊢
  obtain ⟨ks, hKsMem, hpKs⟩ := List.mem_flatten.mp hp
  obtain ⟨r, hrMem, rfl⟩ := List.mem_map.mp hKsMem
  refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hrMem, ?_⟩
  cases hOut : r.2 with
  | failed => simp [PrivateDescendantTagsCm.keys, hOut] at hpKs
  | factor _ _ => simp [PrivateDescendantTagsCm.keys, hOut] at hpKs
  | row rs =>
    simp only [PrivateDescendantTagsCm.keys, hOut,
      PrivateDescendantTagsCm.recordKeys, PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hpKs ⊢
    obtain ⟨rec, hRecIn, atom, hAtomIn, hMem⟩ := hpKs
    obtain ⟨hGt, hHi, hEx⟩ := (BandLowerDependenciesCm.prime_mem lo₂ hi p atom.rational).mp hMem
    exact ⟨rec, hRecIn, atom, hAtomIn,
      (BandLowerDependenciesCm.prime_mem lo₁ hi p atom.rational).mpr ⟨lt_of_le_of_lt hLe hGt, hHi, hEx⟩⟩

theorem narrow_complete_at_wideLower {N base narrowLo top : ℕ}
    (hLe : base ≤ narrowLo)
    {mainRecs mainExtra : List (Record N)}
    {firstMulti laterMulti : List Multi} {done : Store NarrowOddHistoryTwoPassCm.Tape Cell}
    (hFin : CofinalOddTwoPassRationalReceiptCm.Finished (mainRecs ++ mainExtra) base top
      firstMulti laterMulti done) :
    ∀ p ∈ (CappedPrivateDescendantDemandCm.requests narrowLo
        (FifthOwnRationalPopulation.rationalCutoff N) mainRecs).flatten,
      p ≤ top →
      PrivateCompletionMaskCm.covered
        ((firstMulti ++ laterMulti).map Multi.certificate) p = true := by
  intro p hp hTop
  exact narrow_complete_of_finished hFin p (requests_mono_lo hLe mainRecs hp) hTop

set_option linter.unusedVariables false in
/-- Variant of `stage3_oddNarrow_exec_of_opened` taking `ContiguousBandJobs` at
`alphabet Coppersmith.kappa_u room.narrow (u * v)` (the exact bottom endpoint delivered by
`stockAuxPlan_contiguous_bands`) and producing `Finished` at `room.narrow` together with `Raw`
at `room.algebraic`! -/
theorem stage3_oddNarrow_exec_narrowBase
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (hSubdiv : Wave3GConcreteGoldenStage34InstCloseCm.RoomSubdivided room)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (descEq : column.descending = room.parameters.descending)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
    (rowCount : ℕ)
    (hRowCountEq : rowCount = (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length)
    (aW : WidePoolOut)
    (hAPfx : aW.1.1 = .complete hA)
    (hAGs : aW.2.1.2 = setupOut.groupedPool.gs)
    (hAWord : aW.2.2 = some setupOut.groupedProbe.wordGrp)
    (mainRecs : List (Record (u * v))) (wideOuts : List (Outcome (u * v) Word))
    (hMainLen : mainRecs.length ≤ 64 * wideColumns privateRates (u * v))
    (hMainPrimes : WideReachedStockLiveCm.RationalPrimes mainRecs)
    (mainKeysCap wideWordCap : ℕ → ℕ)
    (hMainKeys : ∀ lo hi, ∀ r ∈ mainRecs, (HistoryDemandSurveyCm.mainKeys lo hi r).length ≤ mainKeysCap (u * v))
    (hWideLen : wideOuts.length = (WideMainDemandCm.primes (wideTop (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs).length)
    (hWideKeys : ∀ lo hi, ∀ r ∈ ((WideReachedQueueArchiveCm.items 1
        (WideAuxJobInputCm.origin rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
        receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record,
      (HistoryDemandSurveyCm.mainKeys lo hi r).length ≤ wideWordCap (u * v))
    (hWidePrimes : WideReachedStockLiveCm.RationalPrimes
      (((WideReachedQueueArchiveCm.items 1
        (WideAuxJobInputCm.origin rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
        receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record))
    (sGrp : Store FreshSetupEntryCm.Tape Cell)
    (hSGrpArch : letI : NeZero (u * v) := ⟨pos.ne'⟩
      sGrp CompactSourcePlanCm.archivePort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.archivePort)
    (hSGrpHdr : letI : NeZero (u * v) := ⟨pos.ne'⟩
      sGrp CompactSourcePlanCm.headerPort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.headerPort)
    (hSGrpBook : letI : NeZero (u * v) := ⟨pos.ne'⟩
      sGrp CompactSourcePlanCm.bookPort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.bookPort)
    (mInst : Store Tape Cell)
    (seedInst : Store CappedPrivateFirstBandCm.Port Cell)
    (firstJob : Job) (restJobs : List Job)
    (hJobsEq : firstJob :: restJobs =
      column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric))
    (hContig : ContiguousBandJobs (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
      firstJob.lower restJobs)
    (hDesc0 : firstJob.lower ≤ firstJob.upper)
    (hSeedLedger : seedInst CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstJob.lower firstJob.upper)
        (mainRecs ++ ((WideReachedQueueArchiveCm.items 1
          (WideAuxJobInputCm.origin rowCount (u * v))
          (WideMainDemandCm.primes (wideTop (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
          receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record)).reverse)
    (hStartOn : ∀ p,
      NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seedInst (fun _ => []) sGrp [] firstJob restJobs [] [] [] [] [] false) [] []) [] p =
      mInst (CofinalOddNarrowRunCm.historyPort p))
    (hOutBlankAll : ∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) = [])
    (hGrpAddr : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
        a.Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)) ∧ a.r ∈ FifthIncoming.offsets (MGrp (u * v)))
    (hGrpCoeff : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
        ∀ i, (a.field i).natAbs ≤ u * v)
    (hSide : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      bandJob.band.base ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.rational ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      BulkJoinRadixWidthCm.keyBits (setupOut.groupedPool.aTailGrp.length + 2) bandJob.band.upper ≤
        NarrowHistoryWidthMountCm.width (u * v) ∧
      2 * bandJob.upper < MGrp (u * v) ∧
      4 < MGrp (u * v) ∧
      MGrp (u * v) ≤ u * v ∧
      nGrp (u * v) + 2 + 1 ≤ u * v ∧
      MGrp (u * v) ^ (nGrp (u * v) + 2) ≤ u * v ∧
      2 * bandJob.band.sourceSpan ≤ MGrp (u * v) ∧
      4 ≤ bandJob.band.sourceSpan ∧
      16 ≤ bandJob.band.height * bandJob.band.sourceSpan ∧
      16 ≤ bandJob.band.height * bandJob.band.bulkSpan ∧
      max bandJob.band.sourceSpan bandJob.band.bulkSpan ≤ bandJob.band.height ∧
      (nGrp (u * v) + 3) * (u * v) * bandJob.band.height ^ (nGrp (u * v) + 2) ≤ (u * v) ^ 3 ∧
      bandJob.band.height * bandJob.band.height ≤ (u * v) ^ 3 ∧
      (bandJob.upper + 1) * (auxGroups (u * v) * auxCount column (u * v)) *
        NarrowGroupedStripTranscriptCm.scheduledCap (u * v) .source * (3 * (u * v).size) <
        2 ^ NarrowHistoryWidthMountCm.width (u * v))
    (hAllow : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ (idx : Fin column.descending.length)
        (past front : List CorrectedPrivateSurveyCm.Public)
        (b : ShiftedBandPlanBundle setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
          (canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp)
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt))
          (mainRecs ++ ((WideReachedQueueArchiveCm.items 1
            (WideAuxJobInputCm.origin rowCount (u * v))
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
            receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record) past front),
        CanonicalBandBundlePred column setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp _ _ past front b →
        (BandTargetWindowFramesCm.windows
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt)).band
          (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests
            (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
              (column.descending[idx.val]'idx.isLt))
            (mainRecs ++ ((WideReachedQueueArchiveCm.items 1
              (WideAuxJobInputCm.origin rowCount (u * v))
              (WideMainDemandCm.primes (wideTop (u * v))
                (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
              receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record) past front))).length ≤
          bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val →
        b.spec.totalTickets ≤ 2 ^ (64 * (u * v).size) ∧
        b.spec.totalAllowance ≤
          Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap column s.toAdmitted.fresh (u * v))
    (T : Wave3GConcreteGoldenSingleBandWorkCm.OddNarrowTotalWorkParams)
    (hTBandCount : column.descending.length ≤ T.bandCount)
    (hTJobsGeom : ∀ (idx : Fin column.descending.length),
      let j := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      width j.context ≤ T.jobCtxWCap ∧ width j.band.tree.right ≤ T.jobBandWCap)
    (hTStepBound : letI : NeZero (u * v) := ⟨pos.ne'⟩
      let mainAll := mainRecs ++ ((WideReachedQueueArchiveCm.items 1
        (WideAuxJobInputCm.origin rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
        receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record
      ∀ (idx : Fin column.descending.length)
        (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
        (bCanon : ShiftedBandPlanBundle setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
          (canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp)
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt))
          mainAll (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems)),
        CanonicalBandBundlePred column setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp _ _
          (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems) bCanon →
        (pastItems ++ frontItems).length ≤ bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val →
        (∀ it ∈ pastItems ++ frontItems, it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
          ∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) →
        ∃ (P : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams),
          Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstJob.lower firstJob.upper bCanon P ∧
          Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap P ≤ T.workCap ∧
          (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows frontItems)).length ≤ T.itemsStreamCap ∧
          (∀ (bOut : BandReadOut),
            Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
              (m := setupOut.groupedPool.aTailGrp.length)
              (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
              (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
              (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
                (column.descending[idx.val]'idx.isLt)) bOut →
            bOut.items.length ≤ bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val * (3 * (u * v).size + 1) →
            (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).length ≤ T.itemsStreamCap ∧
            (ReachedNarrowMultiRuleFramesCm.certificates bOut.multis).length ≤ T.keysPerBandCap ∧
            (∀ it ∈ bOut.items, NarrowOddCertificateSurveyCm.oneFee it ≤ P.surveyOneFeeCap) ∧
            (∀ it ∈ bOut.items, width (CorrectedArchiveFrameCm.frame it.job) ≤ P.frameWCap)) ∧
          (let j := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
              (column.descending[idx.val]'idx.isLt)
           let info := HistoryOpenedBandCm.metadata j mainAll
              (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems)
           let req := HistoryOpenedBandCm.requests j mainAll
              (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems)
           (tape (num info.u)).length ≤ T.sizeLenCap ∧ (Emit.stream info.u req 0).length ≤ T.demandsLenCap))
    (fair : Stream) (midN midS : List Bool) (narSum : NarrowAfterWideOut)
    (hNarRead : (adaptiveNarrowReader rh grh room column s.toAdmitted.fresh
      (canonicalBandStepSpecOf rh grh column privateRates margin pos)
      aW mainRecs wideOuts).read midN = some (narSum, midS))
    (hCov : Draw.Covers fair 0 midN)
    (hNoMiss : missed narSum.report = false)
    (hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) setupOut.groupedPool.gs)
    (hRoughCut : ∀ pr : ℕ, pr.Prime → pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (hStepSoundScales : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤ bandJob.lower ∧
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤ bandJob.band.upper ∧
      bandJob.band.lower ≤ bandJob.band.upper ∧
      4 ≤ bandJob.band.bulkSpan ∧
      2 ^ AuxiliaryPrintedScales.bits Coppersmith.kappa_u ((room.narrow : ℝ) - Coppersmith.eta_copp) (u * v) ≤
        bandJob.band.lower) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let psWide := WideMainDemandCm.primes (wideTop (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs
    let wideItems := WideReachedQueueArchiveCm.items 1
      (WideAuxJobInputCm.origin rowCount (u * v)) psWide wideOuts
    let mainAll := mainRecs ++ (wideItems.map receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record
    ∃ (d : TwoPassOddNarrowData (u * v)) (outs : List BandReadOut),
      d.mInst = mInst ∧
      d.j = firstJob ∧
      d.js = restJobs ∧
      midN = (d.front ++ d.back) ++ midS ∧
      d.firstMulti = narSum.firstMulti ∧
      d.laterMulti = narSum.laterMulti ∧
      d.pastEnd = NarrowOddCertificateSurveyCm.rows narSum.pastItems ∧
      d.frontEnd = NarrowOddCertificateSurveyCm.rows narSum.frontItems ∧
      d.firstBad = false ∧
      d.endBad = false ∧
      narSum.pastItems ++ narSum.frontItems = outs.flatMap BandReadOut.items ∧
      narSum.firstMulti ++ narSum.laterMulti = outs.flatMap BandReadOut.multis ∧
      List.Forall₂ (Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
        (m := setupOut.groupedPool.aTailGrp.length)
        (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
        (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)))
        (firstJob :: restJobs) outs ∧
      (let r := buildOddNarrowReach d
       CofinalOddNarrowReachedClockCm.work r ≤ Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap T ∧
       CofinalOddNarrowRunCm.block.Exec mInst
         (CofinalOddNarrowRunCm.returned mInst (CofinalOddNarrowReachedClockCm.done r))
         (d.front ++ d.back) (CofinalOddNarrowReachedClockCm.work r) ∧
       Draw.Covers fair 0 (d.front ++ d.back) ∧
       CofinalOddTwoPassRationalReceiptCm.Finished mainAll
         (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
         firstJob.upper narSum.firstMulti narSum.laterMulti (CofinalOddNarrowReachedClockCm.done r)) ∧
      (∀ mRule ∈ narSum.firstMulti ++ narSum.laterMulti,
        CofinalOddIndexedColumnRunCm.Raw
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v)) mRule) := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  subst hRowCountEq
  let cg := Link1AcceptedClosure.production_character_grh grh
  let psWide := WideMainDemandCm.primes (wideTop (u * v))
    (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs
  let wideItems := WideReachedQueueArchiveCm.items 1
    (WideAuxJobInputCm.origin (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length (u * v)) psWide wideOuts
  let wideRecs := (wideItems.map receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record
  let mainAll := mainRecs ++ wideRecs
  have hWideRecsLen : wideRecs.length ≤ 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v) := by
    have hItemsLen : ∀ (occ i : ℕ) (ps : List ℕ) (os : List (Outcome (u * v) Word)),
        os.length = ps.length → (WideReachedQueueArchiveCm.items occ i ps os).length = ps.length := by
      intro occ i ps
      induction ps generalizing i with
      | nil => intro os hos; cases os <;> simp_all [WideReachedQueueArchiveCm.items]
      | cons p pt ih =>
        intro os hos
        cases os with
        | nil => simp at hos
        | cons o ot =>
          simp only [WideReachedQueueArchiveCm.items, List.length_cons]
          exact congrArg (· + 1) (ih (i + 1) ot (by simpa using hos))
    have h1 : wideRecs.length = psWide.length := by
      dsimp only [wideRecs, wideItems]
      rw [List.length_map, List.length_map, hItemsLen 1 _ psWide wideOuts hWideLen]
    rw [h1]
    have hPs : psWide.length ≤ mainRecs.length * mainKeysCap (u * v) := by
      let dummyJob : Job := {
        lower := wideTop (u * v)
        upper := FifthOwnRationalPopulation.rationalCutoff (u * v)
        band := ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩ }
      have h1 := band_keys_length_le_of_bounds dummyJob
        mainRecs [] [] (mainKeysCap (u * v)) 0 (fun r hr => hMainKeys _ _ r hr) (by simp)
      simp only [List.length_nil, Nat.add_zero, Nat.zero_mul] at h1
      have hReqEq : psWide =
          BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests dummyJob mainRecs [] []) := by
        simp [psWide, dummyJob, WideMainDemandCm.primes, WideMainDemandCm.demand, HistoryOpenedBandCm.requests,
          HistoryDemandNumberedCm.requests, CorrectedPublicLowerDemandCm.requests]
      rw [hReqEq]
      exact h1
    exact hPs.trans (Nat.mul_le_mul_right _ hMainLen)
  have hAllLen : (firstJob :: restJobs).length = column.descending.length := by
    rw [hJobsEq, List.length_map]
  let Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop :=
    fun j pastItems frontItems =>
      (pastItems ++ frontItems).length ≤ bandItemsCap privateRates mainKeysCap wideWordCap (u * v) j ∧
      (∀ it ∈ pastItems ++ frontItems,
        it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
        ∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime)
  have hInv0 : Inv 0 [] [] := ⟨by simp [bandItemsCap], by simp⟩
  let stepReader : Fin column.descending.length →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut :=
    fun idx pastItems frontItems =>
      Wave3GConcreteGoldenAdaptiveNarrowCm.concreteAdaptiveBandStep rh grh room column s.toAdmitted.fresh
        (canonicalBandStepSpecOf rh grh column privateRates margin pos) aW mainRecs wideOuts idx pastItems frontItems
  have hExecStep : Wave3GConcreteGoldenSingleBandWorkCm.GuardedShiftedAdaptiveExecBounded
      (mSlot := setupOut.groupedPool.aTailGrp.length)
      (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
      (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
      stepReader Inv mainAll seedInst (fun _ => []) sGrp [] (firstJob :: restJobs) hAllLen T := by
    refine ⟨hTBandCount, fun idx => ?_, fun idx remJobs pastItems frontItems firstKeys laterKeys provenance beforeMiss w bOut coins
        hInv hRead hCovStep hNoMissStep => ?_⟩
    · have hJobAt : (firstJob :: restJobs)[idx.val]'(idx.isLt.trans_eq hAllLen.symm) =
          ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt) := by
        simp only [hJobsEq, List.getElem_map]
      rw [hJobAt]; exact hTJobsGeom idx
    have hJobAt : (firstJob :: restJobs)[idx.val]'(idx.isLt.trans_eq hAllLen.symm) =
        ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
          (column.descending[idx.val]'idx.isLt) := by
      simp only [hJobsEq, List.getElem_map]
    rw [hJobAt]
    let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
      (column.descending[idx.val]'idx.isLt)
    let past := NarrowOddCertificateSurveyCm.rows pastItems
    let front := NarrowOddCertificateSurveyCm.rows frontItems
    obtain ⟨hBB, hBRC, hBAC, hBHC, hKF, hHiM, h4M, hMN, hD3, hPN, hSrcM, hS4,
      hSrcR, hBlkR, hSpanM, hNCube, hRCube, hSpB⟩ := hSide idx
    have hKeysPrime : ∀ p ∈ BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests
        bandJob (mainRecs ++ ((WideReachedQueueArchiveCm.items 1
          (WideAuxJobInputCm.origin (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length (u * v))
          (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)
          wideOuts).map receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record)
        past front), p.Prime := by
      intro p hp
      obtain ⟨row, hRow, hpRow⟩ := (BandDemandTargetMountCm.key_mem _ p).mp hp
      rcases List.mem_append.mp hRow with hMain | hPub
      · obtain ⟨r, hrMem, rfl⟩ := List.mem_map.mp hMain
        have hrInAll : r ∈ mainAll := hrMem
        cases hOut : r.2 with
        | failed => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut] at hpRow
        | factor _ _ => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut] at hpRow
        | row recs =>
          simp only [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut,
            PrivateDescendantTagsCm.recordKeys, PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hpRow
          obtain ⟨rec, hRecIn, atom, hAtomIn, hMem⟩ := hpRow
          obtain ⟨e, he⟩ := ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hMem).2.2
          rcases List.mem_append.mp hrInAll with hrM | hrW
          · exact hMainPrimes r.1 recs (by rw [← hOut]; exact hrM) rec hRecIn atom hAtomIn (p, e) he
          · exact hWidePrimes r.1 recs (by rw [← hOut]; exact hrW) rec hRecIn atom hAtomIn (p, e) he
      · obtain ⟨pub, hPubMem, rfl⟩ := List.mem_map.mp hPub
        have hInPF : pub ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
          simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hPubMem
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hInPF
        unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels at hpRow
        obtain ⟨e, he⟩ := ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hpRow).2.2
        exact (hInv.2 it hit).2 (p, e) he
    obtain ⟨bCanon, hPred, hSpecEq⟩ :=
      canonicalBandStepSpecOf_of_opened room pos descEq setupOut hMatch aW hAPfx hAGs hAWord
        mainRecs wideOuts idx pastItems frontItems
        hBB hBRC hBAC hBHC hKF hHiM h4M hMN hD3 hPN hSrcM hS4 hGrpAddr hGrpCoeff hSpB
        (by simpa only [List.map_map, Function.comp_def] using hKeysPrime)
    have hPsLeTasks : (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)).length ≤
        bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
      have hK := band_keys_length_le_split bandJob mainRecs wideRecs pastItems frontItems
        (mainKeysCap (u * v)) (wideWordCap (u * v)) (3 * (u * v).size)
        (fun r hr => hMainKeys _ _ r hr)
        (fun r hr => hWideKeys _ _ r hr)
        (fun it hit => (hInv.2 it hit).1)
      have hItemLen : pastItems.length + frontItems.length ≤
          bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
        simpa only [List.length_append] using hInv.1
      have hM1 := Nat.mul_le_mul_right (mainKeysCap (u * v)) hMainLen
      have hW1 := Nat.mul_le_mul_right (wideWordCap (u * v)) hWideRecsLen
      have hI1 := Nat.mul_le_mul_right (3 * (u * v).size) hItemLen
      dsimp only [mainAll, past, front, bandTasksCap]
      omega
    have hWsLeTasks : (BandTargetWindowFramesCm.windows bandJob.band
        (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front))).length ≤
        bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
      simpa only [BandTargetWindowFramesCm.windows, List.length_map] using hPsLeTasks
    obtain ⟨hTix, hAllowLe⟩ := hAllow idx past front bCanon hPred hWsLeTasks
    obtain ⟨P, hPFit, hPWorkLe, hFrontStreamLe, hBOutBounds, hSzDemLe⟩ :=
      hTStepBound idx pastItems frontItems bCanon hPred hInv.1 hInv.2
    have hReadShell : (singleBandShellReader rh cg bCanon.spec).read coins = some (bOut, []) := by
      have hSp := step_bandJob_specs room column margin (u * v) pos descEq idx
      simp only [List.getElem_map] at hSp
      obtain ⟨hStepMem, hBandLo, hBandHi, hBandSrcSpan, hBandBlkSpan, _, hBandAlg, hBandAnc, hBandHt, hBandFast⟩ := hSp
      obtain ⟨hY0Lo, hY0Anc, hAlgLeAnc, hBlkGe4, h2ELeAlg⟩ := hStepSoundScales idx
      obtain ⟨hOutsEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSrcCompW, hEvComp, hOdComp, _, _⟩ := hPred
      have hAccCanon : AcceptedFieldArchiveCm.accepted bCanon.outsGrp =
          setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp := by
        rw [hOutsEq]; exact setupOut.groupedPool.hGroupedFields
      have hMainAllPrimes : WideReachedStockLiveCm.RationalPrimes mainAll := by
        intro a recs hMem rec hRecIn atom hAtomIn pe hPe
        rcases List.mem_append.mp hMem with hM | hW
        · exact hMainPrimes a recs hM rec hRecIn atom hAtomIn pe hPe
        · exact hWidePrimes a recs hW rec hRecIn atom hAtomIn pe hPe
      have hPubPrimes : ∀ pub ∈ past ++ front,
          ∀ p ∈ CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper pub, p.Prime := by
        intro pub hPub p hp
        have hInPF : pub ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
          simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hPub
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hInPF
        unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels at hp
        obtain ⟨e, he⟩ := ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hp).2.2
        exact (hInv.2 it hit).2 (p, e) he
      have hSound := stepPrimeCleanHit_implies_band_no_miss setupOut hRoughCut hCleanGs _ hStepMem
        bCanon hAccCanon
        (fun idxW h1 h2 => by
          obtain ⟨pl, hps, hComp, _⟩ := hSrcCompW idxW h1 h2
          exact ⟨pl, hps, hComp⟩)
        hEvComp hOdComp
        hBandLo hBandHi hBandAlg hBandAnc hBandSrcSpan hBandBlkSpan hBandHt hBandFast
        hY0Lo hY0Anc hBHC hAlgLeAnc hSrcR hBlkR hBlkGe4
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hSrcM)
        (le_trans (le_max_right _ _) (by rw [← hBandHt]; exact hSpanM))
        hMN hD3 hPN hGrpCoeff h2ELeAlg hHiM hMainAllPrimes hPubPrimes
      have hStepEq := Wave3GConcreteGoldenAdaptiveNarrowCm.concreteAdaptiveBandStep_eq_on_clean
        rh grh room column s.toAdmitted.fresh
        (canonicalBandStepSpecOf rh grh column privateRates margin pos)
        aW mainRecs wideOuts idx pastItems frontItems bCanon.spec
        hSpecEq (by rwa [hAGs]) hTix hAllowLe hSound
      dsimp only [stepReader] at hRead
      rwa [hStepEq] at hRead
    let bPhys := shiftedBandPlanBundle_transportStore hSGrpArch hSGrpHdr hSGrpBook bCanon
    have hSpecSame : bPhys.spec = bCanon.spec := rfl
    rw [← hSpecSame] at hReadShell
    have hPFitPhys : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstJob.lower firstJob.upper bPhys P :=
      { hN := hPFit.hN, hLo := hPFit.hLo, hHi := hPFit.hHi,
        hLsrc := hPFit.hLsrc, hCsrc := hPFit.hCsrc, hRawSrc := hPFit.hRawSrc, hMaxSrc := hPFit.hMaxSrc,
        hLev := hPFit.hLev, hCev := hPFit.hCev, hRawEv := hPFit.hRawEv, hMaxEv := hPFit.hMaxEv,
        hLod := hPFit.hLod, hCod := hPFit.hCod, hRawOd := hPFit.hRawOd, hMaxOd := hPFit.hMaxOd,
        hOrdRowsLen := hPFit.hOrdRowsLen, hOrdCount := hPFit.hOrdCount,
        hHeaderW := hPFit.hHeaderW, hBandW := hPFit.hBandW, hBulkWinW := hPFit.hBulkWinW, hBookW := hPFit.hBookW,
        hOrdRowW := hPFit.hOrdRowW, hOrdFit := hPFit.hOrdFit, hTasksLe := hPFit.hTasksLe,
        hWinW := hPFit.hWinW, hWTarget := hPFit.hWTarget, hPrepWork := hPFit.hPrepWork,
        hSrcPerWin := hPFit.hSrcPerWin.imp fun _ _ ⟨pl, hps, hJ, hG, hL, hR, hF, hW, hWin⟩ =>
          ⟨shiftedWindowPlan_transportStore hSGrpArch hSGrpHdr hSGrpBook pl, hps, hJ, hG, hL, hR, hF, hW, hWin⟩,
        hEvGroups := hPFit.hEvGroups, hEvJsLen := hPFit.hEvJsLen, hEvJsRowFee := hPFit.hEvJsRowFee,
        hEvJsFrame := hPFit.hEvJsFrame, hEvWalkPrice := hPFit.hEvWalkPrice,
        hOdGroups := hPFit.hOdGroups, hOdJsLen := hPFit.hOdJsLen, hOdJsRowFee := hPFit.hOdJsRowFee,
        hOdJsFrame := hPFit.hOdJsFrame, hOdWalkPrice := hPFit.hOdWalkPrice,
        hItemsPerSlot := hPFit.hItemsPerSlot }
    obtain ⟨_, _, _, _, hEvidPre, _⟩ :=
      Wave3GConcreteGoldenNarrowPlanBridgeCm.singleBand_exec_of_shifted_bundle rh cg
        seedInst (fun _ => []) sGrp [] bandJob remJobs mainAll past front firstKeys laterKeys
        provenance beforeMiss firstJob.lower firstJob.upper hSeedLedger bPhys w bOut coins
        hReadShell hCovStep hNoMissStep
    have hAccEq : AcceptedFieldArchiveCm.accepted bPhys.outsGrp =
        setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp := by
      change AcceptedFieldArchiveCm.accepted bCanon.outsGrp = _
      rw [hPred.1]
      exact setupOut.groupedPool.hGroupedFields
    rw [hAccEq] at hEvidPre
    obtain ⟨srcLists, mid1, evCells, mid2, odCells, _, _, _, hAsm⟩ :=
      (Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_read_iff rh cg bPhys.spec coins [] bOut).mp hReadShell
    have hBandHtEq : bandJob.band.height = MGrp (u * v) := by
      have hSp := step_bandJob_specs room column margin (u * v) pos descEq idx
      simp only [List.getElem_map] at hSp
      exact hSp.2.2.2.2.2.2.2.2.1
    have hBnd := band_items_and_factors_bound_of_evidence (m := setupOut.groupedPool.aTailGrp.length)
      (PGrp := setupOut.groupedProbe.PGrp) (bookGrp := setupOut.groupedProbe.bookGrp)
      (acc := setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
      (bandJob := bandJob) (mainAll := mainAll) (past := past) (front := front)
      (maxSrcFields := bPhys.maxSrcFields) (maxEvFields := bPhys.maxEvFields) (maxOdFields := bPhys.maxOdFields)
      (hKeyFit := bPhys.hKeyFit) (srcLists := srcLists) (evCells := evCells) (odCells := odCells)
      bOut (by simpa only [ShiftedBandPlanBundle.spec, hAccEq] using hAsm.symm)
      hEvidPre (by rw [hBandHtEq]; exact hGrpAddr) hGrpCoeff hSrcR hBlkR hSpanM hNCube hRCube
    have hNewLe : bOut.items.length ≤
        bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val * (3 * (u * v).size + 1) :=
      hBnd.2.1.trans (Nat.mul_le_mul_right _ hPsLeTasks)
    have hInvNext : Inv (idx.val + 1) (pastItems ++ frontItems) bOut.items := by
      refine ⟨?_, ?_⟩
      · rw [List.length_append]
        have hOldLe := hInv.1
        dsimp only [bandItemsCap, bandTasksCap] at hOldLe hNewLe ⊢
        omega
      · intro it hit
        rcases List.mem_append.mp hit with hOld | hNew
        · exact hInv.2 it hOld
        · exact hBnd.2.2 it hNew
    obtain ⟨hNewStreamLe, hKeysPerBandLe, hOneFee, hFrameW⟩ := hBOutBounds bOut hEvidPre hNewLe
    obtain ⟨workH, hWorkLe, hBandH, hEvidH, hScanH⟩ :=
      Wave3GConcreteGoldenSingleBandWorkCm.singleBand_exec_of_shifted_bundle_bounded rh cg
        seedInst (fun _ => []) sGrp [] bandJob remJobs mainAll past front firstKeys laterKeys
        provenance beforeMiss firstJob.lower firstJob.upper hSeedLedger bPhys P hPFitPhys w bOut coins
        hReadShell hCovStep hNoMissStep hOneFee hFrameW
    rw [hAccEq] at hEvidH
    let info := HistoryOpenedBandCm.metadata bandJob mainAll past front
    let req := HistoryOpenedBandCm.requests bandJob mainAll past front
    exact ⟨tape (num info.u), Emit.stream info.u req 0, workH,
      hWorkLe.trans hPWorkLe, hFrontStreamLe, hNewStreamLe, hSzDemLe.1, hSzDemLe.2,
      hKeysPerBandLe, hInvNext, hBandH, hEvidH, hScanH⟩
  obtain ⟨d, outs, hdm, hdj, hdjs, hMidEq, hFM, hLM, hPE, hFE, hFB, hEB, hItemsSum, hMultisSum,
    hEvidAll, hWorkNarLe, hExec, hCovNar, hFin⟩ :=
    Wave3GConcreteGoldenSingleBandWorkCm.buildTwoPass_of_guardedAdaptiveRead_bounded
      mInst seedInst (fun _ => []) sGrp [] mainAll
      firstJob restJobs [] fair hDesc0 hContig hAllLen hInv0 hExecStep hStartOn hOutBlankAll
      midN midS narSum hNarRead hCov hNoMiss
  have hRawAll : ∀ mRule ∈ narSum.firstMulti ++ narSum.laterMulti,
      CofinalOddIndexedColumnRunCm.Raw
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v)) mRule := by
    intro mRule hm
    rw [hMultisSum] at hm
    obtain ⟨bOut, hbOutIn, hmIn⟩ := List.mem_flatMap.mp hm
    have hEvidMem : ∀ {js : List Job} {os : List BandReadOut},
        List.Forall₂ (Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
          (m := setupOut.groupedPool.aTailGrp.length)
          (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
          (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js os →
        ∀ o ∈ os, ∃ j ∈ js,
          Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
            (m := setupOut.groupedPool.aTailGrp.length)
            (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
            (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)) j o := by
      intro js os hF
      induction hF with
      | nil => intro _ h; cases h
      | cons hHead _ ih =>
        intro o ho
        rcases List.mem_cons.mp ho with rfl | htl
        · exact ⟨_, List.mem_cons_self, hHead⟩
        · obtain ⟨j, hj, hEv⟩ := ih o htl
          exact ⟨j, List.mem_cons_of_mem _ hj, hEv⟩
    obtain ⟨j, hjMem, hEvJ⟩ := hEvidMem hEvidAll bOut hbOutIn
    have hRawJ := hEvJ.raw mRule hmIn
    rw [hJobsEq] at hjMem
    obtain ⟨spec, hSpecIn, rfl⟩ := List.mem_map.mp hjMem
    obtain ⟨idxV, hIdxLt, hSpecAt⟩ := List.mem_iff_getElem.mp hSpecIn
    have hSp := step_bandJob_specs room column margin (u * v) pos descEq ⟨idxV, hIdxLt⟩
    simp only [List.getElem_map] at hSp
    have hLowEq : (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric spec).band.lower =
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v) := by
      rw [← hSpecAt]; exact hSp.2.2.2.2.2.2.1
    rwa [hLowEq] at hRawJ
  exact ⟨d, outs, hdm, hdj, hdjs, hMidEq, hFM, hLM, hPE, hFE, hFB, hEB, hItemsSum, hMultisSum,
    hEvidAll, ⟨hWorkNarLe, hExec, hCovNar, hFin⟩, hRawAll⟩

theorem wideQueue_item_hit {N : ℕ} (c : RelaxedDispatchCm.Mount N) :
    ∀ (ps : List ℕ) (ord : ℕ) (coins tail : List Bool) (outs : List (Outcome N Word)),
      (WideReachedQueueBookCm.reader c ps).read coins = some (outs, tail) →
      ∀ it ∈ WideReachedQueueArchiveCm.items 1 ord ps outs,
        it.occurrence = 1 ∧
        ∀ w, it.reply = .row w → ∃ bits rem, c.top it.prime bits = some (.row w, rem) := by
  intro ps
  induction ps with
  | nil =>
    intro ord coins tail outs hRead it hit
    simp only [WideReachedQueueBookCm.reader, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    rcases hRead with ⟨rfl, _⟩
    simp [WideReachedQueueArchiveCm.items] at hit
  | cons q qs ih =>
    intro ord coins tail outs hRead it hit
    unfold WideReachedQueueBookCm.reader FairCursorLaw.mapped at hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨o, mid1, hRoot, hRest⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest
    obtain ⟨os, mid2, hQs, hDone⟩ := hRest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    rcases hDone with ⟨rfl, rfl⟩
    simp only [WideReachedQueueArchiveCm.items, List.mem_cons] at hit
    rcases hit with rfl | htl
    · refine ⟨rfl, fun w hw => ?_⟩
      dsimp only at hw
      subst hw
      rw [RelaxedTerminalReaderCm.root_eq] at hRoot
      exact ⟨coins, mid1, hRoot⟩
    · exact ih (ord + 1) mid1 mid2 os hQs it htl

theorem orderedCoverage_of_finished_and_wide {N base narrowLo top ord rowCount : ℕ}
    (hBaseLe : base ≤ narrowLo)
    {c : RelaxedDispatchCm.Mount N}
    (hRetimed : c.rational ≤ top)
    {ps : List ℕ} {coins tail : List Bool} {outs : List (Outcome N Word)}
    (hQueue : (WideReachedQueueBookCm.reader c ps).read coins = some (outs, tail))
    {mainRecs : List (Record N)}
    {firstMulti laterMulti : List Multi} {done : Store NarrowOddHistoryTwoPassCm.Tape Cell}
    (hFin : CofinalOddTwoPassRationalReceiptCm.Finished
      (mainRecs ++ (WideReachedQueueArchiveCm.items 1 ord ps outs).map
        (fun it => (receiptOfWideItem it).record))
      base top firstMulti laterMulti done)
    (report : List Bool) :
    PairedBandRuleSemanticsCm.OrderedCoverage narrowLo
      (WideCompletionGateCm.eligible report
        (WideReachedQueueArchiveCm.rules (WideReachedQueueArchiveCm.items 1 ord ps outs)) ++
        ReachedNarrowMultiRuleFramesCm.rules rowCount (firstMulti ++ laterMulti)) := by
  let wideItems := WideReachedQueueArchiveCm.items 1 ord ps outs
  let mainAll := mainRecs ++ wideItems.map (fun it => (receiptOfWideItem it).record)
  let narRules := ReachedNarrowMultiRuleFramesCm.rules rowCount (firstMulti ++ laterMulti)
  have hNarOrd : PairedBandRuleSemanticsCm.OrderedCoverage base narRules :=
    CofinalOddLiveRationalOrderCm.ordered_narrow hFin.1 rowCount
  have hPrep : ∀ (ws : List (OrderedPhysicalPeelCm.Rule StampedAtom)),
      (∀ r ∈ ws, ∀ e ∈ r.2, PairedBandRuleSemanticsCm.Covered base narRules e.1) →
      PairedBandRuleSemanticsCm.OrderedCoverage base (ws ++ narRules) := by
    intro ws hReach
    induction ws with
    | nil => exact hNarOrd
    | cons r rs ih =>
      refine ⟨?_, ih (fun r' hr' => hReach r' (List.mem_cons_of_mem _ hr'))⟩
      intro e he
      rcases hReach r List.mem_cons_self e he with hOk | ⟨pRule, hLater, hEq⟩
      · exact Or.inl hOk
      · exact Or.inr ⟨pRule, List.mem_append_right rs hLater, hEq⟩
  have hBaseOrd : PairedBandRuleSemanticsCm.OrderedCoverage base
      (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++ narRules) := by
    refine hPrep _ (fun r hrAct e he => ?_)
    have hrInRules : r ∈ WideReachedQueueArchiveCm.rules wideItems := by
      unfold WideCompletionGateCm.eligible at hrAct
      split at hrAct
      · cases hrAct
      · exact hrAct
    obtain ⟨it, hitMem, hRuleEq⟩ := List.mem_filterMap.mp hrInRules
    cases hRep : it.reply with
    | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hRuleEq
    | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hRuleEq
    | row w =>
      simp only [WideReachedQueueArchiveCm.Item.rule, hRep, Option.some.injEq] at hRuleEq
      obtain ⟨hOcc1, hHitFn⟩ := wideQueue_item_hit c ps ord coins tail outs hQueue it hitMem
      obtain ⟨bits, rem, hTopHit⟩ := hHitFn w hRep
      let hitW : WideNarrowPeelingCm.Hit c 1 := ⟨it.ordinal, it.prime, w, bits, rem, hTopHit⟩
      have hrEqHit : r = hitW.rule := by
        rw [← hRuleEq]
        unfold WideNarrowPeelingCm.Hit.rule
        dsimp only [hitW]
        rw [hOcc1]
      rw [hrEqHit] at he
      rcases e with ⟨(k | _), z⟩
      · cases k with
        | sign => exact Or.inl trivial
        | denominator => exact Or.inl trivial
        | prime p =>
          by_cases hSmall : p ≤ base
          · exact Or.inl hSmall
          · have hBelow : p ≤ top :=
              (WideRelaxedAuxSourceCm.low c hitW.prime 1 hitW.ordinal hitW.reached he).trans hRetimed
            obtain ⟨a, haInW, exp, hFacIn⟩ := WideNarrowPeelingCm.factor_origin hitW he
            have hRecEq : (receiptOfWideItem it).record = (it.ordinal, .row [((it.prime, 1), w)]) := by
              unfold receiptOfWideItem WideNarrowReceiptCm.Receipt.record
              simp [WideNarrowReceiptCm.group, hRep]
            have hRecMem : (it.ordinal, .row [((it.prime, 1), w)]) ∈ mainAll := by
              rw [← hRecEq]
              exact List.mem_append_right _ (List.mem_map_of_mem hitMem)
            have hMainOff : HistoryDemandClosureCm.MainOffered mainAll p := by
              refine ⟨(it.ordinal, .row [((it.prime, 1), w)]), hRecMem, ?_⟩
              change p ∈ PrivateDescendantTagsCm.recordKeys 0 p [((it.prime, 1), w)]
              exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self, List.mem_flatMap.mpr ⟨a, haInW,
                (BandLowerDependenciesCm.prime_mem 0 p p a.rational).mpr ⟨by omega, le_rfl, exp, hFacIn⟩⟩⟩
            obtain ⟨m, hmIn, hmPar⟩ := CofinalOddLiveRationalOrderCm.eventual hFin.1 p
              (Or.inl hMainOff) (Nat.lt_of_not_ge hSmall) hBelow
            obtain ⟨r', hr'In, hr'Eq⟩ := CofinalOddLiveRationalOrderCm.rule_parent (i := rowCount) hmIn
            exact Or.inr ⟨r', hr'In, by rw [hr'Eq, hmPar]⟩
      · exact Or.inl trivial
  exact orderedCoverage_mono_base hBaseLe hBaseOrd

/-! ### Section 2. `ledgersWorkCap_rate_wideBaseSz` & `driverWorkCap_rate_wideBaseSz` -/

theorem nat_size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  have hx : x < 2 ^ (x.size + y.size) :=
    (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : y < 2 ^ (x.size + y.size) :=
    (Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.size_le.mpr
  rw [pow_succ']
  omega

/-- Variant of `PrivateMixedLedgersCm.ledgersWorkCap_rate` requiring `Rate 0` on
`(B N x).wideBase.size` instead of `Rate b` on `(B N x).wideBase` (essential because
`wideBase = WideAuxJobInputCm.origin rowCount N` has `Rate (2 * B privateRates)` while its
`.size` has `Rate 0`!). -/
theorem ledgersWorkCap_rate_wideBaseSz {X : ℕ → Type}
    (B : ∀ N, X N → PrivateMixedLedgersCm.LedgersBounds) (a b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hb3η : b + 3 * η ≤ a)
    (hOrig : Rate b (fun N x => (B N x).origCount))
    (hRet : Rate b (fun N x => (B N x).retCount))
    (hRawW : Rate 0 (fun N x => (B N x).rawW))
    (hCtxW : Rate η (fun N x => (B N x).ctxW))
    (hJobW : Rate 0 (fun N x => (B N x).jobW))
    (hOutW : Rate 0 (fun N x => (B N x).outW))
    (hOidW : Rate 0 (fun N x => (B N x).oidW))
    (hSkelW : Rate 0 (fun N x => (B N x).skelW))
    (hWideLen : Rate b (fun N x => (B N x).wideLen))
    (hNarLen : Rate b (fun N x => (B N x).narrowLen))
    (hWideCells : Rate b (fun N x => (B N x).wideCells))
    (hNarCells : Rate b (fun N x => (B N x).narrowCells))
    (hPeelLim : Rate 0 (fun N x => (B N x).peelLimit))
    (hRepLen : Rate 0 (fun N x => (B N x).reportLen))
    (hOutEnt : Rate 0 (fun N x => (B N x).outEntries))
    (hAtomCap : Rate 0 (fun N x => (B N x).atomCap))
    (hRatEnt : Rate 0 (fun N x => (B N x).ratEntries))
    (hOrdCap : Rate 0 (fun N x => (B N x).ordCap))
    (hAtomExp : Rate 0 (fun N x => (B N x).atomExpCap))
    (hRatKey : Rate 0 (fun N x => (B N x).ratKeyCap))
    (hRatExp : Rate 0 (fun N x => (B N x).ratExpCap))
    (hBaseSz : Rate 0 (fun N x => (B N x).baseSz))
    (hWideBaseSz : Rate 0 (fun N x => (B N x).wideBaseSz))
    (hWideBaseActualSz : Rate 0 (fun N x => (B N x).wideBase.size))
    (hArcLen : Rate b (fun N x => (B N x).arcLen))
    (hArcW : Rate 0 (fun N x => (B N x).arcW))
    (hMixTreeW : Rate η (fun N x => (B N x).mixedTreeW))
    (hMixCost : Rate η (fun N x => (B N x).mixedCostMax))
    (hMixSteps : Rate η (fun N x => (B N x).mixedStepsMax))
    (hMaxFlag : Rate 0 (fun N x => (B N x).maxFlagLen))
    (hExpFrameW : Rate 0 (fun N x => (B N x).expFrameW)) :
    Rate a (fun N x => PrivateMixedLedgersCm.ledgersWorkCap (B N x)) := by
  open PrivateMixedLedgersCm in
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  have hηa : η ≤ a := by linarith
  have hQ : Rate b (fun N x => capQ (B N x)) := hRet.right hAtomCap
  have hQSz : Rate 0 (fun N x => (capQ (B N x)).size) := hQ.size
  have hArcSz : Rate 0 (fun N x => (B N x).arcLen.size) := hArcLen.size
  have hOrig1Sz : Rate 0 (fun N x => ((B N x).origCount + 1).size) :=
    (hOrig.add ((Rate.c 1).widen hb)).size
  have hW : Rate 0 (fun N x => capW (B N x)) := by
    have hLeftSz : Rate 0 (fun N x => ((B N x).arcLen + capQ (B N x) + 1).size) :=
      ((hArcLen.add hQ).add ((Rate.c 1).widen hb)).size
    exact ((hLeftSz.add hWideBaseActualSz).add (Rate.c 1)).mono
      (Eventually.of_forall fun N x => by
        unfold capW
        have hEq : (B N x).arcLen + capQ (B N x) + (B N x).wideBase + 1 =
            ((B N x).arcLen + capQ (B N x) + 1) + (B N x).wideBase := by omega
        rw [hEq]
        exact nat_size_add_le _ _)
  have hWSz : Rate 0 (fun N x => (capW (B N x)).size) := hW.size
  have hOrdW : Rate 0 (fun N x => capOrdersW (B N x)) :=
    (((Rate.c 4).left hBaseSz).add ((Rate.c 4).left hWideBaseSz)).add (Rate.c 3)
  have hSmallCtxW : Rate η (fun N x => capSmallCtxW (B N x)) :=
    ((hOrdW.widen hη).add hMixTreeW).add ((Rate.c 1).widen hη)
  have hM1 : Rate 0 (fun N x => capM1 (B N x)) := by
    have hIn : Rate 0 (fun N x => 40 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (capQ (B N x)).size + 180) :=
      ((((Rate.c 40).left hBaseSz).add ((Rate.c 40).left hWideBaseSz)).add
        ((Rate.c 15).left hQSz)).add (Rate.c 180)
    have h1 : Rate 0 (fun N x => 2 * ((B N x).atomCap * (40 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (capQ (B N x)).size + 180))) :=
      (Rate.c 2).left (hAtomCap.left hIn)
    exact ((((h1.add hSkelW).add ((Rate.c 4).left hBaseSz)).add
      ((Rate.c 4).left hWideBaseSz)).add ((Rate.c 4).left hQSz)).add (Rate.c 90)
  have hM2 : Rate 0 (fun N x => capM2 (B N x)) :=
    (hArcW.add ((Rate.c 15).left hArcSz)).add (Rate.c 25)
  have hM3 : Rate 0 (fun N x => capM3 (B N x)) := by
    have hW1 : Rate 0 (fun N x => capW (B N x) * (15 * (capW (B N x)).size + 45)) :=
      hW.left (((Rate.c 15).left hWSz).add (Rate.c 45))
    exact ((((Rate.c 40).left hArcW).add hW1).add
      ((Rate.c 15).left hArcSz)).add (((Rate.c 4).left hWSz).add (Rate.c 90))
  have hM4 : Rate 0 (fun N x => capM4 (B N x)) := by
    have hW1 : Rate 0 (fun N x => capW (B N x) * (15 * (capW (B N x)).size + 45)) :=
      hW.left (((Rate.c 15).left hWSz).add (Rate.c 45))
    have hIn : Rate 0 (fun N x => 150 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (B N x).ordCap +
        15 * (capQ (B N x)).size + 2 * (capW (B N x) * (15 * (capW (B N x)).size + 45)) + 300) :=
      ((((((Rate.c 150).left hBaseSz).add ((Rate.c 40).left hWideBaseSz)).add
        ((Rate.c 15).left hOrdCap)).add ((Rate.c 15).left hQSz)).add ((Rate.c 2).left hW1)).add (Rate.c 300)
    have h1 : Rate 0 (fun N x => 2 * ((B N x).atomCap * (150 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (B N x).ordCap +
        15 * (capQ (B N x)).size + 2 * (capW (B N x) * (15 * (capW (B N x)).size + 45)) + 300))) :=
      (Rate.c 2).left (hAtomCap.left hIn)
    exact (((((h1.add hSkelW).add ((Rate.c 4).left hBaseSz)).add
      ((Rate.c 4).left hWideBaseSz)).add ((Rate.c 4).left hWSz)).add ((Rate.c 4).left hQSz)).add (Rate.c 90)
  have hRowVis : Rate η (fun N x => capRowVisits (B N x)) := by
    have hA1 : Rate 0 (fun N x => 85 * ((B N x).baseSz + (B N x).wideBaseSz + (B N x).ordCap + 1)) :=
      (Rate.c 85).left (((hBaseSz.add hWideBaseSz).add hOrdCap).add (Rate.c 1))
    have hA2 : Rate η (fun N x => (B N x).mixedCostMax + (B N x).mixedStepsMax + 525 * (B N x).atomExpCap + 120) := by
      have h3 : Rate 0 (fun N x => 525 * (B N x).atomExpCap + 120) :=
        ((Rate.c 525).left hAtomExp).add (Rate.c 120)
      exact ((hMixCost.add hMixSteps).add (h3.widen hη)).mono (Eventually.of_forall fun _ _ => by omega)
    have hA3 : Rate 0 (fun N x => 22 * (B N x).maxFlagLen + 100) :=
      ((Rate.c 22).left hMaxFlag).add (Rate.c 100)
    have hFl : Rate η (fun N x => (B N x).atomCap * (85 * ((B N x).baseSz + (B N x).wideBaseSz + (B N x).ordCap + 1) +
        ((B N x).mixedCostMax + (B N x).mixedStepsMax + 525 * (B N x).atomExpCap + 120) + 22 * (B N x).maxFlagLen + 100) + 12) := by
      have hSum := ((hA1.widen hη).add hA2).add (hA3.widen hη)
      exact (hAtomCap.left hSum).add ((Rate.c 12).widen hη)
    have hRt : Rate 0 (fun N x => (B N x).ratEntries * ((B N x).ratKeyCap + 525 * (B N x).ratExpCap + 110) + 10) := by
      have hIn : Rate 0 (fun N x => (B N x).ratKeyCap + 525 * (B N x).ratExpCap + 110) :=
        (hRatKey.add ((Rate.c 525).left hRatExp)).add (Rate.c 110)
      exact (hRatEnt.left hIn).add (Rate.c 10)
    have hTail : Rate 0 (fun N x => 40 * (B N x).expFrameW + 80) :=
      ((Rate.c 40).left hExpFrameW).add (Rate.c 80)
    exact (hFl.add (hRt.widen hη)).add (hTail.widen hη)
  have hM5 : Rate η (fun N x => capM5 (B N x)) := by
    have h1 : Rate 0 (fun N x => (B N x).atomCap * ((B N x).arcW + 2)) :=
      hAtomCap.left (hArcW.add (Rate.c 2))
    exact ((((hRowVis.add (hSkelW.widen hη)).add (h1.widen hη)).add hSmallCtxW).add
      (hExpFrameW.widen hη)).add ((Rate.c 10).widen hη)
  have hSel : Rate b (fun N x => capSelectFee (B N x)) := by
    have hIn : Rate 0 (fun N x => 5 * (B N x).rawW + 2 * ((B N x).origCount + 1).size + 25) :=
      (((Rate.c 5).left hRawW).add ((Rate.c 2).left hOrig1Sz)).add (Rate.c 25)
    exact (hOrig.right hIn).add ((Rate.c 25).widen hb)
  have hMount : Rate b (fun N x => capMountFee (B N x)) := by
    have h1 : Rate b (fun N x => (B N x).retCount * ((B N x).rawW + 1)) :=
      hRet.right (hRawW.add (Rate.c 1))
    exact ((Rate.c 4).left h1).add ((Rate.c 10).widen hb)
  have hPeelAll : Rate a (fun N x => capPeelAllFee (B N x)) := by
    let rRow := max b (3 * η)
    have hbr : b ≤ rRow := le_max_left _ _
    have h3ηr : 3 * η ≤ rRow := le_max_right _ _
    have h0r : 0 ≤ rRow := le_trans hb hbr
    have hηr : η ≤ rRow := by linarith
    have hUnwrap : Rate (3 * η) (fun N x => TreeIO.cubic unwrap
        (40 * ((B N x).ctxW + (B N x).rawW + 1) + 40 * (B N x).rawW + 45)) := by
      have h1 : Rate η (fun N x => 40 * ((B N x).ctxW + (B N x).rawW + 1)) :=
        (Rate.c 40).left ((hCtxW.add (hRawW.widen hη)).add ((Rate.c 1).widen hη))
      have h2 : Rate 0 (fun N x => 40 * (B N x).rawW + 45) :=
        ((Rate.c 40).left hRawW).add (Rate.c 45)
      have hArg : Rate η (fun N x => 40 * ((B N x).ctxW + (B N x).rawW + 1) + 40 * (B N x).rawW + 45) :=
        (h1.add (h2.widen hη)).mono (Eventually.of_forall fun _ _ => by omega)
      exact (TreeIO.cubic_rate unwrap hArg).widen (by linarith)
    have hJobB : Rate 0 (fun N x => TreeIO.cubic RetainedMainSignedJobCm.program
        (40 * (B N x).rawW + 40 * (B N x).jobW + 60)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).rawW + 40 * (B N x).jobW + 60) :=
        (((Rate.c 40).left hRawW).add ((Rate.c 40).left hJobW)).add (Rate.c 60)
      exact (TreeIO.cubic_rate RetainedMainSignedJobCm.program hArg).widen (by norm_num)
    have hProjB : Rate 0 (fun N x => TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil)
        (40 * (B N x).jobW + 40 * (B N x).jobW + 45)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).jobW + 40 * (B N x).jobW + 45) :=
        (((Rate.c 40).left hJobW).add ((Rate.c 40).left hJobW)).add (Rate.c 45)
      exact (TreeIO.cubic_rate _ hArg).widen (by norm_num)
    have hFstB : Rate 0 (fun N x => TreeIO.cubic fstOnly (40 * (B N x).jobW + 40 * (B N x).oidW + 45)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).jobW + 40 * (B N x).oidW + 45) :=
        (((Rate.c 40).left hJobW).add ((Rate.c 40).left hOidW)).add (Rate.c 45)
      exact (TreeIO.cubic_rate fstOnly hArg).widen (by norm_num)
    have hSplitB : Rate 0 (fun N x => TreeIO.cubic ExpandedSignedSplitCm.program
        (40 * (B N x).outW + 40 * (B N x).skelW + 70 * (B N x).outEntries + 60)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).outW + 40 * (B N x).skelW + 70 * (B N x).outEntries + 60) :=
        ((((Rate.c 40).left hOutW).add ((Rate.c 40).left hSkelW)).add
          ((Rate.c 70).left hOutEnt)).add (Rate.c 60)
      exact (TreeIO.cubic_rate ExpandedSignedSplitCm.program hArg).widen (by norm_num)
    have hPeelGate : Rate b (fun N x => 5 * (B N x).wideCells +
        Walk.price OrderedPhysicalPeelCm.program (B N x).peelLimit ((B N x).wideLen + (B N x).narrowLen) + 15) := by
      have hWalk : Rate b (fun N x => Walk.price OrderedPhysicalPeelCm.program
          (B N x).peelLimit ((B N x).wideLen + (B N x).narrowLen)) :=
        Walk.price_rate OrderedPhysicalPeelCm.program hPeelLim (hWideLen.add hNarLen)
      have h5W : Rate b (fun N x => 5 * (B N x).wideCells) := (Rate.c 5).left hWideCells
      exact (h5W.add hWalk).add ((Rate.c 15).widen hb)
    have hRowRate : Rate rRow (fun N x => capPeelRowFee (B N x)) := by
      have hPart1 : Rate rRow (fun N x => 2 * (B N x).rawW + 2 * (B N x).ctxW) :=
        (((Rate.c 2).left hRawW).widen h0r).add (((Rate.c 2).left hCtxW).widen hηr)
      have hPart2 : Rate rRow (fun N x => 4 * (B N x).rawW + 3 * (B N x).narrowCells) :=
        (((Rate.c 4).left hRawW).widen h0r).add (((Rate.c 3).left hNarCells).widen hbr)
      have hPart3 : Rate 0 (fun N x => 12 * (B N x).jobW + 12 * (B N x).outW + 5 * (B N x).reportLen +
          6 * (B N x).oidW + 5 * (B N x).skelW + 150) :=
        ((((((Rate.c 12).left hJobW).add ((Rate.c 12).left hOutW)).add
          ((Rate.c 5).left hRepLen)).add ((Rate.c 6).left hOidW)).add ((Rate.c 5).left hSkelW)).add (Rate.c 150)
      have hTot := (((((((hPart1.add (hUnwrap.widen h3ηr)).add hPart2).add (hJobB.widen h0r)).add
        (hProjB.widen h0r)).add (hPeelGate.widen hbr)).add (hFstB.widen h0r)).add
        (hSplitB.widen h0r)).add (hPart3.widen h0r)
      exact hTot.mono (Eventually.of_forall fun _ _ => by simp only [capPeelRowFee]; omega)
    have hMul := hRet.mul hRowRate
    have hSumR : b + rRow ≤ a := by
      simp only [rRow, add_max]
      exact max_le (by linarith) (by linarith)
    exact ((hMul.widen hSumR).add ((Rate.c 1).widen ha)).mono
      (Eventually.of_forall fun _ _ => by simp [capPeelAllFee])
  have hPost : Rate a (fun N x => capPostPeelWork (B N x)) := by
    have hSkelTL : Rate b (fun N x => (B N x).retCount * ((B N x).skelW + 1)) :=
      hRet.right (hSkelW.add (Rate.c 1))
    have hArcTL : Rate b (fun N x => (B N x).arcLen * ((B N x).arcW + 1)) :=
      hArcLen.right (hArcW.add (Rate.c 1))
    have hArcTW : Rate b (fun N x => (B N x).arcLen * ((B N x).arcW + 1) + 1) :=
      hArcTL.add ((Rate.c 1).widen hb)
    have hProbeTW : Rate (max b η) (fun N x => capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) +
        (B N x).mixedTreeW + 2) := by
      have h0m : 0 ≤ max b η := le_trans hb (le_max_left _ _)
      exact (((hOrdW.widen h0m).add (hArcTW.widen (le_max_left _ _))).add
        (hMixTreeW.widen (le_max_right _ _))).add ((Rate.c 2).widen h0m)
    have hMarksL : Rate b (fun N x => (B N x).retCount * ((B N x).atomCap + 1)) :=
      hRet.right (hAtomCap.add (Rate.c 1))
    have hQCountW : Rate 0 (fun N x => capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) :=
      (hOrdW.add ((Rate.c 4).left hQSz)).add (Rate.c 2)
    have hWTreeW : Rate 0 (fun N x => 4 * (capW (B N x)).size + 1) :=
      ((Rate.c 4).left hWSz).add (Rate.c 1)
    have hCompWB : Rate 0 (fun N x => TreeIO.cubic computeWProgram
        (40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
          40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40)) := by
      have hSq : Rate 0 (fun N x => 200 * (capW (B N x) + 1) ^ 2) :=
        (Rate.c 200).left ((hW.add (Rate.c 1)).pow 2)
      have h1 : Rate 0 (fun N x => 40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2)) :=
        (Rate.c 40).left ((hQCountW.add ((Rate.c 4).left hArcSz)).add (Rate.c 2))
      have hArg : Rate 0 (fun N x => 40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
          40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40) :=
        ((h1.add ((Rate.c 40).left hWTreeW)).add hSq).add (Rate.c 40)
      exact (TreeIO.cubic_rate computeWProgram hArg).widen (by norm_num)
    have hTableL : Rate b (fun N x => (B N x).arcLen * (capW (B N x) + (B N x).arcW + 3)) :=
      hArcLen.right ((hW.add hArcW).add (Rate.c 3))
    have hReqsL : Rate b (fun N x => capQ (B N x) * (2 * capW (B N x) + 3)) :=
      hQ.right (((Rate.c 2).left hW).add (Rate.c 3))
    have hRepL : Rate b (fun N x => capQ (B N x) * (capW (B N x) + (B N x).arcW + 3)) :=
      hQ.right ((hW.add hArcW).add (Rate.c 3))
    have hBundL : Rate b (fun N x => (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3)) := by
      have hIn : Rate 0 (fun N x => (B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) :=
        (hSkelW.add (hAtomCap.left (hArcW.add (Rate.c 2)))).add (Rate.c 3)
      exact hRet.right hIn
    have hBundCost : Rate b (fun N x => (B N x).retCount *
        ((B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) +
        (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) + 2) := by
      have hIn : Rate 0 (fun N x => (B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) :=
        (hSkelW.add (Rate.c 4)).add (hAtomCap.left ((hW.add hArcW).add (Rate.c 5)))
      exact ((hRet.right hIn).add hBundL).add ((Rate.c 2).widen hb)
    have hExpSL : Rate b (fun N x => (B N x).retCount * ((B N x).expFrameW + 1)) :=
      hRet.right (hExpFrameW.add (Rate.c 1))
    have hWP1 : Rate b (fun N x => Walk.price marksAndCountProgram (capM1 (B N x)) (B N x).retCount) :=
      Walk.price_rate marksAndCountProgram hM1 hRet
    have hWP2 : Rate b (fun N x => Walk.price countArchiveProgram (capM2 (B N x)) (B N x).arcLen) :=
      Walk.price_rate countArchiveProgram hM2 hArcLen
    have hWP3 : Rate b (fun N x => Walk.price formatTableProgram (capM3 (B N x)) (B N x).arcLen) :=
      Walk.price_rate formatTableProgram hM3 hArcLen
    have hWP4 : Rate b (fun N x => Walk.price requestsProgram (capM4 (B N x)) (B N x).retCount) :=
      Walk.price_rate requestsProgram hM4 hRet
    have hWP5 : Rate (b + 3 * η) (fun N x => Walk.price fastParityProgram (capM5 (B N x)) (B N x).retCount) :=
      walk_price_rate_gen fastParityProgram hM5 hRet
    have hLkp : Rate b (fun N x => BitTape.Lookup.price (capW (B N x)) (B N x).arcW (capQ (B N x)) (B N x).arcLen) := by
      have hSReq : Rate b (fun N x => BitTape.Lookup.sortRequests (capW (B N x)) (capQ (B N x))) := by
        have h1 : Rate b (fun N x => 3 * (capQ (B N x) * (2 * capW (B N x) + 3)) + 3) :=
          ((Rate.c 3).left hReqsL).add ((Rate.c 3).widen hb)
        exact (hW.left h1).add ((Rate.c 1).widen hb)
      have hMrg : Rate b (fun N x => (capQ (B N x) + (B N x).arcLen + 1) * (10 * (capW (B N x) + (B N x).arcW) + 30)) :=
        ((hQ.add hArcLen).add ((Rate.c 1).widen hb)).right (((Rate.c 10).left (hW.add hArcW)).add (Rate.c 30))
      have hSRep : Rate b (fun N x => BitTape.Lookup.sortReplies (capW (B N x)) (B N x).arcW (capQ (B N x))) := by
        have h1 : Rate b (fun N x => 3 * (capQ (B N x) * (capW (B N x) + (B N x).arcW + 3)) + 3) :=
          ((Rate.c 3).left hRepL).add ((Rate.c 3).widen hb)
        exact (hW.left h1).add ((Rate.c 1).widen hb)
      exact (((hSReq.add hMrg).add hSRep).add hReqsL).add ((Rate.c 5).widen hb)
    have hMba : max b η ≤ a := max_le hba hηa
    have hBase : Rate a (fun N x =>
        (B N x).retCount * ((B N x).skelW + 1) +
        (capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) + (B N x).mixedTreeW + 2) +
        capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) +
        (B N x).arcLen * ((B N x).arcW + 1) + (B N x).arcLen + (B N x).mixedTreeW +
        (B N x).retCount * ((B N x).atomCap + 1) +
        (capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) +
        (4 * (capW (B N x)).size + 1) + (B N x).arcLen.size + (capQ (B N x)).size +
        (B N x).arcLen * (capW (B N x) + (B N x).arcW + 3) +
        capQ (B N x) * (2 * capW (B N x) + 3) +
        capQ (B N x) * (capW (B N x) + (B N x).arcW + 3) +
        (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) +
        ((B N x).retCount * ((B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) +
          (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) + 2) +
        capSmallCtxW (B N x) + (B N x).retCount * ((B N x).expFrameW + 1) + 1) := by
      exact (((((((((((((((((((hSkelTL.widen hba).add (hProbeTW.widen hMba)).add (hOrdW.widen ha)).add
        (hArcTW.widen hba)).add (hArcTL.widen hba)).add (hArcLen.widen hba)).add (hMixTreeW.widen hηa)).add
        (hMarksL.widen hba)).add (hQCountW.widen ha)).add (hWTreeW.widen ha)).add (hArcSz.widen ha)).add
        (hQSz.widen ha)).add (hTableL.widen hba)).add (hReqsL.widen hba)).add (hRepL.widen hba)).add
        (hBundL.widen hba)).add (hBundCost.widen hba)).add (hSmallCtxW.widen hηa)).add
        (hExpSL.widen hba)).add ((Rate.c 1).widen ha)
    have hBig : Rate a (fun N x =>
        Walk.price marksAndCountProgram (capM1 (B N x)) (B N x).retCount +
        Walk.price countArchiveProgram (capM2 (B N x)) (B N x).arcLen +
        TreeIO.cubic computeWProgram
          (40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
            40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40) +
        Walk.price formatTableProgram (capM3 (B N x)) (B N x).arcLen +
        Walk.price requestsProgram (capM4 (B N x)) (B N x).retCount +
        BitTape.Lookup.price (capW (B N x)) (B N x).arcW (capQ (B N x)) (B N x).arcLen +
        Walk.price fastParityProgram (capM5 (B N x)) (B N x).retCount) :=
      ((((((hWP1.widen hba).add (hWP2.widen hba)).add (hCompWB.widen ha)).add
        (hWP3.widen hba)).add (hWP4.widen hba)).add (hLkp.widen hba)).add (hWP5.widen hb3η)
    have hComb := ((Rate.c 200).left hBase).add hBig
    exact hComb.mono (Eventually.of_forall fun _ _ => by simp only [capPostPeelWork]; omega)
  have hFinal := (((hSel.widen hba).add (hMount.widen hba)).add hPeelAll).add
    (((Rate.c 2).left hPost).add ((Rate.c 5).widen ha))
  exact hFinal.mono (Eventually.of_forall fun _ _ => by simp only [ledgersWorkCap]; omega)

/-- Variant of `Wave3GConcreteGoldenDriverWorkCm.driverWorkCap_rate` using
`ledgersWorkCap_rate_wideBaseSz` (`Rate 0` on `(D N x).ledgers.wideBase.size` in place of
`Rate b` on `(D N x).ledgers.wideBase`). -/
theorem driverWorkCap_rate_wideBaseSz {X : ℕ → Type} (k : Cost X) (l : ∀ N, X N → Ledger N)
    (D : ∀ N, X N → Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds) (a b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hb3η : b + 3 * η ≤ a) (h4η : 4 * η ≤ a)
    (hOrig : Rate b (fun N x => (D N x).ledgers.origCount))
    (hRet : Rate b (fun N x => (D N x).ledgers.retCount))
    (hRawW : Rate 0 (fun N x => (D N x).ledgers.rawW))
    (hCtxW : Rate η (fun N x => (D N x).ledgers.ctxW))
    (hJobW : Rate 0 (fun N x => (D N x).ledgers.jobW))
    (hOutW : Rate 0 (fun N x => (D N x).ledgers.outW))
    (hOidW : Rate 0 (fun N x => (D N x).ledgers.oidW))
    (hSkelW : Rate 0 (fun N x => (D N x).ledgers.skelW))
    (hWideLen : Rate b (fun N x => (D N x).ledgers.wideLen))
    (hNarLen : Rate b (fun N x => (D N x).ledgers.narrowLen))
    (hWideCells : Rate b (fun N x => (D N x).ledgers.wideCells))
    (hNarCells : Rate b (fun N x => (D N x).ledgers.narrowCells))
    (hPeelLim : Rate 0 (fun N x => (D N x).ledgers.peelLimit))
    (hRepLen : Rate 0 (fun N x => (D N x).ledgers.reportLen))
    (hOutEnt : Rate 0 (fun N x => (D N x).ledgers.outEntries))
    (hAtomCap : Rate 0 (fun N x => (D N x).ledgers.atomCap))
    (hRatEnt : Rate 0 (fun N x => (D N x).ledgers.ratEntries))
    (hOrdCap : Rate 0 (fun N x => (D N x).ledgers.ordCap))
    (hAtomExp : Rate 0 (fun N x => (D N x).ledgers.atomExpCap))
    (hRatKey : Rate 0 (fun N x => (D N x).ledgers.ratKeyCap))
    (hRatExp : Rate 0 (fun N x => (D N x).ledgers.ratExpCap))
    (hBaseSz : Rate 0 (fun N x => (D N x).ledgers.baseSz))
    (hWideBaseSz : Rate 0 (fun N x => (D N x).ledgers.wideBaseSz))
    (hWideBaseActualSz : Rate 0 (fun N x => (D N x).ledgers.wideBase.size))
    (hArcLen : Rate b (fun N x => (D N x).ledgers.arcLen))
    (hArcW : Rate 0 (fun N x => (D N x).ledgers.arcW))
    (hMixTreeW : Rate η (fun N x => (D N x).ledgers.mixedTreeW))
    (hMixCost : Rate η (fun N x => (D N x).ledgers.mixedCostMax))
    (hMixSteps : Rate η (fun N x => (D N x).ledgers.mixedStepsMax))
    (hMaxFlag : Rate 0 (fun N x => (D N x).ledgers.maxFlagLen))
    (hExpFrameW : Rate 0 (fun N x => (D N x).ledgers.expFrameW))
    (hFirstCerts : Rate b (fun N x => (D N x).firstCertsLen))
    (hLaterCerts : Rate b (fun N x => (D N x).laterCertsLen))
    (hErase : Rate a (fun N x => (D N x).eraseCost))
    (hErMax : Rate b (fun N x => (D N x).erasureMaxLen))
    (hInMax : Rate b (fun N x => (D N x).inputMaxLen))
    (hQuota : Rate b (fun N x => (D N x).qQuota))
    (hSpCnt : Rate b (fun N x => (D N x).sparseCount))
    (hSpRows : Rate b (fun N x => (D N x).sparseRowsLen))
    (hEdges : Rate b (fun N x => (D N x).sparseEdges))
    (hCols : Rate b (fun N x => (D N x).sparseCols))
    (hSparseW : Rate 0 (fun N x => (D N x).sparseW))
    (hSurv : Rate a (fun N x => (D N x).surveyPrice))
    (hDim : Rate a (fun N x => (D N x).dimMountPrice))
    (hKSz : Rate 0 (fun N x => (k N x).size))
    (hColsR : Rate η (fun N x => (D N x).columns))
    (hfW : Rate η (fun N x => (D N x).fWidth))
    (hRatBud : Rate 0 (fun N x => (D N x).ratCaps.budget.size))
    (hRatW : Rate 0 (fun N x => (D N x).ratCaps.width))
    (hRatRowL : Rate 0 (fun N x => (D N x).ratCaps.rowLength))
    (hSignedLen : Rate b (fun N x => (l N x).signed.length))
    (hRatViewTot : Rate a (fun N x => ReachedSignedRationalArchiveCm.total (l N x).signed))
    (hRatViewLen : Rate b (fun N x => (ReachedSignedRationalArchiveCm.payload (l N x).signed).length))
    (hScratch : Rate 0 (fun N x => (D N x).scratchLen))
    (hScLim : Rate 0 (fun N x => (D N x).scalarLimit))
    (hRecCtx : Rate η (fun N x => (D N x).recipeCtxM))
    (hRecItem : Rate 0 (fun N x => (D N x).recipeItemM))
    (hSlots : Rate η (fun N x => (D N x).slotCount))
    (hResetRead : Rate 0 (fun N x => (D N x).resetReadMax))
    (hFieldIdSz : Rate 0 (fun N x => (D N x).fieldIdSzMax))
    (hFieldExecSum : Rate a (fun N x => (D N x).fieldExecSum))
    (hCrtBill : Rate a (fun N x => (D N x).crtBillCap))
    (hCrtStream : Rate a (fun N x => (D N x).crtStreamLen)) :
    Rate a (fun N x => Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (k N x) (l N x) (D N x)) := by
  open Wave3GConcreteGoldenDriverWorkCm in
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  let c (m : ℕ) := Rate.c (X := X) m
  let bits := Rate.bits (X := X)
  have hLedgers := ledgersWorkCap_rate_wideBaseSz (fun N x => (D N x).ledgers) a b η
    hb hη h2b hb3η hOrig hRet hRawW hCtxW hJobW hOutW hOidW hSkelW hWideLen hNarLen
    hWideCells hNarCells hPeelLim hRepLen hOutEnt hAtomCap hRatEnt hOrdCap hAtomExp
    hRatKey hRatExp hBaseSz hWideBaseSz hWideBaseActualSz hArcLen hArcW hMixTreeW hMixCost
    hMixSteps hMaxFlag hExpFrameW
  have hOrigSz : Rate 0 (fun N x => (D N x).ledgers.origCount.size) := hOrig.size
  have hQuotaSz : Rate 0 (fun N x => (D N x).qQuota.size) := hQuota.size
  have hExpStream : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) :=
    hRet.right (hExpFrameW.add (c 1))
  have hCertCap : Rate a (fun N x => 3 * (D N x).firstCertsLen + 5 * (D N x).laterCertsLen + 12) :=
    ((((c 3).left hFirstCerts).add ((c 5).left hLaterCerts)).add ((c 12).widen hb)).widen hba
  have hErCap : Rate a (fun N x => (D N x).eraseCost +
      2 * (((3 * (D N x).erasureMaxLen + 5) * ErasureSlotsHelper.count) + 1) + 4) := by
    have hRep : Rate b (fun N x => (3 * (D N x).erasureMaxLen + 5) * ErasureSlotsHelper.count + 1) :=
      ((((c 3).left hErMax).add ((c 5).widen hb)).right (c _)).add ((c 1).widen hb)
    exact (hErase.add (((c 2).left hRep).widen hba)).add ((c 4).widen ha)
  have hLedCap : Rate a (fun N x => PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + 1 +
      (3 * (D N x).ledgers.origCount.size + 3 * ((D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) + 9)) := by
    have hMir : Rate a (fun N x => 3 * (D N x).ledgers.origCount.size +
        3 * ((D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) + 9) :=
      ((((c 3).left hOrigSz).widen ha).add (((c 3).left hExpStream).widen hba)).add ((c 9).widen ha)
    exact (hLedgers.add ((c 1).widen ha)).add hMir
  have hSpCap : Rate a (fun N x => sparseSolveCap (D N x)) :=
    sparseSolveCap_rate D a b hb h2b hOrig hRet hExpFrameW hQuota hSpCnt hSpRows hEdges hCols hSparseW hSurv hDim
  have hLiveMax : Rate a (fun N x => (D N x).inputMaxLen +
      PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) :=
    ((((hInMax.widen hba).add hLedgers).add (hQuotaSz.widen ha)).add hSpCap).add ((c 50).widen ha)
  have hLiveEcho : Rate a (fun N x => 3 * (((3 * ((D N x).inputMaxLen +
      PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
        LiveEchoSlotsHelper.count) + 1) + 2) :=
    ((c 3).left (((((c 3).left hLiveMax).add ((c 5).widen ha)).right (c _)).add ((c 1).widen ha))).add ((c 2).widen ha)
  have hRatCap : Rate a (fun N x => PrivateMixedRationalTailCm.rationalTailCap N (k N x)
      (D N x).columns (D N x).fWidth (D N x).sparseW (D N x).ratCaps (l N x).signed) :=
    PrivateMixedRationalTailCm.rationalTailCap_rate hKSz hColsR hfW hSparseW hRatBud hRatW hRatRowL
      hSignedLen hRatViewTot hRatViewLen hb3η
  have hScalarCap : Rate a (fun N x =>
      (4 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) +
      (10 * ((D N x).ledgers.retCount * ((D N x).sparseW + 4)) +
        30 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) +
        Pick.Fold.steps N (D N x).ledgers.retCount + 50 * (D N x).ledgers.retCount + 80)) := by
    have hRL : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) :=
      hRet.right (hScLim.add (c 1))
    have hRW : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).sparseW + 4)) :=
      hRet.right (hSparseW.add (c 4))
    have hWSc : Rate b (fun N x => Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) :=
      Walk.price_rate fast.code (fast.fee_rate hScLim) hRet
    have hFold : Rate b (fun N x => Pick.Fold.steps N (D N x).ledgers.retCount) :=
      Pick.Fold.rate hRet
    have hPart1 : Rate b (fun N x => 4 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) :=
      (((c 4).left hRL).add ((c 8).widen hb)).add hWSc
    have hPart2 : Rate b (fun N x => 10 * ((D N x).ledgers.retCount * ((D N x).sparseW + 4)) +
        30 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) +
        Pick.Fold.steps N (D N x).ledgers.retCount + 50 * (D N x).ledgers.retCount + 80) :=
      (((((c 10).left hRW).add ((c 30).left hRL)).add hFold).add ((c 50).left hRet)).add ((c 80).widen hb)
    exact (hPart1.add hPart2).widen hba
  have hRecipeCap : Rate a (fun N x =>
      ResidentRecipeLiteralQueueCm.fee_fast (D N x).recipeCtxM (D N x).recipeItemM (D N x).slotCount + 1 +
      (((3 * ((D N x).inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
        BootSlotsHelper.count) + 1) + 1 +
      ((D N x).slotCount * (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) +
        2 * (D N x).fieldExecSum + 1)) := by
    have hLit := ResidentRecipeLiteralQueueCm.fee_fast_rate hRecCtx hRecItem hSlots h4η
    have hBoot : Rate a (fun N x => (3 * ((D N x).inputMaxLen +
        PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
          BootSlotsHelper.count + 1) :=
      ((((c 3).left hLiveMax).add ((c 5).widen ha)).right (c _)).add ((c 1).widen ha)
    have hReset : Rate 0 (fun N x => 130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) :=
      (((c 130).left hResetRead).add ((c 10).left hFieldIdSz)).add (c 250)
    have hPerSlot : Rate 0 (fun N x => 2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) :=
      ((c 2).left hReset).add (c 6)
    have hSlotPart : Rate a (fun N x => (D N x).slotCount *
        (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6)) :=
      (hSlots.right hPerSlot).widen (by linarith)
    have hQueue : Rate a (fun N x => (D N x).slotCount *
        (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) +
        2 * (D N x).fieldExecSum + 1) :=
      (hSlotPart.add ((c 2).left hFieldExecSum)).add ((c 1).widen ha)
    exact (((hLit.add ((c 1).widen ha)).add hBoot).add ((c 1).widen ha)).add hQueue
  have hCrtCap : Rate a (fun N x => 3 * (D N x).crtStreamLen + (D N x).crtBillCap +
      512 * (N.size + 1) ^ 3 + 15 * N.size + (D N x).scratchLen + 80) := by
    have hCub : Rate 0 (fun N (_ : X N) => 512 * (N.size + 1) ^ 3) :=
      (c 512).left ((bits.add (c 1)).pow 3)
    exact ((((((c 3).left hCrtStream).add hCrtBill).add (hCub.widen ha)).add
      (((c 15).left bits).widen ha)).add (hScratch.widen ha)).add ((c 80).widen ha)
  unfold driverWorkCap
  exact ((((((((hCertCap.add hErCap).add hLedCap).add hSpCap).add hLiveEcho).add
    hRatCap).add hScalarCap).add hRecipeCap).add hCrtCap).add ((c 200).widen ha)

/-! ### Section 3. Normalized `Stage1BridgeData` & Zero-Work Fibre Stage-2 `mPrepT` Builder -/

/-- Normalize `Stage1BridgeData` so `qSplit = splitQuery column privateRates margin (u * v) pos`
(`hqN = rfl`), `firstJob :: restJobs` are the canonical `stockAuxPlan` jobs independent of `x`,
`cPlan = MainRetimedMarkedReserveCm.plan (u * v) (B column)`, `aKey = aLit`, and
`(MMainSeed, MWideSeed, MGrpSeed) = (MMain (u * v), MWide (B column) (u * v), MGrp (u * v))`! -/
def normalizeStage1Bridge
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k wFirst wGrouped wPrelude wFeed : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA}
    (st1_0 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (headBand0 : ScaleBandJobCm.Spec) (restBands0 : List ScaleBandJobCm.Spec)
    (hDesc0 : column.descending = headBand0 :: restBands0)
    (aLit : BitTape.Private.Entry.Setting k (u * v))
    {tagLit levelsLit probesLit : T}
    (hMountedLit : MainActualResidentDispatchCm.Bound
      (MainRetimedMarkedReserveCm.plan (u * v) (B column)) aLit tagLit levelsLit probesLit)
    (hGeomLit : MainHybridParityCm.Geometry aLit)
    (hSameLit : letI : NeZero (u * v) := ⟨pos.ne'⟩
      SameMainField aLit
        (CofinalMainTotalSampleSettingCm.total (k := k) rh
          (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
          ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
           (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩))
    (hQSplitEq : st1_0.qSplit = splitQuery column privateRates margin (u * v) pos)
    (hKeyEq : aLit.key = st1_0.aKey.key)
    (hJobs0Eq : st1_0.firstJob :: st1_0.restJobs =
      column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric)) :
    Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed :=
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let q0 := splitQuery column privateRates margin (u * v) pos
  let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand0
  let restJobs0 := restBands0.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric)
  have hPairJobs : st1_0.firstJob :: st1_0.restJobs = firstJob0 :: restJobs0 := by
    rw [hJobs0Eq, hDesc0]; rfl
  have hFirstEq : st1_0.firstJob = firstJob0 := List.cons.inj hPairJobs |>.1
  have hRestEq : st1_0.restJobs = restJobs0 := List.cons.inj hPairJobs |>.2
  { qSplit := q0
    hqN := rfl
    pStock := st1_0.pStock
    headBand := headBand0
    restBands := restBands0
    hDesc := hDesc0
    firstJob := firstJob0
    restJobs := restJobs0
    hJobs := st1_0.hJobs.trans hPairJobs
    cFirst := st1_0.cFirst
    cGrouped := st1_0.cGrouped
    cPrelude := st1_0.cPrelude
    hAfterSplit := st1_0.hAfterSplit
    cPlan := MainRetimedMarkedReserveCm.plan (u * v) (B column)
    aKey := aLit
    tag := tagLit
    levels := levelsLit
    probes := probesLit
    mounted := hMountedLit
    geom := hGeomLit
    aKey_n_eq := hSameLit.n_eq
    aKey_Q_eq := hSameLit.Q_eq
    aKey_r_eq := hSameLit.r_eq
    aKey_f_eq := hSameLit.f_eq
    aKey_xs_eq := hSameLit.xs_eq
    aKey_bad_eq := hSameLit.bad_eq
    hPlanEq := rfl
    outSetup := st1_0.outSetup
    outAux := st1_0.outAux
    outWide := st1_0.outWide
    mainPhase := st1_0.mainPhase
    grpTape := st1_0.grpTape
    wideTape := st1_0.wideTape
    outFirstOf := st1_0.outFirstOf
    outGroupedOf := st1_0.outGroupedOf
    outPreludeOf := st1_0.outPreludeOf
    hWideSourcesIndep := fun h => by
      have hInd := st1_0.hWideSourcesIndep h
      rcases st1_0 with ⟨qSplit, hqN, pStock, hb, rb, hd, fj, rj, hj, cF, cG, cP, hAS,
        cPl, aK, tg, lv, pr, mnt, gm, nE, qE, rE, fE, xE, bE, pE,
        oS, oA, oW, mP, gT, wT, oFO, oGO, oPO, hWSI, hEH, hOWG, hPP, hGP, hWP,
        mMS, mWS, mGS, osM, rsM, osW, rsW, osG, rsG, hTM, hAM, hTW, hAW, hWAT, hWST,
        hTG, hAG, hGAT, hGST, hMH, hMA, hMST, qN0, rN0, hGH, qW0, rW0, hWH, hWGP, hBP⟩
      dsimp only at hQSplitEq hKeyEq hFirstEq hInd ⊢
      subst hQSplitEq; subst hFirstEq
      simpa only [hKeyEq] using hInd
    hExecH := fun h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := st1_0.hExecH h
      refine ⟨h1, h2, h3, h4, ?_, ?_, h7, h8, h9, h10⟩
      · simpa only [hKeyEq, hFirstEq] using h5
      · simpa only [hQSplitEq] using h6
    hOutWideGeom := by simpa only [hQSplitEq] using st1_0.hOutWideGeom
    hPhasePortH := st1_0.hPhasePortH
    hGrpTapePortH := st1_0.hGrpTapePortH
    hWideTapePortH := st1_0.hWideTapePortH
    MMainSeed := MMain (u * v)
    MWideSeed := MWide (B column) (u * v)
    MGrpSeed := MGrp (u * v)
    outsMain := st1_0.outsMain
    rowsMain := st1_0.rowsMain
    outsWide := st1_0.outsWide
    rowsWide := st1_0.rowsWide
    outsGrp := st1_0.outsGrp
    rowsGrp := st1_0.rowsGrp
    hTypedMain := st1_0.hTypedMain
    hAccMain := st1_0.hAccMain
    hTypedWide := st1_0.hTypedWide
    hAccWide := st1_0.hAccWide
    hWideArchiveTape := st1_0.hWideArchiveTape
    hWideScanTape := st1_0.hWideScanTape
    hTypedGrp := st1_0.hTypedGrp
    hAccGrp := st1_0.hAccGrp
    hGrpArchiveTape := st1_0.hGrpArchiveTape
    hGrpScanTape := st1_0.hGrpScanTape
    hMainHdr := st1_0.hMainHdr
    hMainArch := st1_0.hMainArch
    hMainScanTape := st1_0.hMainScanTape
    QN := st1_0.QN
    rN := st1_0.rN
    hGrpHdr := st1_0.hGrpHdr
    QW := st1_0.QW
    rW := st1_0.rW
    hWideHdr := st1_0.hWideHdr
    hWideGeomPortH := st1_0.hWideGeomPortH
    hBootPortH := st1_0.hBootPortH }

/-- Canonical zero-work `ReachedRow` list built purely from `(rowsT, numberedA)` (independent of
Stage-2 coins and `ReachedRow.work`)! -/
@[expose] def canonicalCompleted0 {N : ℕ} (rowsT : List (Row N)) (numberedA : List (Record N)) :
    List (ReachedRow N) :=
  List.zipWith (fun row rec => ⟨rec.1, row, rec.2, 0⟩) rowsT numberedA

theorem canonicalCompleted0_spec {N : ℕ} (lo hi : ℕ)
    (rowsT : List (Row N)) (numberedA : List (Record N)) (receipts : List T)
    (hLen : rowsT.length = numberedA.length)
    (hNumIdx : numberedA.map Prod.fst = List.range' 0 rowsT.length)
    (hPrinted : receipts = numberedA.map (frame lo hi)) :
    (canonicalCompleted0 rowsT numberedA).map ReachedRow.row = rowsT ∧
    (canonicalCompleted0 rowsT numberedA).map ReachedRow.index = List.range' 0 rowsT.length ∧
    (canonicalCompleted0 rowsT numberedA).map (ReachedRow.receipt lo hi) = receipts := by
  have h1 : ∀ (rs : List (Row N)) (ns : List (Record N)),
      rs.length = ns.length →
      (canonicalCompleted0 rs ns).map ReachedRow.row = rs ∧
      (canonicalCompleted0 rs ns).map ReachedRow.index = ns.map Prod.fst ∧
      (canonicalCompleted0 rs ns).map (ReachedRow.receipt lo hi) = ns.map (frame lo hi) := by
    intro rs
    induction rs with
    | nil =>
      intro ns hL
      cases ns with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp at hL
    | cons r rtl ih =>
      intro ns hL
      cases ns with
      | nil => simp at hL
      | cons n ntl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        obtain ⟨a, b, c⟩ := ih ntl hL
        refine ⟨congrArg (r :: ·) a, congrArg (n.1 :: ·) b, ?_⟩
        simp only [canonicalCompleted0, List.zipWith_cons_cons, List.map_cons]
        exact congrArg (frame lo hi n :: ·) c
  obtain ⟨hr, hi', hrec⟩ := h1 rowsT numberedA hLen
  exact ⟨hr, hi'.trans hNumIdx, hrec.trans hPrinted.symm⟩

theorem completed_eq_zeroWork_canonical {N : ℕ} (lo hi : ℕ)
    (rowsT : List (Row N)) (numberedA : List (Record N)) (receipts : List T)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    {completedT : List (ReachedRow N)} {numberedT : List (Record N)}
    (hRowsT : completedT.map ReachedRow.row = rowsT)
    (hRecsT : completedT.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedT : receipts = numberedT.map (frame lo hi)) :
    numberedT = numberedA ∧
    completedT.map zeroWorkRow = canonicalCompleted0 rowsT numberedA ∧
    completedT.map (ReachedRow.output 0 lo hi) =
      (canonicalCompleted0 rowsT numberedA).map (ReachedRow.output 0 lo hi) ∧
    completedT.map (ReachedRow.receipt lo hi) =
      (canonicalCompleted0 rowsT numberedA).map (ReachedRow.receipt lo hi) := by
  have hNumEq : numberedT = numberedA :=
    List.map_injective_iff.mpr (frame_inj lo hi) (hPrintedT.symm.trans hPrintedA)
  subst hNumEq
  have hPair : completedT.map (ReachedRow.receipt lo hi) = numberedT.map (frame lo hi) :=
    hRecsT.trans hPrintedT
  have hZW : ∀ (cs : List (ReachedRow N)) (ns : List (Record N)),
      cs.map (ReachedRow.receipt lo hi) = ns.map (frame lo hi) →
      cs.map zeroWorkRow = canonicalCompleted0 (cs.map ReachedRow.row) ns := by
    intro cs
    induction cs with
    | nil =>
      intro ns h
      cases ns with
      | nil => rfl
      | cons _ _ => simp at h
    | cons c ctl ih =>
      intro ns h
      cases ns with
      | nil => simp at h
      | cons n ntl =>
        simp only [List.map_cons, List.cons.injEq] at h
        have hPairEq : (c.index, c.answer) = n := frame_inj lo hi h.1
        have hIdxEq : c.index = n.1 := congrArg Prod.fst hPairEq
        have hAnsEq : c.answer = n.2 := congrArg Prod.snd hPairEq
        have hHead : zeroWorkRow c = ⟨n.1, c.row, n.2, 0⟩ := by
          cases c; dsimp only [zeroWorkRow] at hIdxEq hAnsEq ⊢
          subst hIdxEq; subst hAnsEq; rfl
        simp only [List.map_cons, canonicalCompleted0, List.zipWith_cons_cons, hHead]
        exact congrArg _ (ih ntl h.2)
  have hZWEq : completedT.map zeroWorkRow = canonicalCompleted0 rowsT numberedT := by
    rw [← hRowsT]; exact hZW completedT numberedT hPair
  have hOutEq : completedT.map (ReachedRow.output 0 lo hi) =
      (canonicalCompleted0 rowsT numberedT).map (ReachedRow.output 0 lo hi) := by
    rw [← hZWEq, List.map_map]; rfl
  have hRecEq : completedT.map (ReachedRow.receipt lo hi) =
      (canonicalCompleted0 rowsT numberedT).map (ReachedRow.receipt lo hi) := by
    rw [← hZWEq, List.map_map]; rfl
  exact ⟨rfl, hZWEq, hOutEq, hRecEq⟩

/-! ### Section 4. Deterministic Fibre Stage-2 `mPrepExplicit` Execution & `wPrepCap` Bound -/

private theorem mainPort_nonCompact_final {p : CofinalWinningDriverCm.Main}
    (h : ¬ ∃ i : Compact.Stack, CofinalWinningDriverCm.mainCompact i = p) :
    CofinalWinningDriverCm.mainPort p = .inr (.inl p) := by
  unfold CofinalWinningDriverCm.mainPort publicOrPrivate
  exact dite_eq_right h

/-- Execute `(CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw)` from ANY
Stage-2 `mRecT` whose `(completedT, numberedT)` matches `(rowsT, receipts, numberedA)` onto the
fixed deterministic store `mPrepExplicit mRec0T (st1.outPreludeOf hT) ...`, with an explicit
closed-form `wPrepCap` depending ONLY on `(rowsT.length, M, minRows, wBands, wSavedPlan, wBounds)`! -/
theorem fibre_stage2_mPrep_and_work
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k wFirst wGrouped wPrelude wFeed : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (_hqId : st1.qSplit = splitQuery column privateRates margin (u * v) pos)
    (lo hi M minRows W archW : ℕ)
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (hMinEq : minRows = Wave3GPrivateTenRows32.target (u * v)
      (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos)))
    (rowsA rowsT : List (Row st1.qSplit.N))
    (completedA : List (ReachedRow st1.qSplit.N))
    (numberedA : List (Record st1.qSplit.N))
    (receipts : List T)
    (_hRowsA : completedA.map ReachedRow.row = rowsA)
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNumIdxA : numberedA.map Prod.fst = List.range' 0 rowsA.length)
    (hLenEq : rowsT.length = rowsA.length)
    (hMEq : M = stage2FrameCap st1.qSplit.N W archW rowsT.length lo hi)
    (hFrameW : ∀ r ∈ numberedA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M)
    (hRowArchT : ∀ row ∈ rowsT, width row.archive ≤ archW)
    (hNumAns : ∀ t ∈ numberedA, width (BitTape.Private.FactorScan.tree t.2) ≤
      BitTape.Private.FactorScan.bound st1.qSplit.N W)
    (hT : History) :
    let outPreludeA' := CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hA)
    let outMainA := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPreludeA' st1.qSplit.N lo hi rowsA.length
        st1.aKey.key (batch (ReachedRow.output 0 lo hi) completedA).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mSA := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMainA
    let mRecA := overlay receipt mSA
      (CofinalMainReceiptMountCm.installed (fun p => mSA (.inr p))
        (batch (ReachedRow.receipt lo hi) completedA).reverse)
    let completed0T := canonicalCompleted0 rowsT numberedA
    let outPreludeT := st1.outPreludeOf hT
    let outPreludeT' := CofinalMainResidentFeedCm.clearSourceD outPreludeT
    let outMain0T := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length
        st1.aKey.key (batch (ReachedRow.output 0 lo hi) completed0T).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS0T := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
    let mRec0T := overlay receipt mS0T
      (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt lo hi) completed0T).reverse)
    let mPrepT := mPrepExplicit mRec0T outPreludeT st1.qSplit lo hi minRows rowsT.length
      st1.firstJob st1.restJobs numberedA completed0T
    let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows)
    let newReceipt0T := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked0T).reverse
    let historyFirstT := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state (initialSeedFirst newReceipt0T) (fun _ => [])
        (preludeSetupBank outPreludeT) [] st1.firstJob st1.restJobs [] [] [] [] [] false) [] []
    (∀ completedT : List (ReachedRow st1.qSplit.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT) ∧
    (∃ wPrep0T : ℕ,
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRec0T mPrepT [] wPrep0T ∧
      Stage2PrepPost mRec0T mPrepT lo hi minRows rowsT.length numberedA completed0T historyFirstT ∧
      ∀ (completedT : List (ReachedRow st1.qSplit.N)) (numberedT : List (Record st1.qSplit.N)),
        completedT.map ReachedRow.row = rowsT →
        completedT.map (ReachedRow.receipt lo hi) = receipts →
        receipts = numberedT.map (frame lo hi) →
        let outMainT := CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length
            st1.aKey.key (batch (ReachedRow.output 0 lo hi) completedT).reverse)
          (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
        let mST := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMainT
        let mRecT := overlay receipt mST
          (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
            (batch (ReachedRow.receipt lo hi) completedT).reverse)
        mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
          mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
        mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
          mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
        mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
        (∃ wPrepT, wPrepT ≤ wPrep0T ∧
          (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
            mRecT mPrepT [] wPrepT ∧
          Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)) := by
  intro outPreludeA' outMainA mSA mRecA completed0T outPreludeT outPreludeT' outMain0T mS0T mRec0T
    mPrepT picked0T newReceipt0T historyFirstT
  have hNumLen : numberedA.length = rowsT.length := by
    have h1 := congrArg List.length hNumIdxA
    rw [List.length_map, List.length_range'] at h1
    omega
  have hNumIdxT : numberedA.map Prod.fst = List.range' 0 rowsT.length := by
    rw [hLenEq]; exact hNumIdxA
  obtain ⟨hRows0, hIdx0, hRecs0⟩ :=
    canonicalCompleted0_spec lo hi rowsT numberedA receipts hNumLen.symm hNumIdxT hPrintedA
  have hRecFitsAll : ∀ completedT : List (ReachedRow st1.qSplit.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT := by
    intro completedT hRT hIT hRcT
    rw [hMEq]
    refine stage2_recFits_of_served (W := W) (archW := archW) (endOrdinal := rowsT.length)
      (lo := lo) (hi := hi) completedT ?_ ?_ ?_
    · intro r hr
      have hm : r.index ∈ List.range' 0 rowsT.length := hIT ▸ List.mem_map_of_mem hr
      rcases List.mem_range'.mp hm with ⟨i, hi', heq⟩
      omega
    · intro r hr
      exact hRowArchT r.row (hRT ▸ List.mem_map_of_mem hr)
    · intro r hr
      have hm : frame lo hi (r.index, r.answer) ∈ numberedA.map (frame lo hi) := by
        have h1 : ReachedRow.receipt lo hi r ∈ completedT.map (ReachedRow.receipt lo hi) :=
          List.mem_map_of_mem hr
        rwa [hRcT, hPrintedA] at h1
      obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hm
      have hPair := frame_inj lo hi hEq
      have hAns : t.2 = r.answer := congrArg Prod.snd hPair
      rw [← hAns]
      exact hNumAns t ht
  refine ⟨hRecFitsAll, ?_⟩
  obtain ⟨_, _, _, _, _, hPlanT, hBandsT, _, hMinT, hCompNonDT⟩ := st1.hExecH hT
  obtain ⟨hEmptyH, hEmptyW, hMinS, hCompS⟩ := compactIn_of_outPrelude_clearD
    (source privateRates k pos) outPreludeT st1.qSplit.N lo hi rowsT.length st1.aKey.key
    (batch (ReachedRow.output 0 lo hi) completed0T).reverse minRows u v
    (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
    (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) []
    (by rw [hMinEq]; exact hMinT) hCompNonDT
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact_final (by rintro ⟨i, h⟩; cases h)
  have hSavedS0 : mS0T (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completed0T).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
      (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨_, hHistRec0, hSignedRec0, hCompRec0⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mS0T lo hi M completed0T
      hSavedS0 hEmptyH hEmptyW (hRecFitsAll completed0T hRows0 hIdx0 hRecs0)
  have hHistRecNum0 : mRec0T CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedA).reverse := by
    dsimp only [mRec0T]
    rw [hHistRec0]
    congr 1
    have hmap : completed0T.map (ReachedRow.receipt lo hi) =
        numberedA.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecs0.trans hPrintedA
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  have hMinRec0 : mRec0T CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows := by
    have h1 := overlay_at receipt mS0T
      (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt lo hi) completed0T).reverse)
      (i := .inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum))))) rfl
    have hne1 : (Sum.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.historyAt := by nofun
    have hne2 : (Sum.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.wideAt := by nofun
    have h2 : CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt lo hi) completed0T).reverse
        (.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum))))) =
        mS0T CofinalMainSuccessTallyCm.minimumAt := by
      rw [CofinalMainReceiptMountCm.installed, ite_eq_right (fun h => h.elim hne1 hne2)]
      rfl
    exact h1.trans (h2.trans hMinS)
  let newSigned0T := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked0T).reverse
  let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
  have hTrimSigned0 : mTrim0T CofinalOversampleMainTrimCm.driverSignedAt = newSigned0T := by
    simp [mTrim0T, CofinalOversampleMainTrimCm.installed]
  have hTrimHist0 : mTrim0T CofinalOversampleMainTrimCm.driverHistoryAt = newReceipt0T := by
    have hne : CofinalOversampleMainTrimCm.driverHistoryAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim0T, CofinalOversampleMainTrimCm.installed, hne]
  have hTrimAway0 : ∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      p ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim0T p = (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length st1.aKey.key
            (mTrim0T CofinalOversampleMainTrimCm.driverSignedAt))
          (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p := by
    rw [hTrimSigned0]
    intro p hS' hH' hW'
    have h1 : mTrim0T p = mRec0T p := by
      have hneHW : ¬ (p = CofinalOversampleMainTrimCm.driverHistoryAt ∨
          p = CofinalOversampleMainTrimCm.driverWideAt) := fun h => h.elim hH' hW'
      simp only [mTrim0T, CofinalOversampleMainTrimCm.installed, ite_eq_right hS', ite_eq_right hneHW]
    rw [h1]
    rcases p with pC | pR
    · have h2 := hCompRec0 pC
      have hcompEq : ∀ z1 z2 : List Cell,
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length st1.aKey.key z1)
              (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) =
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length st1.aKey.key z2)
              (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) := by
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
    · have h2 : mRec0T (.inr pR) = mS0T (.inr pR) := by
        have ha := overlay_at receipt mS0T
          (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
            (batch (ReachedRow.receipt lo hi) completed0T).reverse) (i := pR) rfl
        have hneH : pR ≠ CofinalMainReceiptMountCm.historyAt := fun e => hH' (congrArg Sum.inr e)
        have hneW : pR ≠ CofinalMainReceiptMountCm.wideAt := fun e => hW' (congrArg Sum.inr e)
        have hb : CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
            (batch (ReachedRow.receipt lo hi) completed0T).reverse pR = mS0T (.inr pR) := by
          simp [CofinalMainReceiptMountCm.installed, hneH, hneW]
        exact ha.trans hb
      rw [h2]
      dsimp only [mS0T, outMain0T]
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
  have hBandsT' : outPreludeT' (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output st1.pStock).left :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPreludeT (by nofun)).trans hBandsT
  obtain ⟨hResF1, hResF2, hBandsRes, hRtRes, hHistView, hCurHist, hGeoF, hRowF, hPlanF, hStampF,
    hSgnF, hStkF, hQtaF, hNoWide, hNoMask, hNoRuleCtx, hNoCertCtx, hNoScanCtx, hNoMaskWalkCtx⟩ :=
    prepReady_of_outPrelude (source privateRates k pos) outPreludeT' st1.qSplit.N lo hi rowsT.length st1.aKey.key
      st1.pStock st1.firstJob st1.restJobs hBandsT' mTrim0T hTrimAway0
  rw [hTrimHist0] at hHistView hCurHist hGeoF hRowF hPlanF hStampF hSgnF hStkF hQtaF hNoWide hNoMask hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  have hSetupBankEq : preludeSetupBank outPreludeT' = preludeSetupBank outPreludeT :=
    Wave3GConcreteGoldenStage2ReadyCm.preludeSetupBank_clearSourceD outPreludeT
  rw [hSetupBankEq] at hRtRes hHistView hCurHist hGeoF hRowF hPlanF hStampF hSgnF hStkF hQtaF
  rw [hSetupBankEq] at hNoWide hNoMask hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  let sSetup := preludeSetupBank outPreludeT
  let seedFirst := initialSeedFirst newReceipt0T
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim0T false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
  let mWide := CofinalWidePortsMountCm.installed mHist st1.qSplit.N rowsT.length
  let xSurv : CofinalWinningSurveyHeadersCm.Input := ⟨st1.qSplit, lo, hi⟩
  have hResExec := (CofinalHistoryResidentMountCm.reached mTrim0T hResF1 hResF2).1
  have hLoadExec := CofinalHistoryJobsMountCm.loaded mRes st1.pStock (fun _ => []) sSetup [] [] [] []
    hBandsRes hRtRes
  dsimp only at hLoadExec
  rw [st1.hJobs] at hLoadExec
  have hOpenExec := CofinalHistoryJobsMountCm.opened (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
    (HistoryBandRollCm.opened seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs [] [] [] [] [] false)
    hHistView
  have hJobsExec := hLoadExec.seq hOpenExec
  obtain ⟨_, hWidePortsExec⟩ := CofinalWidePortsMountCm.reached mHist st1.qSplit.N lo hi rowsT.length st1.aKey.key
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
      mWide p = mTrim0T p := by
    intro p hp
    have hnotCtx : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        p ≠ CofinalWidePortsMountCm.planAt ∧
        p ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nofun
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
    have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim0T false)
      true (hnotT true)
    have h4 := CofinalHistoryResidentMountCm.aside mTrim0T false (hnotT false)
    exact h1.trans (h2.trans (h3.trans h4))
  have hMainPlanPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
      CofinalWidePortsMountCm.savedAt :=
    mainPort_nonCompact_final (by rintro ⟨i, h⟩; cases h)
  have hMainBoundsPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
      CofinalWinningSurveyMountCm.firstBoundsAt :=
    mainPort_nonCompact_final (by rintro ⟨i, h⟩; cases h)
  have hPlanEq' : outPreludeT' CofinalMainSignedMountCm.savedPlanPort =
      tape (ProbePlanNumbersCm.saved st1.qSplit) :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPreludeT (by nofun)).trans hPlanT
  have hRecSaved : mRec0T CofinalWidePortsMountCm.savedAt =
      tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    have h1 : mRec0T CofinalWidePortsMountCm.savedAt = mS0T CofinalWidePortsMountCm.savedAt := by
      change overlay receipt mS0T _ (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
      rw [overlay_at receipt mS0T _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]
      rfl
    have h2 : mS0T CofinalWidePortsMountCm.savedAt = outMain0T CofinalMainSignedContextCm.planPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
        (i := CofinalMainSignedContextCm.planPort) (congrArg some hMainPlanPort)
    exact h1.trans (h2.trans hPlanEq')
  have hWideSaved : mWide CofinalWidePortsMountCm.savedAt =
      tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have h1 : mTrim0T CofinalWidePortsMountCm.savedAt = mRec0T CofinalWidePortsMountCm.savedAt := by
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact h1.trans hRecSaved
  have hWideBounds : mWide CofinalWinningSurveyMountCm.firstBoundsAt =
      tape (BandLowerDependenciesCm.bounds lo hi) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
    have h1 : mTrim0T CofinalWinningSurveyMountCm.firstBoundsAt =
        mS0T CofinalWinningSurveyMountCm.firstBoundsAt := by
      have h1a : mTrim0T CofinalWinningSurveyMountCm.firstBoundsAt =
          mRec0T CofinalWinningSurveyMountCm.firstBoundsAt := by
        dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      have h1b : mRec0T CofinalWinningSurveyMountCm.firstBoundsAt =
          mS0T CofinalWinningSurveyMountCm.firstBoundsAt := by
        change overlay receipt mS0T _ (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
        rw [overlay_at receipt mS0T _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
        dsimp only [CofinalMainReceiptMountCm.installed]
        rw [ite_eq_right (by rintro (h | h) <;> cases h)]
        rfl
      exact h1a.trans h1b
    have h2 : mS0T CofinalWinningSurveyMountCm.firstBoundsAt =
        outMain0T CofinalMainSignedContextCm.boundsPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
        (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hMainBoundsPort)
    exact h1.trans h2
  have hTime30 : 30 ≤ M := by
    rw [hMEq]; exact stage2_frameCap_ge_30 st1.qSplit.N W archW rowsT.length lo hi
  have hTrimAndPrep := Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
    mRec0T lo hi M minRows numberedA completed0T hMinRec0 hHistRecNum0 hSignedRec0
    (hRecs0.trans hPrintedA) hTime30 hFrameW xSurv hResExec hJobsExec hWidePortsExec
    hSgnF hStkF hQtaF hWideSaved hWideBounds hNoWide hNoMask
    hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  have hPrepPres : ∀ p, p ≠ CofinalPrepareReceiptsCm.solverQuota →
      p ≠ CofinalPrepareReceiptsCm.stockReceipt →
      p ≠ CofinalPrepareReceiptsCm.solverSigned →
      p ≠ CofinalWinningSurveyMountCm.wideAt →
      p ≠ CofinalWinningSurveyMountCm.maskAt →
      p ≠ CofinalPrepareReceiptsCm.ruleCtxAt →
      p ≠ CofinalPrepareReceiptsCm.certCtxAt →
      p ≠ CofinalPrepareReceiptsCm.scanCtxAt →
      p ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt → mPrepT p = mWide p := by
    intro p h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact CofinalPrepareReceiptsCm.prepared_other mWide xSurv h3 h2 h1 h4 h5 h6 h7 h8 h9
  have hWideAtTrim : mTrim0T CofinalOversampleMainTrimCm.driverWideAt = newReceipt0T := by
    have hne : CofinalOversampleMainTrimCm.driverWideAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by
      nofun
    simp [mTrim0T, CofinalOversampleMainTrimCm.installed, hne]
  have hHistEq : ∀ i, mPrepT (CofinalHistoryJobsMountCm.historyAt i) = historyFirstT i := by
    intro i
    have h1 := hPrepPres (CofinalHistoryJobsMountCm.historyAt i)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    have hnotC := hHistNeNonHist i
    have h2 : mWide (CofinalHistoryJobsMountCm.historyAt i) =
        mHist (CofinalHistoryJobsMountCm.historyAt i) := by
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.2, ite_eq_right hnotC.2.2.2.2.2.2.2.2.2.1,
        ite_eq_right hnotC.2.2.2.2.2.2.2.2.1, ite_eq_right hnotC.2.2.2.2.2.2.2.1]
    have h3 : mHist (CofinalHistoryJobsMountCm.historyAt i) = historyFirstT i :=
      overlay_at history (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
        historyFirstT (i := i) rfl
    exact h1.trans (h2.trans h3)
  have hPrepPorts := CofinalPrepareReceiptsCm.prepared_ports mWide xSurv
  have hmPrepDef : mPrepT = CofinalPrepareReceiptsCm.prepared mWide xSurv := rfl
  have hPost0 : Stage2PrepPost mRec0T mPrepT lo hi minRows rowsT.length numberedA completed0T historyFirstT := by
    refine {
      picked_eq := ⟨?_, ?_, ?_⟩
      driver_receipts_eq := ⟨?_, ?_, ?_⟩
      wide_ports_eq := ⟨?_, ?_, ?_, ?_⟩
      history_eq := hHistEq
      compact_eq := ?_
      hWideSurveyAt := ?_
      hMaskSurveyAt := ?_
      hRuleCtxAt := hmPrepDef ▸ hPrepPorts.2.2.2.2.2.1
      hCertCtxAt := hmPrepDef ▸ hPrepPorts.2.2.2.2.2.2.1
      hScanCtxAt := hmPrepDef ▸ hPrepPorts.2.2.2.2.2.2.2.1
      hMaskWalkCtxAt := hmPrepDef ▸ hPrepPorts.2.2.2.2.2.2.2.2
    }
    · exact (congrFun hmPrepDef _).trans (hPrepPorts.1.trans ((hPresToWide _ (Or.inl rfl)).trans hTrimSigned0))
    · exact (congrFun hmPrepDef _).trans (hPrepPorts.2.1.trans ((hPresToWide _ (Or.inr (Or.inl rfl))).trans hWideAtTrim))
    · have h1 : mTrim0T CofinalPrepareReceiptsCm.quotaSource = mRec0T CofinalMainSuccessTallyCm.minimumAt := by
        dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
        rfl
      exact (congrFun hmPrepDef _).trans (hPrepPorts.2.2.1.trans
        ((hPresToWide _ (Or.inr (Or.inr (Or.inl rfl)))).trans (h1.trans hMinRec0)))
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      rw [hPresToWide _ (Or.inl rfl), hTrimSigned0]
    · exact hHistEq (.inl HistoryDemandLiveInputCm.mainLedger)
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      rw [hPresToWide _ (Or.inr (Or.inl rfl)), hWideAtTrim]
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      have h1 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
      have h2 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
      rw [h1, ← h2, hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      have h1 : mWide (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
      have h2 : mWide (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
          mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
      rw [h1, ← h2, hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      have h1 : mWide CofinalWidePortsMountCm.planAt = mHist CofinalWidePortsMountCm.savedAt := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_left rfl]
      have h2 : mWide CofinalWidePortsMountCm.savedAt = mHist CofinalWidePortsMountCm.savedAt := by
        dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
        rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
      rw [h1, ← h2, hWideSaved, ← hRecSaved]
    · rw [hPrepPres _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      rw [ite_eq_left rfl]
    · intro pC
      rw [hPrepPres (.inl pC) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.stampAt),
        ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.planAt),
        ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt),
        ite_eq_right (by nofun : (Sum.inl pC : Tape) ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)]
      have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ .inl pC := by intro i h; cases h
      have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ .inl pC := fun i => hnotH (.inl (.inl (.inr i)))
      have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ .inl pC := by intro b i; cases b <;> nofun
      have h1 : mHist (.inl pC) = CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ hnotH)
      have h2 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue (.inl pC) = mRes (.inl pC) :=
        overlay_off _ _ _ (injection_off _ _ hnotR)
      have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim0T false)
        true (hnotT true)
      have h4 := CofinalHistoryResidentMountCm.aside mTrim0T false (hnotT false)
      have h5 : mTrim0T (.inl pC) = mRec0T (.inl pC) := by
        dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    · intro q' hq'
      have hqEq := Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact (congrFun hmPrepDef _).trans (hPrepPorts.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).1))
    · intro q' hq'
      have hqEq := Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact (congrFun hmPrepDef _).trans (hPrepPorts.2.2.2.2.1.trans
        (congrArg tape (Wave3GConcreteGoldenStage2InstCm.survey_headers_eq_of_saved_eq lo hi hqEq).2))
  refine ⟨_, hTrimAndPrep, hPost0, fun completedT numberedT hRowsT hRecsT hPrintedT => ?_⟩
  obtain ⟨hNumEq, hZWEq, hOutMapEq, hRecMapEq⟩ :=
    completed_eq_zeroWork_canonical lo hi rowsT numberedA receipts hPrintedA hRowsT hRecsT hPrintedT
  subst hNumEq
  have hBatchEq : ∀ {α : Type} (g : α → T) (xs ys : List α),
      xs.map g = ys.map g → batch g xs = batch g ys := by
    intro α g xs ys h
    have hbf : ∀ zs : List α, batch g zs = (zs.map g).flatMap Packing.segment := fun zs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf xs, hbf ys, h]
  have hBatchOut : batch (ReachedRow.output 0 lo hi) completedT =
      batch (ReachedRow.output 0 lo hi) completed0T := hBatchEq _ _ _ hOutMapEq
  have hBatchRec : batch (ReachedRow.receipt lo hi) completedT =
      batch (ReachedRow.receipt lo hi) completed0T := hBatchEq _ _ _ hRecMapEq
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N lo hi rowsT.length
      st1.aKey.key (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mST := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMainT
  let mRecT := overlay receipt mST
    (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
      (batch (ReachedRow.receipt lo hi) completedT).reverse)
  have hRecTEq : mRecT = mRec0T := by
    dsimp only [mRecT, mST, outMainT, mRec0T, mS0T, outMain0T]
    rw [hBatchOut, hBatchRec]
  have hInd := st1.hWideSourcesIndep hT
  have hRecToBase : ∀ (hX : History) (rLen : ℕ) (z1 z2 : List Cell) (p : Tape),
      (p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
       p = CofinalWidePortsMountCm.savedAt) →
      (let outM := CofinalMainSignedContextCm.bank
         (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hX))
           st1.qSplit.N lo hi rLen st1.aKey.key z1)
         (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
       let mSX := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outM
       overlay receipt mSX (CofinalMainReceiptMountCm.installed (fun q' => mSX (.inr q')) z2) p) =
      overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hX))
            st1.qSplit.N st1.firstJob.lower st1.firstJob.upper 0 st1.aKey.key [])
          (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds st1.firstJob.lower st1.firstJob.upper))) p := by
    intro hX rLen z1 z2 p hp
    subst hLoEq; subst hHiEq
    have hSub : ∀ (q0 : CofinalWinningDriverCm.Main),
        (¬ ∃ i : Compact.Stack, CofinalWinningDriverCm.mainCompact i = q0) →
        q0 ≠ CofinalMainSignedContextCm.signedPort →
        q0 ≠ CofinalMainSignedContextCm.contextPort →
        (let outM := CofinalMainSignedContextCm.bank
           (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hX))
             st1.qSplit.N st1.firstJob.lower st1.firstJob.upper rLen st1.aKey.key z1)
           (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds st1.firstJob.lower st1.firstJob.upper))
         let mSX := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outM
         overlay receipt mSX (CofinalMainReceiptMountCm.installed (fun q' => mSX (.inr q')) z2) (.inr (.inl q0))) =
        overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
          (CofinalMainSignedContextCm.bank
            (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hX))
              st1.qSplit.N st1.firstJob.lower st1.firstJob.upper 0 st1.aKey.key [])
            (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds st1.firstJob.lower st1.firstJob.upper)))
          (.inr (.inl q0)) := by
      intro q0 hNC hNeS hNeC
      dsimp only
      rw [overlay_at receipt _ _ (i := .inl q0) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]
      have hmp := mainPort_nonCompact_final hNC
      rw [overlay_at CofinalWinningDriverCm.main _ _ (i := q0) (congrArg some hmp),
        overlay_at CofinalWinningDriverCm.main _ _ (i := q0) (congrArg some hmp)]
      rcases q0 with ((_ | (q2 | _)) | (q3 | _))
      · rfl
      · cases q2 with
        | rev => exact (hNeS rfl).elim
        | ctx => exact (hNeC rfl).elim
        | _ => rfl
      · rfl
      · cases q3 <;> rfl
      · rfl
    rcases hp with rfl | rfl | rfl
    · exact hSub _ (by rintro ⟨i, h⟩; cases h) (by nofun) (by nofun)
    · exact hSub _ (by rintro ⟨i, h⟩; cases h) (by nofun) (by nofun)
    · exact hSub _ (by rintro ⟨i, h⟩; cases h) (by nofun) (by nofun)
  have hGeoEq : mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) := by
    rw [hRecTEq]
    exact (hRecToBase hT rowsT.length _ _ _ (Or.inl rfl)).trans
      (hInd.1.trans (hRecToBase hA rowsA.length _ _ _ (Or.inl rfl)).symm)
  have hRowEq : mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) := by
    rw [hRecTEq]
    exact (hRecToBase hT rowsT.length _ _ _ (Or.inr (Or.inl rfl))).trans
      (hInd.2.1.trans (hRecToBase hA rowsA.length _ _ _ (Or.inr (Or.inl rfl))).symm)
  have hSavEq : mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt := by
    rw [hRecTEq]
    exact (hRecToBase hT rowsT.length _ _ _ (Or.inr (Or.inr rfl))).trans
      (hInd.2.2.trans (hRecToBase hA rowsA.length _ _ _ (Or.inr (Or.inr rfl))).symm)
  have hPickedMapOut :
      (((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows)).map
        (ReachedRow.output 0 lo hi ∘ Prod.fst) =
      picked0T.map (ReachedRow.output 0 lo hi ∘ Prod.fst) := by
    dsimp only [picked0T, completed0T]
    rw [← hZWEq]
    clear * -
    generalize MainOutcomeBitsCm.flags numberedT = fl
    generalize 2 * minRows = capN
    have h1 : ∀ (cs : List (ReachedRow st1.qSplit.N)) (fs : List Bool),
        (((cs.map zeroWorkRow).zip fs).filter Prod.snd) =
        ((cs.zip fs).filter Prod.snd).map (fun p => (zeroWorkRow p.1, p.2)) := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons c ct ih =>
        intro fs
        cases fs with
        | nil => rfl
        | cons b bt =>
          cases b <;> simp [List.zip_cons_cons, ih]
    rw [h1 completedT fl, ← List.map_take, List.map_map]; rfl
  have hPickedMapRec :
      (((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows)).map
        (ReachedRow.receipt lo hi ∘ Prod.fst) =
      picked0T.map (ReachedRow.receipt lo hi ∘ Prod.fst) := by
    dsimp only [picked0T, completed0T]
    rw [← hZWEq]
    clear * -
    generalize MainOutcomeBitsCm.flags numberedT = fl
    generalize 2 * minRows = capN
    have h1 : ∀ (cs : List (ReachedRow st1.qSplit.N)) (fs : List Bool),
        (((cs.map zeroWorkRow).zip fs).filter Prod.snd) =
        ((cs.zip fs).filter Prod.snd).map (fun p => (zeroWorkRow p.1, p.2)) := by
      intro cs
      induction cs with
      | nil => intro _; rfl
      | cons c ct ih =>
        intro fs
        cases fs with
        | nil => rfl
        | cons b bt =>
          cases b <;> simp [List.zip_cons_cons, ih]
    rw [h1 completedT fl, ← List.map_take, List.map_map]; rfl
  have hPostT : Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT := by
    rw [hRecTEq]
    exact {
      picked_eq := ⟨by rw [hBatchEq _ _ _ hPickedMapOut]; exact hPost0.picked_eq.1,
        by rw [hBatchEq _ _ _ hPickedMapRec]; exact hPost0.picked_eq.2.1,
        hPost0.picked_eq.2.2⟩
      driver_receipts_eq := ⟨by rw [hBatchEq _ _ _ hPickedMapOut]; exact hPost0.driver_receipts_eq.1,
        by rw [hBatchEq _ _ _ hPickedMapRec]; exact hPost0.driver_receipts_eq.2.1,
        by rw [hBatchEq _ _ _ hPickedMapRec]; exact hPost0.driver_receipts_eq.2.2⟩
      wide_ports_eq := hPost0.wide_ports_eq
      history_eq := hPost0.history_eq
      compact_eq := hPost0.compact_eq
      hWideSurveyAt := hPost0.hWideSurveyAt
      hMaskSurveyAt := hPost0.hMaskSurveyAt
      hRuleCtxAt := hPost0.hRuleCtxAt
      hCertCtxAt := hPost0.hCertCtxAt
      hScanCtxAt := hPost0.hScanCtxAt
      hMaskWalkCtxAt := hPost0.hMaskWalkCtxAt }
  refine ⟨hGeoEq, hRowEq, hSavEq, _, le_rfl, ?_, hPostT⟩
  change (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec mRecT mPrepT [] _
  rwa [hRecTEq]


/-! ### Section 5. Fixed Fibre Stage 2--4 Replay Builder (Using `numberedT = numberedA` via `frame_inj`) -/

/-- Tight per-row `LedgersFit` restricting `rowMounted` and `rowNarrow` to atoms
`a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries` actually
visited by `r.reached`! -/
structure LedgersFitInRow {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N))
    (rows : List (ReachedMixedLedgerCm.Ready (N := N) c field report limit))
    (B : PrivateMixedLedgersCm.LedgersBounds) : Prop where
  origCount : original.length ≤ B.origCount
  retCount : rows.length ≤ B.retCount
  origRawW : ∀ r ∈ original, width (r.output field lo hi) ≤ B.rawW
  ctxW : width ctx ≤ B.ctxW
  wideLen : c.wide.length ≤ B.wideLen
  narrowLen : c.narrow.length ≤ B.narrowLen
  wideCells : (OrderedPhysicalPeelCm.frames atomTree c.wide).length ≤ B.wideCells
  narrowCells : (OrderedPhysicalPeelCm.frames atomTree c.narrow).length ≤ B.narrowCells
  peelLimit : limit ≤ B.peelLimit
  reportLen : (latch (missed report)).length ≤ B.reportLen
  baseSz : c.probes.base.size ≤ B.baseSz
  wideBaseSz : c.probes.wideBase.size ≤ B.wideBaseSz
  wideBase : c.probes.wideBase ≤ B.wideBase
  arcLen : c.probes.archive.length ≤ B.arcLen
  arcW : ∀ x ∈ c.probes.archive, width (CorrectedPublicLowerDemandCm.frame x) ≤ B.arcW
  mixedTreeW : width c.probes.mixed.tree ≤ B.mixedTreeW
  mixedCost : c.probes.mixed.cost ≤ B.mixedCostMax
  rowRawW : ∀ r ∈ rows, width (ReachedMixedLedgerCm.Ready.raw lo hi r) ≤ B.rawW
  rowJobW : ∀ r ∈ rows, width (RetainedMainSignedJobCm.job r.source r.signed) ≤ B.jobW
  rowOutW : ∀ r ∈ rows, width ((PrivateMixedLedgersCm.result r).tree atomTree) ≤ B.outW
  rowOidW : ∀ r ∈ rows, width (RetainedMainSignedJobCm.identity r.source) ≤ B.oidW
  rowSkelW : ∀ r ∈ rows, width (PrivateMixedLedgersCm.rowSkeleton r) ≤ B.skelW
  rowOutEntries : ∀ r ∈ rows, (PrivateMixedLedgersCm.result r).entries.length ≤ B.outEntries
  rowAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries).length ≤ B.atomCap
  rowRats : ∀ r ∈ rows, (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries).length ≤ B.ratEntries
  rowAtomMeta : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
    a.1.ordinal.size ≤ B.ordCap ∧ a.2.natAbs.size ≤ B.atomExpCap
  rowRatMeta : ∀ r ∈ rows, ∀ e ∈ ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries,
    keyFee e.1 ≤ B.ratKeyCap ∧ e.2.natAbs.size ≤ B.ratExpCap
  rowMounted : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
    ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
      MainExpandedAtomParityCm.steps m.input ≤ B.mixedStepsMax ∧
      (MainExpandedAtomParityCm.flags m.input).length ≤ B.maxFlagLen
  rowNarrow : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
    ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ B.maxFlagLen
  rowExpFrameW : ∀ r ∈ rows, width (ExpandedLedgerSurveyCm.frame (ReachedMixedLedgerCm.Ready.expanded r)) ≤ B.expFrameW

theorem exactLedgersFitInRow {N field limit : ℕ}
    (c : MixedMainFrameCallbackCm.Resident) (ctx : T) (lo hi : ℕ)
    (report : List Bool) (original : List (ReachedRow N))
    (rows : List (ReachedMixedLedgerCm.Ready (N := N) c field report limit))
    (mixedStepsCap maxFlagCap : ℕ)
    (hMounted : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap)
    (hNarrow : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagCap) :
    LedgersFitInRow c ctx lo hi report original rows
      (exactLedgersBounds c ctx lo hi report original rows mixedStepsCap maxFlagCap) where
  origCount := le_rfl
  retCount := le_rfl
  origRawW := fun _ hr =>
    (le_rowMax_of original (fun r => width (r.output field lo hi)) hr).trans (le_max_left _ _)
  ctxW := le_rfl
  wideLen := le_rfl
  narrowLen := le_rfl
  wideCells := le_rfl
  narrowCells := le_rfl
  peelLimit := le_rfl
  reportLen := le_rfl
  baseSz := le_rfl
  wideBaseSz := le_rfl
  wideBase := le_rfl
  arcLen := le_rfl
  arcW := fun _ hx => le_rowMax_of c.probes.archive (fun x => width (CorrectedPublicLowerDemandCm.frame x)) hx
  mixedTreeW := le_rfl
  mixedCost := le_rfl
  rowRawW := fun _ hr =>
    (le_rowMax_of rows (fun r => width (ReachedMixedLedgerCm.Ready.raw lo hi r)) hr).trans (le_max_right _ _)
  rowJobW := fun _ hr => le_rowMax_of rows (fun r => width (RetainedMainSignedJobCm.job r.source r.signed)) hr
  rowOutW := fun _ hr => le_rowMax_of rows (fun r => width ((PrivateMixedLedgersCm.result r).tree atomTree)) hr
  rowOidW := fun _ hr => le_rowMax_of rows (fun r => width (RetainedMainSignedJobCm.identity r.source)) hr
  rowSkelW := fun _ hr => le_rowMax_of rows (fun r => width (PrivateMixedLedgersCm.rowSkeleton r)) hr
  rowOutEntries := fun _ hr => le_rowMax_of rows (fun r => (PrivateMixedLedgersCm.result r).entries.length) hr
  rowAtoms := fun _ hr =>
    le_rowMax_of rows (fun r => (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries).length) hr
  rowRats := fun _ hr =>
    le_rowMax_of rows (fun r => (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries).length) hr
  rowAtomMeta := fun _ hr _ ha =>
    ⟨(le_rowMax_of _ (fun a : ExpandedSignedSplitCm.SignedAtom => a.1.ordinal.size) ha).trans
       (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries)
         fun a => a.1.ordinal.size) hr),
     (le_rowMax_of _ (fun a : ExpandedSignedSplitCm.SignedAtom => a.2.natAbs.size) ha).trans
       (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries)
         fun a => a.2.natAbs.size) hr)⟩
  rowRatMeta := fun _ hr _ he =>
    ⟨(le_rowMax_of _ (fun e : FifthSignedSourceWord.RationalKey × ℤ => keyFee e.1) he).trans
       (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries)
         fun e => keyFee e.1) hr),
     (le_rowMax_of _ (fun e : FifthSignedSourceWord.RationalKey × ℤ => e.2.natAbs.size) he).trans
       (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries)
         fun e => e.2.natAbs.size) hr)⟩
  rowMounted := hMounted
  rowNarrow := hNarrow
  rowExpFrameW := fun _ hr => le_rowMax_of rows (fun r => width (ExpandedLedgerSurveyCm.frame r.expanded)) hr

structure DriverWorkFitInRow {N k : ℕ} (C : ℕ) [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (D : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds) : Prop where
  ledgersFit : LedgersFitInRow l.resident l.context l.windows.low l.windows.high
    l.report l.original l.retained D.ledgers
  firstCertsLen : (PrivateCompletionDictionaryCm.frames first).length ≤ D.firstCertsLen
  laterCertsLen : (PrivateCompletionDictionaryCm.frames later).length ≤ D.laterCertsLen
  eraseCostLe : eraseCost ≤ D.eraseCost
  erasureMaxLen : ∀ i, (l.resident.erasure i).length ≤ D.erasureMaxLen
  inputMaxLen : ∀ i, (l.input i).length ≤ D.inputMaxLen
  qQuotaLe : qQuota ≤ D.qQuota
  solverLimitLe : solverLimit ≤ D.solverLimit
  sparseCount : l.count = D.sparseCount
  sparseRowsLen : (ExpandedLedgerSurveyCm.rows l.records).length = D.sparseRowsLen
  sparseEdges : ((ExpandedLedgerSurveyCm.rows l.records).map List.length).sum = D.sparseEdges
  sparseCols : (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length = D.sparseCols
  sparseW : MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records) = D.sparseW
  surveyPrice : ExpandedLedgerSurveyCm.price l.records solverLimit ≤ D.surveyPrice
  dimMountPrice : SparseDimensionMountCm.price (ExpandedLedgerSurveyCm.info l.records)
    (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length ≤ D.dimMountPrice
  kSize : k.size ≤ D.kSize
  columns : C = D.columns
  fWidth : width f = D.fWidth
  ratCaps : p = D.ratCaps
  ratViewTotal : ReachedSignedRationalArchiveCm.total l.signed ≤ D.ratViewTotal
  ratViewLen : (ReachedSignedRationalArchiveCm.payload l.signed).length ≤ D.ratViewLen
  scratchLen : c.index.length + c.limit.length + c.clock.length ≤ D.scratchLen
  scalarLimit : l.windows.limit = D.scalarLimit
  recipeVisits : ∀ s ∈ slots, ResidentFieldRecipeCm.visits F s.id s.width ≤ D.recipeCtxM
  recipeMsg : ∀ s ∈ slots, width (ResidentRecipeQueueCm.message s) ≤ D.recipeCtxM
  recipeCtx : width (ResidentRecipeQueueCm.context N f) ≤ D.recipeCtxM
  recipeItemW : ∀ s ∈ slots, ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s) ≤ D.recipeItemM
  recipeItemWire : ∀ s ∈ slots, (ResidentRecipeQueueCm.wire s).length ≤ D.recipeItemM
  slotCount : slots.length = D.slotCount
  resetReadMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots,
    PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ ≤ D.resetReadMax
  fieldIdSzMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots, q.field.size ≤ D.fieldIdSzMax
  fieldExecSum : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ansLen := (Validate.binary (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).length
    ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
      ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
        (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
        (3 * ansLen + 4 + 1 + 7) + 1 +
        SelectedSignedFieldPacketCm.price q l.signed A
          (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).sum ≤
      D.fieldExecSum
  crtBillCap : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    MultiFieldFoldCm.bill A ps ≤ D.crtBillCap
  crtStreamLen : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    (MultiFieldFoldCm.stream ps).length ≤ D.crtStreamLen

private theorem foldr_max_le_inRow {α : Type} (xs : List α) (g : α → ℕ) :
    ∀ x ∈ xs, g x ≤ xs.foldr (fun y acc => max (g y) acc) 0 := by
  induction xs with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih x htl).trans (le_max_right _ _)

theorem exactDriverWorkFitInRow {N k : ℕ} (C : ℕ) [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap : ℕ)
    (hErMax : ∀ i, (l.resident.erasure i).length ≤ erasureMaxCap)
    (hInMax : ∀ i, (l.input i).length ≤ inputMaxCap)
    (hMounted : ∀ r ∈ l.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap)
    (hNarrow : ∀ r ∈ l.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (n : MixedExpandedFlagsCm.Narrow l.resident.probes a), n.flags.length ≤ maxFlagCap) :
    DriverWorkFitInRow C big F f l p c slots A qQuota solverLimit
      qPos fair cursor first later eraseCost
      (exactDriverWorkBounds C F f l p c slots A qQuota solverLimit qPos fair cursor
        first later eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap) := by
  dsimp only [exactDriverWorkBounds]
  exact {
    ledgersFit := exactLedgersFitInRow l.resident l.context l.windows.low l.windows.high
      l.report l.original l.retained mixedStepsCap maxFlagCap hMounted hNarrow
    firstCertsLen := le_rfl
    laterCertsLen := le_rfl
    eraseCostLe := le_rfl
    erasureMaxLen := hErMax
    inputMaxLen := hInMax
    qQuotaLe := le_rfl
    solverLimitLe := le_rfl
    sparseCount := rfl
    sparseRowsLen := rfl
    sparseEdges := rfl
    sparseCols := rfl
    sparseW := rfl
    surveyPrice := le_rfl
    dimMountPrice := le_rfl
    kSize := le_rfl
    columns := rfl
    fWidth := rfl
    ratCaps := rfl
    ratViewTotal := le_rfl
    ratViewLen := le_rfl
    scratchLen := le_rfl
    scalarLimit := rfl
    recipeVisits := fun s hs =>
      (foldr_max_le_inRow slots (fun u => ResidentFieldRecipeCm.visits F u.id u.width) s hs).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    recipeMsg := fun s hs =>
      (foldr_max_le_inRow slots (fun u => width (ResidentRecipeQueueCm.message u)) s hs).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    recipeCtx := le_max_left _ _
    recipeItemW := fun s hs =>
      (foldr_max_le_inRow slots (fun u => ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request u)) s hs).trans
        (le_max_left _ _)
    recipeItemWire := fun s hs =>
      (foldr_max_le_inRow slots (fun u => (ResidentRecipeQueueCm.wire u).length) s hs).trans
        (le_max_right _ _)
    slotCount := rfl
    resetReadMax := fun q hq =>
      foldr_max_le_inRow (ResidentRecipeRecoveryMountCm.ready slots)
        (fun u => PrivateRecipeResetStepsCm.readCost ⟨N, u⟩) q hq
    fieldIdSzMax := fun q hq =>
      foldr_max_le_inRow (ResidentRecipeRecoveryMountCm.ready slots) (fun u => u.field.size) q hq
    fieldExecSum := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl
    crtBillCap := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl
    crtStreamLen := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl }

namespace InRowLedgersHelper
open PrivateMixedLedgersCm
open ReachedMixedLedgerCm (Ready)
open FullExpandedFrameLedgerCm (bank expandedPort)
open BitTape.Packing.Queue (place)
open OrderedPhysicalPeelCm (frames)
open WideCompletionGateCm (eligible)
open Wave3GCRTParityLabels (Column)
open PrivateMixedLedgersCm (work)
open private peelSkelRowFee peelAllRowsFee peelSkel_walk_exec divCost2_le fastRatAppendFee_le selectLink qualified_fee_le walk_price_mono batch_width_le postPeel_exec_raw from PrivateMixedLedgersCm
open private selected_map from ReachedMixedLedgerCm
open private mount mounted retainedSource privateWalk machineLink from FullExpandedFrameLedgerCm
open private projection from RetainedMainPeelCm

local instance : DecidableEq Port := Classical.decEq _

theorem fastFlagsCost_le_inRow {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N := N) c field report limit)
    (ordCap mixedCostMax mixedStepsMax maxFlagLen atomExpCap : ℕ)
    (hCost : c.probes.mixed.cost ≤ mixedCostMax)
    (hOrd : ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries,
      a.1.ordinal.size ≤ ordCap ∧ a.2.natAbs.size ≤ atomExpCap)
    (hTr : ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries,
      ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsMax ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagLen)
    (hNar : ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries,
      ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagLen) :
    fastFlagsCost r ≤
      (ExpandedSignedSplitCm.atomPart (result r).entries).length *
        (85 * (c.probes.base.size + c.probes.wideBase.size + ordCap + 1) +
          (mixedCostMax + mixedStepsMax + 525 * atomExpCap + 120) + 22 * maxFlagLen + 100) + 12 := by
  have hAux : ∀ {as : List ExpandedSignedSplitCm.SignedAtom} {es : List (SparseParityRuns.Entry Column)}
      {sp : ℕ} (tr : MixedExpandedFlagsCm.Trace c.probes as es sp),
      (∀ a ∈ as, a.1.ordinal.size ≤ ordCap ∧ a.2.natAbs.size ≤ atomExpCap) →
      (∀ a ∈ as, ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsMax ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagLen) →
      (∀ a ∈ as, ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagLen) →
      ∃ n, FastTrace c.probes as es n ∧
        n ≤ as.length *
          (85 * (c.probes.base.size + c.probes.wideBase.size + ordCap + 1) +
            (mixedCostMax + mixedStepsMax + 525 * atomExpCap + 120) + 22 * maxFlagLen + 100) + 12 := by
    intro as es sp tr
    induction tr with
    | done => intro _ _ _; exact ⟨12, .done, by simp⟩
    | @main a rest out sp before field m tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx))
        (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        (fun x hx => hN x (List.mem_cons_of_mem _ hx))
      obtain ⟨hSt, hFl⟩ := hM a List.mem_cons_self m
      have hOA := (hO a List.mem_cons_self).1
      refine ⟨_, .main before field m ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, List.length_cons,
        Nat.add_mul, one_mul]
      omega
    | @wide a rest out sp after later field m tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx))
        (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        (fun x hx => hN x (List.mem_cons_of_mem _ hx))
      obtain ⟨hSt, hFl⟩ := hM a List.mem_cons_self m
      have hOA := (hO a List.mem_cons_self).1
      refine ⟨_, .wide after later field m ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, List.length_cons,
        Nat.add_mul, one_mul]
      omega
    | @narrow a rest out sp nar tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx))
        (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        (fun x hx => hN x (List.mem_cons_of_mem _ hx))
      have hFl := hN a List.mem_cons_self nar
      obtain ⟨hOA, hEA⟩ := hO a List.mem_cons_self
      have hDiv := divCost2_le a.2.natAbs
      refine ⟨_, .narrow nar ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, fastNarrowFee,
        List.length_cons, Nat.add_mul, one_mul]
      omega
  obtain ⟨n, ftr, hn⟩ := hAux r.reached hOrd hTr hNar
  exact (Nat.find_min' (fastTrace_of_trace r.reached) ftr).trans hn

private theorem peelAllRowsFee_le_inRow {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {ctx : T} {lo hi : ℕ} {report : List Bool} {original : List (ReachedRow N)}
    {rows : List (Ready (N := N) c field report limit)} {B : LedgersBounds}
    (hFit : LedgersFitInRow c ctx lo hi report original rows B) :
    peelAllRowsFee lo hi ctx rows + 1 ≤ capPeelAllFee B := by
  have hRow : ∀ r ∈ rows,
      ((2 * width (Ready.raw lo hi r) + 2 * width ctx + 4) + 1 + peelSkelRowFee lo hi ctx r + 1 +
        (width (rowSkeleton r) + 1)) + 2 ≤ capPeelRowFee B := by
    intro r hr
    have hRawW := hFit.rowRawW r hr
    have hRawW' : width (r.source.output field lo hi) ≤ B.rawW := hRawW
    have hCtxW := hFit.ctxW
    have hJobW := hFit.rowJobW r hr
    have hSignedW : width (r.signed.tree atomTree) ≤ B.jobW := by
      have h := hJobW
      simp only [RetainedMainSignedJobCm.job, TreeIO.pair_width] at h
      omega
    have hOutW := hFit.rowOutW r hr
    have hOidW := hFit.rowOidW r hr
    have hSkelW := hFit.rowSkelW r hr
    have hEntL := hFit.rowOutEntries r hr
    have hUnwrap : TreeIO.bill unwrap (.pair ctx (Ready.raw lo hi r)) (Ready.raw lo hi r) true 5 ≤
        TreeIO.cubic unwrap (40 * (B.ctxW + B.rawW + 1) + 40 * B.rawW + 45) := by
      apply TreeIO.cubic_bound; unfold TreeIO.visits; simp only [TreeIO.pair_width]; omega
    have hJobBill : TreeIO.bill RetainedMainSignedJobCm.program
        (r.source.output field lo hi) (RetainedMainSignedJobCm.job r.source r.signed) true 20 ≤
        TreeIO.cubic RetainedMainSignedJobCm.program (40 * B.rawW + 40 * B.jobW + 60) := by
      apply TreeIO.cubic_bound; unfold TreeIO.visits; omega
    have hProjBill : TreeIO.bill (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil)
        (RetainedMainSignedJobCm.job r.source r.signed) (r.signed.tree atomTree) false 5 ≤
        TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil) (40 * B.jobW + 40 * B.jobW + 45) := by
      apply TreeIO.cubic_bound; unfold TreeIO.visits; omega
    have hFstBill : TreeIO.bill fstOnly
        (RetainedMainSignedJobCm.job r.source r.signed) (RetainedMainSignedJobCm.identity r.source) false 5 ≤
        TreeIO.cubic fstOnly (40 * B.jobW + 40 * B.oidW + 45) := by
      apply TreeIO.cubic_bound; unfold TreeIO.visits; omega
    have hSplitPrice : ExpandedSignedSplitCm.price (result r) ≤
        TreeIO.cubic ExpandedSignedSplitCm.program (40 * B.outW + 40 * B.skelW + 70 * B.outEntries + 60) := by
      have hOutSkel : width (ExpandedSignedSplitCm.output (result r)) ≤ B.skelW := by
        have := hSkelW; simp only [rowSkeleton, TreeIO.pair_width] at this; omega
      have hFeeLe : ExpandedSignedSplitCm.fee (result r).entries + 12 ≤ 70 * B.outEntries + 20 := by
        have hAux : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
            ExpandedSignedSplitCm.fee es ≤ 70 * es.length + 8 := by
          intro es; induction es with
          | nil => simp [ExpandedSignedSplitCm.fee]
          | cons e es ih => cases e; simp only [ExpandedSignedSplitCm.fee, List.length_cons]; omega
        have := hAux (result r).entries; omega
      apply TreeIO.cubic_bound; unfold TreeIO.visits; omega
    have hPeelGate : WideNarrowPeelGateCm.fee c.wide c.narrow report limit ≤
        5 * B.wideCells + Walk.price OrderedPhysicalPeelCm.program B.peelLimit (B.wideLen + B.narrowLen) + 15 := by
      have hEligCells : (frames atomTree (eligible report c.wide)).length ≤ B.wideCells := by
        unfold eligible; split_ifs
        · simp [frames, batch]
        · exact hFit.wideCells
      have hEligLen : ((eligible report c.wide) ++ c.narrow).length ≤ B.wideLen + B.narrowLen := by
        unfold eligible; split_ifs
        · simp; have := hFit.narrowLen; omega
        · simp; have := hFit.wideLen; have := hFit.narrowLen; omega
      have hWalk : Walk.price OrderedPhysicalPeelCm.program limit ((eligible report c.wide) ++ c.narrow).length ≤
          Walk.price OrderedPhysicalPeelCm.program B.peelLimit (B.wideLen + B.narrowLen) :=
        walk_price_mono OrderedPhysicalPeelCm.program hFit.peelLimit hEligLen
      simp only [WideNarrowPeelGateCm.fee]
      have hWideCells := hFit.wideCells
      split_ifs <;> omega
    have hNarCells := hFit.narrowCells
    have hRepLen := hFit.reportLen
    have hArchW : width (PostPeelSignedArchiveCm.frame (result r)) = width ((result r).tree atomTree) := rfl
    have hProjBill' : TreeIO.bill projection
        (RetainedMainSignedJobCm.job r.source r.signed) (r.signed.tree atomTree) false 5 ≤
        TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil) (40 * B.jobW + 40 * B.jobW + 45) :=
      hProjBill
    simp only [peelSkelRowFee, capPeelRowFee, RetainedMainPeelCm.fee, TreeTapePairCm.fee, hArchW]
    omega
  have hSum : ∀ rs : List (Ready (N := N) c field report limit),
      (∀ r ∈ rs, ((2 * width (Ready.raw lo hi r) + 2 * width ctx + 4) + 1 +
        peelSkelRowFee lo hi ctx r + 1 + (width (rowSkeleton r) + 1)) + 2 ≤ capPeelRowFee B) →
      peelAllRowsFee lo hi ctx rs ≤ rs.length * capPeelRowFee B := by
    intro rs hrs; induction rs with
    | nil => simp [peelAllRowsFee]
    | cons r rs ih =>
      have h1 := hrs r List.mem_cons_self
      have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
      simp only [peelAllRowsFee, List.length_cons, Nat.add_mul, one_mul]; omega
  have h1 := hSum rows hRow
  have h2 := Nat.mul_le_mul_right (capPeelRowFee B) hFit.retCount
  simp only [capPeelAllFee]; omega

theorem produced_with_origin_fast_inRow {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N)) (clean : List Bool)
    (rows : List (Ready (N := N) c field report limit)) (B : LedgersBounds)
    (hFit : LedgersFitInRow c ctx lo hi report original rows B)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (signedTape : Store InitialMainSignedLedgerCm.Port Cell)
    (size : original.length = clean.length)
    (measured : c.erasure WideQualifiedMaskCm.maskPort = bits clean)
    (kept : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean)
    (signed : signedTape CappedPrivateDescendantBatchCm.descendantPort =
      (batch (ReachedRow.output field lo hi) original).reverse) :
    let initial := QualifiedRetainedMainCm.bank c.erasure signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0)
    let start := bank initial (fun _ => []) (ExpandedFrameWalkCm.bank (place ctx [] []) (work c [])) []
    ∃ (done : Store Port Cell) (spent : ℕ), block.Exec start done [] spent ∧
      spent ≤ ledgersWorkCap B ∧
      done expandedPort = (ExpandedSignedLedgerAppendCm.stream (rows.map Ready.expanded)).reverse ∧
      done signedPort = (PostPeelSignedArchiveCm.stream (rows.map result)).reverse ∧
      done countPort = Compact.bin (clean.count true) ∧
      done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
  intro initial start
  obtain ⟨selection, tapeSel, count⟩ := QualifiedRetainedMainCm.mounted c.erasure signedTape original clean
    field lo hi size signed measured
  let entries := (original.map (ReachedRow.output field lo hi)).zip clean
  let retained := QualifiedRetainedMainCm.bank c.erasure signedTape (RetainedSignedMainFramesCm.output entries)
  have filtered : RetainedSignedMainFramesCm.retained entries = rows.map (Ready.raw lo hi) := by
    change DescendantExpandedSparseCm.selected (original.map (ReachedRow.output field lo hi)) clean = _
    rw [selected_map, ← kept, List.map_map]; rfl
  let raw := batch id (rows.map (Ready.raw lo hi))
  have selected : retained QualifiedRetainedMainCm.outputPort = raw.reverse := by
    change retained QualifiedRetainedMainCm.outputPort =
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.retained entries)).reverse at tapeSel
    rw [tapeSel, filtered]; simp [raw, RetainedSignedMainFramesCm.framed]
  let setup (src frames archive : List Cell) :=
    bank retained (fun _ => []) (ExpandedFrameWalkCm.bank (place ctx src frames) (work c archive)) []
  have select := selectLink.drawRun selection (m := start) (s := setup [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_|_)|(_|u)) h
      · cases h
      · rfl
      · rfl
      · cases u; rfl)
  have load := mounted (Work := Work) retainedSource (by nofun) retained (fun _ => []) ctx [] [] raw
    (work c []) selected
  rw [List.append_nil] at load
  have walk := peelSkel_walk_exec c ctx lo hi report rows guard [] []
  simp only [List.append_nil] at walk
  let skelRev := (batch rowSkeleton rows).reverse
  let exactSigned := (PostPeelSignedArchiveCm.stream (rows.map result)).reverse
  have hRawEq : batch (Ready.raw lo hi) rows = raw := by
    simp [raw, batch, List.flatMap_map]
  rw [hRawEq] at walk
  have peelStep : (privateWalk _).Exec (setup raw [] []) (setup [] skelRev exactSigned)
      (peelAllRowsFee lo hi ctx rows + 1) :=
    machineLink.subrun walk (m := setup raw [] []) (s := setup [] skelRev exactSigned)
      (fun _ => rfl) (fun _ => rfl) (by
        rintro (_|(_|u)) h
        · rfl
        · cases h
        · cases u; rfl)
  have hVisits : ∀ r ∈ rows, fastParityRowVisits r ≤ capRowVisits B := by
    intro r hr
    have hFl := fastFlagsCost_le_inRow r B.ordCap B.mixedCostMax B.mixedStepsMax B.maxFlagLen B.atomExpCap
      hFit.mixedCost (hFit.rowAtomMeta r hr) (hFit.rowMounted r hr) (hFit.rowNarrow r hr)
    have hRat := fastRatAppendFee_le (ExpandedSignedSplitCm.rationalPart (result r).entries)
      B.ratKeyCap B.ratExpCap (hFit.rowRatMeta r hr)
    have hAt := hFit.rowAtoms r hr
    have hRt := hFit.rowRats r hr
    have hEF := hFit.rowExpFrameW r hr
    have hB1 := hFit.baseSz; have hB2 := hFit.wideBaseSz
    have hMulFl : (ExpandedSignedSplitCm.atomPart (result r).entries).length *
        (85 * (c.probes.base.size + c.probes.wideBase.size + B.ordCap + 1) +
          (B.mixedCostMax + B.mixedStepsMax + 525 * B.atomExpCap + 120) + 22 * B.maxFlagLen + 100) ≤
        B.atomCap * (85 * (B.baseSz + B.wideBaseSz + B.ordCap + 1) +
          (B.mixedCostMax + B.mixedStepsMax + 525 * B.atomExpCap + 120) + 22 * B.maxFlagLen + 100) :=
      Nat.mul_le_mul hAt (by omega)
    have hMulRt : (ExpandedSignedSplitCm.rationalPart (result r).entries).length *
        (B.ratKeyCap + 525 * B.ratExpCap + 110) ≤
        B.ratEntries * (B.ratKeyCap + 525 * B.ratExpCap + 110) :=
      Nat.mul_le_mul_right _ hRt
    simp only [fastParityRowVisits, capRowVisits]; omega
  obtain ⟨postPaid, hPost, hPostLe⟩ :=
    postPeel_exec_raw c ctx lo hi report original rows B (capRowVisits B)
      hFit.retCount hFit.baseSz hFit.wideBaseSz hFit.wideBase hFit.arcLen hFit.arcW hFit.mixedTreeW
      hFit.rowSkelW hFit.rowAtoms (fun r hr a ha => (hFit.rowAtomMeta r hr a ha).1)
      hFit.rowExpFrameW hVisits le_rfl (setup [] skelRev exactSigned) rfl rfl
  let done := Function.update (setup [] skelRev exactSigned) expandedPort
    (ExpandedSignedLedgerAppendCm.stream (rows.map Ready.expanded)).reverse
  have hAll : block.Exec start done [] _ :=
    select.seq (((load.seq peelStep).seq hPost).draw)
  have hSelFee := qualified_fee_le original clean field lo hi B.origCount B.rawW size hFit.origCount hFit.origRawW
  have hMountFee : FullExpandedFrameLedgerCm.mountFee raw ≤ capMountFee B := by
    have hRawL : raw.length ≤ B.retCount * (B.rawW + 1) := by
      rw [← hRawEq]
      exact (batch_width_le _ rows B.rawW hFit.rowRawW).trans (Nat.mul_le_mul_right _ hFit.retCount)
    simp only [FullExpandedFrameLedgerCm.mountFee, capMountFee]; omega
  have hPeelFee := peelAllRowsFee_le_inRow hFit
  have hTotalLe : QualifiedRetainedMainCm.fee entries + 1 +
      ((FullExpandedFrameLedgerCm.mountFee raw + 1 + (peelAllRowsFee lo hi ctx rows + 1)) + 1 + postPaid) ≤
      ledgersWorkCap B := by
    dsimp only [entries]; simp only [ledgersWorkCap, capSelectFee]; omega
  have hExpOut : done expandedPort = (ExpandedSignedLedgerAppendCm.stream (rows.map Ready.expanded)).reverse := by
    simp [done]
  have hSigOut : done signedPort = exactSigned := by
    have hNe : signedPort ≠ expandedPort := by nofun
    simp [done, hNe]; rfl
  have hCntOut : done countPort = Compact.bin (clean.count true) := by
    have hNe : countPort ≠ expandedPort := by nofun
    simp only [done, Function.update_of_ne hNe]; exact count
  have hSrcOut : done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
    have hNe : (Sum.inl (.inl QualifiedRetainedMainCm.outputPort) : Port) ≠ expandedPort := by nofun
    simpa [done, hNe, setup, bank, raw, batch, List.flatMap_map] using selected
  exact ⟨done, _, hAll, hTotalLe, hExpOut, hSigOut, hCntOut, hSrcOut⟩
end InRowLedgersHelper

namespace InRowRecoveryHelper
open Wave3GConcreteGoldenDriverWorkCm
open ExpandedLedgerSurveyCm (rows)
open DescendantExpandedSparseCm (sparseAnswer)
open PrivateMixedDriverTailCm (RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open private rationalExec tag_test closeReady sources closeRead close_exec rowTag tagIsRow
  succeed scalarExec recipeExec close from PrivateMixedRecoveryTailCm
open private recipeLink queueLink from ResidentRecipeRecoveryMountCm

theorem recoveryTail_reached_bounded_inRow {N k C : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRow C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D)
    (h : q ≤ l.count)
    (prod : Store PrivateMixedLedgersCm.Port Cell)
    (solver : Store ExpandedSparseCm.Tape Cell)
    (archiveSigned : prod PrivateMixedLedgersCm.signedPort = (PostPeelSignedArchiveCm.stream l.signed).reverse)
    (originalTape : prod (.inl (.inl QualifiedRetainedMainCm.outputPort)) =
      (batch (ReachedRow.output l.windows.field l.windows.low l.windows.high) l.origins).reverse)
    (replyTape : solver ReachedExpandedRadixCm.answerAt =
      Validate.binary (MaterializedRecordEncoder.width (rows l.records))
        (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor))
    (statusTape : solver ReachedExpandedRadixCm.statusAt =
      [.bit (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor).isSome])
    (okay : (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor).isSome = true)
    (liveMax : ℕ)
    (hLivePort : ∀ i, (PrivateMixedSparsePortCm.state prod solver [] [.bit true] i).length ≤ liveMax) :
    let live := PrivateMixedSparsePortCm.state prod solver [] [.bit true]
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    let publicRoot := (PrivateMixedRationalTailCm.eval p F l.signed reply).1
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    let ratCap := PrivateMixedRationalTailCm.rationalTailCap N k D.columns D.fWidth D.sparseW D.ratCaps l.signed
    let scalarCap :=
      (4 * (D.ledgers.retCount * (D.scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount) +
      (10 * (D.ledgers.retCount * (D.sparseW + 4)) + 30 * (D.ledgers.retCount * (D.scalarLimit + 1)) +
        Pick.Fold.steps N D.ledgers.retCount + 50 * D.ledgers.retCount + 80)
    let resetCap := 130 * D.resetReadMax + 10 * D.fieldIdSzMax + 250
    let bootCap := (3 * liveMax + 5) * BootSlotsHelper.count + 1
    let recipeCap :=
      ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM D.slotCount + 1 +
      bootCap + 1 + (D.slotCount * (2 * resetCap + 6) + 2 * D.fieldExecSum + 1)
    let crtCap :=
      3 * D.crtStreamLen + D.crtBillCap + 512 * (N.size + 1) ^ 3 + 15 * N.size + D.scratchLen + 80
    ∃ (done : Store PrivateMixedRecoveryTailCm.Tape Cell) (recCost : ℕ),
      (PrivateMixedRecoveryTailCm.block (F := F) (f := f) big).Exec
        (PrivateMixedRecoveryTailCm.bank live (PrivateMixedLiveEchoCm.localState p c seed slots live live live))
        done recCost ∧
      recCost ≤ ratCap + scalarCap + recipeCap + crtCap + 20 ∧
      (∀ i, done (PrivateMixedRecoveryTailCm.compactAt i) =
        Compact.output N (PrivateMixedRecoveryTailCm.result A
          (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) ps publicRoot) i) ∧
      ∀ d, PrivateMixedRecoveryTailCm.result A
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) ps publicRoot = some d →
        BitXHeap.Safe N d := by
  intro live reply publicRoot ps ratCap scalarCap resetCap bootCap recipeCap crtCap
  let srcCtx : PrivateRecipeResetPortsCm.Context :=
    ⟨prod, solver, (PostPeelSignedArchiveCm.stream l.signed).reverse⟩
  let wVal := MaterializedRecordEncoder.width (rows l.records)
  let recipeState := ResidentRecipeRecoveryMountCm.bank (Walk.place
    (batch ResidentRecipeQueueCm.message slots) (ResidentRecipeQueueCm.context N f) [])
    (ResidentRecipeRecoveryMountCm.stage srcCtx (PrivateRecipeQueueBootCm.blank []))
  let base := PrivateMixedRecoveryTailCm.initial (k := k) p f live c seed recipeState
  have hLocalEq : PrivateMixedLiveEchoCm.localState p c seed slots live live live = base := rfl
  rw [hLocalEq]
  have hReplyLen : (reply.getD []).length ≤ l.signed.length := by
    have h1 := sparseAnswer_length_le l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    dsimp only [reply]
    simpa only [Ledger.signed, Ledger.records, List.length_map] using h1
  have hLiveSigned : live PrivateMixedSparsePortCm.recoveryPort = (PostPeelSignedArchiveCm.stream l.signed).reverse :=
    archiveSigned
  obtain ⟨rat, paidRat, recovered, hRatLe, wordOut, tag, keptRat⟩ :=
    PrivateMixedRationalTailCm.reached_fast wVal p F f live l.signed reply
      hLiveSigned replyTape statusTape big ready (recoverFits.rational reply okay) hReplyLen
  have hRatCapEq : PrivateMixedRationalTailCm.rationalTailCap N k C (width f) wVal p l.signed = ratCap := by
    dsimp only [wVal]; rw [hFit.columns, hFit.fWidth, hFit.sparseW, hFit.ratCaps]
  rw [hRatCapEq] at hRatLe
  let mid : PrivateMixedRecoveryTailCm.Local := {base with rational := rat}
  have aRat := rationalExec base recovered keptRat (fun _ => rfl)
  have gateRat := tag_test live mid publicRoot tag
  change rat PrivateMixedRationalResultCm.tagAt = Compact.bin (ReachedRationalPortCm.tagNumber publicRoot) at tag
  change rat PrivateMixedRationalResultCm.valueAt = Pick.Scalar.num N.size (ReachedRationalPortCm.value publicRoot) at wordOut
  cases actual : publicRoot with
  | failed =>
    rw [actual] at tag
    have wired := closeReady mid c (.failed : MainInternalChildLoop.Outcome N (ZMod N)) rfl rfl tag
    obtain ⟨last, finCost, closedR, hFinLe, ports⟩ := crtOutcomeClose_failed_bounded N c (sources mid)
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) mid ran ports
    have noRead : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = false := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_no (P := succeed (F := F) (f := f) big) noRead done),
      ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [crtCap]; omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · intro d hd; simp only [PrivateMixedRecoveryTailCm.result] at hd; cases hd
  | factor d safety =>
    rw [actual] at tag wordOut
    have wired := closeReady mid c (.factor d safety : MainInternalChildLoop.Outcome N (ZMod N)) rfl rfl tag
    have factorTape : (sources mid) 1 = Pick.Scalar.num N.size d := wordOut
    obtain ⟨last, finCost, closedR, hFinLe, ports⟩ :=
      crtOutcomeClose_early_bounded safety c (sources mid) factorTape
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) mid ran ports
    have noRead : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = false := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_no (P := succeed (F := F) (f := f) big) noRead done),
      ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [crtCap]; omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · intro fac hf; simp only [PrivateMixedRecoveryTailCm.result, Option.some.injEq] at hf
      exact hf ▸ safety
  | row z =>
    rw [actual] at tag wordOut
    have hOrigReply : (reply.getD []).length ≤ l.origins.length := by
      simpa only [Ledger.origins, Ledger.signed, List.length_map] using hReplyLen
    obtain ⟨privOut, spentSc, scanned, hScLe, scalarWord, scalarKept⟩ :=
      scalarRecovery_exec_bounded big live seed l.windows.field l.windows.low l.windows.high
        l.windows.limit wVal l.origins reply originalTape replyTape statusTape
        recoverFits.scalarRoom recoverFits.scalarContext recoverFits.scalar hOrigReply
    have hScCapLe : spentSc ≤ scalarCap := by
      have hOrigLen : l.origins.length ≤ D.ledgers.retCount := by
        simp only [Ledger.origins, List.length_map]; exact hFit.ledgersFit.retCount
      have hWalkMono : Walk.price fast.code (fast.fee l.windows.limit) l.origins.length ≤
          Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount := by
        rw [hFit.scalarLimit]
        unfold Walk.price Walk.unit TreeIO.cubic TreeIO.gas Arena.segmentCost Boot.price Arena.work
          Arena.tick Extract.price Arena.price
        gcongr
      have hFoldMono : Pick.Fold.steps N l.origins.length ≤ Pick.Fold.steps N D.ledgers.retCount :=
        Pick.Fold.steps_mono hOrigLen
      have hMul1 : l.origins.length * (l.windows.limit + 1) ≤ D.ledgers.retCount * (D.scalarLimit + 1) := by
        rw [hFit.scalarLimit]; exact Nat.mul_le_mul_right _ hOrigLen
      have hMul2 : l.origins.length * (wVal + 4) ≤ D.ledgers.retCount * (D.sparseW + 4) := by
        rw [show wVal = D.sparseW from hFit.sparseW]; exact Nat.mul_le_mul_right _ hOrigLen
      dsimp only [scalarCap]; omega
    have bSc := scalarExec mid scanned scalarKept (fun _ => rfl)
    let both : PrivateMixedRecoveryTailCm.Local := {mid with scalar := privOut}
    have hRecEmit := ResidentRecipeLiteralQueueCm.reached_fast big slots D.recipeCtxM D.recipeItemM
      hFit.recipeVisits hFit.recipeMsg hFit.recipeCtx hFit.recipeItemW hFit.recipeItemWire
    rw [ResidentRecipeRecoveryMountCm.wired slots] at hRecEmit
    let jobsStream := ReachedPrivateRecoveryQueueCm.jobs (ResidentRecipeRecoveryMountCm.ready slots)
    let ctxRec := ResidentRecipeQueueCm.context N f
    let stage0 := ResidentRecipeRecoveryMountCm.stage srcCtx (PrivateRecipeQueueBootCm.blank [])
    have hRecWrite := recipeLink.subrun hRecEmit
      (m := ResidentRecipeRecoveryMountCm.bank (Walk.place (batch ResidentRecipeQueueCm.message slots) ctxRec []) stage0)
      (s := ResidentRecipeRecoveryMountCm.bank (Walk.place jobsStream ctxRec []) stage0)
      (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h'; cases h'; rfl)
    have hBoot := PrivateRecipeQueueBootCm.loaded srcCtx jobsStream [] archiveSigned
    have hBootLe : PrivateRecipeQueueBootCm.price srcCtx ≤ bootCap := by
      refine BootSlotsHelper.price_le srcCtx liveMax ?_ ?_
      · have := hLivePort PrivateMixedSparsePortCm.recoveryPort
        change (PostPeelSignedArchiveCm.stream l.signed).reverse.length ≤ liveMax
        rw [← archiveSigned]; exact this
      · intro sp; exact hLivePort (.inr (.inr (.inr (.inl sp))))
    have hFieldSumLe :
        ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
          ReachedSignedFieldLoadCm.price srcCtx.sparse q l.signed + 1 +
            SelectedSignedFieldPacketCm.price q l.signed A wVal reply).sum ≤ D.fieldExecSum := by
      have hSp : SelectedSignedSparseReplyCm.copyCost srcCtx.sparse =
          3 * (Validate.binary wVal reply).length + 4 + 1 + 7 := by
        unfold SelectedSignedSparseReplyCm.copyCost
        have hA : srcCtx.sparse ReachedExpandedRadixCm.answerAt = Validate.binary wVal reply := replyTape
        have hS : srcCtx.sparse ReachedExpandedRadixCm.statusAt = [.bit reply.isSome] := statusTape
        rw [hA, hS]; simp
      have hMapEq : ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
            ReachedSignedFieldLoadCm.price srcCtx.sparse q l.signed + 1 +
              SelectedSignedFieldPacketCm.price q l.signed A wVal reply) =
          ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
            ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
              (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
              (3 * (Validate.binary wVal reply).length + 4 + 1 + 7) + 1 +
              SelectedSignedFieldPacketCm.price q l.signed A wVal reply) := by
        refine List.map_congr_left (fun q _ => ?_)
        unfold ReachedSignedFieldLoadCm.price; rw [hSp]
      rw [hMapEq]; exact hFit.fieldExecSum h
    have hTailInit : PrivateRecipeQueueBootCm.installed srcCtx [] ReachedSignedFieldLoadCm.packetAt = [] := by
      simp [PrivateRecipeQueueBootCm.installed, PrivateRecipeQueueBootCm.blank,
        ReachedSignedFieldLoadCm.packetAt, SelectedSignedFieldPacketCm.packetAt]
    obtain ⟨finishedL, qPaid, hQExec, hQLe, hQPkt, _⟩ :=
      recipeQueue_exec_bounded srcCtx (ResidentRecipeRecoveryMountCm.ready slots) l.signed A wVal reply
        (PrivateRecipeQueueBootCm.installed srcCtx []) [] 0 resetCap
        (PrivateRecipeQueueBootCm.installed_stable srcCtx []) hTailInit
        archiveSigned rfl replyTape statusTape
        (le_of_eq (installed_capacity_zero srcCtx [] jobsStream))
        (fun q hq => by
          have h1 := hFit.resetReadMax q hq
          have h2 := hFit.fieldIdSzMax q hq
          dsimp only [resetCap]; omega)
    have hQRead := queueLink.subrun (hBoot.seq hQExec)
      (m := ResidentRecipeRecoveryMountCm.bank (Walk.place jobsStream ctxRec []) stage0)
      (s := ResidentRecipeRecoveryMountCm.bank (Walk.place [] ctxRec [])
        (ResidentRecipeRecoveryMountCm.stage srcCtx finishedL))
      (by rintro (_|u); rfl; cases u; rfl)
      (by rintro (_|u); rfl; cases u; rfl)
      (by
        rintro (p|_) h'
        · cases p <;> (first | rfl | cases h')
        · cases h')
    let readyRecipe := ResidentRecipeRecoveryMountCm.bank (Walk.place [] ctxRec [])
      (ResidentRecipeRecoveryMountCm.stage srcCtx finishedL)
    have dRec := recipeExec (F := F) (f := f) big both (out := readyRecipe)
      (hRecWrite.seq hQRead) (fun _ => rfl) (fun _ => rfl)
    have hRecCostLe : ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM slots.length + 1 +
        (PrivateRecipeQueueBootCm.price srcCtx + 1 + qPaid) ≤ recipeCap := by
      have hRdyLen : (ResidentRecipeRecoveryMountCm.ready slots).length = D.slotCount := by
        simp [ResidentRecipeRecoveryMountCm.ready, hFit.slotCount]
      rw [hRdyLen] at hQLe; rw [hFit.slotCount]; dsimp only [recipeCap]; omega
    let next : PrivateMixedRecoveryTailCm.Local := {both with recipe := readyRecipe}
    have wired := closeReady next c (.row z) rfl rfl tag
    have pack : (sources next) 0 = MultiFieldFoldCm.stream ps := by
      simpa only [sources, next, readyRecipe, ResidentRecipeRecoveryMountCm.packetsAt,
        ResidentRecipeRecoveryMountCm.bank, ResidentRecipeRecoveryMountCm.stage,
        PrivateMixedRecoveryQueueCm.packetsAt, PrivateRecipeResetCm.carry,
        PrivateMixedRecoveryQueueCm.bank, ReachedCRTProductCloseCm.sources,
        Sum.elim_inr, Sum.elim_inl, ps, List.append_nil] using hQPkt
    have publicTape : (sources next) 1 = Pick.Scalar.num N.size z.val := wordOut
    have privateTape : (sources next) 2 = Pick.Scalar.num N.size
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply).val := scalarWord
    obtain ⟨last, finCost, closedR, hFinLe, ports, safeR⟩ :=
      crtOutcomeClose_row_bounded A ps (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply)
        z big c (sources next) pack publicTape privateTape
    have hCrtLe : finCost ≤ crtCap := by
      have hB := hFit.crtBillCap h
      have hS := hFit.crtStreamLen h
      have hSc := hFit.scratchLen
      dsimp only [crtCap, ps, reply] at hB hS hFinLe ⊢; omega
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead next) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) next ran ports
    have readFields : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = true := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_yes (D := close) readFields ((bSc.seq dRec).seq done)),
      ?_, ?_, ?_⟩
    · omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using safeR
end InRowRecoveryHelper

namespace InRowDriverTailHelper
open Wave3GConcreteGoldenDriverWorkCm
open ExpandedLedgerSurveyCm (rows)
open DescendantExpandedSparseCm (sparseAnswer gateFee frameFee)
open PrivateMixedDriverTailCm (SolveFit RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open private expandedSparse_price_le from Wave3GConcreteGoldenDriverWorkCm
open PrivateMixedDriverTailCm (mark reject)
open private mountedProducer runSparse quotaPassed solverPassed tailExec tailLink mark_bank finished closed recovery from PrivateMixedDriverTailCm
open private counts from PrivateMixedSparsePortCm

private theorem expandedSparse_start_nil_zero_len_inRow (sp : ExpandedSparseCm.Tape) :
    (ExpandedSparseCm.start [] 0 sp).length ≤ 30 := by
  rcases sp with (((enc | u) | mrk) | b0) | extra
  · rcases enc with _ | p
    · decide
    · cases p <;> decide
  · cases u
    change (TreeIO.tape (Survey.state .nil 0 0)).length ≤ 30
    rw [TreeIO.tape_len]; simp [Survey.state, num, TreeIO.pair_width, TreeIO.nil_width]
  · rcases mrk with tr | metaP
    · rcases tr with t1 | t2
      · cases t1 <;> decide
      · cases t2 <;> decide
    · cases metaP <;> decide
  · cases b0 <;> decide
  · simp [ExpandedSparseCm.start, ExpandedSparseCm.bank, SparseDimensionMountCm.bank]

theorem driverTail_reached_bounded_inRow {N k C : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRow C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    let expStreamLen := D.ledgers.retCount * (D.ledgers.expFrameW + 1)
    let ledgersCap := PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + 1 +
      (3 * D.ledgers.origCount.size + 3 * expStreamLen + 9)
    let spCap := sparseSolveCap D
    let liveMax := D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + D.qQuota.size + spCap + 50
    let liveEchoCap := 3 * ((3 * liveMax + 5) * LiveEchoSlotsHelper.count + 1) + 2
    let ratCap := PrivateMixedRationalTailCm.rationalTailCap N k D.columns D.fWidth D.sparseW D.ratCaps l.signed
    let scalarCap :=
      (4 * (D.ledgers.retCount * (D.scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount) +
      (10 * (D.ledgers.retCount * (D.sparseW + 4)) + 30 * (D.ledgers.retCount * (D.scalarLimit + 1)) +
        Pick.Fold.steps N D.ledgers.retCount + 50 * D.ledgers.retCount + 80)
    let resetCap := 130 * D.resetReadMax + 10 * D.fieldIdSzMax + 250
    let bootCap := (3 * liveMax + 5) * BootSlotsHelper.count + 1
    let recipeCap :=
      ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM D.slotCount + 1 +
      bootCap + 1 + (D.slotCount * (2 * resetCap + 6) + 2 * D.fieldExecSum + 1)
    let crtCap :=
      3 * D.crtStreamLen + D.crtBillCap + 512 * (N.size + 1) ^ 3 + 15 * N.size + D.scratchLen + 80
    ∃ out paid, (PrivateMixedDriverTailCm.block (F := F) (f := f) big).Exec
        (PrivateMixedDriverTailCm.bank
          (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
        out coins paid ∧
      paid ≤ ledgersCap + spCap + liveEchoCap + ratCap + scalarCap + recipeCap + crtCap + 100 ∧
      Draw.Covers fair cursor coins ∧
      out PrivateMixedDriverTailCm.tagAt = [outcome.tag] ∧
      (∀ i, out (PrivateMixedDriverTailCm.compactAt i) = Compact.output N outcome.answer i) ∧
      ∀ d, outcome.answer = some d → BitXHeap.Safe N d := by
  intro s outcome coins expStreamLen ledgersCap spCap liveMax liveEchoCap ratCap scalarCap resetCap bootCap recipeCap crtCap
  let entry := PrivateMixedDriverTailCm.bank
    (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s []
  obtain ⟨prod, emitCost, emitted, hEmitLe, archiveFrames, archiveSigned, natural, originalTape⟩ :=
    InRowLedgersHelper.produced_with_origin_fast_inRow l.resident l.context
      l.windows.low l.windows.high l.report l.original l.mask l.retained D.ledgers hFit.ledgersFit
      l.latch l.signedTape l.shape l.actualMask l.selected l.actualSigned
  have built := mountedProducer (q := q) s emitted
  have measured : prod PrivateMixedLedgersCm.countPort = Compact.bin l.count := natural
  have hCntLe : l.count ≤ D.ledgers.origCount := by
    have h1 : l.count ≤ l.mask.length := List.count_le_length
    have h2 : l.original.length ≤ D.ledgers.origCount := hFit.ledgersFit.origCount
    have h3 := l.shape
    omega
  have hExpLen : (ExpandedSignedLedgerAppendCm.stream l.records).length ≤ expStreamLen := by
    have hAux : ∀ rs : List (ReachedMixedLedgerCm.Ready (N := N) l.resident l.windows.field l.report l.peelLimit),
        (∀ r ∈ rs, width (ExpandedLedgerSurveyCm.frame r.expanded) ≤ D.ledgers.expFrameW) →
        (ExpandedSignedLedgerAppendCm.stream (rs.map ReachedMixedLedgerCm.Ready.expanded)).length ≤
          rs.length * (D.ledgers.expFrameW + 1) := by
      intro rs hrs; induction rs with
      | nil => simp [ExpandedSignedLedgerAppendCm.stream, batch]
      | cons r rs ih =>
        have h1 := hrs r List.mem_cons_self
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, ExpandedSignedLedgerAppendCm.stream, batch, List.flatMap_cons,
          List.length_append, Packing.segment, TreeIO.tape_len, List.length_cons, List.length_nil,
          Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact (hAux l.retained hFit.ledgersFit.rowExpFrameW).trans (Nat.mul_le_mul_right _ hFit.ledgersFit.retCount)
  have hMirrorLe : PrivateMixedSolveMirrorsCm.price prod ≤ 3 * D.ledgers.origCount.size + 3 * expStreamLen + 9 := by
    unfold PrivateMixedSolveMirrorsCm.price
    rw [measured, Compact.bin_len,
      show prod PrivateMixedSparsePortCm.framePort = (ExpandedSignedLedgerAppendCm.stream l.records).reverse from archiveFrames,
      List.length_reverse]
    have hSz := Nat.size_le_size hCntLe; omega
  have hGateLe : gateFee l.count q ≤
      3 * D.ledgers.origCount.size + 5 + quotaGateCap D.ledgers.origCount.size D.qQuota.size := by
    unfold gateFee
    have hSz1 : l.count.size ≤ D.ledgers.origCount.size := Nat.size_le_size hCntLe
    have hSz2 : q.size ≤ D.qQuota.size := Nat.size_le_size hFit.qQuotaLe
    have h1 := quotaGate_price_le l.count q D.ledgers.origCount.size D.qQuota.size hSz1 hSz2
    omega
  by_cases h : q ≤ l.count
  · obtain ⟨solver, scan, covers, replyTape, statusTape, kept⟩ :=
      PrivateMixedSparsePortCm.solve prod l.records qPos h l.countFits measured archiveFrames
        solverLimit solveFits.positive solveFits.count solveFits.records fair cursor
    let live := PrivateMixedSparsePortCm.state prod solver [] [.bit true]
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    have hSparseLe :
        gateFee l.count q + 1 + (frameFee l.records + 1 + ExpandedSparseCm.price l.records l.count solverLimit + 2) ≤
        spCap := by
      have hFr : frameFee l.records ≤ 4 * expStreamLen + 6 := by unfold frameFee; omega
      have hES := expandedSparse_price_le l solverLimit D hFit.sparseCount hFit.sparseRowsLen
        hFit.sparseEdges hFit.sparseCols hFit.sparseW hFit.surveyPrice hFit.dimMountPrice
      dsimp only [spCap, sparseSolveCap, expStreamLen] at *; omega
    have b := runSparse s scan
    have gate : quotaPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = true := rfl
    have storedStatus : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome] := statusTape
    by_cases okay : reply.isSome = true
    · have gateSparse : solverPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = true := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true)) = true
        simp [storedStatus, okay]
      have hProdPort : ∀ i, (prod i).length ≤ D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers := by
        intro i
        have h1 := drawBlock_exec_length emitted i
        change (prod i).length ≤ (l.input i).length + emitCost at h1
        have h2 := hFit.inputMaxLen i; omega
      have hLivePort : ∀ i, (live i).length ≤ liveMax := by
        intro i
        have hScanLen := drawBlock_exec_length scan i
        have hInitLive : (PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) [] i).length ≤
            D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + D.qQuota.size + 40 := by
          rcases i with p | (cnt | (frm | (sp | (fl | u))))
          · have := hProdPort p; change (prod p).length ≤ _; omega
          · change (counts prod cnt).length ≤ _
            unfold counts; split_ifs
            · have := hProdPort PrivateMixedLedgersCm.countPort; omega
            · simp
          · exact (SparseFramesHelper.state_frames_len prod q frm _ (hProdPort PrivateMixedSparsePortCm.framePort)).trans
              (by omega)
          · change (ExpandedSparseCm.start [] 0 sp).length ≤ _
            have := expandedSparse_start_nil_zero_len_inRow sp; omega
          · cases fl
            · change (Compact.bin q).length ≤ _; rw [Compact.bin_len]
              have := Nat.size_le_size hFit.qQuotaLe; omega
            · change ([] : List Cell).length ≤ _; simp
          · cases u; change ([] : List Cell).length ≤ _; simp
        dsimp only [live, liveMax] at hScanLen ⊢; omega
      have hEchoLe : PrivateMixedLiveEchoCm.price live ≤ liveEchoCap :=
        LiveEchoSlotsHelper.price_le live liveMax hLivePort
      have echoed := PrivateMixedLiveEchoCm.mounted p c seed slots live
      have echo := tailExec echoed
      have scalarTape : prod (.inl (.inl QualifiedRetainedMainCm.outputPort)) =
          (batch (ReachedRow.output l.windows.field l.windows.low l.windows.high) l.origins).reverse := by
        simpa only [Ledger.origins, ReachedMixedLedgerCm.Ready.raw, batch, List.flatMap_map] using originalTape
      obtain ⟨done, recCost, used, hRecLe, compactProof, safe⟩ :=
        InRowRecoveryHelper.recoveryTail_reached_bounded_inRow big F f l p seed c slots A q solverLimit M
          qPos fair cursor ready recoverFits first later eraseCost D hFit h prod solver
          archiveSigned scalarTape replyTape statusTape okay liveMax hLivePort
      have recover := tailLink.subrun used
        (m := Sum.elim (PrivateMixedRecoveryTailCm.bank live (PrivateMixedLiveEchoCm.localState p c seed slots live live live))
          (fun _ => [])) (s := Sum.elim done (fun _ => []))
        (fun _ => rfl) (fun _ => rfl) (by
          rintro (i|u) off
          · rw [tailLink.forward i (.inl i) rfl] at off; cases off
          · cases u; rfl)
      let last : Store PrivateMixedDriverTailCm.Tape Cell := fun t => match t with | .inr () => [.last] | .inl i => done i
      have markDone : (mark .last).Exec (Sum.elim done (fun _ => [])) last 1 := by
        apply Order.Control.exec; rintro (_|⟨⟩) <;> rfl
      have final := Rational.Branch.choose_yes (D := reject.seq (mark .sep)) gateSparse ((echo.seq recover).seq markDone)
      have run := Rational.Branch.choose_yes (D := reject.seq (mark .mark)) gate final
      have hFull := DriverTailHelper.exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
        (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
        (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
          finished, closed, recovery])
        (by simp only [entry, Ledger.input])
        (by simp only [coins, drawBits, ite_eq_left h, List.nil_append, List.append_nil])
      refine ⟨last, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ledgersCap, ratCap, scalarCap, resetCap, bootCap, recipeCap, crtCap] at hRecLe ⊢; omega
      · simpa only [coins, drawBits, ite_eq_left h] using covers
      · simp only [last, PrivateMixedDriverTailCm.tagAt, outcome, chosen, dite_eq_left h, reply, okay, ite_true, Exit.tag]
      · intro i
        simpa only [last, PrivateMixedDriverTailCm.compactAt, outcome, chosen, dite_eq_left h, reply, okay,
          ite_true, Exit.answer] using compactProof i
      · simpa only [outcome, chosen, dite_eq_left h, reply, okay, ite_true, Exit.answer] using safe
    · have noReply : reply.isSome = false := Bool.eq_false_iff.mpr okay
      have gateSparse : solverPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = false := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true)) = false
        simp [storedStatus, noReply]
      have failedR := reject_exec_bounded N c live s rfl
      let out := PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [.sep]
      have written : (mark .sep).Exec (PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} []) out 1 :=
        mark_bank _ _ _
      have rejectSparse := Rational.Branch.choose_no (P := (recovery (F := F) (f := f) big).seq (mark .last))
        gateSparse (failedR.seq written)
      have run := Rational.Branch.choose_yes (D := reject.seq (mark .mark)) gate rejectSparse
      have hFull := DriverTailHelper.exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
        (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
        (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
          finished, closed])
        (by simp only [entry, Ledger.input])
        (by simp only [coins, drawBits, ite_eq_left h, List.nil_append, List.append_nil])
      refine ⟨out, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
      · have hSc := hFit.scratchLen; dsimp only [ledgersCap, crtCap]; omega
      · simpa only [coins, drawBits, ite_eq_left h] using covers
      · simp only [out, PrivateMixedDriverTailCm.bank, PrivateMixedDriverTailCm.tagAt, outcome, chosen,
          dite_eq_left h, reply, ite_eq_right okay, Exit.tag, Sum.elim_inr]
      · intro i
        simp only [out, PrivateMixedDriverTailCm.compactAt, PrivateMixedDriverTailCm.bank,
          PrivateMixedRecoveryTailCm.bank, PrivateMixedRecoveryTailCm.compactAt, outcome, chosen,
          dite_eq_left h, reply, ite_eq_right okay, Exit.answer, Sum.elim_inl]
      · intro d found
        simp only [outcome, chosen, dite_eq_left h, reply, ite_eq_right okay, Exit.answer] at found
        cases found
  · have below : l.count < q := Nat.lt_of_not_ge h
    have rejected := PrivateMixedSparsePortCm.short prod measured below
    let live := PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] l.count) [] []
    have b := runSparse s rejected
    have gate : quotaPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = false := rfl
    have failedR := reject_exec_bounded N c live s rfl
    let out := PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [.mark]
    have written : (mark .mark).Exec (PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} []) out 1 :=
      mark_bank _ _ _
    have run := Rational.Branch.choose_no (P := Rational.Branch.choose solverPassed
      ((recovery (F := F) (f := f) big).seq (mark .last)) (reject.seq (mark .sep))) gate (failedR.seq written)
    have hFull := DriverTailHelper.exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
      (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
      (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
        finished, closed])
      (by simp only [entry, Ledger.input])
      (by simp only [coins, drawBits, ite_eq_right h, List.nil_append])
    refine ⟨out, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [ledgersCap, spCap, sparseSolveCap, crtCap]; omega
    · simp only [coins, drawBits, ite_eq_right h]; trivial
    · simp only [out, PrivateMixedDriverTailCm.bank, PrivateMixedDriverTailCm.tagAt, outcome, chosen,
        dite_eq_right h, Exit.tag, Sum.elim_inr]
    · intro i
      simp only [out, PrivateMixedDriverTailCm.compactAt, PrivateMixedDriverTailCm.bank,
        PrivateMixedRecoveryTailCm.bank, PrivateMixedRecoveryTailCm.compactAt, outcome, chosen,
        dite_eq_right h, Exit.answer, Sum.elim_inl]
    · intro d found
      simp only [outcome, chosen, dite_eq_right h, Exit.answer] at found
      cases found
end InRowDriverTailHelper

namespace InRowBandDriverHelper
open Wave3GConcreteGoldenDriverWorkCm
open PrivateMixedDriverTailCm (SolveFit RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open ReachedBandPrivateDriverCm (tagAt)
open ExpandedRadixRecoveryCm (drawSub)
open PrivateMixedErasureDriverCm (start ports)
open private erasureLink driverLink from PrivateMixedErasureDriverCm
open private tailLink tailPort wired aside laterClear stop from ReachedBandPrivateDriverCm

theorem continued_bounded_inRow {N k C : ℕ} [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List Certificate) {eraseCost : ℕ}
    (clear : band bandFailure = [])
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort) = (frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort) = (frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i)) = band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i) = band (.inl i))
    (erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
      (WideCompletionGateCm.bank wide (frames (first ++ later)).reverse firstMiss [] []) [])
      l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big M)
    (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRow C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let driver := start l s q (fun _ => []) (fun _ => [])
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    ∃ out paid, ReachedNarrowDriverCm.fixedBlock.Exec
        (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) out coins paid ∧
      paid ≤ driverWorkCap k l D ∧
      Draw.Covers fair cursor coins ∧ out tagAt = [outcome.tag] ∧
      (∀ i, out (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ i, out (.inl i) = band i) ∧
      ∀ d, outcome.answer = some d → BitXHeap.Safe N d := by
  intro s driver outcome coins
  have collect := ReachedNarrowCertificatesCm.mounted band mask requests wide firstMiss first later driver readFirst readLater
  let before := WideQualifiedMaskCm.bank mask requests (WideCompletionGateCm.bank wide
    (frames (first ++ later)).reverse firstMiss [] []) []
  let cold := start l s q (fun _ => []) (fun _ => [])
  let warm := start l s q l.resident.erasure l.resident.erasure
  have hEraseSub := erasureLink.subrun erased
    (m := PrivateMixedErasureDriverCm.bank before cold)
    (s := PrivateMixedErasureDriverCm.bank l.resident.erasure cold)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|_) h
      · rw [erasureLink.forward i (.inl i) rfl] at h; cases h
      · rfl)
  have hInst := PrivateMixedErasureDriverCm.installed l s q
  obtain ⟨tailOut, tailPaid, hTailRan, hTailLe, hCov, hTag, hComp, hSafe⟩ :=
    InRowDriverTailHelper.driverTail_reached_bounded_inRow big F f l p seed c slots A q solverLimit M qPos fair cursor
      ready solveFits recoverFits first later eraseCost D hFit
  have hTailSub := driverLink.drawRun hTailRan
    (m := PrivateMixedErasureDriverCm.bank l.resident.erasure warm)
    (s := PrivateMixedErasureDriverCm.bank l.resident.erasure tailOut)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h
      · rfl
      · rw [driverLink.forward i (.inr i) rfl] at h; cases h)
  have hErasureRan := DriverTailHelper.exec_cast (Q := PrivateMixedErasureDriverCm.block (F := F) (f := f) big)
    (m2 := PrivateMixedErasureDriverCm.bank before cold) (cs := coins)
    ((hEraseSub.seq hInst).draw.seq hTailSub)
    (by simp only [PrivateMixedErasureDriverCm.block]) rfl (by simp only [coins, List.nil_append])
  let work := PrivateMixedErasureDriverCm.bank before cold
  let carried := overlay tailLink (ReachedBandPrivateDriverCm.bank band work)
    (PrivateMixedErasureDriverCm.bank l.resident.erasure tailOut)
  have hLiveBand : ∀ i, before (erasureBand i) = band (.inl i) := sameBand
  have hLoaded := drawSub tailLink tailPort (fun _ => rfl) hErasureRan
    (m := ReachedBandPrivateDriverCm.bank band work) (wired band work hLiveBand)
  have hGoodBand : laterClear (peek (ReachedBandPrivateDriverCm.bank band work)) = true := by
    change (band bandFailure).head?.isNone = true; rw [clear]; rfl
  have hBandRan' := Draw.Block.choose_yes (D := stop.draw) (cond := laterClear) hGoodBand hLoaded
  have on : laterClear (peek (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver)) = true := by
    change (band bandFailure).head?.isNone = true; rw [clear]; rfl
  have hCertLe : ReachedNarrowCertificatesCm.price (frames first).reverse (frames later).reverse ≤
      3 * D.firstCertsLen + 5 * D.laterCertsLen + 12 := by
    unfold ReachedNarrowCertificatesCm.price
    rw [List.length_reverse, List.length_reverse]
    have h1 := hFit.firstCertsLen; have h2 := hFit.laterCertsLen; omega
  have hErReplayLe : FieldConfigReplayCm.price l.resident.erasure ports ≤
      (3 * D.erasureMaxLen + 5) * ErasureSlotsHelper.count + 1 :=
    ErasureSlotsHelper.price_le l.resident.erasure D.erasureMaxLen hFit.erasureMaxLen
  have hTop0 := DriverTailHelper.exec_cast (Q := ReachedNarrowDriverCm.block (F := F) (f := f) big)
    (m2 := ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) (cs := coins)
    (Draw.Block.choose_yes (D := ReachedBandPrivateDriverCm.block (F := F) (f := f) big)
      (cond := laterClear) on (collect.draw.seq hBandRan'))
    (by simp only [ReachedNarrowDriverCm.block, ReachedBandPrivateDriverCm.block])
    rfl (by simp only [List.nil_append])
  rw [ReachedNarrowDriverCm.block_fixed (F := F) (f := f) big] at hTop0
  refine ⟨carried, _, hTop0, ?_, hCov, ?_, ?_, ?_, hSafe⟩
  · have hErC := hFit.eraseCostLe; unfold driverWorkCap; dsimp only; omega
  · exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
      (i := .inr PrivateMixedDriverTailCm.tagAt) (j := tagAt) rfl).trans hTag
  · intro i
    exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
      (i := .inr (PrivateMixedDriverTailCm.compactAt i)) (j := compactAt i) rfl).trans (hComp i)
  · rintro (i|i)
    · exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
        (i := .inl (erasureBand i)) (j := .inl (.inl i)) rfl).trans (keptBand i)
    · exact overlay_off tailLink (ReachedBandPrivateDriverCm.bank band work) _ (aside i)
end InRowBandDriverHelper

theorem driverExec_of_wire_inRow_bounded {N k : ℕ} [NeZero N]
    (F : Family N k) (body : T) (big : 1 < N)
    (reference ledgerT : Ledger N)
    (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (nStore : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (maskStore : Store WideQualifiedMaskCm.Mask Cell)
    (requestsStore : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate)
    (eraseCost columns solverLimit recoveryLimit budget qQuota : ℕ)
    (positive : 0 < qQuota) (seed : ZMod N) (midS : List Bool)
    (clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = [])
    (readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames firstCerts).reverse)
    (readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames laterCerts).reverse)
    (sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (erased : WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank maskStore requestsStore
        (WideCompletionGateCm.bank
          (wideStore WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
          (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F body columns)
    (solveFits : PrivateMixedDriverTailCm.SolveFit ledgerT solverLimit)
    (recoverFitsOf : Common reference ledgerT →
      PrivateMixedDriverTailCm.RecoverFit ledgerT caps slots big recoveryLimit)
    (hCommon0 : Common reference ledgerT)
    (D : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds)
    (hDriverFit : DriverWorkFitInRow columns big F body ledgerT caps
      scratch slots budget qQuota solverLimit positive
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 firstCerts laterCerts eraseCost D) :
    let fair := Wave3GSparseFiniteLossCm.streamOfBits midS
    let outcome := chosen ledgerT caps budget qQuota positive seed slots fair 0
    ∃ (outDriver : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ),
      driverWork ≤ Wave3GConcreteGoldenDriverWorkCm.driverWorkCap k ledgerT D ∧
      (∀ (hCommon : Common reference ledgerT),
        ReachedNarrowDriverCm.fixedBlock.Exec
          ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big ledgerT caps slots scratch nStore
            oldBand maskStore requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
            recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
            ready solveFits (recoverFitsOf hCommon)).input seed qQuota)
          outDriver (drawBits ledgerT qQuota fair 0) driverWork) ∧
      Draw.Covers fair 0 (drawBits ledgerT qQuota fair 0) ∧
      outDriver ReachedBandPrivateDriverCm.tagAt = [outcome.tag] ∧
      (∀ i, outDriver (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ fac, outcome.answer = some fac → BitXHeap.Safe N fac) := by
  intro fair outcome
  let w0 := Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big ledgerT caps slots scratch nStore
    oldBand maskStore requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
    recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
    ready solveFits (recoverFitsOf hCommon0)
  obtain ⟨outDriver, driverWork, hRan, hWorkLe, hCov, hTag, hComp, _, hSafe⟩ :=
    InRowBandDriverHelper.continued_bounded_inRow big F body ledgerT caps seed w0.scratch slots
      budget qQuota w0.solverLimit w0.recoveryLimit positive fair 0 w0.band w0.mask w0.requests
      w0.wide w0.firstMiss w0.first w0.later w0.clear w0.readFirst w0.readLater
      w0.sameBand w0.keptBand w0.erased w0.ready w0.solveFits w0.recoverFits D hDriverFit
  exact ⟨outDriver, driverWork, hWorkLe, fun _ => hRan, hCov, hTag, hComp, hSafe⟩

/-- Fixed `ConcreteFibreReplayData` removing the ungrounded universal quantifiers on
`hFitsFactorT` and `hReadHistT` (using the anchor `hFitsFactorA : MainFactorPickCm.Fits lo hi M numberedA`
and `numberedT = numberedA` proved inside `stage23_fibre_executed_replay_fixed` via `frame_inj`). -/
structure ConcreteFibreReplayDataFixed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1)) where
  hT : History
  hReadT : (screens rh (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm x.1) (fun i => classEquiv.symm (t i).val) empty).read (List.ofFn x.2.2) =
      some (.complete hT, afterA)
  rowsT : List (Row st1.qSplit.N)
  hCapT : (st1.hqN ▸ rowsT : List (Row (u * v))).map
    (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap
  hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N
  hRecFitsT : ∀ completedT : List (ReachedRow st1.qSplit.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    MainReceiptProjectionCm.fits lo hi M completedT
  overheadT : ℕ
  wPrepCap : ℕ
  hLocalFitsT : ∀ completedT : List (ReachedRow st1.qSplit.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    ∀ data ∈ completedT, ∀ {answer coins tail},
      BitDirectPrivateSlots.primes (MainHybridReaderCm.source st1.cPlan st1.aKey) data.row.factors coins =
        some (answer, tail) →
      MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates st1.aKey.key lo hi
        data.index st1.aKey.s.Q st1.aKey.s.r 20 W 0 data.row answer + 2 ≤ overheadT
  mPrepT : Store Tape Cell
  historyFirstT : Store CofinalHistoryJobsMountCm.History Cell
  hPrepStepT : ∀ (completedT : List (ReachedRow st1.qSplit.N)) (numberedT : List (Record st1.qSplit.N)),
    completedT.map ReachedRow.row = rowsT →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    receipts = numberedT.map (frame lo hi) →
    let outMainT := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hT))
        st1.qSplit.N lo hi rowsT.length st1.aKey.key
        (batch (ReachedRow.output 0 lo hi) completedT).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mST := overlay CofinalWinningDriverCm.main (searchStart (source privateRates kClock pos)) outMainT
    let mRecT := overlay CofinalWinningDriverCm.receipt mST
      (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
        (batch (ReachedRow.receipt lo hi) completedT).reverse)
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
    (∃ wPrepT, wPrepT ≤ wPrepCap ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT ∧
      Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)
  inpT : PostStage2Stage3Inputs (N := st1.qSplit.N) column margin mPrepT
  dT : TwoPassOddNarrowData (u * v)
  hEndBadFalse : dT.endBad = false
  wideDoneT : Store NarrowWideDirectRecoveryCm.Direct Cell
  hMWideEq : inpT.mWide = mWideOfPrep mPrepT wideDoneT
  hNarrowEq : narrowScan2Store inpT =
    CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
  hMInstEq : dT.mInst =
    CofinalWideUniformDemandAppendCm.write
      (CofinalWidePortsMountCm.write (mWideOfPrep mPrepT wideDoneT) CofinalPostNarrowRulesCm.maskReceipt
        (mWideOfPrep mPrepT wideDoneT CofinalPostNarrowRulesCm.historyReceipt))
      CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst (st1.hqN ▸ inpT.rsInst)).reverse ++
        CofinalWidePortsMountCm.write (mWideOfPrep mPrepT wideDoneT) CofinalPostNarrowRulesCm.maskReceipt
          (mWideOfPrep mPrepT wideDoneT CofinalPostNarrowRulesCm.historyReceipt) CofinalWideFirstHistoryCm.ledger)
  hCoinsT :
    (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
      Draw.Covers inpT.fairWide 0 cW →
      CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
      cW = cWideRef) ∧
    inpT.narrow.front ++ inpT.narrow.tail = cNarRef
  ledgerT : Ledger (u * v)
  mainField : reference.windows.field = ledgerT.windows.field
  mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
    ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original
  maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
    ledgerT.resident.erasure WideQualifiedMaskCm.maskPort
  rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
      reference.resident.narrow =
    WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
      ledgerT.resident.narrow
  probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree
  ss : List (ReachedRow (u * v))
  src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss
  sameFlags : src.flags = flags
  hsub : ledgerT.original.Sublist ss
  hScalarRoom : (u * v).size + 2 ≤ ledgerT.windows.limit
  hScalarCtx : width (num (u * v).size) ≤ ledgerT.windows.limit
  hScalarOrig : ∀ r ∈ ledgerT.original,
    width (r.output ledgerT.windows.field ledgerT.windows.low ledgerT.windows.high) ≤
      ledgerT.windows.limit ∧
    (RetainedScalarViewCm.emitted
      ⟨u * v, pos, ledgerT.windows.field, ledgerT.windows.low, ledgerT.windows.high, r⟩).length ≤
      ledgerT.windows.limit
  firstLo : ℕ
  firstHi : ℕ
  commonLo : ℕ
  roomRules : ℕ
  keyM : T
  bookM : T
  bookW : T
  bookA : T
  recordsT : List (Record (u * v))
  hCursorNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalWidePortsMountCm.mainCursor =
    tape (CappedPrivateDescendantWalkCm.context (u * v) firstLo firstHi keyM rowCount)
  hFitRules : ReachedNarrowMultiRuleFramesCm.Fits roomRules rowCount (dT.firstMulti ++ dT.laterMulti)
  hRulesFree : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRulesCm.narrowAt = []
  hGrpArchNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRecipeSlotsCm.groupedArchive =
    FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw)
  hRecipeFreeNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRecipeSlotsCm.recipeSource = []
  hWidths : ∀ r ∈ st1.rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ roomRules
  hFitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted st1.outsGrp).length →
    CofinalRecipeSlotFramesCm.numeric roomRules j
  wideFree :
    afterNarrowRecipes
      (CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)))
      rowCount dT.firstMulti dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt = []
  hMainBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.mainAt = tape bookM
  hWideBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.wideAt = tape bookW
  hNarBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.narrowAt = tape bookA
  hOrigPrep : mPrepT CofinalWinningRecoveryBootCm.original = Compact.bin (u * v)
  seedModelT : T
  hSeedPath : RunBandPlanCm.follow [false, true, false, false] seedModelT = num (canonPair x.1).a
  hSeedPrep : mPrepT CofinalWinningMeasuredBootCm.seedSource = tape seedModelT
  QM : ℕ
  rM : ℕ
  capM : ℕ
  QW : ℕ
  rW : ℕ
  capW : ℕ
  QN : ℕ
  rN : ℕ
  capN : ℕ
  seedM : T
  seedW : T
  seedN : T
  fitM : st1.rowsMain.length ≤ capM
  fitW : st1.rowsWide.length ≤ capW
  fitN : st1.rowsGrp.length ≤ capN
  σM : ℕ
  σW : ℕ
  σN : ℕ
  hdrM : mPrepT (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σM (u * v) (nMain (u * v)) QM rM seedM)
  archM : mPrepT (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => T.pair y .nil)
  hdrW : mPrepT (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σW (u * v) (nWide (B column) (u * v)) QW rW seedW)
  archW : mPrepT (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => T.pair y .nil)
  hdrN : mPrepT (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σN (u * v) (nGrp (u * v)) QN rN seedN)
  archN : mPrepT (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => T.pair y .nil)
  hRecipeCtxFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRecipeSlotsCm.recipeContext = []
  hRationalFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalCRTResidentContextsCm.rationalHeader = []
  hStockHeader : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWinningSurveyMountCm.maskAt =
    tape (Survey.state (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v))) 0 0)
  hStockRows : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPrepareReceiptsCm.stockReceipt =
    (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) recordsT).reverse
  hBootFree : CofinalRecoveryBootExecCm.Blank
    (postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
  hCursorMir : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWidePortsMountCm.mainCursor =
    tape (CappedPrivateDescendantWalkCm.context (u * v) firstLo firstHi keyM rowCount)
  hStampMir : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWidePortsMountCm.stampAt =
    tape (.pair (num 1) (num (WideAuxJobInputCm.origin rowCount (u * v))))
  hParityFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.mixedAt = []
  hFamEq : CofinalCRTResidentContextsCm.family
      (ResidentAcceptedFamilyCm.output (u * v) (nMain (u * v))
        (projectedPayload st1.outsMain st1.rowsMain) seedM)
      (ResidentAcceptedFamilyCm.output (u * v) (nWide (B column) (u * v))
        (projectedPayload st1.outsWide st1.rowsWide) seedW)
      (ResidentAcceptedFamilyCm.output (u * v) (nGrp (u * v))
        (projectedPayload st1.outsGrp st1.rowsGrp) seedN)
      bookM bookW bookA = body
  hTreeEq : (MixedExpandedFlagsCm.Resident.mk
      ⟨(MixedProbeBooksCm.merged bookM bookW bookA).left.left,
        CofinalCRTResidentContextsCm.counts body, countCall⟩
      rowCount (WideAuxJobInputCm.origin rowCount (u * v))
      (dT.pastEnd ++ dT.frontEnd)).tree = ledgerT.resident.probes.tree
  hCtxNil : ledgerT.context = .nil
  hAuxNil : ledgerT.resident.aux = .nil
  scratch : ReachedRecoverStageCm.Scratch
  hMirSigned : ∀ sp : InitialMainSignedLedgerCm.Port,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (signedTapePort sp) = ledgerT.signedTape sp
  hMirQuota : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPrepareReceiptsCm.solverQuota = Compact.bin qQuota
  hMirWide : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt =
    OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree ledgerT.resident.wide
  hMirNarrow : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.narrowAt =
    OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree ledgerT.resident.narrow
  hMirRecipe : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRecipeSlotsCm.recipeSource =
    CofinalPostNarrowRecipeSlotsCm.recipeTokens (setupOut.groupedPool.aTailGrp.length + 1)
  hMirCompact : ∀ i : Compact.Stack,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length (.inl i) =
      ReachedRecoverStageCm.initial (u * v) scratch i
  hMirMaskBandZero : ∀ j,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl (.inl (.inl j)))))) = []
  hMirGateBlank : ∀ g : WideCompletionGateCm.Port,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inl g)))))) = []
  hMirErasureScratch :
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inr ())))))) = []
  hMirDriverBlank : ∀ p : PrivateMixedDriverTailCm.Tape,
    (∀ i, p ≠ PrivateMixedDriverTailCm.compactAt i) →
    let tp := CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p))
    (∀ q ∈ installedWrittenPorts, tp ≠ q) →
    (∀ sp, tp ≠ signedTapePort sp) →
    tp ≠ CofinalPrepareReceiptsCm.solverQuota →
    tp ≠ CofinalPostNarrowRulesCm.wideAt →
    tp ≠ CofinalPostNarrowRulesCm.narrowAt →
    tp ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length tp = []
  eraseCost : ℕ
  hNarKeepMix : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    ∀ i : NarrowErasureInputsCm.Narrow,
      mMix (CofinalOddNarrowRunCm.narrowPort i) =
        CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
          (CofinalOddNarrowRunCm.narrowPort i)
  hOldBandBlanks : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [] ∧
    oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.laterKeyPort) = [] ∧
    oldBandOfMix mMix bandFailure = []
  hKeptBand : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i)
  hErased : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    (let wRad := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v)) recordsT, (u * v).size⟩
     mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num wRad) ∧
     mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate wRad (.bit false) ∧
     mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num wRad) ∧
     mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate wRad (.bit false) ∧
     mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true]) →
    WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank (maskStoreOfMix mMix) (requestsStoreOfMix mMix)
        (WideCompletionGateCm.bank
          (wideStoreOfMix mMix WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames
            ((dT.firstMulti.map Multi.certificate) ++
              (dT.laterMulti.map Multi.certificate))).reverse
          (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost
  hCommon0 : Common reference ledgerT
  driverBounds : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds
  hDriverFit : DriverWorkFitInRow cols0 big
    (concreteFamilyOfOpened setupOut) body ledgerT
    (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    scratch (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0)
    (u * v).size qQuota (concreteSolverLimit ledgerT) positive
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
    (dT.firstMulti.map Multi.certificate)
    (dT.laterMulti.map Multi.certificate)
    eraseCost driverBounds
  hBillFits :
    let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
    let src := afterNarrowRecipes (narrowScan2Store inpT) rowCount dT.firstMulti dT.laterMulti accCount
    let bundle := buildPostScan2SnapshotAndTraces dT mPrepT wideDoneT
      inpT.loInst inpT.hiInst (st1.hqN ▸ inpT.rsInst) hMInstEq
      rowCount accCount rowCount firstLo firstHi commonLo countCall
      keyM bookM bookW bookA recordsT
      hMainBookPrep hWideBookPrep hNarBookPrep hOrigPrep
      hRecipeCtxFree hRationalFree hStockHeader hStockRows hBootFree
      hCursorMir hStampMir hParityFree
      seedModelT (canonPair x.1).a (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1 hSeedPath hSeedPrep
      (nMain (u * v)) QM rM capM seedM st1.outsMain st1.rowsMain st1.hTypedMain fitM ⟨σM, hdrM⟩ archM
      (nWide (B column) (u * v)) QW rW capW seedW st1.outsWide st1.rowsWide st1.hTypedWide fitW ⟨σW, hdrW⟩ archW
      (nGrp (u * v)) QN rN capN seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp fitN ⟨σN, hdrN⟩ archN
    let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
      wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
      (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel st1.qSplit.N)
    let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M
    let wWideVal := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
      inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
      inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
    let wScan1Val := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
    let wMirVal := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInstVal := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
    let wNarVal := CofinalOddNarrowReachedClockCm.work inpT.narrow
    let wScan2Val := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
    let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v) firstLo firstHi
      rowCount roomRules keyM dT.firstMulti dT.laterMulti st1.rowsGrp accCount
    let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
      (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundle.snap)
      bundle.snap bundle.ma bundle.wi bundle.na σM σW σN
    let copyCap := resumeCopyWorkCap dT rowCount accCount
    let drvCap := Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
      (setupOut.groupedPool.aTailGrp.length + 2) ledgerT driverBounds
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
      (stage4TotalStagesWorkCap M receipts.length
        wFirst wGrouped wPrelude wMainCap wRecCap wPrepCap
        wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstCap mixCap)
        (copyCap + 1 + drvCap)) ≤
      publicBudget kClock (u * v)

/-- Fixed Stage 2--3 fibre execution replay deriving `numberedT = numberedA`,
`MainFactorPickCm.Fits lo hi M numberedT`, and
`mRecT historyAt = (batch (mainFrame lo hi) numberedT).reverse` directly from
`stage2_mainRest_exec_clearD` + `stage2_receipt_mount_exec` + `frame_inj`! -/
theorem stage23_fibre_executed_replay_fixed
    {u v k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column : Parameters) (margin : ℚ)
    (startClass : Classes u v) {rawLen : ℕ} (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    {q : ProbePlanNumbersCm.Query} (hqN : q.N = u * v)
    {c : RetimedMainCallbackCm.Plan q.N} {a : BitTape.Private.Entry.Setting k q.N}
    {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ) (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hFitsFactorA : MainFactorPickCm.Fits lo hi M numberedA)
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (reference : Ledger (u * v))
    (commonFair : Stream) (commonCursor : ℕ) (flags cWideRef cNarRef : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (rowsT : List (Row q.N))
    (hCapT : ∀ hT, (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) →
      (hqN ▸ rowsT : List (Row (u * v))).map
        (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap)
    (hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N)
    (startStore : Store Compact.Stack Cell)
    (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
    (keyWorkT overheadT wPrepCap : ℕ)
    (hLiveT : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart startStore) outPreludeT)) = true)
    (hKeyT : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart startStore) outPreludeT)
      (CofinalMainSignedContextCm.start (clearSourceD outPreludeT) a.key lo hi []) keyWorkT)
    (hPlanT : outPreludeT savedPlanPort = tape (ProbePlanNumbersCm.saved q))
    (hSavedRowsT : outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (rowsT.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (hRecFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT)
    (hLocalFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      ∀ data ∈ completedT, ∀ {answer coins tail},
        BitDirectPrivateSlots.primes (MainHybridReaderCm.source c a) data.row.factors coins =
          some (answer, tail) →
        MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates a.key lo hi
          data.index a.s.Q a.s.r 20 W 0 data.row answer + 2 ≤ overheadT)
    (mPrepT : Store Tape Cell)
    (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell)
    (hPrepStepT : ∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
      completedT.map ReachedRow.row = rowsT →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numberedT.map (frame lo hi) →
      let outMainT := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) q.N lo hi rowsT.length a.key
          (batch (ReachedRow.output 0 lo hi) completedT).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
      let mRecT := overlay receipt mST
        (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
          (batch (ReachedRow.receipt lo hi) completedT).reverse)
      ∃ wPrepT, wPrepT ≤ wPrepCap ∧
        (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
          mRecT mPrepT [] wPrepT ∧
        Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)
    (inpT : PostStage2Stage3Inputs (N := q.N) column margin mPrepT)
    (hCoinsT :
      (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
        Draw.Covers inpT.fairWide 0 cW →
        CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
        cW = cWideRef) ∧
      inpT.narrow.front ++ inpT.narrow.tail = cNarRef)
    (ledgerT : Ledger (u * v))
    (mainField : reference.windows.field = ledgerT.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original)
    (maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledgerT.resident.erasure WideQualifiedMaskCm.maskPort)
    (rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
        ledgerT.resident.narrow)
    (probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree)
    (fair : Stream) (cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss)
    (sameFlags : src.flags = flags)
    (hsub : ledgerT.original.Sublist ss) :
    ∃ (hT : History) (execT : Stage23Executed (N := q.N) startStore outPreludeT),
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) ∧
      execT.cMain = cMain ∧
      execT.cWide = cWideRef ∧
      execT.narrow.front ++ execT.narrow.tail = cNarRef ∧
      execT.mScan2 = CofinalOddNarrowRunCm.returned
        (CofinalWideUniformDemandAppendCm.write
          (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
            (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt))
          CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
            (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
              (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger))
        (CofinalOddNarrowReachedClockCm.done inpT.narrow) ∧
      execT.lo = lo ∧ execT.hi = hi ∧ execT.M = M ∧
      MainReachedFactorReturnCm.scanFee lo hi M execT.rows ≤ stage2ScanFeeCap M receipts.length ∧
      execT.wMain ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := q.N) keyWorkT
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel q.N) ∧
      execT.wRec ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M ∧
      execT.wPrep ≤ wPrepCap ∧
      execT.wWide = CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide ∧
      execT.wScan1 = WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3 ∧
      execT.wMir = 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4 ∧
      execT.wInst = CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst ∧
      execT.narrow = inpT.narrow ∧
      execT.wScan2 = WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3 ∧
      Common reference ledgerT ∧
      Nonempty (Aligned startClass t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ledgerT) := by
  rcases q with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  subst hqN
  obtain ⟨hT, hreadT, _, _, hAgree⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
      rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot cap lo hi c a rowsA hCapA t
  obtain ⟨_, hReaderEq⟩ := hAgree rowsT (hCapT hT hreadT)
  have hObsT : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsT).read afterWideProbe =
      some (receipts, tailMain) := by
    rw [← hReaderEq]; exact hObsA
  obtain ⟨completedT, cMainT, numberedT, hRowsT, hIdxT, hRecsT, hPrintedT, _, _, hPaidT,
    hSplitT, hMainExecT, hContT⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD mounted ready paid inputFits outputFits
      startStore outPreludeT hLiveT lo hi [] hKeyT hPlanT hFitT hSavedRowsT hObsT
  simp only [List.append_nil] at hMainExecT hContT
  have hcMainEq : cMainT = cMain := by
    have h := hSplitT.symm.trans hSplitA
    simpa using h
  rcases hcMainEq with rfl
  have hNumEq : numberedT = numberedA :=
    List.map_injective_iff.mpr (frame_inj lo hi) (hPrintedT.symm.trans hPrintedA)
  subst hNumEq
  have hCompLen : completedT.length = rowsT.length := by
    have h := congrArg List.length hRowsT
    simpa only [List.length_map] using h
  have hMainWorkLe :
      Wave3GConcreteStages23ExecCm.mainRestWork keyWorkT
        (CofinalMainSignedContextCm.fare ⟨u * v, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩ a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) (completedT.map ReachedRow.work).sum ≤
      Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := u * v) keyWorkT
        (CofinalMainSignedContextCm.fare ⟨u * v, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩ a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel (u * v)) := by
    have hSumLe := MainPaidSignedLedgerCm.work_bound 0 MainSettledSettingCm.coordinates
      a.key lo hi a.s.Q a.s.r 20 W (top + MainResidentFloorWorkCm.fixed W (fuel (u * v))) overheadT
      (MainHybridReaderCm.source c a) completedT hPaidT
      (hLocalFitsT completedT hRowsT hIdxT hRecsT)
    rw [hCompLen] at hSumLe
    dsimp only at hSumLe
    unfold Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap Wave3GConcreteStages23ExecCm.mainRestWork
    omega
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) (u * v) lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
  have hEmptyHT : mST (.inr CofinalMainReceiptMountCm.historyAt) = [] :=
    overlay_off _ _ _ (by
      cases hf : CofinalWinningDriverCm.main.fromSlot (.inr CofinalMainReceiptMountCm.historyAt) with
      | none => rfl
      | some j =>
        have hb := CofinalWinningDriverCm.main.backward _ _ hf
        have hne : CofinalWinningDriverCm.mainPort j ≠ .inr CofinalMainReceiptMountCm.historyAt := by
          unfold CofinalWinningDriverCm.mainPort publicOrPrivate
          split_ifs <;> nofun
        exact (hne (Option.some.inj hb)).elim)
  have hEmptyWT : mST (.inr CofinalMainReceiptMountCm.wideAt) = [] :=
    overlay_off _ _ _ (by
      cases hf : CofinalWinningDriverCm.main.fromSlot (.inr CofinalMainReceiptMountCm.wideAt) with
      | none => rfl
      | some j =>
        have hb := CofinalWinningDriverCm.main.backward _ _ hf
        have hne : CofinalWinningDriverCm.mainPort j ≠ .inr CofinalMainReceiptMountCm.wideAt := by
          unfold CofinalWinningDriverCm.mainPort publicOrPrivate
          split_ifs <;> nofun
        exact (hne (Option.some.inj hb)).elim)
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact_final (by rintro ⟨i, h⟩; cases h)
  have hSavedST : mST (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completedT).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart startStore)
      outMainT (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  have hFitsT := hRecFitsT completedT hRowsT hIdxT hRecsT
  obtain ⟨hRecExecT, hHistRecT, _, _⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mST lo hi M completedT
      hSavedST hEmptyHT hEmptyWT hFitsT
  have hRecWorkLe :
      CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completedT).length
        (batch (ReachedRow.receipt lo hi) completedT).length completedT.length M ≤
      Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M := by
    have hOutLe : (batch (ReachedRow.output 0 lo hi) completedT).length ≤ rowsT.length * (M + 1) := by
      rw [← hCompLen]
      exact Packing.batch_length (ReachedRow.output 0 lo hi) completedT (fun r hr => (hFitsT r hr).2.1)
    have hRcpLe : (batch (ReachedRow.receipt lo hi) completedT).length ≤ rowsT.length * M := by
      rw [← hCompLen]
      have hGen : ∀ xs : List (ReachedRow (u * v)),
          (∀ r ∈ xs, (Packing.segment (r.receipt lo hi)).length ≤ M) →
          (batch (ReachedRow.receipt lo hi) xs).length ≤ xs.length * M := by
        intro xs hxs
        induction xs with
        | nil => simp [batch]
        | cons r rs ih =>
          simp only [batch, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
          have h1 := hxs r List.mem_cons_self
          have h2 := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          rw [Nat.add_mul, Nat.one_mul]; omega
      exact hGen completedT (fun r hr => (hFitsT r hr).2.2.2)
    rw [hCompLen]
    unfold Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap CofinalPublicReceiptCostCm.receiptWork
    omega
  let mRecT := overlay CofinalWinningDriverCm.receipt mST
    (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
      (batch (ReachedRow.receipt lo hi) completedT).reverse)
  obtain ⟨wPrepT, hwPrepLe, hPrepExecT, _⟩ :=
    hPrepStepT completedT numberedT hRowsT hRecsT hPrintedT
  have hReadHistT : mRecT CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse := by
    dsimp only [mRecT]
    rw [hHistRecT]
    congr 1
    have hmap : completedT.map (ReachedRow.receipt lo hi) =
        numberedT.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecsT.trans hPrintedT
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  obtain ⟨cWideT, leftWideT, hSplitW, hCovW, hWideT, hScan1T, hFound1T, hMirT, hInstT,
    _, _, hScan2T, hFound2T⟩ :=
    stage3_exec_from_mPrep column margin mPrepT inpT
  have hcWideEq : cWideT = cWideRef := hCoinsT.1 cWideT leftWideT _ hSplitW hCovW hWideT
  have hcNarEq : inpT.narrow.front ++ inpT.narrow.tail = cNarRef := hCoinsT.2
  have hNumLen : numberedT.length = receipts.length := by
    have h2 := congrArg List.length hPrintedA
    simp only [List.length_map] at h2
    exact h2.symm
  have hScanFeeLe : MainReachedFactorReturnCm.scanFee lo hi M numberedT ≤ stage2ScanFeeCap M receipts.length :=
    hNumLen ▸ scanFee_le_stage2ScanFeeCap lo hi M numberedT hFitsFactorA
  let mMirT := CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
    (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)
  let mInstT := CofinalWideUniformDemandAppendCm.write mMirT CofinalWideFirstHistoryCm.ledger
    ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
      mMirT CofinalWideFirstHistoryCm.ledger)
  let mNarT := CofinalOddNarrowRunCm.returned mInstT
    (CofinalOddNarrowReachedClockCm.done inpT.narrow)
  let execT : Stage23Executed (N := u * v) startStore outPreludeT :=
    { outMain := outMainT
      mRec := mRecT
      mPrep := mPrepT
      mWide := inpT.mWide
      mScan1 := inpT.mWide
      mMir := mMirT
      mInst := mInstT
      mNar := mNarT
      mScan2 := mNarT
      lo := lo
      hi := hi
      M := M
      rows := numberedT
      cMain := cMainT
      cWide := cWideT
      narrow := inpT.narrow
      wMain := _
      wRec := _
      wPrep := wPrepT
      wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
      wScan1 := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
      wMir := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
      wInst := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
      wScan2 := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
      hMain := hMainExecT
      hCont := hContT
      hRec := hRecExecT
      fits := hFitsFactorA
      read := hReadHistT
      noMainFactor := hNoFactorA
      hPrep := hPrepExecT
      hWide := hWideT
      hScan1 := hScan1T
      scan1NotFound := hFound1T
      hMir := hMirT
      hInst := hInstT
      narrowInput := inpT.hNarrowIn
      narrowDone := rfl
      hScan2 := hScan2T
      scan2NotFound := hFound2T }
  obtain ⟨_, _, hCom, _, hAl, _⟩ :=
    stage3_fibre_invariance rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      lo hi c a rowsA hCapA reference commonFair commonCursor flags
      cWideRef cNarRef t ledgerT cWideT (inpT.narrow.front ++ inpT.narrow.tail)
      hcWideEq hcNarEq mainField mainRows maskEq rulesEq probesEq fair cursor suffix
      src sameFlags hsub
  exact ⟨hT, execT, hreadT, rfl, hcWideEq, hcNarEq, rfl, rfl, rfl, rfl, hScanFeeLe,
    hMainWorkLe, hRecWorkLe, hwPrepLe, rfl, rfl, rfl, rfl, rfl, rfl, hCom, hAl⟩

private structure Stage4SideResultFixed
    {u v k : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (pos : 0 < u * v) (big : 1 < u * v)
    (startClass : Classes u v)
    (reference ledgerT : Ledger (u * v))
    (F : Family (u * v) k) (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (columns : ℕ) (ready : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) k F body))
    (midS : List Bool)
    (scratch : ReachedRecoverStageCm.Scratch)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate)
    (eraseCost : ℕ)
    (hScalarRoom : (u * v).size + 2 ≤ ledgerT.windows.limit)
    (hScalarCtx : width (num (u * v).size) ≤ ledgerT.windows.limit)
    (hScalarOrig : ∀ r ∈ ledgerT.original,
      width (r.output ledgerT.windows.field ledgerT.windows.low ledgerT.windows.high) ≤
        ledgerT.windows.limit ∧
      (RetainedScalarViewCm.emitted
        ⟨u * v, pos, ledgerT.windows.field, ledgerT.windows.low, ledgerT.windows.high, r⟩).length ≤
        ledgerT.windows.limit)
    (σM σW σN mixCapRef copyCapRef drvCapRef : ℕ)
    (mMir : Store Tape Cell) where
  limit : ℕ
  snap : Snapshot (u * v) mMir
  sized : SurveyFit snap limit
  ma : FieldTrace (u * v) mMir .main
  wi : FieldTrace (u * v) mMir .wide
  na : FieldTrace (u * v) mMir .narrow
  hHdrM : mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σM (u * v) ma.degree ma.Q ma.r ma.seed)
  hHdrW : mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σW (u * v) wi.degree wi.Q wi.r wi.seed)
  hHdrN : mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σN (u * v) na.degree na.Q na.r na.seed)
  hMixCapEq : Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap limit snap ma wi na σM σW σN = mixCapRef
  nStore : Store NarrowErasureInputsCm.Narrow Cell
  oldBand : Store Bands Cell
  maskStore : Store WideQualifiedMaskCm.Mask Cell
  requestsStore : Store WideQualifiedMaskCm.Demand Cell
  wideStore : Store NarrowWideFactorMountCm.Wide Cell
  clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = []
  readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
    (PrivateCompletionDictionaryCm.frames firstCerts).reverse
  readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
    (PrivateCompletionDictionaryCm.frames laterCerts).reverse
  sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
    NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  erased : WideErasureUseCm.block.Exec
    (WideQualifiedMaskCm.bank maskStore requestsStore
      (WideCompletionGateCm.bank
        (wideStore WideReachedMainErasureCm.certPort)
        (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
        (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
    ledgerT.resident.erasure eraseCost
  blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = []
  blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = []
  blankFail : oldBand bandFailure = []
  scanScratch : Store Walk.Port Cell
  viewEqExact :
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    let cpExact : na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (na))
    let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
    let flds := CofinalWinningMixedCm.store mMir (readyFields ma wi na aExact bExact cExact) (fun _ => [])
    let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
          scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota)
        scanScratch
  outDriver : Store ReachedBandPrivateDriverCm.Tape Cell
  driverWork : ℕ
  hDriverExec : ∀ (hCommon : Common reference ledgerT),
    ReachedNarrowDriverCm.fixedBlock.Exec
      ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big ledgerT
        (concreteCaps F reference) slots scratch nStore oldBand maskStore requestsStore wideStore
        firstCerts laterCerts eraseCost columns (concreteSolverLimit ledgerT)
        (concreteRecoveryLimit body slots) clearMiss readFirstCerts readLaterCerts sameBand
        keptBand erased ready (concreteSolveFit ledgerT)
        (concreteRecoverFit body reference ledgerT slots big hCommon
          hScalarRoom hScalarCtx hScalarOrig)).input ((canonPair startClass).a : A u v) qQuota)
      outDriver (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0) driverWork
  hDriverCov : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
    (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0)
  hDriverCompact : ∀ i, outDriver (compactAt i) =
    Compact.output (u * v)
      (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
        ((canonPair startClass).a : A u v) slots
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer i
  hDriverSafe : ∀ fac,
    (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
      ((canonPair startClass).a : A u v) slots
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer = some fac →
    BitXHeap.Safe (u * v) fac
  hCopyWorkLe : Wave3GConcreteMixedWorkBoundsCm.copyWorkBound WideReachedMainErasureCm.certPort
    (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
      scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota) ≤
    copyCapRef
  hDriverWorkLe : driverWork ≤ drvCapRef

private def buildStage4SideOfMirroredFixed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (cfd : ConcreteFibreReplayDataFixed (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t)
    (mMir : Store Tape Cell)
    (hMirEq : mMir = postScan2MirroredStore cfd.dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length) :
    let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
    let bundleRef := buildPostScan2SnapshotAndTraces cfd.dT cfd.mPrepT cfd.wideDoneT
      cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
      rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
      cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
      cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
      cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
      cfd.hCursorMir cfd.hStampMir cfd.hParityFree
      cfd.seedModelT (canonPair x.1).a (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1
      cfd.hSeedPath cfd.hSeedPrep
      (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
      (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
      (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
    Stage4SideResultFixed pos big x.1 reference cfd.ledgerT (concreteFamilyOfOpened setupOut) body
      qQuota positive columns ready
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
      midS cfd.scratch
      (cfd.dT.firstMulti.map Multi.certificate)
      (cfd.dT.laterMulti.map Multi.certificate)
      cfd.eraseCost cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig
      cfd.σM cfd.σW cfd.σN
      (Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundleRef.snap)
        bundleRef.snap bundleRef.ma bundleRef.wi bundleRef.na cfd.σM cfd.σW cfd.σN)
      (resumeCopyWorkCap cfd.dT rowCount accCount)
      (Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
        (setupOut.groupedPool.aTailGrp.length + 2) cfd.ledgerT cfd.driverBounds)
      mMir := by
  cases hMirEq
  have hSeedLt : (canonPair x.1).a < u * v :=
    (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1
  have hSeedVal : ((canonPair x.1).a : A u v).val = (canonPair x.1).a :=
    (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).2.1
  let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
  let bundle := buildPostScan2SnapshotAndTraces cfd.dT cfd.mPrepT cfd.wideDoneT
    cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
    rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
    cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
    cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
    cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
    cfd.hCursorMir cfd.hStampMir cfd.hParityFree
    cfd.seedModelT (canonPair x.1).a hSeedLt cfd.hSeedPath cfd.hSeedPrep
    (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
    (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
    (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
  have hPresSt1 : ∀ k : CofinalLiveFieldFamilyCm.Kind, ∀ p : FreshSetupEntryCm.Tape,
      postScan2MirroredStore cfd.dT rowCount accCount (CofinalLiveFieldFamilyCm.source k p) =
        cfd.mPrepT (CofinalLiveFieldFamilyCm.source k p) := by
    have hRaw := (stage3_postNarrow_preserves_stage1_ports cfd.mPrepT cfd.wideDoneT
      cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst)
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT))
      rowCount accCount cfd.dT.firstMulti cfd.dT.laterMulti).1
    intro k p
    unfold postScan2MirroredStore
    rw [cfd.hMInstEq]
    exact hRaw k p
  have hHdrM : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σM (u * v) bundle.ma.degree bundle.ma.Q bundle.ma.r bundle.ma.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .main CompactSourcePlanCm.headerPort).trans cfd.hdrM
  have hHdrW : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σW (u * v) bundle.wi.degree bundle.wi.Q bundle.wi.r bundle.wi.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .wide CompactSourcePlanCm.headerPort).trans cfd.hdrW
  have hHdrN : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σN (u * v) bundle.na.degree bundle.na.Q bundle.na.r bundle.na.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .narrow CompactSourcePlanCm.headerPort).trans cfd.hdrN
  let aExact := projectedPayload bundle.ma.outs bundle.ma.rows
  let bExact := projectedPayload bundle.wi.outs bundle.wi.rows
  let cExact := projectedPayload bundle.na.outs bundle.na.rows
  let cpExact : bundle.na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (bundle.na))
  let uIn := snapshotInput bundle.snap bundle.ma bundle.wi bundle.na aExact bExact cExact cpExact
  let flds := CofinalWinningMixedCm.store
    (postScan2MirroredStore cfd.dT rowCount accCount)
    (readyFields bundle.ma bundle.wi bundle.na aExact bExact cExact) (fun _ => [])
  let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
  have hMixPres : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore cfd.dT rowCount accCount p :=
    fun p hp => installed_raw_other flds uIn p hp
  have hMeta := snapshotInput_buildPostScan2_fields cfd.dT cfd.mPrepT cfd.wideDoneT
    cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
    rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
    cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
    cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
    cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
    cfd.hCursorMir cfd.hStampMir cfd.hParityFree
    cfd.seedModelT (canonPair x.1).a hSeedLt cfd.hSeedPath cfd.hSeedPrep
    (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
    (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
    (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
  have hRadixMix :
      let wRad := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info cfd.commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v)) cfd.recordsT,
          (u * v).size⟩
      mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num wRad) ∧
      mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate wRad (.bit false) ∧
      mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num wRad) ∧
      mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate wRad (.bit false) ∧
      mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true] := by
    have hR := installed_raw_radix flds uIn
    rw [hMeta.2.2.2.2.2] at hR
    exact hR
  have hCerts := nStoreOfMix_certs_of_oddNarrow cfd.dT mMix
    (cfd.hNarKeepMix mMix hMixPres) cfd.hEndBadFalse
  have hBlanks := cfd.hOldBandBlanks mMix hMixPres
  have hSameBand := maskStoreOfMix_sameBand mMix
  have hKeptBand := cfd.hKeptBand mMix hMixPres
  have hErased := cfd.hErased mMix hMixPres hRadixMix
  have hViewEq :
      CofinalNativeResumeCm.view mMix =
        NarrowWideFactorMountCm.bank
          (Wave3GConcreteCRTDepositRootCm.preResumeBase cfd.ledgerT
            (concreteCaps (concreteFamilyOfOpened setupOut) reference)
            (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
            cfd.scratch (nStoreOfMix mMix) (wideStoreOfMix mMix) (oldBandOfMix mMix)
            (maskStoreOfMix mMix) (requestsStoreOfMix mMix) ((canonPair x.1).a : A u v) qQuota)
          (scanScratchOfMix mMix) := by
    have hUK : uIn.k = setupOut.groupedPool.aTailGrp.length + 2 := by
      rw [hMeta.2.1, st1.hAccGrp]; rfl
    have hUFam : uIn.family = body := hMeta.2.2.1.trans cfd.hFamEq
    have hUTree : uIn.resident.tree = cfd.ledgerT.resident.probes.tree := by
      rw [hMeta.2.2.2.1, hMeta.2.2.1, cfd.hFamEq]
      exact cfd.hTreeEq
    have hUSeed : uIn.seedA = ((canonPair x.1).a : A u v).val := hMeta.2.2.2.2.1.trans hSeedVal.symm
    have hMirRecipeSlots : postScan2MirroredStore cfd.dT rowCount accCount
        CofinalPostNarrowRecipeSlotsCm.recipeSource =
        batch ResidentRecipeQueueCm.message
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) := by
      rw [concreteRecipeSlots_batch_eq_recipeTokens]
      exact cfd.hMirRecipe
    exact viewEqExact_of_mMix (postScan2MirroredStore cfd.dT rowCount accCount) flds (fun _ => rfl) uIn
      cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
      cfd.scratch ((canonPair x.1).a : A u v) qQuota
      hMeta.1 hUK hUFam hUTree hUSeed rfl cfd.hCtxNil cfd.hAuxNil
      cfd.hMirSigned cfd.hMirQuota cfd.hMirWide cfd.hMirNarrow hMirRecipeSlots cfd.hMirCompact
      cfd.hMirMaskBandZero cfd.hMirGateBlank cfd.hMirErasureScratch cfd.hMirDriverBlank
  have hCopyWorkLe := copyWorkBound_preResumeBase_le_cap cfd.dT rowCount accCount cfd.ledgerT
    (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
    cfd.scratch mMix ((canonPair x.1).a : A u v) qQuota
    hMixPres (cfd.hNarKeepMix mMix hMixPres) cfd.hEndBadFalse
  have hDrv := driverExec_of_wire_inRow_bounded (concreteFamilyOfOpened setupOut) body big
    reference cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0)
    cfd.scratch (nStoreOfMix mMix) (oldBandOfMix mMix) (maskStoreOfMix mMix)
    (requestsStoreOfMix mMix) (wideStoreOfMix mMix)
    (cfd.dT.firstMulti.map Multi.certificate)
    (cfd.dT.laterMulti.map Multi.certificate)
    cfd.eraseCost cols0 (concreteSolverLimit cfd.ledgerT)
    (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0))
    (u * v).size qQuota positive ((canonPair x.1).a : A u v) midS
    hCerts.1 hCerts.2.1 hCerts.2.2.1 hSameBand hKeptBand hErased ready0
    (concreteSolveFit cfd.ledgerT)
    (fun hCommon => concreteRecoverFit body reference cfd.ledgerT
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0) big hCommon
      cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
    cfd.hCommon0 cfd.driverBounds cfd.hDriverFit
  let outDriver := Classical.choose hDrv
  let driverWork := Classical.choose (Classical.choose_spec hDrv)
  have hDrvSpec := Classical.choose_spec (Classical.choose_spec hDrv)
  have hChosenEq := concreteRecipeSlots_chosen_eq (concreteFamilyOfOpened setupOut) body
    cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference) (u * v).size qQuota positive
    ((canonPair x.1).a : A u v) cols0 ready0 columns ready
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
  exact {
    limit := Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundle.snap
    snap := bundle.snap
    sized := bundle.sized
    ma := bundle.ma
    wi := bundle.wi
    na := bundle.na
    hHdrM := hHdrM
    hHdrW := hHdrW
    hHdrN := hHdrN
    hMixCapEq := rfl
    nStore := nStoreOfMix mMix
    oldBand := oldBandOfMix mMix
    maskStore := maskStoreOfMix mMix
    requestsStore := requestsStoreOfMix mMix
    wideStore := wideStoreOfMix mMix
    clearMiss := hCerts.1
    readFirstCerts := hCerts.2.1
    readLaterCerts := hCerts.2.2.1
    sameBand := hSameBand
    keptBand := hKeptBand
    erased := hErased
    blankFirst := hBlanks.1
    blankLater := hBlanks.2.1
    blankFail := hBlanks.2.2
    scanScratch := scanScratchOfMix mMix
    viewEqExact := hViewEq
    outDriver := outDriver
    driverWork := driverWork
    hDriverExec := fun hCommon => by
      have hInpEq := wireOfMixedStore_input_eq_slots (concreteFamilyOfOpened setupOut) body big
        cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
        cfd.scratch (nStoreOfMix mMix) (oldBandOfMix mMix) (maskStoreOfMix mMix)
        (requestsStoreOfMix mMix) (wideStoreOfMix mMix)
        (cfd.dT.firstMulti.map Multi.certificate)
        (cfd.dT.laterMulti.map Multi.certificate)
        cfd.eraseCost cols0 columns (concreteSolverLimit cfd.ledgerT)
        (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0))
        (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready))
        hCerts.1 hCerts.2.1 hCerts.2.2.1 hSameBand hKeptBand hErased ready0 ready
        (concreteSolveFit cfd.ledgerT)
        (concreteRecoverFit body reference cfd.ledgerT
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0) big hCommon
          cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
        (concreteRecoverFit body reference cfd.ledgerT
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) big hCommon
          cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
        ((canonPair x.1).a : A u v) qQuota
      rw [← hInpEq]
      exact hDrvSpec.2.1 hCommon
    hDriverCov := hDrvSpec.2.2.1
    hDriverCompact := fun i => by rw [← hChosenEq]; exact hDrvSpec.2.2.2.2.1 i
    hDriverSafe := fun fac hFac => by rw [← hChosenEq] at hFac; exact hDrvSpec.2.2.2.2.2 fac hFac
    hCopyWorkLe := hCopyWorkLe
    hDriverWorkLe := hDrvSpec.1 }

attribute [local irreducible] buildStage4SideOfMirroredFixed

private def buildExactMemberWithLedgerFixed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hreadA : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    {cost : ℕ → ℕ → ℕ}
    (readyRun : Ready st1.cPlan st1.aKey S U W)
    (paidRun : Paid st1.cPlan st1.aKey S U W cost top)
    (inputFits : st1.qSplit.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output st1.qSplit.N (desk st1.qSplit.N U) (fuel st1.qSplit.N) ≤ W)
    (lo hi M minRows rowCount countCall : ℕ)
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (rowsA : List (Row st1.qSplit.N))
    (hCapA : (st1.hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow st1.qSplit.N)) (numberedA : List (Record st1.qSplit.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hFitsFactorA : MainFactorPickCm.Fits lo hi M numberedA)
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v)) (body : T)
    (qQuota : ℕ) (positive : 0 < qQuota)
    (hQuotaLe : qQuota ≤ reference.count)
    (hMidSLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤ midS.length)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (cfd : ConcreteFibreReplayDataFixed (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t) :
    { e : ExactMemberStage4Inputs column privateRates margin kClock
        setupOut.groupedPool.aTailGrp.length pos big
        rh (Link1AcceptedClosure.production_character_grh grh)
        x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) reference
        (concreteFamilyOfOpened setupOut) body
        (concreteCaps (concreteFamilyOfOpened setupOut) reference) qQuota positive
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 //
      e.ledger = cfd.ledgerT } := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  have hArchAfterRules :
      afterNarrowRules
        (CofinalOddNarrowRunCm.returned cfd.dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT)))
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw) :=
    afterNarrowRules_groupedArchive_eq cfd.hGrpArchNar
  have hRecFreeAfterRules :
      afterNarrowRules
        (CofinalOddNarrowRunCm.returned cfd.dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT)))
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti CofinalPostNarrowRecipeSlotsCm.recipeSource = [] :=
    afterNarrowRules_recipeSource_eq cfd.hRecipeFreeNar
  have hPreRaw := Wave3GConcreteGoldenPostScan2WorkCm.multiRulesAndRecipes_exec_from_oddNarrow_bounded
    cfd.dT cfd.firstLo cfd.firstHi
    rowCount cfd.roomRules cfd.keyM (outs := st1.outsGrp) (rows := st1.rowsGrp)
    cfd.hCursorNar cfd.hFitRules
    cfd.hRulesFree st1.hTypedGrp hArchAfterRules hRecFreeAfterRules cfd.hWidths cfd.hFitSlots
  let firstWork := Classical.choose hPreRaw
  have hPreSpec := Classical.choose_spec hPreRaw
  have hFirstWorkLe : firstWork ≤ Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v)
      cfd.firstLo cfd.firstHi rowCount cfd.roomRules cfd.keyM
      cfd.dT.firstMulti cfd.dT.laterMulti st1.rowsGrp (AcceptedFieldArchiveCm.accepted st1.outsGrp).length :=
    hPreSpec.1
  have hPreExec : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec (narrowScan2Store cfd.inpT)
      (afterNarrowRecipes (narrowScan2Store cfd.inpT)
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
      firstWork := by
    rw [cfd.hNarrowEq]; exact hPreSpec.2
  have hWideFree : afterNarrowRecipes (narrowScan2Store cfd.inpT)
      rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt = [] := by
    rw [cfd.hNarrowEq]; exact cfd.wideFree
  have hMirStoreEq :
      CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes (narrowScan2Store cfd.inpT)
          rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length) =
      postScan2MirroredStore cfd.dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length :=
    mirrored_afterNarrowRecipes_eq_postScan2 (narrowScan2Store cfd.inpT) cfd.dT rowCount
      (AcceptedFieldArchiveCm.accepted st1.outsGrp).length cfd.hNarrowEq
  let r := buildStage4SideOfMirroredFixed rh grh column privateRates margin kClock odd pos big s x
    hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
    receipts mRecA reference body qQuota positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
    cfd _ hMirStoreEq
  have hSt1Exec := st1.hExecH cfd.hT
  have hUniqHT : ∀ hT',
      (screens rh cg (classEquiv.symm x.1) (fun i => classEquiv.symm (t i).val) empty).read
        (List.ofFn x.2.2) = some (.complete hT', afterA) → hT' = cfd.hT := by
    intro hT' hEq
    have hInj := Option.some.inj (hEq.symm.trans cfd.hReadT)
    have hRes := (Prod.mk.inj hInj).1
    cases hRes; rfl
  have hKeyT : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart (source privateRates kClock pos)) (st1.outPreludeOf cfd.hT))
      (CofinalMainSignedContextCm.start (clearSourceD (st1.outPreludeOf cfd.hT)) st1.aKey.key lo hi []) wFeed := by
    have hK := hSt1Exec.2.2.2.2.1
    rw [← hLoEq, ← hHiEq] at hK
    exact hK
  have hSavedRowsT : (st1.outPreludeOf cfd.hT) (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (cfd.rowsT.map fun row => FullPrivateParityCm.augmented row.retained)).reverse := by
    have hSaved := hSt1Exec.2.2.2.2.2.2.2.1
    have hMapEq : (cfd.rowsT.map fun row => FullPrivateParityCm.augmented row.retained) =
        cfd.hT.rows.take (PrivateOversamplePortsCm.ceiling
          (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos)) := by
      rw [← hCapEq, ← map_eqRec_rows st1.hqN cfd.rowsT]
      exact cfd.hCapT
    rw [hMapEq]; exact hSaved
  have hBillMono :
      let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      let src := afterNarrowRecipes (narrowScan2Store cfd.inpT) rowCount cfd.dT.firstMulti cfd.dT.laterMulti accCount
      let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase cfd.ledgerT
        (concreteCaps (concreteFamilyOfOpened setupOut) reference)
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        cfd.scratch r.nStore r.wideStore r.oldBand r.maskStore r.requestsStore ((canonPair x.1).a : A u v) qQuota
      let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
        wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice cfd.rowsT) cfd.rowsT.length cfd.overheadT top W (fuel st1.qSplit.N)
      let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap cfd.rowsT.length M
      let wWideVal := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        cfd.inpT.qWide ⟨cfd.inpT.xWide, rfl⟩ cfd.inpT.uWide cfd.inpT.loWide cfd.inpT.hiWide
        cfd.inpT.firstLoWide cfd.inpT.firstHiWide cfd.inpT.KWide cfd.inpT.mainWide
      let wScan1Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs1 cfd.inpT.B1 + 1 + 3
      let wMirVal := 3 * (cfd.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
      let wInstVal := CofinalWideUniformDemandAppendCm.cost cfd.inpT.loInst cfd.inpT.hiInst cfd.inpT.roomInst cfd.inpT.rsInst
      let wNarVal := CofinalOddNarrowReachedClockCm.work cfd.inpT.narrow
      let wScan2Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs2 cfd.inpT.B2 + 1 + 3
      let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap r.limit r.snap r.ma r.wi r.na cfd.σM cfd.σW cfd.σN
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
        (stage4TotalStagesWorkCap M receipts.length
          wFirst wGrouped wPrelude wMainCap wRecCap cfd.wPrepCap
          wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixCap)
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort bStore + 1 + r.driverWork)) ≤
      publicBudget kClock (u * v) := by
    dsimp only
    have hC := r.hCopyWorkLe
    have hD := r.hDriverWorkLe
    have hStep :
        let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
        let src := afterNarrowRecipes (narrowScan2Store cfd.inpT) rowCount cfd.dT.firstMulti cfd.dT.laterMulti accCount
        let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase cfd.ledgerT
          (concreteCaps (concreteFamilyOfOpened setupOut) reference)
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
          cfd.scratch r.nStore r.wideStore r.oldBand r.maskStore r.requestsStore ((canonPair x.1).a : A u v) qQuota
        let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
          wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
          (CappedPrivateDescendantBatchCm.loadPrice cfd.rowsT) cfd.rowsT.length cfd.overheadT top W (fuel st1.qSplit.N)
        let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap cfd.rowsT.length M
        let wWideVal := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
          cfd.inpT.qWide ⟨cfd.inpT.xWide, rfl⟩ cfd.inpT.uWide cfd.inpT.loWide cfd.inpT.hiWide
          cfd.inpT.firstLoWide cfd.inpT.firstHiWide cfd.inpT.KWide cfd.inpT.mainWide
        let wScan1Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs1 cfd.inpT.B1 + 1 + 3
        let wMirVal := 3 * (cfd.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
        let wInstVal := CofinalWideUniformDemandAppendCm.cost cfd.inpT.loInst cfd.inpT.hiInst cfd.inpT.roomInst cfd.inpT.rsInst
        let wNarVal := CofinalOddNarrowReachedClockCm.work cfd.inpT.narrow
        let wScan2Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs2 cfd.inpT.B2 + 1 + 3
        let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v) cfd.firstLo cfd.firstHi
          rowCount cfd.roomRules cfd.keyM cfd.dT.firstMulti cfd.dT.laterMulti st1.rowsGrp accCount
        let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap r.limit r.snap r.ma r.wi r.na cfd.σM cfd.σW cfd.σN
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
          (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
          (stage4TotalStagesWorkCap M receipts.length
            wFirst wGrouped wPrelude wMainCap wRecCap cfd.wPrepCap
            wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
            (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixCap)
            (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
              WideReachedMainErasureCm.certPort bStore + 1 + r.driverWork)) ≤
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
          (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
          (stage4TotalStagesWorkCap M receipts.length
            wFirst wGrouped wPrelude wMainCap wRecCap cfd.wPrepCap
            wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
            (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstCap mixCap)
            (resumeCopyWorkCap cfd.dT rowCount accCount + 1 +
              Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
                (setupOut.groupedPool.aTailGrp.length + 2) cfd.ledgerT cfd.driverBounds)) := by
      dsimp only
      unfold Wave3GConcreteRunsFromLandingCm.landingBill stage4TotalStagesWorkCap
        Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
      dsimp only
      omega
    refine hStep.trans ?_
    rw [r.hMixCapEq]
    exact cfd.hBillFits
  -- Eliminate `st1.qSplit.N = u * v` so `execT` has type `Stage23Executed (N := u * v)` directly
  let qQuery := st1.qSplit
  have hqN : qQuery.N = u * v := st1.hqN
  have hEx := stage23_fibre_executed_replay_fixed rh cg column margin x.1 x.2.1 (List.ofFn x.2.2)
    afterA hA hreadA hunit hnoEarlySlot (q := qQuery) hqN
    st1.mounted readyRun paidRun inputFits outputFits
    lo hi M minRows rowsA hCapA afterWideProbe cMainRef tailMain receipts hObsA hSplitA
    completedA numberedA hRecsA hPrintedA hFitsFactorA hNoFactorA
    reference (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 flags cWideRef cNarRef t
    cfd.rowsT (fun hT' hEq => (hUniqHT hT' hEq) ▸ cfd.hCapT) cfd.hFitT
    (source privateRates kClock pos) (st1.outPreludeOf cfd.hT) wFeed cfd.overheadT cfd.wPrepCap
    hSt1Exec.2.2.2.1 hKeyT hSt1Exec.2.2.2.2.2.1 hSavedRowsT cfd.hRecFitsT cfd.hLocalFitsT
    cfd.mPrepT cfd.historyFirstT
    (fun compT numT hRT hRcT hPT => (cfd.hPrepStepT compT numT hRT hRcT hPT).2.2.2)
    cfd.inpT cfd.hCoinsT cfd.ledgerT cfd.mainField cfd.mainRows cfd.maskEq cfd.rulesEq cfd.probesEq
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 rfl cfd.src cfd.sameFlags cfd.hsub
  let hT_ex := Classical.choose hEx
  let hEx1 := Classical.choose_spec hEx
  let execT0 := Classical.choose hEx1
  have hSpec := Classical.choose_spec hEx1
  obtain ⟨hReadT_ex, hCMain, hCWide, hCNar, hScan2Eq, hLoEqEx, hHiEqEx, hMEqEx, hScanFeeLe,
    hWMainLe, hWRecLe, hWPrepLe, hWWideEq, hWScan1Eq, hWMirEq, hWInstEq, hNarEq, hWScan2Eq,
    hCommon, hAlNonempty⟩ := hSpec
  have hHTEq : hT_ex = cfd.hT := hUniqHT hT_ex hReadT_ex
  have hMidSplit := (drawBits_eq_take_streamOfBits reference cfd.ledgerT qQuota midS hCommon
    hQuotaLe hMidSLen).2
  let tailBits := midS.drop (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count)
  have hCut : afterA =
      (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ execT0.cMain ++
        ([] ++ (execT0.cWide ++ (execT0.narrow.front ++ execT0.narrow.tail) ++
          drawBits cfd.ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0))) ++ tailBits :=
    list_cut_eq hAfterAll hMidSplit hCMain hCWide hCNar
  -- Cast `execT0 : Stage23Executed (N := st1.qSplit.N)` along `st1.hqN : st1.qSplit.N = u * v`
  have hGoal : ∀ (N' : ℕ) (hN : N' = u * v)
      (execX : Stage23Executed (N := N') (source privateRates kClock pos) (st1.outPreludeOf cfd.hT))
      (inpX : PostStage2Stage3Inputs (N := N') column margin cfd.mPrepT),
      execX.cMain = cMainRef →
      execX.cWide = cWideRef →
      execX.narrow.front ++ execX.narrow.tail = cNarRef →
      execX.mScan2 = narrowScan2Store inpX →
      narrowScan2Store inpX = narrowScan2Store cfd.inpT →
      execX.lo = lo → execX.hi = hi → execX.M = M →
      MainReachedFactorReturnCm.scanFee lo hi M execX.rows ≤ stage2ScanFeeCap M receipts.length →
      execX.wMain ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
        wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice cfd.rowsT) cfd.rowsT.length cfd.overheadT top W (fuel st1.qSplit.N) →
      execX.wRec ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap cfd.rowsT.length M →
      execX.wPrep ≤ cfd.wPrepCap →
      execX.wWide = CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        cfd.inpT.qWide ⟨cfd.inpT.xWide, rfl⟩ cfd.inpT.uWide cfd.inpT.loWide cfd.inpT.hiWide
        cfd.inpT.firstLoWide cfd.inpT.firstHiWide cfd.inpT.KWide cfd.inpT.mainWide →
      execX.wScan1 = WideReachedFactorReturnCm.inspectFee cfd.inpT.xs1 cfd.inpT.B1 + 1 + 3 →
      execX.wMir = 3 * (cfd.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4 →
      execX.wInst = CofinalWideUniformDemandAppendCm.cost cfd.inpT.loInst cfd.inpT.hiInst cfd.inpT.roomInst cfd.inpT.rsInst →
      CofinalOddNarrowReachedClockCm.work execX.narrow = CofinalOddNarrowReachedClockCm.work cfd.inpT.narrow →
      execX.wScan2 = WideReachedFactorReturnCm.inspectFee cfd.inpT.xs2 cfd.inpT.B2 + 1 + 3 →
      { e : ExactMemberStage4Inputs column privateRates margin kClock
          setupOut.groupedPool.aTailGrp.length pos big
          rh cg x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
          (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) reference
          (concreteFamilyOfOpened setupOut) body
          (concreteCaps (concreteFamilyOfOpened setupOut) reference) qQuota positive
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
          (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 //
        e.ledger = cfd.ledgerT } := by
    intro N' hN execX inpX hcM hcW hcN hSc1 hSc2 hL hH hM' hSF hWM hWR hWP hWW hWS1 hWMi hWIn hWN hWS2
    subst hN
    have hCutX : afterA =
        (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ execX.cMain ++
          ([] ++ (execX.cWide ++ (execX.narrow.front ++ execX.narrow.tail) ++
            drawBits cfd.ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0))) ++ tailBits :=
      list_cut_eq hAfterAll hMidSplit hcM hcW hcN
    exact mkExactMemberWithScan2 cfd.hT afterA tailBits cfd.hReadT
      (st1.outFirstOf cfd.hT) (st1.outGroupedOf cfd.hT) (st1.outPreludeOf cfd.hT)
      st1.cFirst st1.cGrouped st1.cPrelude wFirst wGrouped wPrelude
      hSt1Exec.1 hSt1Exec.2.1 hSt1Exec.2.2.1 execX (narrowScan2Store cfd.inpT)
      (hSc1.trans hSc2).symm rowCount cfd.dT.firstMulti cfd.dT.laterMulti st1.outsGrp firstWork
      hPreExec hWideFree r.limit r.snap r.sized r.ma r.wi r.na cfd.σM cfd.σW cfd.σN
      r.hHdrM r.hHdrW r.hHdrN cfd.ledgerT cfd.scratch r.nStore r.oldBand r.maskStore
      r.requestsStore r.wideStore
      (cfd.dT.firstMulti.map Multi.certificate)
      (cfd.dT.laterMulti.map Multi.certificate)
      cfd.eraseCost columns r.clearMiss r.readFirstCerts r.readLaterCerts r.sameBand
      r.keptBand r.erased ready
      (concreteRecoverFit body reference cfd.ledgerT
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) big hCommon
        cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
      r.blankFirst r.blankLater r.blankFail r.scanScratch r.viewEqExact
      hCommon (Classical.choice hAlNonempty) hCutX r.outDriver r.driverWork
      (r.hDriverExec hCommon) r.hDriverCov r.hDriverCompact r.hDriverSafe
      (fun mixWork hMixLe => by
        have hMixBound :
            Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
              (afterNarrowRecipes (narrowScan2Store cfd.inpT) rowCount cfd.dT.firstMulti cfd.dT.laterMulti
                (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
              firstWork mixWork ≤
            Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
              (afterNarrowRecipes (narrowScan2Store cfd.inpT) rowCount cfd.dT.firstMulti cfd.dT.laterMulti
                (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
              firstWork
              (Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap r.limit r.snap r.ma r.wi r.na cfd.σM cfd.σW cfd.σN) := by
          unfold Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound Wave3GConcreteMultiMixedExecCm.mixedWorkBound
          omega
        rw [hL, hH, hM', hWW, hWS1, hWMi, hWIn, hWN, hWS2]
        exact (landingBill_stage4TotalStagesWork_le_cap _ _ lo hi M receipts.length execX.rows
          wFirst wGrouped wPrelude hSF hWM hWR hWP hMixBound le_rfl).trans hBillMono)
  exact hGoal st1.qSplit.N st1.hqN execT0 cfd.inpT hCMain hCWide hCNar hScan2Eq rfl
    hLoEqEx hHiEqEx hMEqEx hScanFeeLe hWMainLe hWRecLe hWPrepLe
    hWWideEq hWScan1Eq hWMirEq hWInstEq (congrArg _ hNarEq) hWScan2Eq

/-- Fixed `buildMemberOfAndAnchorEq` taking `ConcreteFibreReplayDataFixed` + anchor `hFitsFactorA`. -/
def buildMemberOfAndAnchorEqFixed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hreadA : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    {cost : ℕ → ℕ → ℕ}
    (readyRun : Ready st1.cPlan st1.aKey S U W)
    (paidRun : Paid st1.cPlan st1.aKey S U W cost top)
    (inputFits : st1.qSplit.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output st1.qSplit.N
      (desk st1.qSplit.N U) (fuel st1.qSplit.N) ≤ W)
    (lo hi M minRows rowCount countCall peelLimit : ℕ)
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (rowsA : List (Row st1.qSplit.N))
    (hCapA : (st1.hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow st1.qSplit.N)) (numberedA : List (Record st1.qSplit.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hFitsFactorA : MainFactorPickCm.Fits lo hi M numberedA)
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA : Store Tape Cell)
    (cols0 : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (firstMulti laterMulti : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (report : List Bool) (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount (firstMulti ++ laterMulti)) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount (firstMulti ++ laterMulti) pastItems frontItems)
    (flags : List Bool)
    (hQuotaLe : ∀ (big : 1 < u * v) (q : ℕ),
      q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
          st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
        cols0 countCall ready0 hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      q ≤ ref.count ∧
      Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ midS.length)
    (cfdOf : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q), q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
      let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert
      ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
        ConcreteFibreReplayDataFixed (S := S) (U := U) (W := W) (top := top) (cap := cap)
          rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
          ref body q positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t)
    (hAnchorLedger : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
      (cfdOf big q positive hq (selfFibre x.1 x.2.1)).ledgerT =
        buildStage4ConcreteLedger big setupOut
          (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
            st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
          cols0 countCall ready0 hCountCall erasure wideItems
          (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
          report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert) :
    let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
    { memberOf :
        ∀ (big : 1 < u * v) (columns : ℕ)
          (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
          (q : ℕ) (positive : 0 < q),
          q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
          let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert
          ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
            ExactMemberStage4Inputs column privateRates margin kClock
              setupOut.groupedPool.aTailGrp.length pos big
              rh (Link1AcceptedClosure.production_character_grh grh)
              x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
              (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ref
              (concreteFamilyOfOpened setupOut) body
              (concreteCaps (concreteFamilyOfOpened setupOut) ref) q positive
              (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
              (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 //
      ∀ (big : 1 < u * v) (columns : ℕ)
        (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
        (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
        (memberOf big columns ready q positive hq (selfFibre x.1 x.2.1)).ledger =
          buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert } :=
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  ⟨fun big columns ready q positive hq t =>
    (buildExactMemberWithLedgerFixed rh grh column privateRates margin kClock odd pos big s x
      hA afterA setupOut hreadA hunit hnoEarlySlot wFirst wGrouped wPrelude wFeed st1
      readyRun paidRun inputFits outputFits lo hi M minRows rowCount countCall
      hCapEq hLoEq hHiEq rowsA hCapA afterWideProbe cMainRef tailMain cWideRef cNarRef midS
      receipts hObsA hSplitA hAfterAll completedA numberedA hRecsA hPrintedA hFitsFactorA hNoFactorA
      mRecA
      (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert)
      body q positive (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
      cols0 ready0 columns ready flags t (cfdOf big q positive hq t)).1,
   fun big columns ready q positive hq =>
    (buildExactMemberWithLedgerFixed rh grh column privateRates margin kClock odd pos big s x
      hA afterA setupOut hreadA hunit hnoEarlySlot wFirst wGrouped wPrelude wFeed st1
      readyRun paidRun inputFits outputFits lo hi M minRows rowCount countCall
      hCapEq hLoEq hHiEq rowsA hCapA afterWideProbe cMainRef tailMain cWideRef cNarRef midS
      receipts hObsA hSplitA hAfterAll completedA numberedA hRecsA hPrintedA hFitsFactorA hNoFactorA
      mRecA
      (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert)
      body q positive (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
      cols0 ready0 columns ready flags (selfFibre x.1 x.2.1)
      (cfdOf big q positive hq (selfFibre x.1 x.2.1))).2.trans (hAnchorLedger big q positive hq)⟩


end Wave3GConcreteGoldenMasterCloseFinalBaseCm
