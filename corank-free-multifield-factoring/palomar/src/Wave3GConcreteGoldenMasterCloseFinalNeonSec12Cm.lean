/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalMidCm
import all Wave3GConcreteGoldenMasterCloseFinalBaseCm
public import ExpandedSignedParityCm
import all ExpandedSignedParityCm
public import MainTerminalSurveyFormatCm
import all MainTerminalSurveyFormatCm
public import FreshAuxAfterMainCm
public import Wave3GConcreteMainSetupBoundsCm
import all Wave3GConcreteMainSetupBoundsCm
public import NativeProbeMetadata
import all NativeProbeMetadata
public import Wave3GConcreteGoldenStage1Cm
import all Wave3GConcreteGoldenStage1Cm
public import Wave3GConcreteGoldenStage1LiteralCm
import all Wave3GConcreteGoldenStage1LiteralCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import BandArchiveIdealParityCm
import all BandArchiveIdealParityCm
public import BandLowerDependenciesCm
import all BandLowerDependenciesCm
public import Wave3GConcreteGoldenNarrowPlanBridgeCm
import all Wave3GConcreteGoldenNarrowPlanBridgeCm
public import RetainedScalarViewCm
public import Wave3GConcreteGoldenFibreCloseBridgeCm
import all Wave3GConcreteGoldenFibreCloseBridgeCm
public import Wave3GConcreteGoldenFibreMemberCm
import all Wave3GConcreteGoldenFibreMemberCm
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
import all PrivateDescendantTagsCm
import all NarrowBandWindowRequestsCm
import all Wave3GConcreteGoldenMasterCloseWorkCm
import all CompactSourceTemplateCm
import all NarrowOddHitSelectCm
import all RetimedMainSigmaNumbersCm

public section

/-! Final end-to-end conditional Coppersmith closure:
proves `stage34_concrete_inst_full`, `subdivided_ideal_floor_data`, and
`completeFactorisation_coppersmith_conditional` on top of
`Wave3GConcreteGoldenMasterCloseFinalMid2Cm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm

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
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan stage1_golden_opening)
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
   concreteRecipeSlots_batch_eq_recipeTokens concreteMergedBook mounted_direct_probes_eq)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload project_call_exact concreteBodyOfOpened concreteCaps
   concreteFamily_ready concreteSolverLimit concreteSolveFit
   concreteRecoveryLimit concreteRecoverFit drawBits_eq_take_streamOfBits
   shiftedBook_slot_eq_concreteMergedBook narrow_request_probes_eq_of_slot_eq)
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
open Wave3GConcreteGoldenStage1LiteralCm
  (literalOutcomeTree outcomeR_literalOutcomeTree projectedPayload_map_literalOutcomeTree
   archive_pair_nil_inj)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenSingleBandWorkBaseCm (width_left_le width_right_le)

open ExpandedSignedParityCm (keyFee)
open private labelWidth from ExpandedSignedParityCm
open private frameFast from MainTerminalSurveyFormatCm
open FreshAuxAfterMainCm (restore)
open private pair_width_rate num_width_rate from Wave3GConcreteMainSetupBoundsCm
open private printed_H_bound bits_of_bound from NativeProbeMetadata
open private stage1_main_budgets_auto stage1_grp_budgets_auto stage1_wide_budgets_auto
  from Wave3GConcreteGoldenStage1Cm
open private st1_main_lit_bundle st1_grp_lit_bundle st1_wide_lit_bundle
  from Wave3GConcreteGoldenStage1LiteralCm
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 1a. Uniform `Rate 0` Proposal Probe Count & Prime-Size Bounds -/

private theorem bits_le_of_pow_local {x k : ℕ} (h : x ≤ 2 ^ k) :
    ProbeClassAllowance.bits x ≤ k + 2 :=
  bits_of_bound (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))

theorem proposal_probe_bounds {N n : ℕ} (P : Proposal N n)
    (big : 64 ≤ N.size) (half : 2 * (n + 2) ≤ N.size)
    (height : ∀ i, (P.form i).natAbs ≤ N) :
    NativeProbeIdealField.count P ≤ N.size ^ 8 ∧
    NativeProbeParameters.precision P (LateUniformProbeFamily.width N) ≤ 20 * N.size ^ 6 ∧
    ∀ q : NativeProbeIdealField.Population P (LateUniformProbeFamily.width N),
      q.val.p.size ≤ (20 * N.size ^ 6) ^ 8 + 1 := by
  let b := N.size
  have bp : 0 < b := by omega
  have dLe : n + 2 ≤ b := by omega
  have hD : NativeProbeParameters.D P ≤ 2 ^ (b ^ 3) :=
    NativeProbeDeterminantHeight.native_D_size P big dLe height
  have hG : NativeProbeParameters.G P ≤ 2 ^ (b ^ 4) :=
    NativeProbeOrderHeight.native_G_size P big half height
  have hHEq : NativeProbeParameters.H P =
      NativeProbePrintedBudget.HInteger (n + 2) (NativeProbeParameters.D P) (NativeProbeParameters.G P) := by
    unfold NativeProbeParameters.H NativeProbePrintedBudget.HInteger
    rw [NativeProbeOrderDiscriminant.exact_ceiling P, show n + 2 - 1 = n + 1 by omega]
  have hCnt : NativeProbeIdealField.count P ≤ b ^ 8 := by
    change NativeProbePrintedBudget.printedCount b (n + 2) (NativeProbeParameters.H P) ≤ b ^ 8
    rw [hHEq]
    exact NativeProbeMetadata.printed_probes_le big dLe hD hG
  have hH : NativeProbeParameters.H P ≤ 2 ^ (5 * b ^ 5) := by
    rw [hHEq]
    exact printed_H_bound big dLe hD hG
  have h2H : 2 * NativeProbeParameters.H P ≤ 2 ^ (5 * b ^ 5 + 1) := by
    rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hH
  have hDelta : NativeProbeParameters.Delta P ≤ 2 ^ (4 * b ^ 4) := by
    unfold NativeProbeParameters.Delta
    have h1 : (NativeProbeParameters.G P) ^ 2 ≤ 2 ^ (2 * b ^ 4) := by
      calc (NativeProbeParameters.G P) ^ 2 ≤ (2 ^ (b ^ 4)) ^ 2 := Nat.pow_le_pow_left hG 2
        _ = 2 ^ (b ^ 4 * 2) := (pow_mul 2 _ _).symm
        _ = 2 ^ (2 * b ^ 4) := by ring_nf
    have h2 : 8 ^ (n + 2) ≤ 2 ^ (3 * b) := by
      calc 8 ^ (n + 2) = (2 ^ 3) ^ (n + 2) := by norm_num
        _ = 2 ^ (3 * (n + 2)) := (pow_mul 2 3 _).symm
        _ ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : (NativeProbeParameters.D P) ^ (n + 2) ≤ 2 ^ (b ^ 4) := by
      calc (NativeProbeParameters.D P) ^ (n + 2) ≤ (2 ^ (b ^ 3)) ^ (n + 2) := Nat.pow_le_pow_left hD _
        _ = 2 ^ (b ^ 3 * (n + 2)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (b ^ 3 * b) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dLe)
        _ = 2 ^ (b ^ 4) := by ring_nf
    have h3b : 3 * b ≤ b ^ 4 := by
      have : b ^ 1 ≤ b ^ 4 := Nat.pow_le_pow_right bp (by decide)
      have hb3 : 3 ≤ b ^ 3 := by
        have : 64 ≤ b ^ 3 := by calc 64 ≤ b := big
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ 3 := Nat.pow_le_pow_right bp (by decide)
        omega
      calc 3 * b ≤ b ^ 3 * b := Nat.mul_le_mul_right b hb3
        _ = b ^ 4 := by ring
    calc (NativeProbeParameters.G P) ^ 2 * 8 ^ (n + 2) * (NativeProbeParameters.D P) ^ (n + 2)
        ≤ 2 ^ (2 * b ^ 4) * 2 ^ (3 * b) * 2 ^ (b ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 2 ^ (2 * b ^ 4 + 3 * b + b ^ 4) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (4 * b ^ 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2Delta : 2 * NativeProbeParameters.Delta P ≤ 2 ^ (4 * b ^ 4 + 1) := by
    rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hDelta
  have h2D : 2 * NativeProbeParameters.D P ≤ 2 ^ (b ^ 3 + 1) := by
    rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hD
  have h2G : 2 * NativeProbeParameters.G P ≤ 2 ^ (b ^ 4 + 1) := by
    rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hG
  have hV : NativeProbeParameters.V P (LateUniformProbeFamily.width N) ≤ 2 ^ (5 * b ^ 2) := by
    unfold NativeProbeParameters.V NativeProbeHeight.printedNormHeight LateUniformProbeFamily.width
    have hNLt : N < 2 ^ b := Nat.lt_size_self N
    have hA : 1 + P.A.natAbs ≤ 2 ^ (b + 1) := by
      have hALe : P.A.natAbs ≤ N := height (Fin.last (n + 2))
      rw [pow_succ']
      omega
    have hMass : 1 + NativeProbeHeight.coefficientMass P.form ≤ 2 ^ (2 * b) := by
      unfold NativeProbeHeight.coefficientMass
      have hSum : ∑ i : Fin (n + 3), (P.form i).natAbs ≤ (n + 3) * N := by
        calc ∑ i : Fin (n + 3), (P.form i).natAbs ≤ ∑ _i : Fin (n + 3), N :=
              Finset.sum_le_sum fun i _ => height i
          _ = (n + 3) * N := by simp
      have hN3 : n + 3 ≤ b := by omega
      have hBLt : b + 1 ≤ 2 ^ b := by
        have h1 : b < 2 ^ b := Nat.lt_two_pow_self
        omega
      have hProd : 1 + (n + 3) * N ≤ (b + 1) * 2 ^ b := by
        have h1 : (n + 3) * N ≤ b * 2 ^ b := Nat.mul_le_mul hN3 hNLt.le
        have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
        calc 1 + (n + 3) * N ≤ 2 ^ b + b * 2 ^ b := by omega
          _ = (b + 1) * 2 ^ b := by ring
      calc 1 + ∑ i : Fin (n + 3), (P.form i).natAbs
          ≤ 1 + (n + 3) * N := by omega
        _ ≤ (b + 1) * 2 ^ b := hProd
        _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hBLt
        _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    have hW : 1 + 2 ^ (2 * b) ≤ 2 ^ (2 * b + 1) := by
      have hp : 1 ≤ 2 ^ (2 * b) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']; omega
    have hP1 : (1 + P.A.natAbs) ^ (n + 2) ≤ 2 ^ ((b + 1) * b) := by
      calc (1 + P.A.natAbs) ^ (n + 2) ≤ (2 ^ (b + 1)) ^ (n + 2) := Nat.pow_le_pow_left hA _
        _ = 2 ^ ((b + 1) * (n + 2)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ ((b + 1) * b) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dLe)
    have hP3 : (1 + 2 ^ (2 * b)) ^ (n + 2) ≤ 2 ^ ((2 * b + 1) * b) := by
      calc (1 + 2 ^ (2 * b)) ^ (n + 2) ≤ (2 ^ (2 * b + 1)) ^ (n + 2) := Nat.pow_le_pow_left hW _
        _ = 2 ^ ((2 * b + 1) * (n + 2)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ ((2 * b + 1) * b) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ dLe)
    calc _ ≤ 2 ^ ((b + 1) * b) * 2 ^ (2 * b) * 2 ^ ((2 * b + 1) * b) :=
          Nat.mul_le_mul (Nat.mul_le_mul hP1 hMass) hP3
      _ = 2 ^ ((b + 1) * b + 2 * b + (2 * b + 1) * b) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (5 * b ^ 2) := Nat.pow_le_pow_right (by decide) (by
          have : 4 * b ≤ 2 * b ^ 2 := by nlinarith
          nlinarith)
  have h2V : 2 * NativeProbeParameters.V P (LateUniformProbeFamily.width N) ≤ 2 ^ (5 * b ^ 2 + 1) := by
    rw [pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_right 2 hV
  have h2B : 2 * (N.size + 1) ≤ 2 ^ (b + 1) := by
    change 2 * (b + 1) ≤ 2 ^ (b + 1)
    have h1 : b + 1 ≤ 2 ^ b := by have := Nat.lt_two_pow_self (n := b); omega
    rw [pow_succ']; omega
  have hPrec : NativeProbeParameters.precision P (LateUniformProbeFamily.width N) ≤ 20 * b ^ 6 := by
    unfold NativeProbeParameters.precision ProbePrintedWindow.precision
    dsimp only
    have bH := bits_le_of_pow_local h2H
    have bDel := bits_le_of_pow_local h2Delta
    have bD := bits_le_of_pow_local h2D
    have bG := bits_le_of_pow_local h2G
    have bV := bits_le_of_pow_local h2V
    have bB := bits_le_of_pow_local h2B
    have h1 : b ≤ b ^ 6 := by simpa only [pow_one] using Nat.pow_le_pow_right bp (by decide : 1 ≤ 6)
    have h2 : b ^ 2 ≤ b ^ 6 := Nat.pow_le_pow_right bp (by decide)
    have h3 : b ^ 3 ≤ b ^ 6 := Nat.pow_le_pow_right bp (by decide)
    have h4 : b ^ 4 ≤ b ^ 6 := Nat.pow_le_pow_right bp (by decide)
    have h5 : b ^ 5 ≤ b ^ 6 := Nat.pow_le_pow_right bp (by decide)
    have h64 : 64 ≤ b ^ 6 := big.trans h1
    change 10 + b + (n + 2) + ProbeClassAllowance.bits (2 * NativeProbeParameters.H P) +
      ProbeClassAllowance.bits (2 * NativeProbeParameters.Delta P) +
      ProbeClassAllowance.bits (2 * NativeProbeParameters.D P) +
      ProbeClassAllowance.bits (2 * NativeProbeParameters.G P) +
      ProbeClassAllowance.bits (2 * NativeProbeParameters.V P (LateUniformProbeFamily.width N)) +
      ProbeClassAllowance.bits (2 * (N.size + 1)) ≤ 20 * b ^ 6
    omega
  refine ⟨hCnt, hPrec, fun q => ?_⟩
  obtain ⟨s, hs, hProp⟩ := NativeProbeIdealField.accepted P (LateUniformProbeFamily.width N) q
  have hsLe : s.1 ≤ ProbePrintedWindow.xNat (NativeProbeParameters.precision P (LateUniformProbeFamily.width N)) := by
    have hMem := (Finset.mem_product.mp hs).1
    exact (Finset.mem_Ioc.mp hMem).2
  have hQp : q.val.p = s.1 := by
    unfold ProbePopulation.proposal at hProp
    split_ifs at hProp with hPr
    exact ProbeRootEnumeration.prime_label P.f s.1 q.val (List.mem_of_getElem? hProp)
  have hLePow : q.val.p ≤ 2 ^ ((20 * b ^ 6) ^ 8) := by
    rw [hQp]
    exact hsLe.trans (by
      unfold ProbePrintedWindow.xNat
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hPrec 8))
  have hSz := Nat.size_le_size hLePow
  rwa [Nat.size_pow] at hSz

/-! ### Section 1b. Normalized `Stage1BridgeData` with `pStock = stockAuxPlan` -/

theorem stage1_pStock_left_eq_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k padding : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (k15 : 15 ≤ k)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (hgen : gen k = g)
    (colEq : value column.base = room.common)
    (colSlack : value column.slack = z)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (algColEq : column.algebraic = room.parameters.algebraic)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (_huv : u * v = N)
        (odd : Odd (u * v)) (pos : 0 < u * v)
        (s : ConcreteSetup rh grh column privateRates margin k odd pos)
        (_hSc : SetupScales rh grh column k (u * v))
        (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : History) (afterA : List Bool)
        (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
        (wFirst wGrouped wPrelude wFeed : ℕ)
        (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed),
        (CofinalAuxInputCm.output st1.pStock).left =
          (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left ∧
        st1.grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
          tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
            (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))) ∧
        st1.wideTape (.inl (.inl (.inr (some false)))) =
          tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nWide (B column) (u * v)) 0 0
            (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEv⟩ :=
    stage1_golden_opening rh grh room column privateRates z margin k padding
      zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock
  filter_upwards [hEv] with N hStage1
  intro u v hu hv huv odd pos s hSc x hA afterA setupOut wFirst wGrouped wPrelude wFeed st1
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates k (u * v) :=
    ⟨u, v, hu, hv, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
      hSc, x, hA, afterA, setupOut⟩
  obtain ⟨cFirst', cGrouped', cPrelude', outSetup', outAux', outWide', _, grpTape', wideTape',
      _, _, hAfterSplit', _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, hGrpHdr'⟩, ⟨_, _, _, _, hWideHdr'⟩, _, _, _, hExecAll'⟩ :=
    hStage1 pt
  let outFirst' := overlay setupLink
    (PrivateThenSetupCm.bank (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA) (fun _ => [])) outSetup'
  let outGrouped' := overlay aux (GroupedAuxAfterMainCm.bank outFirst') outAux'
  let outPrelude' := overlay wide (CofinalGroupedAndWideCm.bank outGrouped') outWide'
  have hSplit1 : afterA = st1.cFirst ++ (st1.cGrouped ++ st1.cPrelude ++ setupOut.wide.afterWideProbe) := by
    have h0 := st1.hAfterSplit; simp only [List.append_assoc] at h0 ⊢; exact h0
  have hSplit1' : afterA = cFirst' ++ (cGrouped' ++ cPrelude' ++ setupOut.wide.afterWideProbe) := by
    simp only [List.append_assoc] at hAfterSplit' ⊢; exact hAfterSplit'
  have hCovOf : ∀ {l1 l2 l : List Bool}, l = l1 ++ l2 →
      Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits l) 0 l1 := by
    intro l1 l2 l hl
    have go : ∀ (k : ℕ) (xs : List Bool),
        (∀ i (hi : i < xs.length), Wave3GSparseFiniteLossCm.streamOfBits l (k + i) = xs[i]'hi) →
        Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits l) k xs := by
      intro k xs
      induction xs generalizing k with
      | nil => intro _; trivial
      | cons a tl ih =>
        intro h
        exact ⟨by simpa using h 0 (Nat.zero_lt_succ _),
          ih (k + 1) (fun i hi => by
            have h1 := h (i + 1) (Nat.succ_lt_succ hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1)⟩
    exact go 0 l1 (fun i hi => by
      simp only [Wave3GSparseFiniteLossCm.streamOfBits, Nat.zero_add, hl, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some])
  obtain ⟨hOutFirstEq, hCFirstEq⟩ :=
    Wave3GConcreteGoldenStage1Cm.draw_exec_unique (st1.hExecH hA).1 (hExecAll' hA).1
      (hCovOf hSplit1) (hCovOf hSplit1')
  have hTail1 : st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) =
      cGrouped' ++ (cPrelude' ++ setupOut.wide.afterWideProbe) := by
    have hBoth : st1.cFirst ++ (st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe)) =
        st1.cFirst ++ (cGrouped' ++ (cPrelude' ++ setupOut.wide.afterWideProbe)) := by
      have ha : afterA = st1.cFirst ++ (st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe)) := by
        simpa only [List.append_assoc] using hSplit1
      have hb : afterA = cFirst' ++ (cGrouped' ++ (cPrelude' ++ setupOut.wide.afterWideProbe)) := by
        simpa only [List.append_assoc] using hSplit1'
      exact (ha.symm.trans hb).trans (by rw [hCFirstEq])
    exact List.append_cancel_left hBoth
  have hGrpExec' := (hExecAll' hA).2.1
  rw [← hOutFirstEq] at hGrpExec'
  obtain ⟨hOutGrpEq, hCGrpEq⟩ :=
    Wave3GConcreteGoldenStage1Cm.draw_exec_unique (st1.hExecH hA).2.1 hGrpExec'
      (hCovOf rfl) (hCovOf hTail1)
  have hTail2 : st1.cPrelude ++ setupOut.wide.afterWideProbe = cPrelude' ++ setupOut.wide.afterWideProbe := by
    have hBoth : st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) =
        st1.cGrouped ++ (cPrelude' ++ setupOut.wide.afterWideProbe) := by
      rw [hTail1, hCGrpEq]
    exact List.append_cancel_left hBoth
  have hPreExec' := (hExecAll' hA).2.2.1
  rw [← hOutFirstEq, ← hOutGrpEq] at hPreExec'
  obtain ⟨hOutPreEq, _⟩ :=
    Wave3GConcreteGoldenStage1Cm.draw_exec_unique (st1.hExecH hA).2.2.1 hPreExec'
      (hCovOf rfl) (hCovOf hTail2)
  have hTapeEq : tape (CofinalAuxInputCm.output st1.pStock).left =
      tape (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left := by
    have hL := (st1.hExecH hA).2.2.2.2.2.2.1.symm
    have hR := (hExecAll' hA).2.2.2.2.2.2.1
    rw [← hOutFirstEq, ← hOutGrpEq] at hR
    exact hL.trans ((congrFun hOutPreEq _).trans hR)
  have hGrpHdr0 : st1.grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
      tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))) := by
    have hL := (st1.hGrpTapePortH hA (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false))))).symm
    have hR := (hExecAll' hA).2.2.2.2.2.2.2.2.2.2.2.1 (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false))))
    rw [← hOutFirstEq, ← hOutGrpEq] at hR
    exact hL.trans ((congrFun hOutPreEq _).trans (hR.trans hGrpHdr'))
  have hWideHdr0 : st1.wideTape (.inl (.inl (.inr (some false)))) =
      tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nWide (B column) (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))) := by
    have hL := (st1.hWideTapePortH hA (.inl (.inl (.inr (some false))))).symm
    have hR := (hExecAll' hA).2.2.2.2.2.2.2.2.2.2.2.2 (.inl (.inl (.inr (some false))))
    rw [← hOutFirstEq, ← hOutGrpEq] at hR
    exact hL.trans ((congrFun hOutPreEq _).trans (hR.trans hWideHdr'))
  exact ⟨Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj hTapeEq, hGrpHdr0, hWideHdr0⟩

/-- Extract exact `st1.rowsGrp = outsGrpCanon.map literalOutcomeTree` eventually using the
three literal stage bundles of `Wave3GConcreteGoldenStage1LiteralCm`! -/
theorem stage1_rowsGrp_literal_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k padding : ℕ)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (colEq : value column.base = room.common)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (_huv : u * v = N)
        (odd : Odd (u * v)) (pos : 0 < u * v)
        (s : ConcreteSetup rh grh column privateRates margin k odd pos)
        (_hSc : SetupScales rh grh column k (u * v))
        (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : History) (afterA : List Bool)
        (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
        (wFirst wGrouped wPrelude wFeed : ℕ)
        (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed),
        letI : NeZero (u * v) := ⟨pos.ne'⟩
        st1.rowsGrp =
          ((setupOut.groupedPool.gs.flatMap
            (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map
            literalOutcomeTree := by
  let X := Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates k
  have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    st1_main_lit_bundle rh grh column privateRates margin k padding hk
      (stage1_main_budgets_auto rh grh column privateRates margin k),
    st1_grp_lit_bundle rh grh column privateRates margin k hAuxLe
      (Wave3GConcreteGoldenStage1Cm.splitAuxDecodeHyp_of_splitPlan column privateRates margin)
      (stage1_grp_budgets_auto rh grh column privateRates margin k hAuxLe),
    st1_wide_lit_bundle rh grh room column privateRates margin k colEq
      (stage1_wide_budgets_auto rh grh room column privateRates margin k colEq)] with
    N hMainEv hGrpEv hWideEv
  intro u v hu hv huv odd pos s hSc x hA afterA setupOut wFirst wGrouped wPrelude wFeed st1
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
    hSc, x, hA, afterA, setupOut⟩
  let qSplit := splitQuery column privateRates margin (u * v) pos
  let pStock := stockAuxPlan column margin (u * v) pos
  let start := source privateRates k pos
  let outPrivA := privateOut column privateRates margin k pos (classEquiv.symm x.1) hA
  let outsGrpCanon := (setupOut.groupedPool.gs.flatMap
    (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
  let grpRowsLit := outsGrpCanon.map literalOutcomeTree
  obtain ⟨outSetupLit, cMainLit, wMainLit, hAfterSplitMain, hMainSetupExec,
      hSetupSav, hSetupX, hSetupJ, hSetupF, hSetupFlag, _⟩ := hMainEv pt
  obtain ⟨outAuxLit, _, cGrpLit, wGrpLit, hAfterSplitGrp, hGrpSetupExec,
      hGrpSav, _, hGrpX0, hGrpJ0, hGrpF0, hGrpPort, _, hGrpArchLit⟩ := hGrpEv pt
  obtain ⟨outWideLit, _, cWideLit, wWideLit, hAfterSplitWide, hWideSetupExec,
      _, _, _, _, _, _⟩ := hWideEv pt
  dsimp only [pt] at hAfterSplitMain hMainSetupExec hSetupSav hSetupX hSetupJ hSetupF hSetupFlag
  dsimp only [pt] at hAfterSplitGrp hGrpSetupExec hGrpSav hGrpX0 hGrpJ0 hGrpF0 hGrpPort hGrpArchLit
  dsimp only [pt] at hAfterSplitWide hWideSetupExec
  let outFirstLit := overlay setupLink (PrivateThenSetupCm.bank outPrivA (fun _ => [])) outSetupLit
  have hFirstLitExec : firstRest.Exec (overlay privateLink (firstStart start) outPrivA)
      outFirstLit cMainLit (wMainLit + 2) := by
    have hEqBank := Wave3GConcreteGoldenStage1Cm.afterPriv_eq_bank start outPrivA
    have hReady : PrivateThenSetupCm.ready (peek (overlay privateLink (firstStart start) outPrivA)) = true := by
      rw [hEqBank]
      exact Wave3GConcretePrivateSourceCm.privateOut_bank_ready column privateRates margin k pos (classEquiv.symm x.1) hA
    have hGet := Wave3GConcreteGoldenStage1Cm.setupLink_get_afterPriv
      column privateRates margin padding k hk pos (classEquiv.symm x.1) hA
    have hRun := Wave3GStage1OpeningBridgeCm.private_choose_yes hReady (by rw [hGet]; exact hMainSetupExec)
    simpa only [hEqBank] using hRun
  have hAfterSplitSt1 : afterA = st1.cFirst ++ (st1.cGrouped ++ st1.cPrelude ++ setupOut.wide.afterWideProbe) := by
    have h0 := st1.hAfterSplit; simp only [List.append_assoc] at h0 ⊢; exact h0
  obtain ⟨hOutFirstEq, hCFirstEq⟩ := Wave3GConcreteGoldenStage1Cm.draw_exec_unique (st1.hExecH hA).1 hFirstLitExec
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterSplitSt1)
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterSplitMain)
  have hAfterMainEq : setupOut.main.afterMainProbe =
      st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) := by
    have hBoth : cMainLit ++ setupOut.main.afterMainProbe =
        cMainLit ++ (st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe)) :=
      hAfterSplitMain.symm.trans (hAfterSplitSt1.trans (congrArg₂ (· ++ ·) hCFirstEq (List.append_assoc _ _ _)))
    exact List.append_cancel_left hBoth
  have hSavedFirst : outFirstLit FreshAuxAfterMainCm.saved = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at setupLink _ _ (i := .inr (.inl ())) rfl).trans hSetupSav
  have hFirstX : outFirstLit (FreshAuxAfterMainCm.original .x) = Compact.bin (u * v) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .x))) rfl).trans hSetupX
  have hFirstJ : outFirstLit (FreshAuxAfterMainCm.original .j) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .j))) rfl).trans hSetupJ
  have hFirstF : outFirstLit (FreshAuxAfterMainCm.original .f) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .f))) rfl).trans hSetupF
  have hFirstFlag : outFirstLit (FreshAuxAfterMainCm.original .flag) = [] :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .flag))) rfl).trans hSetupFlag
  have hGrpAdm : GroupedAuxAfterMainCm.admitted (peek (GroupedAuxAfterMainCm.bank outFirstLit)) = true := by
    unfold GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl FreshAuxAfterMainCm.saved)) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hSavedFirst]
    have h2 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hFirstF]
    have h3 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = none := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hFirstFlag]
    change (peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl FreshAuxAfterMainCm.saved))).isSome &&
      (peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .f)))).isSome &&
      !(peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (fun hn =>
        Wave3GConcreteGoldenStage1LiteralCm.tape_nonempty_lit _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (fun hn =>
        Wave3GConcreteGoldenStage1LiteralCm.compact_bin_nonempty_lit
          (ScheduledNativeClockCm.cutoff_pos k (u * v)) (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  let outGroupedLit := overlay aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
  have hGrpLitExec : groupedRest.Exec (overlay front (groupedStart start) outFirstLit)
      outGroupedLit cGrpLit (wGrpLit + 2) := by
    rw [Wave3GConcreteGoldenStage1Cm.afterFirst_eq_bank]
    have hGet := Wave3GConcreteGoldenStage1Cm.splitGrouped_same_start (ProbePlanNumbersCm.saved qSplit) pStock
      (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
      outFirstLit hSavedFirst hFirstX hFirstJ hFirstF
    exact Wave3GStage1OpeningBridgeCm.grouped_choose_yes hGrpAdm (by rw [hGet]; exact hGrpSetupExec)
  have hSt1GrpExec := (st1.hExecH hA).2.1
  rw [hOutFirstEq] at hSt1GrpExec
  obtain ⟨hOutGroupedEq, hCGroupedEq⟩ := Wave3GConcreteGoldenStage1Cm.draw_exec_unique hSt1GrpExec hGrpLitExec
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterMainEq)
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterSplitGrp)
  have hAfterGrpEq : setupOut.groupedProbe.afterGroupedProbe =
      st1.cPrelude ++ setupOut.wide.afterWideProbe := by
    have hBoth : cGrpLit ++ setupOut.groupedProbe.afterGroupedProbe =
        cGrpLit ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) :=
      hAfterSplitGrp.symm.trans (hAfterMainEq.trans (by rw [hCGroupedEq]))
    exact List.append_cancel_left hBoth
  have hSavedGrp : outGroupedLit (.inl (.inl FreshAuxAfterMainCm.saved)) = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit (i := .inl FreshAuxAfterMainCm.auxSaved) rfl).trans hGrpSav
  have hGrpX : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .x))) = Compact.bin (u * v) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit (i := .inl (FreshAuxAfterMainCm.auxPublic .x)) rfl).trans hGrpX0
  have hGrpJ : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .j))) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit (i := .inl (FreshAuxAfterMainCm.auxPublic .j)) rfl).trans hGrpJ0
  have hGrpF' : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit (i := .inl (FreshAuxAfterMainCm.auxPublic .f)) rfl).trans hGrpF0
  have hGrpFlag : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = [] := by
    have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
    change overlay aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (GroupedAuxAfterMainCm.mainPort (FreshAuxAfterMainCm.original .flag)) = []
    rw [CofinalMainSourcePortsCm.grouped_preserved outFirstLit outAuxLit _ hRes, hFirstFlag]
  have hPrelAdm : CofinalGroupedAndWideCm.admitted (peek (CofinalGroupedAndWideCm.bank outGroupedLit)) = true := by
    unfold CofinalGroupedAndWideCm.admitted GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl FreshAuxAfterMainCm.saved))) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hSavedGrp]
    have h2 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f)))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpF']
    have h3 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) = none := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpFlag]
    change (peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl FreshAuxAfterMainCm.saved)))).isSome &&
      (peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f))))).isSome &&
      !(peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (fun hn =>
        Wave3GConcreteGoldenStage1LiteralCm.tape_nonempty_lit _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (fun hn =>
        Wave3GConcreteGoldenStage1LiteralCm.compact_bin_nonempty_lit
          (ScheduledNativeClockCm.cutoff_pos k (u * v)) (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  let outPreludeLit := overlay wide (CofinalGroupedAndWideCm.bank outGroupedLit) outWideLit
  have hPrelLitExec : preludeRest.Exec (overlay oldLink (preludeStart start) outGroupedLit)
      outPreludeLit cWideLit (wWideLit + 2) := by
    rw [Wave3GConcreteGoldenStage1Cm.afterGrouped_eq_bank]
    have hGet : wide.get (CofinalGroupedAndWideCm.bank outGroupedLit) =
        CofinalWideSetupCm.initial qSplit
          (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v)) := by
      funext i
      exact (CofinalGroupedAndWideCm.same_start qSplit
        (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
        outGroupedLit hSavedGrp hGrpX hGrpJ hGrpF' i).symm
    exact Wave3GStage1OpeningBridgeCm.prelude_choose_yes hPrelAdm (by rw [hGet]; exact hWideSetupExec)
  have hSt1PrelExec := (st1.hExecH hA).2.2.1
  rw [hOutGroupedEq] at hSt1PrelExec
  obtain ⟨hOutPreludeEq, _⟩ := Wave3GConcreteGoldenStage1Cm.draw_exec_unique hSt1PrelExec hPrelLitExec
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterGrpEq)
    (Wave3GConcreteGoldenStage1LiteralCm.covers_prefix_of_split hAfterSplitWide)
  have hGrpArchBoth :
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => .pair y .nil) =
      FieldArchiveDecodeCm.archive (grpRowsLit.map fun y => .pair y .nil) := by
    have hL := ((st1.hGrpTapePortH hA (GroupedAuxProbeMountCm.basePort (.inr none))).trans st1.hGrpArchiveTape).symm
    have hR : outPreludeLit (.inl (GroupedAuxAfterMainCm.entryPort
        (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort
          (GroupedAuxProbeMountCm.basePort (.inr none)))))) =
        FieldArchiveDecodeCm.archive (grpRowsLit.map fun y => .pair y .nil) := by
      dsimp only [outPreludeLit]
      rw [overlay_off wide _ _ (Wave3GConcreteGoldenStage1LiteralCm.wide_fromSlot_grpAux_none_lit _)]
      exact ((overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
        (i := CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort
          (GroupedAuxProbeMountCm.basePort (.inr none)))) rfl).trans (hGrpPort _)).trans hGrpArchLit
    exact hL.trans ((congrFun hOutPreludeEq _).trans hR)
  exact archive_pair_nil_inj hGrpArchBoth

/-- Upgrade `normalizeStage1Bridge` to ALSO normalize `pStock`, `MMainSeed/MWideSeed/MGrpSeed`,
`outsMain/outsWide/outsGrp`, and `QN = rN = QW = rW = 0`! -/
def normalizeStage1BridgeWithPStock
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
      column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric))
    (hPStockLeftEq : (CofinalAuxInputCm.output st1_0.pStock).left =
      (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left)
    (hGrpHdr0 : st1_0.grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
      tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))))
    (hWideHdr0 : st1_0.wideTape (.inl (.inl (.inr (some false)))) =
      tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nWide (B column) (u * v)) 0 0
        (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))))
    (hRowsMainEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
      st1_0.rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
        setupOut.main.leafMain.coefficients setupOut.main.leafMain.field])
    (hRowsWideEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
      st1_0.rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field])
    (hRowsGrpEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
      st1_0.rowsGrp = ((setupOut.groupedPool.gs.flatMap
        (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map
        literalOutcomeTree) :
    Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed :=
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let st := normalizeStage1Bridge st1_0 headBand0 restBands0 hDesc0 aLit hMountedLit hGeomLit hSameLit
    hQSplitEq hKeyEq hJobs0Eq
  { st with
    pStock := stockAuxPlan column margin (u * v) pos
    hJobs := by
      change column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric) = _
      rw [hDesc0]; rfl
    hExecH := fun h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := st.hExecH h
      exact ⟨h1, h2, h3, h4, h5, h6, h7.trans (congrArg tape hPStockLeftEq), h8, h9, h10⟩
    MMainSeed := MMain (u * v)
    MWideSeed := MWide (B column) (u * v)
    MGrpSeed := MGrp (u * v)
    outsMain := [.row setupOut.main.leafMain]
    outsWide := [.row setupOut.wide.leafWide]
    outsGrp := (setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
    hTypedMain := by
      change List.Forall₂ _ [Outcome.row setupOut.main.leafMain] st1_0.rowsMain
      rw [hRowsMainEq]
      exact List.Forall₂.cons (outcomeR_literalOutcomeTree (u * v) (Outcome.row setupOut.main.leafMain)) List.Forall₂.nil
    hAccMain := rfl
    hTypedWide := by
      change List.Forall₂ _ [Outcome.row setupOut.wide.leafWide] st1_0.rowsWide
      rw [hRowsWideEq]
      exact List.Forall₂.cons (outcomeR_literalOutcomeTree (u * v) (Outcome.row setupOut.wide.leafWide)) List.Forall₂.nil
    hAccWide := rfl
    hTypedGrp := by
      change List.Forall₂ _ _ st1_0.rowsGrp
      rw [hRowsGrpEq]
      exact List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun o _ => outcomeR_literalOutcomeTree (u * v) o)
    hAccGrp := setupOut.groupedPool.hGroupedFields
    QN := 0
    rN := 0
    hGrpHdr := hGrpHdr0
    QW := 0
    rW := 0
    hWideHdr := hWideHdr0 }

/-! ### Section 1c. General-Rate `concreteBandWorkParams_rate_gen` (with `b_src = 3/4, b_blk = 17/10`) -/

theorem concreteBandWorkParams_rate_gen {X : ℕ → Type} {a b b_src b_blk η : ℝ}
    (column : Parameters)
    (bandJob : ∀ N, X N → Job)
    (mCap rowsLenCap UCap hdrWCap bookWCap ordRowWCap ordMCap
      tasksCap prepWorkCap wTargetCap surveyOneFeeCap frameWCap : Cost X)
    (hb : 0 ≤ b) (_hbSrc : 0 ≤ b_src) (_hbBlk : 0 ≤ b_blk) (hη : 0 ≤ η)
    (hba : b ≤ a) (_h2b : 2 * b ≤ a) (hb4η : b + 4 * η ≤ a)
    (hbSrcη : b + η + b_src ≤ a) (hbBlkη : η + b_blk ≤ a)
    (hAuxGrp : Rate 0 (fun N (_ : X N) => auxGroups N))
    (hAuxCnt : Rate η (fun N (_ : X N) => auxCount column N))
    (hSrcCap : Rate b_src (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .source))
    (hBlkCap : Rate b_blk (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .evenBulk))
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
    have hCapOd : Rate b_blk (fun N (_ : X N) => NarrowGroupedStripTranscriptCm.scheduledCap N .oddBulk) := hBlkCap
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
    (((hTasks.mul hFields).mul hSrcCap).widen (by linarith))
    hRawSrc
    ((hTasks.mul (hAuxGrp.left hSrcCap)).widen (by linarith))
    ((hTasks.right hAuxGrp).widen hba)
    ((hTasks.mul hFields).widen (by linarith))
    ((hTasks.mul (hMCap.add ((c 1).widen hη))).widen (by linarith))
    ((hTasks.mul hRowsLen).widen (by linarith))
    ((hTasks.mul (hMCap.add ((c 1).widen hη))).widen (by linarith))
    ((hTasks.mul hSrcWalk).widen hb4η)
    hRawEv
    ((hAuxGrp.left hBlkCap).widen (by linarith))
    (hAuxGrp.widen ha)
    ((hFields.mul hBlkCap).widen (by linarith))
    (hFields.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    (hBlkWalk.widen h4η)
    hRawOd
    ((hAuxGrp.left hBlkCap).widen (by linarith))
    (hAuxGrp.widen ha)
    ((hFields.mul hBlkCap).widen (by linarith))
    (hFields.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    (hBlkWalk.widen h4η)
    (hRowsLen.widen hηa)
    ((hMCap.add ((c 1).widen hη)).widen hηa)
    hBookW hCommit

open private input_fast from BandArchiveIdealParityCm
open private rowFee from BandLowerDependenciesCm
open private mkBulkJobs slotMulti slotItems
  from Wave3GConcreteGoldenNarrowPlanBridgeCm

/-! ### Section 1d. Narrow Item Probe/Frame/Fee Bounds & Framed Stage-3 Execution -/

private def vecLen : T → ℕ
  | .pair _ (.pair _ xs) => vecLen xs + 1
  | _ => 0

private theorem vecLen_vec {k : ℕ} (f : Fin k → T) :
    vecLen (BitTape.Probe.Cache.vec f) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : BitTape.Probe.Cache.vec f =
        BitTape.Probe.Cache.cons (f 0) (BitTape.Probe.Cache.vec (fun i => f i.succ)) := by
      unfold BitTape.Probe.Cache.vec
      rw [List.ofFn_succ]
      rfl
    rw [h]
    change vecLen (BitTape.Probe.Cache.vec (fun i => f i.succ)) + 1 = k + 1
    rw [ih]

private theorem find_vec {k : ℕ} (f : Fin k → T) :
    ∀ (j : ℕ) (hj : j < k),
      CompactProbeSlotGuardCm.find j (BitTape.Probe.Cache.vec f) = some (f ⟨j, hj⟩) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have h : BitTape.Probe.Cache.vec f =
        BitTape.Probe.Cache.cons (f 0) (BitTape.Probe.Cache.vec (fun i => f i.succ)) := by
      unfold BitTape.Probe.Cache.vec
      rw [List.ofFn_succ]
      rfl
    rw [h]
    cases j with
    | zero => rfl
    | succ j =>
      change CompactProbeSlotGuardCm.find j (BitTape.Probe.Cache.vec (fun i => f i.succ)) = _
      exact ih (fun i => f i.succ) j (Nat.lt_of_succ_lt_succ hj)

private theorem slot_encoded_bank {N m : ℕ} {n : FieldSlot m → ℕ}
    (P : ∀ i, Proposal N (n i)) (book : LateUniformProbeFamily.Tuple P) (i : FieldSlot m) :
    CompactProbeSlotGuardCm.slot (slotID i) (Wave3GCompactProbeMount.encoded P (some book)) =
      some (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (book i j)) := by
  cases i with
  | none => rfl
  | some idx =>
    change CompactProbeSlotGuardCm.find idx.val
      (BitTape.Probe.Cache.vec fun q : Fin m =>
        BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (book (some q) j)) = _
    exact find_vec _ idx.val idx.isLt

theorem item_probe_bounds_of_savedBook {N nG m : ℕ}
    (PGrp : FieldSlot m → Proposal N nG)
    (bookGrp : LateUniformProbeFamily.Tuple PGrp)
    (it : NarrowOddCertificateSurveyCm.Item)
    (hFldLo : 2 ≤ it.job.archive.field)
    (hFldHi : it.job.archive.field ≤ m + 2)
    (hBook : CorrectedArchiveBookMountCm.savedBook it.job =
      NarrowOddHistoryCallbackCm.shiftedBook (Wave3GCompactProbeMount.encoded PGrp (some bookGrp))) :
    it.job.slots = m + 2 ∧
    ∃ slotGrp : FieldSlot m,
      it.job.count = NativeProbeIdealField.count (PGrp slotGrp) ∧
      ∀ j : Fin it.job.count,
        ∃ j' : Fin (NativeProbeIdealField.count (PGrp slotGrp)),
          BandArchiveCharacterParityCm.prime it.job j = (bookGrp slotGrp j').val.p := by
  have hSlots : it.job.slots = m + 2 := by
    have hVecEq :
        BitTape.Probe.Cache.vec (fun i : Fin it.job.slots =>
          BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (it.job.probes (some i) j)) =
        BitTape.Probe.Cache.cons
          (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (bookGrp none j))
          (BitTape.Probe.Cache.cons
            (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (bookGrp none j))
            (BitTape.Probe.Cache.vec fun i : Fin m =>
              BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (bookGrp (some i) j))) := by
      have h1 := congrArg (fun t : T => t.left.left.right.right) hBook
      exact h1
    have hL := congrArg vecLen hVecEq
    rw [vecLen_vec] at hL
    change it.job.slots = vecLen (BitTape.Probe.Cache.vec fun i : Fin m => _) + 1 + 1 at hL
    rw [vecLen_vec] at hL
    exact hL
  let idx0 := it.job.archive.field - 2
  let slotGrp : FieldSlot m :=
    if h0 : idx0 = 0 then none else some ⟨idx0 - 1, by dsimp only [idx0]; omega⟩
  have hSlotId : slotID slotGrp = idx0 := by
    dsimp only [slotGrp]
    split_ifs with h0
    · simp [slotID, h0]
    · simp [slotID]; omega
  have hFldEq : it.job.archive.field = idx0 + 2 := by dsimp only [idx0]; omega
  have hSlotEq : CompactProbeSlotGuardCm.slot it.job.archive.field
      (CorrectedArchiveBookMountCm.savedBook it.job) =
      CompactProbeSlotGuardCm.slot idx0 (Wave3GCompactProbeMount.encoded PGrp (some bookGrp)) := by
    rw [hBook, hFldEq]
    exact NarrowOddHistoryCallbackCm.shiftedBook_slot_add_two
      (fun i => BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (bookGrp i j)) idx0
  rw [it.job.sameField] at hSlotEq
  unfold CorrectedArchiveBookMountCm.savedBook at hSlotEq
  rw [slot_encoded_bank, ← hSlotId, slot_encoded_bank] at hSlotEq
  have hVec : BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (it.job.probes it.job.field j)) =
      BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (bookGrp slotGrp j)) :=
    Option.some.inj hSlotEq
  have hCnt : it.job.count = NativeProbeIdealField.count (PGrp slotGrp) := by
    have hL := congrArg vecLen hVec
    rwa [vecLen_vec, vecLen_vec] at hL
  refine ⟨hSlots, slotGrp, hCnt, fun j => ?_⟩
  let j' : Fin (NativeProbeIdealField.count (PGrp slotGrp)) := ⟨j.val, hCnt ▸ j.isLt⟩
  refine ⟨j', ?_⟩
  have hF := congrArg (CompactProbeSlotGuardCm.find j.val) hVec
  have hF1 := find_vec (fun k => BitTape.Probe.Cache.item (it.job.probes it.job.field k)) j.val j.isLt
  have hF2 := find_vec (fun k => BitTape.Probe.Cache.item (bookGrp slotGrp k)) j.val j'.isLt
  have hItem := Option.some.inj (hF1.symm.trans (hF.trans hF2))
  have hNum := (T.pair.inj hItem).1
  exact BitYLocal.num_inj hNum

theorem nat_pair_size_le (a b : ℕ) : (Nat.pair a b).size ≤ 2 * max a.size b.size + 2 := by
  let m := max a.size b.size
  have ha : a < 2 ^ m := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ m := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hLt : Nat.pair a b < 2 ^ (2 * m + 2) := by
    have hPow : 2 ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by
      rw [pow_add, two_mul, pow_add]; ring
    rw [hPow]
    unfold Nat.pair
    split_ifs with h
    · nlinarith
    · nlinarith
  exact Nat.size_le.mpr hLt

private theorem factor_prime_size_le_factorsTree (fs : SmallPart.Factors) {p e : ℕ}
    (hMem : (p, e) ∈ fs) : p.size ≤ width (BitYPrivate.factorsTree fs) := by
  induction fs with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hMem with rfl | htl
    · have h1 : width (num p) ≤ width (BitYPrivate.factorsTree ((p, e) :: tl)) := by
        unfold BitYPrivate.factorsTree BitYPrivate.factorTree
        simp only [TreeIO.pair_width]; omega
      exact (Wave3GConcreteGoldenMasterCloseFinalMid2Cm.size_le_width_num_local p).trans h1
    · have h2 : width (BitYPrivate.factorsTree tl) ≤ width (BitYPrivate.factorsTree (hd :: tl)) := by
        cases tl with
        | nil => cases htl
        | cons hd2 tl2 =>
          change width ((BitYPrivate.factorTree hd2).pair (BitYPrivate.factorsTree tl2)) ≤
            width ((BitYPrivate.factorTree hd).pair ((BitYPrivate.factorTree hd2).pair (BitYPrivate.factorsTree tl2)))
          simp only [TreeIO.pair_width]; omega
      exact (ih htl).trans h2

private theorem residue_pointSlope_size_le (p : ℕ) (pt : ℕ × ℕ) :
    (RetainedColumnCodes.residue p (FifthSourceIncidence.pointSlope p pt)).size ≤
      max p.size (pt.1.size + 2) := by
  cases p with
  | zero =>
    have hVal : FifthSourceIncidence.pointSlope 0 pt = (pt.1 : ℤ) * Int.sign (pt.2 : ℤ) := by
      unfold FifthSourceIncidence.pointSlope
      change (pt.1 : ZMod 0) * ZMod.inv 0 (pt.2 : ZMod 0) = _
      simp [ZMod.inv]; rfl
    rw [hVal]
    have hRes : RetainedColumnCodes.residue 0 ((pt.1 : ℤ) * Int.sign (pt.2 : ℤ)) ≤ 2 * pt.1 := by
      cases h2 : pt.2 with
      | zero =>
        change Encodable.encode ((pt.1 : ℤ) * Int.sign (0 : ℤ)) ≤ 2 * pt.1
        simp only [Int.sign_zero, mul_zero]
        exact Nat.zero_le _
      | succ k =>
        change Encodable.encode ((pt.1 : ℤ) * Int.sign ((k + 1 : ℕ) : ℤ)) ≤ 2 * pt.1
        have hSign : Int.sign ((k + 1 : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by omega)
        rw [hSign, mul_one]
        change Equiv.intEquivNat (Int.ofNat pt.1) ≤ 2 * pt.1
        have hEq : Equiv.intEquivNat (Int.ofNat pt.1) = 2 * pt.1 := by
          change Nat.bit false pt.1 = 2 * pt.1
          simp [Nat.bit]
        exact hEq.le
    have hLt : RetainedColumnCodes.residue 0 ((pt.1 : ℤ) * Int.sign (pt.2 : ℤ)) < 2 ^ (pt.1.size + 2) := by
      have hPt := Nat.lt_size_self pt.1
      rw [pow_add]; omega
    exact (Nat.size_le.mpr hLt).trans (le_max_right _ _)
  | succ k =>
    unfold RetainedColumnCodes.residue
    exact (Nat.size_le_size (ZMod.val_lt _).le).trans (le_max_left _ _)

@[expose] def narrowArchWCap (N L : ℕ) : ℕ :=
  Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap
    (Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N L)
    (NarrowHistoryWidthMountCm.width N)

@[expose] def narrowProbeCntCap (N : ℕ) : ℕ := N.size ^ 8

@[expose] def narrowProbePrimeSzCap (N : ℕ) : ℕ := (20 * N.size ^ 6) ^ 8 + 1

@[expose] def narrowCodeSzCap (N L m : ℕ) : ℕ :=
  8 * narrowArchWCap N L + 4 * (m + 2).size + 4 * (narrowProbeCntCap N).size + 60

@[expose] def narrowFrameWCap (N L m : ℕ) : ℕ :=
  narrowArchWCap N L +
    (narrowArchWCap N L + 1 + narrowProbeCntCap N) * (4 * narrowCodeSzCap N L m + 10) + 20

def narrowSurveyOneFeeCap (N L m : ℕ) : ℕ :=
  let archW := narrowArchWCap N L
  let probeCntCap := narrowProbeCntCap N
  let probePrimeSzCap := narrowProbePrimeSzCap N
  let codeSzCap := narrowCodeSzCap N L m
  let frameWCap := narrowFrameWCap N L m
  ((m + 2) + 2) * (15 * ((m + 2) + 2).size + 80) + 15 * ((m + 2) + 2).size +
    BitYProbeCount.access (m + 2) + 15 * archW +
    probeCntCap * (15 * probeCntCap.size + 24) +
    (3 * archW + probeCntCap + probeCntCap * probePrimeSzCap + 3) ^
      BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected +
    (7 * archW + 4) ^ BitYSeed.exp input_fast +
    (archW + 1 + probeCntCap) * (15 * codeSzCap + 35) +
    88 * frameWCap + 400

theorem narrowArchWCap_rate0 {X : ℕ → Type} {L : Cost X} (hL : Rate 0 L) :
    Rate 0 (fun N x => narrowArchWCap N (L N x)) := by
  unfold narrowArchWCap
  exact Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap_rate
    (Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom_rate hL)
    ((Rate.c 32).left (Rate.bits.add (Rate.c 1)))

theorem narrowCodeSzCap_rate0 {X : ℕ → Type} {η : ℝ} {L m : Cost X}
    (hL : Rate 0 L) (hm : Rate η m) :
    Rate 0 (fun N x => narrowCodeSzCap N (L N x) (m N x)) := by
  let c := Rate.c (X := X)
  have hArch := narrowArchWCap_rate0 hL
  have hM2Sz : Rate 0 (fun N x => (m N x + 2).size) := (hm.add ((c 2).widen hm.sign)).size
  have hCnt : Rate 0 (fun N (_ : X N) => narrowProbeCntCap N) := Rate.bits.pow 8
  exact ((((c 8).left hArch).add ((c 4).left hM2Sz)).add ((c 4).left hCnt.size)).add (c 60)

theorem narrowFrameWCap_rate0 {X : ℕ → Type} {η : ℝ} {L m : Cost X}
    (hL : Rate 0 L) (hm : Rate η m) :
    Rate 0 (fun N x => narrowFrameWCap N (L N x) (m N x)) := by
  let c := Rate.c (X := X)
  have hArch := narrowArchWCap_rate0 hL
  have hCnt : Rate 0 (fun N (_ : X N) => narrowProbeCntCap N) := Rate.bits.pow 8
  have hCode := narrowCodeSzCap_rate0 hL hm
  exact (hArch.add (((hArch.add (c 1)).add hCnt).left (((c 4).left hCode).add (c 10)))).add (c 20)

theorem narrowSurveyOneFeeCap_rate {X : ℕ → Type} {η : ℝ} (hη : 0 ≤ η)
    {L m : Cost X} (hL : Rate 0 L) (hm : Rate η m) :
    Rate η (fun N x => narrowSurveyOneFeeCap N (L N x) (m N x)) := by
  let c := Rate.c (X := X)
  have hArch := narrowArchWCap_rate0 hL
  have hCnt : Rate 0 (fun N (_ : X N) => narrowProbeCntCap N) := Rate.bits.pow 8
  have hPSz : Rate 0 (fun N (_ : X N) => narrowProbePrimeSzCap N) :=
    (((c 20).left (Rate.bits.pow 6)).pow 8).add (c 1)
  have hCode := narrowCodeSzCap_rate0 hL hm
  have hFrm := narrowFrameWCap_rate0 hL hm
  have hM2 : Rate η (fun N x => m N x + 2) := hm.add ((c 2).widen hη)
  have hM4 : Rate η (fun N x => (m N x + 2) + 2) := hM2.add ((c 2).widen hη)
  have hAcc : Rate η (fun N x => BitYProbeCount.access (m N x + 2)) :=
    bitYProbeCount_access_rate hM2
  have hPart1 : Rate η (fun N x =>
      ((m N x + 2) + 2) * (15 * ((m N x + 2) + 2).size + 80) + 15 * ((m N x + 2) + 2).size +
        BitYProbeCount.access (m N x + 2)) :=
    ((hM4.right (((c 15).left hM4.size).add (c 80))).add (((c 15).left hM4.size).widen hη)).add hAcc
  have hPart2 : Rate 0 (fun N x =>
      15 * narrowArchWCap N (L N x) +
        narrowProbeCntCap N * (15 * (narrowProbeCntCap N).size + 24) +
        (3 * narrowArchWCap N (L N x) + narrowProbeCntCap N +
          narrowProbeCntCap N * narrowProbePrimeSzCap N + 3) ^
          BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected +
        (7 * narrowArchWCap N (L N x) + 4) ^ BitYSeed.exp input_fast +
        (narrowArchWCap N (L N x) + 1 + narrowProbeCntCap N) * (15 * narrowCodeSzCap N (L N x) (m N x) + 35) +
        88 * narrowFrameWCap N (L N x) (m N x) + 400) := by
    have hA1 : Rate 0 (fun N x => 15 * narrowArchWCap N (L N x)) := (c 15).left hArch
    have hA2 : Rate 0 (fun N (_ : X N) => narrowProbeCntCap N * (15 * (narrowProbeCntCap N).size + 24)) :=
      hCnt.left (((c 15).left hCnt.size).add (c 24))
    have hA3 : Rate 0 (fun N x =>
        (3 * narrowArchWCap N (L N x) + narrowProbeCntCap N +
          narrowProbeCntCap N * narrowProbePrimeSzCap N + 3) ^
          BitYSeed.exp BandArchiveCharacterParityCm.prepareSelected) :=
      (((((c 3).left hArch).add hCnt).add (hCnt.left hPSz)).add (c 3)).pow _
    have hA4 : Rate 0 (fun N x =>
        (7 * narrowArchWCap N (L N x) + 4) ^ BitYSeed.exp input_fast) :=
      (((c 7).left hArch).add (c 4)).pow _
    have hA5 : Rate 0 (fun N x =>
        (narrowArchWCap N (L N x) + 1 + narrowProbeCntCap N) * (15 * narrowCodeSzCap N (L N x) (m N x) + 35)) :=
      ((hArch.add (c 1)).add hCnt).left (((c 15).left hCode).add (c 35))
    have hA6 : Rate 0 (fun N x => 88 * narrowFrameWCap N (L N x) (m N x)) := (c 88).left hFrm
    exact (((((hA1.add hA2).add hA3).add hA4).add hA5).add hA6).add (c 400)
  exact (hPart1.add (hPart2.widen hη)).mono (Eventually.of_forall fun N x => by
    unfold narrowSurveyOneFeeCap; dsimp only; omega)

theorem item_frameW_and_oneFee_le (N L m : ℕ) (it : NarrowOddCertificateSurveyCm.Item)
    (hSlots : it.job.slots ≤ m + 2)
    (hField : it.job.archive.field ≤ m + 2)
    (hArchW : width it.job.archive.tree ≤ narrowArchWCap N L)
    (hCnt : it.job.count ≤ narrowProbeCntCap N)
    (hPrimes : ∀ j : Fin it.job.count, (BandArchiveCharacterParityCm.prime it.job j).size ≤ narrowProbePrimeSzCap N) :
    width (CorrectedArchiveFrameCm.frame it.job) ≤ narrowFrameWCap N L m ∧
    NarrowOddCertificateSurveyCm.oneFee it ≤ narrowSurveyOneFeeCap N L m := by
  let archW := narrowArchWCap N L
  let cntCap := narrowProbeCntCap N
  let codeCap := narrowCodeSzCap N L m
  have hOrigCode : ∀ e ∈ CorrectedArchiveFrameCm.original it.job, e.1.code.size + 1 ≤ codeCap := by
    intro e he
    have hComp := Wave3GConcreteGoldenSingleBandWorkBaseCm.archive_components_le it.job.archive
    have hFldSz : it.job.archive.field.size ≤ (m + 2).size := Nat.size_le_size hField
    unfold CorrectedArchiveFrameCm.original BandArchiveIdealParityCm.prepared at he
    rcases List.mem_append.mp he with hId | hCh
    · obtain ⟨pe, hPe, rfl⟩ := List.mem_map.mp hId
      have hpSz : pe.1.size ≤ archW := by
        unfold BandArchiveIdealParityCm.factors at hPe
        split_ifs at hPe
        · rcases List.mem_cons.mp hPe with rfl | htl
          · exact hComp.2.2.2.1.trans hArchW
          · exact (factor_prime_size_le_factorsTree _ htl).trans (hComp.2.2.2.2.2.2.1.trans hArchW)
        · exact (factor_prime_size_le_factorsTree _ hPe).trans (hComp.2.2.2.2.2.2.1.trans hArchW)
      have hResSz : (RetainedColumnCodes.residue pe.1 (FifthSourceIncidence.pointSlope pe.1 it.job.archive.point)).size ≤
          archW + 2 :=
        (residue_pointSlope_size_le pe.1 it.job.archive.point).trans
          (max_le (by omega) (by have := hComp.2.1; omega))
      have hLblSz : (RetainedColumnCodes.label ⟨pe.1, FifthSourceIncidence.pointSlope pe.1 it.job.archive.point⟩).size ≤
          2 * archW + 6 := by
        unfold RetainedColumnCodes.label; dsimp only
        have h1 := nat_pair_size_le pe.1
          (RetainedColumnCodes.residue pe.1 (FifthSourceIncidence.pointSlope pe.1 it.job.archive.point))
        have hM : max pe.1.size
            (RetainedColumnCodes.residue pe.1 (FifthSourceIncidence.pointSlope pe.1 it.job.archive.point)).size ≤
            archW + 2 := max_le (by omega) hResSz
        omega
      let lbl := RetainedColumnCodes.label ⟨pe.1, FifthSourceIncidence.pointSlope pe.1 it.job.archive.point⟩
      change (Nat.pair 1 (Nat.pair it.job.archive.field lbl)).size + 1 ≤ codeCap
      have h1 := nat_pair_size_le 1 (Nat.pair it.job.archive.field lbl)
      have h2 := nat_pair_size_le it.job.archive.field lbl
      have h1Sz : (1 : ℕ).size = 1 := by decide
      rw [h1Sz] at h1
      have h2' : (Nat.pair it.job.archive.field lbl).size ≤ 2 * ((m + 2).size + (2 * archW + 6)) + 2 := by
        have hM : max it.job.archive.field.size lbl.size ≤ (m + 2).size + (2 * archW + 6) :=
          max_le (by omega) (hLblSz.trans (by omega))
        omega
      have hM1 : max 1 (Nat.pair it.job.archive.field lbl).size ≤
          1 + (2 * ((m + 2).size + (2 * archW + 6)) + 2) := max_le (by omega) (by omega)
      dsimp only [codeCap, narrowCodeSzCap, archW] at h1 h2' hM1 ⊢
      omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hCh
      have hjSz : j.val.size ≤ cntCap.size := Nat.size_le_size (j.isLt.le.trans hCnt)
      change (Nat.pair 2 (Nat.pair it.job.archive.field j.val)).size + 1 ≤ codeCap
      have h1 := nat_pair_size_le 2 (Nat.pair it.job.archive.field j.val)
      have h2 := nat_pair_size_le it.job.archive.field j.val
      have h2Sz : (2 : ℕ).size = 2 := by decide
      rw [h2Sz] at h1
      dsimp only [codeCap, narrowCodeSzCap, archW, cntCap] at *
      have h2' : (Nat.pair it.job.archive.field j.val).size ≤ 2 * ((m + 2).size + (narrowProbeCntCap N).size) + 2 := by
        have hM : max it.job.archive.field.size j.val.size ≤ (m + 2).size + (narrowProbeCntCap N).size :=
          max_le (by omega) (by omega)
        omega
      have hM1 : max 2 (Nat.pair it.job.archive.field j.val).size ≤
          2 + (2 * ((m + 2).size + (narrowProbeCntCap N).size) + 2) := max_le (by omega) (by omega)
      omega
  have hLiftCode : ∀ e ∈ Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original it.job),
      (Wave3GCRTParityLabels.code e.1).size ≤ codeCap := by
    intro e he
    obtain ⟨old, hOld, hMap⟩ := List.mem_filterMap.mp he
    cases hAlg : Wave3GCRTParityLabels.algebraic old.1 with
    | none => simp [hAlg] at hMap
    | some c =>
      simp only [hAlg, Option.map_some, Option.some.injEq] at hMap
      subst hMap
      rw [Wave3GCRTParityLabels.algebraic_code old.1 c hAlg]
      have hSz1 : (old.1.code + 1).size ≤ old.1.code.size + 1 := by
        have hLt : old.1.code + 1 < 2 ^ (old.1.code.size + 1) := by
          have h0 := Nat.lt_size_self old.1.code
          have hP : 0 < 2 ^ old.1.code.size := Nat.pow_pos (by decide)
          rw [pow_succ]; omega
        exact Nat.size_le.mpr hLt
      exact hSz1.trans (hOrigCode old hOld)
  have hFrmW : width (CorrectedArchiveFrameCm.frame it.job) ≤ narrowFrameWCap N L m :=
    width_correctedArchiveFrame_le it.job archW cntCap codeCap hArchW hCnt hLiftCode
  have hFee : NarrowOddCertificateSurveyCm.oneFee it ≤ narrowSurveyOneFeeCap N L m :=
    survey_oneFee_le_explicit it (m + 2) archW cntCap (narrowProbePrimeSzCap N) codeCap
      (narrowFrameWCap N L m) hSlots (by omega) hArchW hCnt hPrimes
      (fun e he => Nat.le_of_succ_le (hOrigCode e he)) hFrmW
  exact ⟨hFrmW, hFee⟩

private theorem mem_keepList_imp {s : NarrowOddHitSelectCm.Context} {hits : List BandArchiveRationalParityCm.Archive}
    {a : BandArchiveRationalParityCm.Archive} (h : a ∈ NarrowOddHitSelectCm.keepList s hits) :
    a ∈ hits := by
  induction hits generalizing s with
  | nil => simp [NarrowOddHitSelectCm.keepList] at h
  | cons hd tl ih =>
    unfold NarrowOddHitSelectCm.keepList at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htl)
    · exact List.mem_cons_of_mem _ (ih h)

/-- Extract `∀ it ∈ bOut.items, width it.job.archive.tree ≤ markedWitnessByteRoomCap P.archiveRoom wNum`
directly from `SingleBandParamsFit` + `hRead` + `hCov` (BEFORE `hOneFee`/`hFrameW` are needed!). -/
theorem bandOut_items_archive_width_le_marked
    {N nGrp m : ℕ} [NeZero N]
    {PProp : FieldSlot m → Proposal N nGrp}
    {book : LateUniformProbeFamily.Tuple PProp}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {bandJob : Job} {main : List (Record N)}
    {past front : List CorrectedPrivateSurveyCm.Public}
    {firstLo firstHi : ℕ}
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (b : Wave3GConcreteGoldenNarrowPlanBridgeCm.ShiftedBandPlanBundle PProp book s bandJob main past front)
    (P : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams)
    (hFit : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstLo firstHi b P)
    (fair : Stream) (bOut : BandReadOut) (coins : List Bool)
    (hRead : (Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader rh cg b.spec).read coins = some (bOut, []))
    (hCov : Draw.Covers fair 0 coins) :
    ∀ it ∈ bOut.items,
      width it.job.archive.tree ≤
        Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
          (NarrowHistoryWidthMountCm.width N) := by
  let acc := AcceptedFieldArchiveCm.accepted b.outsGrp
  let blk := NarrowBandContextWireCm.bulk bandJob.band
  let lo := bandJob.band.lower
  let hi := bandJob.band.upper
  let wNum := NarrowHistoryWidthMountCm.width N
  let A := P.archiveRoom
  have hAsrc : Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N b.Lsrc ≤ A := by
    dsimp only [A]; unfold Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom
    rw [hFit.hN, hFit.hLsrc]; exact le_max_left _ _
  have hAev : Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N b.Lev ≤ A := by
    dsimp only [A]; unfold Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom
    rw [hFit.hN, hFit.hLev]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hAod : Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom N b.Lod ≤ A := by
    dsimp only [A]; unfold Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom
    rw [hFit.hN, hFit.hLod]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨srcLists, mid1, evCells, mid2, odCells, hSrcRead, hEvRead, hOdRead, hAsm⟩ :=
    (Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_read_iff rh cg b.spec coins [] bOut).mp hRead
  obtain ⟨cSrc, _, hCoins1, _, _, _, _, hSrcTreeW, hSrcValid⟩ :=
    Wave3GConcreteGoldenSingleBandWorkStepCm.sourceWindows_block_exec_bounded (lo := lo) (hi := hi)
      rh cg s b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive
      P.srcGroupsCap P.srcJsLenCap P.srcJsRowFeeCap P.srcJsFrameCap P.ordRowW P.ordM P.srcWalkPriceCap P.winW
      hFit.hOrdRowW hFit.hOrdFit hFit.hSrcPerWin hCov hSrcRead
  have hCovMid1 : Draw.Covers (Fair.drop cSrc.length fair) 0 mid1 := by
    rw [hCoins1] at hCov
    exact (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using (Draw.covers_append.mp hCov).2)
  obtain ⟨cEv, _, hMid1Eq, _, _, _, _, hEvTreeW, hEvValid⟩ :=
    Wave3GConcreteGoldenSingleBandWorkStepCm.lapKind_exec_of_read_bounded (lo := lo) (hi := hi)
      rh cg .evenBulk s blk [] [] b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive b.evenPlan b.hEvFieldsLe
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
  let evReqs := (Wave3GConcreteGoldenNarrowPlanBridgeCm.canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (NarrowReadyGroupedPlanCm.parent blk .evenBulk) (NarrowReadyGroupedPlanCm.span blk .evenBulk)
    (b.maxEvFields * NarrowGroupedStripTranscriptCm.scheduledCap N .evenBulk) true evCells).filterMap id
  let odReqs := (Wave3GConcreteGoldenNarrowPlanBridgeCm.canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (NarrowReadyGroupedPlanCm.parent blk .oddBulk) (NarrowReadyGroupedPlanCm.span blk .oddBulk)
    (b.maxOdFields * NarrowGroupedStripTranscriptCm.scheduledCap N .oddBulk) true odCells).filterMap id
  let ev := batch BandShellRequestsCm.input evReqs
  obtain ⟨_, _, _, _, _, _, _, hOdTreeW, hOdValid⟩ :=
    Wave3GConcreteGoldenSingleBandWorkStepCm.lapKind_exec_of_read_bounded (lo := lo) (hi := hi)
      rh cg .oddBulk s blk [] (ev ++ []) b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive b.oddPlan b.hOdFieldsLe
      P.odGroupsCap P.odJsLenCap P.odJsRowFeeCap P.odJsFrameCap P.ordRowW P.ordM P.odWalkPriceCap P.bulkWinW
      hFit.hOdGroups hFit.hOdJsLen hFit.hOdJsRowFee hFit.hOdJsFrame hFit.hOrdRowW hFit.hOrdFit
      hFit.hOdWalkPrice hFit.hBulkWinW hCovMid2 hOdRead
  let req := HistoryOpenedBandCm.requests bandJob main past front
  let ps := BandDemandTargetMountCm.keys req
  let ws := BandTargetWindowFramesCm.windows bandJob.band ps
  let srcReqs := Wave3GConcreteGoldenNarrowPlanBridgeCm.decodeSourceWindowsReqs (N := N) acc m lo hi b.maxSrcFields ws srcLists
  let ordReqs := odReqs ++ evReqs
  have hOrdValid : ∀ r ∈ ordReqs,
      Wave3GConcreteGoldenNarrowPlanBridgeCm.ValidShellReq (N := N) acc m lo hi blk.rational blk.upper 2 bandJob.band.bulkSpan true r ∧
      Wave3GConcreteGoldenNarrowPlanBridgeCm.StripOrigin (N := N) acc blk.height 2 bandJob.band.bulkSpan r.archive := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact hOdValid r h1
    · exact hEvValid r h2
  have hOrdFields : ∀ r ∈ ordReqs, r.archive.field ≤ m + 2 := fun r hr => (hOrdValid r hr).1.fieldHi
  have hOrdUpper : ∀ r ∈ ordReqs, r.upper ≤ hi := fun r hr => (hOrdValid r hr).1.hiEq.le
  let ordReports := mkBulkJobs (w := wNum) ordReqs hOrdFields hOrdUpper b.hKeyFit
  let es := BulkMarkedBatchJoinCm.entries ordReports
  have hSrcTreeBounds : ∀ r ∈ srcReqs, width r.archive.tree ≤ A ∧ r.lower.size ≤ lo.size ∧ r.upper.size ≤ hi.size := by
    intro r hr; obtain ⟨_, _, _, hv, _⟩ := hSrcValid r hr
    exact ⟨(hSrcTreeW r hr).trans hAsrc, hv.loEq ▸ le_rfl, hv.hiEq ▸ le_rfl⟩
  have hOrdTreeBounds : ∀ r ∈ ordReqs, width r.archive.tree ≤ A ∧ r.lower.size ≤ lo.size ∧ r.upper.size ≤ hi.size := by
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact ⟨(hOdTreeW r h1).trans hAod, (hOdValid r h1).1.loEq ▸ le_rfl, (hOdValid r h1).1.hiEq ▸ le_rfl⟩
    · exact ⟨(hEvTreeW r h2).trans hAev, (hEvValid r h2).1.loEq ▸ le_rfl, (hEvValid r h2).1.hiEq ▸ le_rfl⟩
  have hEsWitnessW : ∀ e ∈ es, width e.witness.tree ≤
      Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap A wNum := by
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
    exact Wave3GConcreteGoldenSingleBandWorkBaseCm.marked_archive_width_le q.val.archive a.val hATr hKeyLt
  let hs := Wave3GConcreteGoldenNarrowPlanBridgeCm.canonWitnesses wNum es 0 srcReqs
  obtain ⟨_, _, _, hFromEs⟩ :=
    Wave3GConcreteGoldenSingleBandWorkBaseCm.exists_canon_sourceQueue_trace_bounded wNum es 0 srcReqs hEsWitnessW hSrcTreeBounds
  have hOrdCond : (∀ r ∈ ordReqs, r.archive.field ≤ m + 2) ∧ (∀ r ∈ ordReqs, r.upper ≤ hi) := ⟨hOrdFields, hOrdUpper⟩
  let cs := NarrowOddHistoryEvidenceCm.options srcReqs hs
  let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
  have hBOutEq : bOut = {
      certs := NarrowOddHistoryEvidenceCm.readable slots
      bandReport := slots.map Option.isSome
      multis := slots.flatMap (slotMulti srcReqs hs)
      items := slots.flatMap (slotItems PProp book srcReqs hs) } := by
    rw [← hAsm]; unfold Wave3GConcreteGoldenNarrowPlanBridgeCm.ShiftedBandPlanBundle.spec
      Wave3GConcreteGoldenNarrowPlanBridgeCm.assembleShiftedBandReadOut
    have hOrdCond' := hOrdCond; dsimp only [ordReqs, odReqs, evReqs, blk, acc, lo, hi] at hOrdCond'
    simp only [dite_eq_left hOrdCond']; rfl
  intro it hit
  rw [hBOutEq] at hit
  obtain ⟨o, _, hitO⟩ := List.mem_flatMap.mp hit
  cases o with
  | none => simp [slotItems, slotMulti] at hitO
  | some c =>
    unfold slotItems at hitO
    obtain ⟨mu, hMu, hitMu⟩ := List.mem_flatMap.mp hitO
    unfold slotMulti at hMu
    dsimp only at hMu
    split_ifs at hMu with hcIn
    · simp only [List.mem_singleton] at hMu
      subst hMu
      split_ifs at hitMu with hF
      · unfold Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedBook_ready_of_field_bounds at hitMu
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := List.mem_map.mp hitMu
        change width a.tree ≤ Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap A wNum
        rcases List.mem_cons.mp ha with rfl | hCh
        · exact (hSrcTreeBounds _ (List.getElem_mem _)).1.trans (by
            unfold Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap; omega)
        · have hHitMem := mem_keepList_imp hCh
          obtain ⟨e, he, rfl⟩ := hFromEs _ (List.getElem_mem _) a hHitMem
          exact hEsWitnessW e he
      · cases hitMu
    · cases hMu

private def accumPastFront (past front : List NarrowOddCertificateSurveyCm.Item) :
    List BandReadOut → List NarrowOddCertificateSurveyCm.Item × List NarrowOddCertificateSurveyCm.Item
  | [] => (past, front)
  | bOut :: rest => accumPastFront (past ++ front) bOut.items rest

private theorem accumPastFront_append (past front : List NarrowOddCertificateSurveyCm.Item)
    (outs : List BandReadOut) :
    (accumPastFront past front outs).1 ++ (accumPastFront past front outs).2 =
      past ++ front ++ outs.flatMap BandReadOut.items := by
  induction outs generalizing past front with
  | nil => simp [accumPastFront]
  | cons bOut rest ih =>
    simp only [accumPastFront, List.flatMap_cons]
    rw [ih, List.append_assoc]

private theorem readAdaptiveBandsFrom_inv_end {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop)
    (hStep : ∀ (idx : Fin m) (past front : List NarrowOddCertificateSurveyCm.Item)
      (w : Stream) (bOut : BandReadOut) (coins : List Bool),
      Inv idx.val past front →
      (stepReader idx past front).read coins = some (bOut, []) →
      Draw.Covers w 0 coins →
      missed bOut.bandReport = false →
      Inv (idx.val + 1) (past ++ front) bOut.items) :
    ∀ (j : ℕ) (_hj : j ≤ m) (past front : List NarrowOddCertificateSurveyCm.Item)
      (w : Stream) (mid midEnd : List Bool) (outs : List BandReadOut),
      Inv j past front →
      (Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom stepReader j past front).read mid = some (outs, midEnd) →
      Draw.Covers w 0 mid →
      missed (outs.flatMap BandReadOut.bandReport) = false →
      Inv m (accumPastFront past front outs).1 (accumPastFront past front outs).2 := by
  intro j
  induction h : m - j generalizing j with
  | zero =>
    intro hj past front w mid midEnd outs hInv hRead _ _
    have hEq : j = m := by omega
    subst hEq
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_right (Nat.lt_irrefl _)] at hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, _⟩ := hRead
    exact hInv
  | succ d ih =>
    intro hj past front w mid midEnd outs hInv hRead hCov hNoMiss
    have hLt : j < m := by omega
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_left hLt,
      Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨bOut, mid1, hRead0, hRestBind⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRestBind
    obtain ⟨rest, midEnd', hRestRead, hDone⟩ := hRestBind
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨rfl, _⟩ := hDone
    simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_eq_false_iff] at hNoMiss
    obtain ⟨c0, rfl, _, hExact0⟩ :=
      Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ hRead0
    obtain ⟨hCov0, hCovRest⟩ := Wave3GConcreteGoldenAdaptiveNarrowCm.covers_split_drop hCov
    have hInv1 := hStep ⟨j, hLt⟩ past front w bOut c0 hInv hExact0 hCov0 hNoMiss.1
    exact ih (j + 1) (by omega) (by omega) (past ++ front) bOut.items (Fair.drop c0.length w)
      mid1 midEnd' rest hInv1 hRestRead hCovRest hNoMiss.2

/-- Framed version of `stage3_oddNarrow_exec_narrowBase`: threads `width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameWCap`
and `width it.job.archive.tree ≤ archWCap` through `Inv`, passes `hArchTreeW` into `hBOutBounds`,
and returns the end invariant on `narSum.pastItems ++ narSum.frontItems`! -/
theorem stage3_oddNarrow_exec_narrowBase_framed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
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
    (hContig : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs
      (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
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
    (hAllow : letI : NeZero (u * v) := ⟨pos.ne'⟩; ∀ (idx : Fin column.descending.length)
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
    (itemArchWCap itemFrameWCap : ℕ)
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
        (∀ it ∈ pastItems ++ frontItems,
          it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
          (∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) ∧
          width it.job.archive.tree ≤ itemArchWCap ∧
          width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameWCap) →
        ∃ (P : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams),
          Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstJob.lower firstJob.upper bCanon P ∧
          Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap P ≤ T.workCap ∧
          Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
            (NarrowHistoryWidthMountCm.width (u * v)) ≤ itemArchWCap ∧
          P.frameWCap ≤ itemFrameWCap ∧
          (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows frontItems)).length ≤ T.itemsStreamCap ∧
          (∀ (bOut : BandReadOut),
            Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
              (m := setupOut.groupedPool.aTailGrp.length)
              (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
              (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
              (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
                (column.descending[idx.val]'idx.isLt)) bOut →
            bOut.items.length ≤ bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val * (3 * (u * v).size + 1) →
            (∀ it ∈ bOut.items, width it.job.archive.tree ≤
              Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
                (NarrowHistoryWidthMountCm.width (u * v))) →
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
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v)) mRule) ∧
      ((narSum.pastItems ++ narSum.frontItems).length ≤
          bandItemsCap privateRates mainKeysCap wideWordCap (u * v) column.descending.length ∧
        ∀ it ∈ narSum.pastItems ++ narSum.frontItems,
          it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
          (∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) ∧
          width it.job.archive.tree ≤ itemArchWCap ∧
          width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameWCap) := by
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
        intro os hos; cases os with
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
      rw [hReqEq]; exact h1
    exact hPs.trans (Nat.mul_le_mul_right _ hMainLen)
  have hAllLen : (firstJob :: restJobs).length = column.descending.length := by
    rw [hJobsEq, List.length_map]
  let Inv : ℕ → List NarrowOddCertificateSurveyCm.Item → List NarrowOddCertificateSurveyCm.Item → Prop :=
    fun j pastItems frontItems =>
      (pastItems ++ frontItems).length ≤ bandItemsCap privateRates mainKeysCap wideWordCap (u * v) j ∧
      (∀ it ∈ pastItems ++ frontItems,
        it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
        (∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) ∧
        width it.job.archive.tree ≤ itemArchWCap ∧
        width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameWCap)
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
        exact (hInv.2 it hit).2.1 (p, e) he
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
    obtain ⟨P, hPFit, hPWorkLe, hPArchLe, hPFrmLe, hFrontStreamLe, hBOutBounds, hSzDemLe⟩ :=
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
        exact (hInv.2 it hit).2.1 (p, e) he
      have hSound := stepPrimeCleanHit_implies_band_no_miss setupOut hRoughCut hCleanGs _ hStepMem
        bCanon hAccCanon
        (fun idxW h1 h2 => by obtain ⟨pl, hps, hComp, _⟩ := hSrcCompW idxW h1 h2; exact ⟨pl, hps, hComp⟩)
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
      rw [hPred.1]; exact setupOut.groupedPool.hGroupedFields
    rw [hAccEq] at hEvidPre
    obtain ⟨srcLists, mid1, evCells, mid2, odCells, _, _, _, hAsm⟩ :=
      (Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_read_iff rh cg bPhys.spec coins [] bOut).mp hReadShell
    have hBandHtEq : bandJob.band.height = MGrp (u * v) := by
      have hSp := step_bandJob_specs room column margin (u * v) pos descEq idx
      simp only [List.getElem_map] at hSp; exact hSp.2.2.2.2.2.2.2.2.1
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
    have hNewArchW : ∀ it ∈ bOut.items, width it.job.archive.tree ≤
        Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
          (NarrowHistoryWidthMountCm.width (u * v)) :=
      bandOut_items_archive_width_le_marked rh cg bPhys P hPFitPhys w bOut coins hReadShell hCovStep
    obtain ⟨hNewStreamLe, hKeysPerBandLe, hOneFee, hFrameW⟩ := hBOutBounds bOut hEvidPre hNewLe hNewArchW
    have hInvNext : Inv (idx.val + 1) (pastItems ++ frontItems) bOut.items := by
      refine ⟨?_, ?_⟩
      · rw [List.length_append]
        have hOldLe := hInv.1
        dsimp only [bandItemsCap, bandTasksCap] at hOldLe hNewLe ⊢
        omega
      · intro it hit
        rcases List.mem_append.mp hit with hOld | hNew
        · exact hInv.2 it hOld
        · exact ⟨(hBnd.2.2 it hNew).1, (hBnd.2.2 it hNew).2,
            (hNewArchW it hNew).trans hPArchLe, (hFrameW it hNew).trans hPFrmLe⟩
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
  have hEndInv : (narSum.pastItems ++ narSum.frontItems).length ≤
        bandItemsCap privateRates mainKeysCap wideWordCap (u * v) column.descending.length ∧
      ∀ it ∈ narSum.pastItems ++ narSum.frontItems,
        it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
        (∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) ∧
        width it.job.archive.tree ≤ itemArchWCap ∧
        width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameWCap := by
    have hRead' := hNarRead
    unfold adaptiveNarrowReader Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep at hRead'
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead'
    obtain ⟨outs', midEnd', hBandsRead, hAsmDone⟩ := hRead'
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hAsmDone
    obtain ⟨hNarEq, _⟩ := hAsmDone
    have hNoMiss' : missed (outs'.flatMap BandReadOut.bandReport) = false := by
      have hRep : (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide outs').report =
          outs'.flatMap BandReadOut.bandReport := by
        cases outs' with
        | nil => rfl
        | cons _ _ => rfl
      rw [← hRep, hNarEq]; exact hNoMiss
    have hInvEnd := readAdaptiveBandsFrom_inv_end stepReader Inv
      (fun idx past front w bOut coins hInv hR hC hNM => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hInvNext, _, _, _⟩ :=
          hExecStep.step idx [] past front [] [] [] false w bOut coins hInv hR hC hNM
        exact hInvNext)
      0 (Nat.zero_le _) [] [] fair midN midEnd' outs' hInv0 hBandsRead hCov hNoMiss'
    have hFlatEq : (accumPastFront [] [] outs').1 ++ (accumPastFront [] [] outs').2 =
        narSum.pastItems ++ narSum.frontItems := by
      rw [accumPastFront_append, List.nil_append, List.nil_append, ← hNarEq]
      cases outs' with
      | nil => rfl
      | cons b0 rest =>
        simp only [Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide]
        have hDrop := List.dropLast_append_getLast (l := (b0 :: rest).map BandReadOut.items) (by simp)
        have hFlat := congrArg List.flatten hDrop
        simp only [List.flatten_append, List.flatten_singleton] at hFlat
        have hFM : ∀ (l : List BandReadOut), l.flatMap BandReadOut.items = (l.map BandReadOut.items).flatten := by
          intro l; induction l <;> simp [*]
        rw [hFM]
        exact hFlat.symm
    simpa only [Inv, hFlatEq] using hInvEnd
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
        · obtain ⟨j, hj, hEv⟩ := ih o htl; exact ⟨j, List.mem_cons_of_mem _ hj, hEv⟩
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
    hEvidAll, ⟨hWorkNarLe, hExec, hCovNar, hFin⟩, hRawAll, hEndInv⟩

/-! ### Section 1e. `OddNarrowTotalWorkParams` Builder, Rate, and Eventual Step-Bound Discharge -/

private theorem width_num_le_local (n : ℕ) : width (num n) ≤ 4 * n.size + 1 := by
  have hBits : ∀ bs : List Bool, width (T.bits bs) ≤ 4 * bs.length + 1 := by
    intro bs
    induction bs with
    | nil => change width T.nil ≤ 1; exact le_rfl
    | cons b tl ih =>
      change width (T.pair (.bit b) (T.bits tl)) ≤ 4 * (tl.length + 1) + 1
      rw [TreeIO.pair_width]
      have hb : width (T.bit b) ≤ 3 := by cases b <;> decide
      omega
  have hLen : (BitXHeap.encode n.size n).length = n.size := BitXHeap.encode_length n.size n
  exact (hBits (BitXHeap.encode n.size n)).trans (by rw [hLen])

private theorem width_vec_le {k : ℕ} (f : Fin k → T) (B : ℕ) (hB : ∀ i, width (f i) ≤ B) :
    width (BitTape.Probe.Cache.vec f) ≤ k * (width BitTape.Probe.Cache.dispatch + B + 6) + 1 := by
  induction k with
  | zero =>
    unfold BitTape.Probe.Cache.vec
    simp only [List.ofFn_zero, List.foldr_nil, Nat.zero_mul, Nat.zero_add]
    exact le_rfl
  | succ k ih =>
    have hEq : BitTape.Probe.Cache.vec f =
        BitTape.Probe.Cache.cons (f 0) (BitTape.Probe.Cache.vec fun i => f i.succ) := by
      unfold BitTape.Probe.Cache.vec; rw [List.ofFn_succ]; rfl
    rw [hEq]
    unfold BitTape.Probe.Cache.cons
    simp only [TreeIO.pair_width]
    have h0 := hB 0
    have h1 := ih (fun i => f i.succ) (fun i => hB i.succ)
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem width_encoded_probeBook_le {N m : ℕ} {n : FieldSlot m → ℕ}
    (P : ∀ i, Proposal N (n i)) (book : LateUniformProbeFamily.Tuple P)
    (cntCap pSzCap : ℕ)
    (hCnt : ∀ i, NativeProbeIdealField.count (P i) ≤ cntCap)
    (hPrimes : ∀ i j, (book i j).val.p.size ≤ pSzCap) :
    width (Wave3GCompactProbeMount.encoded P (some book)) ≤
      (m + 1) * (width BitTape.Probe.Cache.dispatch +
        (cntCap * (width BitTape.Probe.Cache.dispatch + (8 * pSzCap + 30) + 6) + 1) + 6) +
        width BitTape.Probe.Cache.choose + 20 := by
  have hResW : ∀ (p : ℕ) (r : ZMod p), p.Prime → width (BitXCode.residue p r) ≤ 4 * p.size + 1 := by
    intro p r hp
    cases p with
    | zero => exact absurd hp Nat.not_prime_zero
    | succ k =>
      change width (num r.val) ≤ 4 * (k + 1).size + 1
      have hSz : r.val.size ≤ (k + 1).size := Nat.size_le_size (ZMod.val_lt r).le
      have hW := width_num_le_local r.val
      omega
  have hItemW : ∀ (i : FieldSlot m) (j : Fin (NativeProbeIdealField.count (P i))),
      width (BitTape.Probe.Cache.item (book i j)) ≤ 8 * pSzCap + 30 := by
    intro i j
    unfold BitTape.Probe.Cache.item
    simp only [TreeIO.pair_width]
    have hp := hPrimes i j
    have h1 := width_num_le_local (book i j).val.p
    have h2 := hResW (book i j).val.p (book i j).val.r (book i j).val.prime
    have hNil : width T.nil = 1 := rfl
    omega
  have hSlotW : ∀ i : FieldSlot m,
      width (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (book i j)) ≤
        cntCap * (width BitTape.Probe.Cache.dispatch + (8 * pSzCap + 30) + 6) + 1 := by
    intro i
    exact (width_vec_le _ (8 * pSzCap + 30) (hItemW i)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hCnt i)) 1)
  unfold Wave3GCompactProbeMount.encoded Wave3GCompactProbeBook.packed BitTape.Probe.Cache.bank
  simp only [TreeIO.pair_width]
  have hNone := hSlotW none
  have hRest := width_vec_le
    (fun i : Fin m => BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (book (some i) j))
    (cntCap * (width BitTape.Probe.Cache.dispatch + (8 * pSzCap + 30) + 6) + 1)
    (fun i => hSlotW (some i))
  have hNil : width T.nil = 1 := rfl
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem listTree_num_width_le (xs : List ℕ) (szCap : ℕ) (hSz : ∀ x ∈ xs, x.size ≤ szCap) :
    width (BitYPrivate.listTree num xs) ≤ xs.length * (4 * szCap + 3) + 1 := by
  induction xs with
  | nil => simp [BitYPrivate.listTree]
  | cons a tl ih =>
    have hCons : width (BitYPrivate.listTree num (a :: tl)) =
        width (num a) + width (BitYPrivate.listTree num tl) + 1 := by
      change width (T.pair (num a) (BitYPrivate.listTree num tl)) = _
      rw [TreeIO.pair_width]
    rw [hCons]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := width_num_le_local a
    have h2 := hSz a List.mem_cons_self
    have h3 := ih (fun x hx => hSz x (List.mem_cons_of_mem _ hx))
    omega

private theorem primes_len_le_factors (lo hi : ℕ) (fs : SmallPart.Factors) :
    (BandLowerDependenciesCm.primes lo hi fs).length ≤ fs.length := by
  induction fs with
  | nil => simp [BandLowerDependenciesCm.primes]
  | cons hd tl ih =>
    unfold BandLowerDependenciesCm.primes
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem wordFee_le_wordTree (lo hi : ℕ) (w : Word) :
    PrivateDescendantTagsCm.wordFee lo hi w ≤
      width (BitTape.Private.Log.wordTree w) * (38 * (lo.size + hi.size) + 260) + 8 := by
  induction w with
  | nil => simp [PrivateDescendantTagsCm.wordFee]
  | cons a tl ih =>
    simp only [PrivateDescendantTagsCm.wordFee, List.foldr_cons] at ih ⊢
    have hPrLen : (BandLowerDependenciesCm.primes lo hi a.rational).length ≤ a.rational.length :=
      primes_len_le_factors lo hi a.rational
    have hRatLen : a.rational.length ≤ width (BitTape.Private.Log.factorsTree a.rational) := by
      have go : ∀ fs : SmallPart.Factors, fs.length ≤ width (BitTape.Private.Log.factorsTree fs) := by
        intro fs; induction fs with
        | nil => simp
        | cons _ t ihf =>
          change t.length + 1 ≤ width (T.pair _ (BitTape.Private.Log.factorsTree t))
          rw [TreeIO.pair_width]; omega
      exact go a.rational
    have hAW : width (BitTape.Private.Log.factorsTree a.rational) + 1 ≤ width (BitTape.Private.Log.atomTree a) := by
      unfold BitTape.Private.Log.atomTree
      simp only [TreeIO.pair_width]
      have hW0 : 1 ≤ width (BitTape.Private.Log.pointTree a.point) := Wave3GConcreteGoldenSingleBandWorkBaseCm.width_pos _
      omega
    have hWT : width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree tl) ≤
        width (BitTape.Private.Log.wordTree (a :: tl)) := by
      change _ ≤ width (T.pair (BitTape.Private.Log.atomTree a) (BitTape.Private.Log.wordTree tl))
      rw [TreeIO.pair_width]; omega
    have hRF : rowFee lo hi = 38 * (lo.size + hi.size) + 170 := rfl
    have hStep : a.rational.length * rowFee lo hi +
        22 * (BandLowerDependenciesCm.primes lo hi a.rational).length + 60 ≤
        width (BitTape.Private.Log.atomTree a) * (38 * (lo.size + hi.size) + 260) := by
      rw [hRF]
      have h1 : a.rational.length * (38 * (lo.size + hi.size) + 170) + 22 * a.rational.length + 60 ≤
          (a.rational.length + 1) * (38 * (lo.size + hi.size) + 260) := by nlinarith
      have h2 : (a.rational.length + 1) * (38 * (lo.size + hi.size) + 260) ≤
          width (BitTape.Private.Log.atomTree a) * (38 * (lo.size + hi.size) + 260) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hMulAdd : width (BitTape.Private.Log.atomTree a) * (38 * (lo.size + hi.size) + 260) +
        width (BitTape.Private.Log.wordTree tl) * (38 * (lo.size + hi.size) + 260) ≤
        width (BitTape.Private.Log.wordTree (a :: tl)) * (38 * (lo.size + hi.size) + 260) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hWT
    omega

private theorem recordFee_le_recordsTree (lo hi : ℕ) (rs : PrivateWordProduct.Records) :
    PrivateDescendantTagsCm.recordFee lo hi rs ≤
      width (BitTape.Private.Log.recordsTree rs) * (38 * (lo.size + hi.size) + 320) + 8 := by
  induction rs with
  | nil => simp [PrivateDescendantTagsCm.recordFee]
  | cons r tl ih =>
    simp only [PrivateDescendantTagsCm.recordFee, List.foldr_cons] at ih ⊢
    have hWF := wordFee_le_wordTree lo hi r.2
    have hWK : (PrivateDescendantTagsCm.wordKeys lo hi r.2).length ≤ width (BitTape.Private.Log.wordTree r.2) := by
      have go : ∀ w : Word, (PrivateDescendantTagsCm.wordKeys lo hi w).length ≤ width (BitTape.Private.Log.wordTree w) := by
        intro w; induction w with
        | nil => simp [PrivateDescendantTagsCm.wordKeys]
        | cons a ws ihw =>
          simp only [PrivateDescendantTagsCm.wordKeys, List.flatMap_cons, List.length_append] at ihw ⊢
          have hP : (BandLowerDependenciesCm.primes lo hi a.rational).length ≤ a.rational.length :=
            primes_len_le_factors lo hi a.rational
          have hR : a.rational.length ≤ width (BitTape.Private.Log.factorsTree a.rational) := by
            induction a.rational with
            | nil => simp
            | cons _ t iht =>
              change t.length + 1 ≤ width (T.pair _ (BitTape.Private.Log.factorsTree t))
              rw [TreeIO.pair_width]; omega
          have hAW : width (BitTape.Private.Log.factorsTree a.rational) ≤ width (BitTape.Private.Log.atomTree a) := by
            unfold BitTape.Private.Log.atomTree; simp only [TreeIO.pair_width]; omega
          have hWT : width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree ws) ≤
              width (BitTape.Private.Log.wordTree (a :: ws)) := by
            change _ ≤ width (T.pair (BitTape.Private.Log.atomTree a) (BitTape.Private.Log.wordTree ws))
            rw [TreeIO.pair_width]; omega
          omega
      exact go r.2
    have hRecW : width (BitTape.Private.Log.wordTree r.2) + 1 ≤ width (BitTape.Private.Log.recordTree r) := by
      change width (BitTape.Private.Log.wordTree r.2) + 1 ≤
        width (T.pair (BitTape.Private.Log.pointTree r.1) (BitTape.Private.Log.wordTree r.2))
      rw [TreeIO.pair_width]
      have h0 : 1 ≤ width (BitTape.Private.Log.pointTree r.1) := Wave3GConcreteGoldenSingleBandWorkBaseCm.width_pos _
      omega
    have hRT : width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree tl) ≤
        width (BitTape.Private.Log.recordsTree (r :: tl)) := by
      change _ ≤ width (T.pair (BitTape.Private.Log.recordTree r) (BitTape.Private.Log.recordsTree tl))
      rw [TreeIO.pair_width]; omega
    have hStep : PrivateDescendantTagsCm.wordFee lo hi r.2 +
        22 * (PrivateDescendantTagsCm.wordKeys lo hi r.2).length + 50 ≤
        width (BitTape.Private.Log.recordTree r) * (38 * (lo.size + hi.size) + 320) := by
      have h1 : (width (BitTape.Private.Log.wordTree r.2) + 1) * (38 * (lo.size + hi.size) + 320) ≤
          width (BitTape.Private.Log.recordTree r) * (38 * (lo.size + hi.size) + 320) :=
        Nat.mul_le_mul_right _ hRecW
      nlinarith
    have hMulAdd : width (BitTape.Private.Log.recordTree r) * (38 * (lo.size + hi.size) + 320) +
        width (BitTape.Private.Log.recordsTree tl) * (38 * (lo.size + hi.size) + 320) ≤
        width (BitTape.Private.Log.recordsTree (r :: tl)) * (38 * (lo.size + hi.size) + 320) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hRT
    omega

theorem mainFee_le_of_mainFrame_width {N : ℕ} (lo hi firstLo firstHi : ℕ) (r : Record N) :
    HistoryDemandSurveyCm.mainFee lo hi r ≤
      width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) * (38 * (lo.size + hi.size) + 320) + 88 := by
  unfold HistoryDemandSurveyCm.mainFee HistoryDemandSurveyCm.mainFrame
    CappedPrivateDescendantDemandCm.frame PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output
  cases hO : r.2 with
  | failed => simp [PrivateDescendantTagsCm.cost]
  | factor _ _ => simp [PrivateDescendantTagsCm.cost]
  | row rs =>
    simp only [PrivateDescendantTagsCm.cost, TreeIO.pair_width]
    have hRF := recordFee_le_recordsTree lo hi rs
    have hFT : width (BitTape.Private.Log.recordsTree rs) ≤
        width (BitTape.Private.FactorScan.tree (.row rs : Outcome N PrivateWordProduct.Records)) := by
      unfold BitTape.Private.FactorScan.tree; simp only [TreeIO.pair_width]; omega
    nlinarith

theorem public_frame_width_le_of_item (it : NarrowOddCertificateSurveyCm.Item) :
    width (CorrectedPublicLowerDemandCm.frame it.row) ≤ width (CorrectedArchiveFrameCm.frame it.job) + 12 := by
  unfold CorrectedPublicLowerDemandCm.frame CorrectedPrivateSurveyCm.input
    NarrowOddCertificateSurveyCm.Item.row CorrectedArchiveFrameCm.frame
  simp only [TreeIO.pair_width]
  have hT : width (T.bit true) ≤ 3 := by decide
  have hF : width (T.bit false) ≤ 3 := by decide
  omega

theorem correctedArchive_stream_len_le (items : List NarrowOddCertificateSurveyCm.Item) (frmCap : ℕ)
    (hFrm : ∀ it ∈ items, width (CorrectedArchiveFrameCm.frame it.job) ≤ frmCap) :
    (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows items)).length ≤
      items.length * (frmCap + 13) := by
  unfold CorrectedArchiveLedgerAppendCm.stream NarrowOddCertificateSurveyCm.rows
  have hEach : ∀ x ∈ (items.map NarrowOddCertificateSurveyCm.Item.row).map
      (Sum.inr : CorrectedPrivateSurveyCm.Public → CorrectedPrivateSurveyCm.Record),
      width (CorrectedPrivateSurveyCm.input x) ≤ frmCap + 12 := by
    intro x hx
    obtain ⟨pub, hPub, rfl⟩ := List.mem_map.mp hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hPub
    exact (public_frame_width_le_of_item it).trans (Nat.add_le_add_right (hFrm it hit) 12)
  have hB := Packing.batch_length CorrectedPrivateSurveyCm.input
    ((items.map NarrowOddCertificateSurveyCm.Item.row).map
      (Sum.inr : CorrectedPrivateSurveyCm.Public → CorrectedPrivateSurveyCm.Record)) hEach
  simpa only [List.length_map] using hB

theorem multi_certificates_len_le_items (bOut : BandReadOut) (archW : ℕ)
    (hItemsEq : bOut.items.map NarrowOddCertificateSurveyCm.Item.raw = bOut.multis.flatMap Multi.archives)
    (hArchW : ∀ it ∈ bOut.items, width it.job.archive.tree ≤ archW) :
    (ReachedNarrowMultiRuleFramesCm.certificates bOut.multis).length ≤
      bOut.items.length * (5 * archW + 12) := by
  have hAllArch : ∀ mRule ∈ bOut.multis, ∀ a ∈ mRule.archives, width a.tree ≤ archW := by
    intro mRule hm a ha
    have haIn : a ∈ bOut.items.map NarrowOddCertificateSurveyCm.Item.raw := by
      rw [hItemsEq]; exact List.mem_flatMap.mpr ⟨mRule, hm, ha⟩
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp haIn
    exact hArchW it hit
  have hFlatLen : (bOut.multis.flatMap Multi.archives).length = bOut.items.length := by
    rw [← hItemsEq, List.length_map]
  rw [← hFlatLen]
  unfold ReachedNarrowMultiRuleFramesCm.certificates PrivateCompletionDictionaryCm.frames
  have go : ∀ ms : List Multi,
      (∀ mRule ∈ ms, ∀ a ∈ mRule.archives, width a.tree ≤ archW) →
      (batch PrivateCompletionDictionaryCm.record (ms.map Multi.certificate)).length ≤
        (ms.flatMap Multi.archives).length * (5 * archW + 12) := by
    intro ms hms
    induction ms with
    | nil => simp [batch]
    | cons mRule tl ih =>
      simp only [List.map_cons, batch, List.flatMap_cons, List.length_append] at ih ⊢
      have hRest := ih (fun r hr => hms r (List.mem_cons_of_mem _ hr))
      have hArchM := hms mRule List.mem_cons_self
      have hSeg : (Packing.segment (PrivateCompletionDictionaryCm.record mRule.certificate)).length ≤
          mRule.archives.length * (5 * archW + 12) := by
        have hSL : (Packing.segment (PrivateCompletionDictionaryCm.record mRule.certificate)).length =
            width (PrivateCompletionDictionaryCm.record mRule.certificate) + 1 := by
          unfold Packing.segment; simp [TreeIO.tape_len]
        rw [hSL]
        unfold PrivateCompletionDictionaryCm.record Multi.certificate
        rw [TreeIO.pair_width]
        have hSrcW := hArchM mRule.source List.mem_cons_self
        have hParSz : mRule.source.parent.size ≤ archW :=
          (Wave3GConcreteGoldenSingleBandWorkBaseCm.archive_components_le mRule.source).2.2.2.1.trans hSrcW
        have hNumW : width (num mRule.source.parent) ≤ 4 * archW + 1 :=
          (width_num_le_local _).trans (by omega)
        have hListW : width (BitYPrivate.listTree BandArchiveRationalParityCm.Archive.tree mRule.archives) ≤
            mRule.archives.length * (archW + 2) + 1 := by
          rw [Wave3GConcreteGoldenMasterCloseFinalMid2Cm.listTree_width_eq_sum]
          have hSum : ∀ xs : List BandArchiveRationalParityCm.Archive,
              (∀ a ∈ xs, width a.tree ≤ archW) →
              (xs.map fun a => TreeIO.width a.tree + 1).sum ≤ xs.length * (archW + 2) := by
            intro xs hxs; induction xs with
            | nil => simp
            | cons a t iha =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have h1 := hxs a List.mem_cons_self
              have h2 := iha (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
              omega
          have := hSum mRule.archives hArchM
          omega
        have hPosLen : 1 ≤ mRule.archives.length := by simp [Multi.archives]
        nlinarith
      rw [Nat.add_mul]
      omega
  exact go bOut.multis hAllArch

private theorem ordFit_of_cap {rows : List T} {accLen Ucap mCap : ℕ}
    (hU : ∀ r ∈ rows, width r ≤ Ucap)
    (hAcc : accLen ≤ mCap + 1) :
    NarrowOrdinalPlanMountCm.fits (max (Ucap + 3) (550 * ((mCap + 1).size + 2) + 300)) accLen rows := by
  refine ⟨fun r hr => ?_, fun j hj => ?_⟩
  · unfold NarrowAcceptedOrdinalCm.raw
    rw [TreeIO.pair_width]
    have h1 := hU r hr
    have hNil : width T.nil = 1 := rfl
    exact (show width r + width T.nil + 1 ≤ Ucap + 3 by omega).trans (le_max_left _ _)
  · have hjSz : j.size ≤ (mCap + 1).size := Nat.size_le_size (hj.trans hAcc)
    have hj1Sz : (j + 1).size ≤ (mCap + 1).size + 1 := by
      have h0 := Nat.lt_size_self j
      have hLt : j + 1 < 2 ^ (j.size + 1) := by
        have hP : 0 < 2 ^ j.size := Nat.pow_pos (by decide)
        rw [pow_succ]; omega
      exact (Nat.size_le.mpr hLt).trans (by omega)
    have hW0 := width_num_le_local j
    have hW1 := width_num_le_local (j + 1)
    have hSeg : (Packing.segment (num j)).length = width (num j) + 1 := by
      unfold Packing.segment; simp [TreeIO.tape_len]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold NarrowAcceptedOrdinalCm.visits NarrowArchiveOrdinalCm.visits
      exact (show 100 * (width (num j) + j.size + 1) + 150 + 32 ≤ 550 * ((mCap + 1).size + 2) + 300 by omega).trans
        (le_max_right _ _)
    · exact (show width (num j) ≤ 550 * ((mCap + 1).size + 2) + 300 by omega).trans (le_max_right _ _)
    · exact (show width (num (j + 1)) ≤ 550 * ((mCap + 1).size + 2) + 300 by omega).trans (le_max_right _ _)
    · rw [hSeg]
      exact (show width (num j) + 1 ≤ 550 * ((mCap + 1).size + 2) + 300 by omega).trans (le_max_right _ _)

private theorem emit_pairs_len_le (reqs : List (List ℕ)) (i : ℕ) :
    (BitTape.Packing.Emit.pairs reqs i).length = (reqs.map List.length).sum := by
  induction reqs generalizing i with
  | nil => simp [BitTape.Packing.Emit.pairs]
  | cons r tl ih =>
    rw [BitTape.Packing.Emit.pairs_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons, ih]

private theorem emit_stream_len_le (w : ℕ) (reqs : List (List ℕ)) (i : ℕ) :
    (BitTape.Packing.Emit.stream w reqs i).length ≤
      (reqs.map List.length).sum * (2 * w + 3) := by
  induction reqs generalizing i with
  | nil =>
    have hNil : BitTape.Packing.Emit.stream w [] i = [] := rfl
    rw [hNil]; simp
  | cons r tl ih =>
    rw [BitTape.Packing.Emit.stream_cons, List.length_append, List.map_cons, List.sum_cons, Nat.add_mul]
    have hRow : (BitTape.Packing.Emit.row w i r).length = r.length * (2 * w + 3) := by
      have hOcc : ∀ c, (BitTape.Packing.Emit.occurrence w i c).length = 2 * w + 3 := by
        intro c
        unfold BitTape.Packing.Emit.occurrence
        have hLow : ∀ k, (BitTape.low k w).length = w := by
          intro k
          have go : ∀ d n, (BitTape.digits k d n).length = n := by
            intro d n; induction n generalizing d with
            | zero => rfl
            | succ n ihn => simp [BitTape.digits, ihn]
          exact go 0 w
        simp only [List.length_append, List.length_cons, List.length_nil, BitTape.bits, List.length_map, hLow]
        omega
      induction r with
      | nil => simp [BitTape.Packing.Emit.row]
      | cons c cs ihc =>
        simp only [BitTape.Packing.Emit.row, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.add_mul, Nat.one_mul, hOcc] at ihc ⊢
        omega
    have h2 := ih (i + 1)
    omega

private theorem foldr_max_le {α : Type} (xs : List α) (f : α → ℕ) (b B : ℕ)
    (hb : b ≤ B) (hf : ∀ x ∈ xs, f x ≤ B) :
    xs.foldr (fun x acc => max acc (f x)) b ≤ B := by
  induction xs with
  | nil => exact hb
  | cons hd tl ih =>
    exact max_le (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))) (hf hd List.mem_cons_self)

private theorem bandDemandCap_le_explicit {N : ℕ}
    (bandJob : Job) (firstLo firstHi : ℕ)
    (mainAll : List (Record N)) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (mainLenCap itemsCap mainFrameW itemFrameW mainKeysMax : ℕ)
    (hMainL : mainAll.length ≤ mainLenCap)
    (hItemsL : (pastItems ++ frontItems).length ≤ itemsCap)
    (hMainW : ∀ r ∈ mainAll, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ mainFrameW)
    (hMainKeys : ∀ r ∈ mainAll, (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r).length ≤ mainKeysMax)
    (hItemFac : ∀ it ∈ pastItems ++ frontItems, it.job.archive.rational.factors.length ≤ 3 * N.size)
    (hItemFrm : ∀ it ∈ pastItems ++ frontItems, width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameW) :
    let rowFeeCap := 38 * (bandJob.lower.size + bandJob.upper.size) + 320
    let keysMax := max mainKeysMax (3 * N.size)
    let MCap := max (width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper))
      (max (mainLenCap + itemsCap).size
        (max (max mainFrameW (itemFrameW + 12))
          (max (keysMax * (4 * bandJob.upper.size + 3) + 1)
            (max (mainFrameW * rowFeeCap + 88) ((3 * N.size) * rowFeeCap + 50)))))
    Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi mainAll
        (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems) ≤ MCap ∧
      (∀ r ∈ mainAll, BitTape.Packing.Survey.wr (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r) ≤ MCap) ∧
      (∀ r ∈ NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems,
        BitTape.Packing.Survey.wr (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper r) ≤ MCap) := by
  intro rowFeeCap keysMax MCap
  have hMainWr : ∀ r ∈ mainAll,
      BitTape.Packing.Survey.wr (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r) ≤
        keysMax * (4 * bandJob.upper.size + 3) + 1 := by
    intro r hr
    unfold BitTape.Packing.Survey.wr
    have hSz : ∀ p ∈ HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r, p.size ≤ bandJob.upper.size := by
      intro p hp
      cases hO : r.2 with
      | failed => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO] at hp
      | factor _ _ => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO] at hp
      | row recs =>
        simp only [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO,
          PrivateDescendantTagsCm.recordKeys, PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hp
        obtain ⟨_, _, a, _, hP⟩ := hp
        exact Nat.size_le_size ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p a.rational).mp hP).2.1
    exact (listTree_num_width_le _ bandJob.upper.size hSz).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((hMainKeys r hr).trans (le_max_left _ _))) 1)
  have hPubWr : ∀ r ∈ NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems,
      BitTape.Packing.Survey.wr (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper r) ≤
        keysMax * (4 * bandJob.upper.size + 3) + 1 := by
    intro r hr
    have hIn : r ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
      simpa only [NarrowOddCertificateSurveyCm.rows, List.map_append] using hr
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hIn
    unfold BitTape.Packing.Survey.wr
    have hSz : ∀ p ∈ CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper it.row,
        p.size ≤ bandJob.upper.size := by
      intro p hp
      unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels at hp
      exact Nat.size_le_size ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hp).2.1
    have hLen : (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper it.row).length ≤ 3 * N.size := by
      unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels
      exact (primes_len_le_factors _ _ _).trans (hItemFac it hit)
    exact (listTree_num_width_le _ bandJob.upper.size hSz).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hLen.trans (le_max_right _ _))) 1)
  have hWrLeM : keysMax * (4 * bandJob.upper.size + 3) + 1 ≤ MCap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨?_, fun r hr => (hMainWr r hr).trans hWrLeM, fun r hr => (hPubWr r hr).trans hWrLeM⟩
  unfold Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap
  have hBase : max (width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper))
      (mainAll.length + (NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems).length).size ≤ MCap := by
    refine max_le (le_max_left _ _) ?_
    have hSum : mainAll.length + (NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems).length ≤ mainLenCap + itemsCap := by
      simp only [List.length_append, NarrowOddCertificateSurveyCm.rows, List.length_map] at hItemsL ⊢
      omega
    exact (Nat.size_le_size hSum).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMainFold : mainAll.foldr (fun r acc =>
      max acc (max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r))
        (max (BitTape.Packing.Survey.wr (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r))
          (HistoryDemandSurveyCm.mainFee bandJob.lower bandJob.upper r))))
      (max (width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper))
        (mainAll.length + (NarrowOddCertificateSurveyCm.rows pastItems ++
          NarrowOddCertificateSurveyCm.rows frontItems).length).size) ≤ MCap := by
    refine foldr_max_le mainAll _ _ MCap hBase fun r hr => ?_
    refine max_le ?_ (max_le ((hMainWr r hr).trans hWrLeM) ?_)
    · exact (hMainW r hr).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (mainFee_le_of_mainFrame_width bandJob.lower bandJob.upper firstLo firstHi r).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (hMainW r hr)) 88).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))))))
  refine foldr_max_le _ _ _ MCap hMainFold fun r hr => ?_
  have hIn : r ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
    simpa only [NarrowOddCertificateSurveyCm.rows, List.map_append] using hr
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hIn
  refine max_le ?_ (max_le ((hPubWr it.row hr).trans hWrLeM) ?_)
  · exact ((public_frame_width_le_of_item it).trans (Nat.add_le_add_right (hItemFrm it hit) 12)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.quote BandLowerDependenciesCm.quote
    have hFac := hItemFac it hit
    have hRF : rowFeeCap = 38 * (bandJob.lower.size + bandJob.upper.size) + 320 := rfl
    have hRowFee : rowFee bandJob.lower bandJob.upper ≤ rowFeeCap := by
      change 38 * (bandJob.lower.size + bandJob.upper.size) + 170 ≤ rowFeeCap; omega
    have hQ : it.job.archive.rational.factors.length *
        rowFee bandJob.lower bandJob.upper + 20 + 20 ≤
        (3 * N.size) * rowFeeCap + 50 := by
      have hM := Nat.mul_le_mul hFac hRowFee; omega
    exact hQ.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))

private theorem bandRequestCap_le_explicit
    (bandJob : Job) (req : List (List ℕ))
    (wTargetCap tasksCap winW : ℕ)
    (hWT : AnchorBandBody.codeWidth req ≤ wTargetCap)
    (hTasks : (BandDemandTargetMountCm.keys req).length ≤ tasksCap)
    (hKeysLe : ∀ p ∈ BandDemandTargetMountCm.keys req, p ≤ bandJob.upper)
    (hWinW : ∀ w ∈ BandTargetWindowFramesCm.windows bandJob.band (BandDemandTargetMountCm.keys req),
      width w.tree ≤ winW) :
    Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req ≤
      max (bandJob.upper.size + tasksCap.size + wTargetCap + 32)
        (max winW (max (4 * (tasksCap + 1).size + 4 * wTargetCap.size + 8) (2 * wTargetCap + 3))) := by
  let B := max (bandJob.upper.size + tasksCap.size + wTargetCap + 32)
    (max winW (max (4 * (tasksCap + 1).size + 4 * wTargetCap.size + 8) (2 * wTargetCap + 3)))
  unfold Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap
  have hJobMem : ∀ (w : ℕ) (i : ℕ) (ts : List CompactSourceTemplateCm.Window)
      (hC : i + ts.length ≤ 2 ^ w) (hK : ∀ t ∈ ts, t.prime < 2 ^ w),
      ∀ j ∈ NarrowBandWindowRequestsCm.jobs w i ts hC hK,
        j.width = w ∧ j.target ∈ ts ∧ i ≤ j.index ∧ j.index < i + ts.length := by
    intro w i ts
    induction ts generalizing i with
    | nil => intro _ _ j hj; cases hj
    | cons t rest ih =>
      intro hC hK j hj
      unfold NarrowBandWindowRequestsCm.jobs at hj
      rcases List.mem_cons.mp hj with rfl | htl
      · exact ⟨rfl, List.mem_cons_self, le_rfl, by simp⟩
      · obtain ⟨hw, ht, hlo, hhi⟩ := ih (i + 1) _ _ j htl
        exact ⟨hw, List.mem_cons_of_mem _ ht, by omega, by simp only [List.length_cons]; omega⟩
  refine foldr_max_le _ _ 0 B (Nat.zero_le _) fun j hj => ?_
  obtain ⟨hJW, hJT, _, hJIdx⟩ := hJobMem _ _ _ _ _ j hj
  have hTsLen : (BandTargetWindowFramesCm.windows bandJob.band (BandDemandTargetMountCm.keys req)).length ≤ tasksCap := by
    simpa only [BandTargetWindowFramesCm.windows, List.length_map] using hTasks
  have hIdxLe : j.index < tasksCap := by omega
  have hIdxSz : j.index.size ≤ tasksCap.size := Nat.size_le_size hIdxLe.le
  have hIdx1Sz : (j.index + 1).size ≤ (tasksCap + 1).size := Nat.size_le_size (by omega)
  have hPVal : j.target.prime ≤ bandJob.upper := by
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hJT
    rw [← hEq]; exact hKeysLe p hp
  have hPSz : j.target.prime.size ≤ bandJob.upper.size := Nat.size_le_size hPVal
  have hWL : j.width ≤ wTargetCap := hJW ▸ hWT
  have hWSz : j.width.size ≤ wTargetCap.size := Nat.size_le_size hWL
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · unfold NarrowBandWindowRequestsCm.room
    exact (show j.target.prime.size + j.index.size + j.width + 32 ≤
      bandJob.upper.size + tasksCap.size + wTargetCap + 32 by omega).trans (le_max_left _ _)
  · exact (hWinW j.target hJT).trans ((le_max_left _ _).trans (le_max_right _ _))
  · unfold NarrowBandWindowRequestsCm.context
    rw [TreeIO.pair_width]
    have h1 := width_num_le_local j.index
    have h2 := width_num_le_local (AnchorBandBody.codeWidth req)
    have h3 : (AnchorBandBody.codeWidth req).size ≤ wTargetCap.size := Nat.size_le_size hWT
    have h4 : j.index.size ≤ (tasksCap + 1).size := Nat.size_le_size (by omega)
    exact (show width (num j.index) + width (num (AnchorBandBody.codeWidth req)) + 1 ≤
      4 * (tasksCap + 1).size + 4 * wTargetCap.size + 8 by omega).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · unfold NarrowBandWindowRequestsCm.context
    rw [TreeIO.pair_width]
    have h1 := width_num_le_local (j.index + 1)
    have h2 := width_num_le_local (AnchorBandBody.codeWidth req)
    have h3 : (AnchorBandBody.codeWidth req).size ≤ wTargetCap.size := Nat.size_le_size hWT
    exact (show width (num (j.index + 1)) + width (num (AnchorBandBody.codeWidth req)) + 1 ≤
      4 * (tasksCap + 1).size + 4 * wTargetCap.size + 8 by omega).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · unfold NarrowBandWindowRequestsCm.output Lookup.requests
      BitTape.Sparse.payloads BitTape.input BitTape.block
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      BitTape.length_stage]
    have hLow : (BitTape.low j.index j.width).length = j.width := by
      have go : ∀ d n, (BitTape.digits j.index d n).length = n := by
        intro d n; induction n generalizing d with
        | zero => rfl
        | succ n ihn => simp [BitTape.digits, ihn]
      exact go 0 j.width
    rw [hLow]
    exact (show j.width + j.width + 3 ≤ 2 * wTargetCap + 3 by omega).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem rate_max {X : ℕ → Type} {a : ℝ} {f g : Cost X}
    (hf : Rate a f) (hg : Rate a g) :
    Rate a (fun N x => max (f N x) (g N x)) :=
  (hf.add hg).mono (Eventually.of_forall fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem rate_finset_sum {X : ℕ → Type} {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    (f : ι → Cost X) (hf : ∀ i ∈ s, Rate a (f i)) :
    Rate a (fun N x => ∑ i ∈ s, f i N x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Rate.c (X := X) 0).widen ha
  | @insert a0 s0 hNotMem ih =>
    have h0 := hf a0 (Finset.mem_insert_self a0 s0)
    have hRest := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h0.add hRest).mono (Eventually.of_forall fun N x => by
      rw [Finset.sum_insert hNotMem])

@[expose] def oddNarrowBandL (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (m Ucap : ℕ) (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let W := (max (bandJob.band.width + bandJob.upper.size)
    (NarrowBandContextWireCm.bulk bandJob.band).width) +
    N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4
  Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) m N.size Ucap W

@[expose] def oddNarrowItemArchWCap (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (m Ucap : ℕ) : ℕ :=
  ∑ idx : Fin column.descending.length, narrowArchWCap N (oddNarrowBandL column margin N pos m Ucap idx)

@[expose] def oddNarrowItemFrameWCap (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (m Ucap : ℕ) : ℕ :=
  ∑ idx : Fin column.descending.length, narrowFrameWCap N (oddNarrowBandL column margin N pos m Ucap idx) m

@[expose] def oddNarrowWTargetCap (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap : ℕ → ℕ) (N : ℕ) (pos : 0 < N)
    (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let mainLenCap := 64 * wideColumns privateRates N + 64 * wideColumns privateRates N * mainKeysCap N
  let itemsCap := bandItemsCap privateRates mainKeysCap wideWordCap N idx.val
  let keysMax := max (max (mainKeysCap N) (wideWordCap N)) (3 * N.size)
  BitTape.Packing.Emit.space (mainLenCap + itemsCap) (keysMax * (4 * bandJob.upper.size + 3) + 1)

@[expose] def oddNarrowPairsCap (privateRates : Parameters)
    (mainKeysCap wideWordCap : ℕ → ℕ) (N : ℕ) (idx : ℕ) : ℕ :=
  let mainLenCap := 64 * wideColumns privateRates N + 64 * wideColumns privateRates N * mainKeysCap N
  let itemsCap := bandItemsCap privateRates mainKeysCap wideWordCap N idx
  mainLenCap * max (mainKeysCap N) (wideWordCap N) + itemsCap * (3 * N.size)

def oddNarrowBandMCap (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (N : ℕ) (pos : 0 < N) (m Ucap : ℕ) (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let mainLenCap := 64 * wideColumns privateRates N + 64 * wideColumns privateRates N * mainKeysCap N
  let itemsCap := bandItemsCap privateRates mainKeysCap wideWordCap N idx.val
  let pubFrameW := oddNarrowItemFrameWCap column margin N pos m Ucap + 12
  let rowFee := 38 * (bandJob.lower.size + bandJob.upper.size) + 320
  let keysMax := max (max (mainKeysCap N) (wideWordCap N)) (3 * N.size)
  max (width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper))
    (max (mainLenCap + itemsCap).size
      (max (max (mainFrameWCap N) pubFrameW)
        (max (keysMax * (4 * bandJob.upper.size + 3) + 1)
          (max (mainFrameWCap N * rowFee + 88) ((3 * N.size) * rowFee + 50)))))

@[expose] def oddNarrowBandWinW (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  max (4 * (bandJob.band.width + bandJob.upper.size) + 60)
    (max (BandTargetWindowFramesCm.suffix bandJob.band).length (4 * bandJob.upper.size + 1))

@[expose] def oddNarrowBandMReqCap (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap : ℕ → ℕ) (N : ℕ) (pos : 0 < N)
    (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let tasksCap := bandTasksCap privateRates mainKeysCap wideWordCap N idx.val
  let wTargetCap := oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N pos idx
  let winW := oddNarrowBandWinW column margin N pos idx
  max (bandJob.upper.size + tasksCap.size + wTargetCap + 32)
    (max winW (max (4 * (tasksCap + 1).size + 4 * wTargetCap.size + 8) (2 * wTargetCap + 3)))

def oddNarrowBandPrepCap (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (N : ℕ) (pos : 0 < N) (m Ucap : ℕ) (idx : Fin column.descending.length) : ℕ :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let mainLenCap := 64 * wideColumns privateRates N + 64 * wideColumns privateRates N * mainKeysCap N
  let itemsCap := bandItemsCap privateRates mainKeysCap wideWordCap N idx.val
  let pubFrameW := oddNarrowItemFrameWCap column margin N pos m Ucap + 12
  let MCap := oddNarrowBandMCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap N pos m Ucap idx
  let wTargetCap := oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N pos idx
  let pairsCap := oddNarrowPairsCap privateRates mainKeysCap wideWordCap N idx.val
  let tasksCap := bandTasksCap privateRates mainKeysCap wideWordCap N idx.val
  let winW := oddNarrowBandWinW column margin N pos idx
  let MReqCap := oddNarrowBandMReqCap column privateRates margin mainKeysCap wideWordCap N pos idx
  let ctxW := width bandJob.context + width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper) +
    MCap + wTargetCap
  bandPrepWorkCap ctxW mainLenCap (mainFrameWCap N) itemsCap itemsCap pubFrameW
    MCap wTargetCap pairsCap tasksCap winW MReqCap

def oddNarrowSingleBandParamsOf (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (N : ℕ) (pos : 0 < N) (m rowsLen Ucap hdrW bookW : ℕ)
    (idx : Fin column.descending.length) :
    Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams :=
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let L := oddNarrowBandL column margin N pos m Ucap idx
  concreteBandWorkParams (N := N) column bandJob m rowsLen Ucap hdrW bookW
    (Ucap + 3) (max (Ucap + 3) (550 * ((m + 1).size + 2) + 300))
    (bandTasksCap privateRates mainKeysCap wideWordCap N idx.val)
    (oddNarrowBandPrepCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap N pos m Ucap idx)
    (oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N pos idx)
    (narrowSurveyOneFeeCap N L m) (narrowFrameWCap N L m)

def oddNarrowTotalParamsOf (column privateRates : Parameters) (margin : ℚ)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (N : ℕ) (pos : 0 < N) (m rowsLen Ucap hdrW bookW : ℕ) :
    Wave3GConcreteGoldenSingleBandWorkCm.OddNarrowTotalWorkParams :=
  let itemArchW := oddNarrowItemArchWCap column margin N pos m Ucap
  let itemFrameW := oddNarrowItemFrameWCap column margin N pos m Ucap
  { bandCount := column.descending.length
    workCap := ∑ idx : Fin column.descending.length,
      Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap
        (oddNarrowSingleBandParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
          N pos m rowsLen Ucap hdrW bookW idx)
    itemsStreamCap := ∑ idx : Fin column.descending.length,
      max (bandItemsCap privateRates mainKeysCap wideWordCap N idx.val)
        (bandTasksCap privateRates mainKeysCap wideWordCap N idx.val * (3 * N.size + 1)) * (itemFrameW + 13)
    jobCtxWCap := ∑ idx : Fin column.descending.length,
      width (ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
        (column.descending[idx.val]'idx.isLt)).context
    jobBandWCap := ∑ idx : Fin column.descending.length,
      width (ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
        (column.descending[idx.val]'idx.isLt)).band.tree.right
    sizeLenCap := ∑ idx : Fin column.descending.length,
      (4 * (oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N pos idx).size + 1)
    demandsLenCap := ∑ idx : Fin column.descending.length,
      oddNarrowPairsCap privateRates mainKeysCap wideWordCap N idx.val *
        (2 * oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N pos idx + 3)
    keysPerBandCap := ∑ idx : Fin column.descending.length,
      (bandTasksCap privateRates mainKeysCap wideWordCap N idx.val * (3 * N.size + 1)) * (5 * itemArchW + 12) }

private theorem oddNarrowJobWidths_rate
    {target : ℝ} {g : ℕ} (room : Room target g)
    {X : ℕ → Type} (column : Parameters) (margin : ℚ)
    (colEq : value column.base = room.common)
    (descEq : column.descending = room.parameters.descending)
    (idx : Fin column.descending.length) :
    let dfltJob : Job := ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩
    let bJob : ∀ N, X N → Job := fun N _ =>
      if h : 0 < N then
        ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric (column.descending[idx.val]'idx.isLt)
      else dfltJob
    Rate 0 (fun N x => (bJob N x).band.width) ∧
    Rate 0 (fun N x => (bJob N x).lower.size) ∧
    Rate 0 (fun N x => (bJob N x).upper.size) ∧
    Rate 0 (fun N x => (NarrowBandContextWireCm.bulk (bJob N x).band).width) ∧
    Rate 0 (fun N x => (bJob N x).band.lower.size) ∧
    Rate 0 (fun N x => (bJob N x).band.upper.size) := by
  intro dfltJob bJob
  let c := Rate.c (X := X)
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    have : (B column : ℝ) = (room.common : ℝ) := by change (value column.base : ℝ) = _; exact_mod_cast colEq
    rw [this]; exact Coppersmith.b_copp_pos.trans (room.narrowLower.trans room.wider)
  have h103 : Rate (X := X) 0 (fun N _ =>
      (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size) :=
    (WideDirectScheduleRateCm.alphabet_rate Coppersmith.kappa_u_pos (by norm_num : (0 : ℝ) < 103 / 100)).size
  have hMGrpSz : Rate (X := X) 0 (fun N _ => (MGrp N).size) :=
    (Rate.bits (X := X)).mono (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      exact Nat.size_le_size (Wave3GConcreteGoldenStage1Cm.mGrp_le_self N hPos))
  have hBaseLt := rate_eventually_lt_two_pow_size (X := fun _ => Unit)
    (RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit) hBcolPos)
  let step := (room.chain.reverse)[idx.val]'(by
    rw [List.length_reverse]
    have hLen : column.descending.length = room.chain.length := by
      rw [descEq, ← room.encoded.length_eq, List.length_reverse]
    omega)
  have hStepMem : step ∈ room.chain := List.mem_reverse.mp (List.getElem_mem _)
  obtain ⟨_, hLoLtUp, hUpLe, hStepV⟩ :=
    Wave3GConcreteGoldenStage34InstCloseCm.peelingChain_steps_valid room.chain room.valid step hStepMem
  have hPoly : Rate 0 (fun N (_ : X N) => 6 * (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size +
      (MGrp N).size + N.size + 12) :=
    ((((c 6).left h103).add hMGrpSz).add Rate.bits).add (c 12)
  have hEv : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (bJob N x).band.width ≤ 6 * (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size +
          (MGrp N).size + N.size + 12 ∧
        (bJob N x).lower.size ≤ (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size ∧
        (bJob N x).upper.size ≤ (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size ∧
        (NarrowBandContextWireCm.bulk (bJob N x).band).width ≤
          6 * (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size +
          (MGrp N).size + N.size + 12 ∧
        (bJob N x).band.lower.size ≤ (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size ∧
        (bJob N x).band.upper.size ≤ (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hBaseLt] with N hPos hBLt x
    dsimp only [bJob]; rw [dite_eq_left hPos]
    have hSp := step_bandJob_specs room column margin N hPos descEq idx
    simp only [List.getElem_map] at hSp
    let j0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin N hPos).numeric (column.descending[idx.val]'idx.isLt)
    have hUp103 : j0.upper ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.1]; exact alphabet_mono_E Coppersmith.kappa_u_pos hUpLe N
    have hLo103' : j0.lower ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.1]; exact alphabet_mono_E Coppersmith.kappa_u_pos (hLoLtUp.le.trans hUpLe) N
    have hSrc103 : j0.band.sourceSpan ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.2.1]; exact alphabet_mono_E Coppersmith.kappa_u_pos (by linarith [room.wider, room.commonCap, hUpLe]) N
    have hBlk103 : j0.band.bulkSpan ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.2.2.1]; exact alphabet_mono_E Coppersmith.kappa_u_pos (by linarith [room.wider, room.commonCap]) N
    have hAuxPos : (0 : ℝ) < (room.auxiliaryCount : ℝ) := by
      obtain ⟨_, _, _, al, ah, _, _, _, _, _, _, _⟩ := hStepV
      linarith [room.countLow, room.marginPos, al, ah]
    have hBandLo103 : j0.band.lower ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.2.2.2.2.1]
      exact alphabet_mono_E Coppersmith.kappa_u_pos
        (by linarith [room.algebraicHigh, hAuxPos, room.marginPos, room.wider, room.commonCap]) N
    have hAnc103 : j0.band.upper ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.2.2.2.2.2.1]
      obtain ⟨_, _, _, _, ah, _, _, _, _, _, _, _⟩ := hStepV
      change (step.anchor : ℝ) + room.margin ≤ (room.narrow : ℝ) at ah
      exact alphabet_mono_E Coppersmith.kappa_u_pos (by linarith [ah, room.marginPos, room.wider, room.commonCap]) N
    have hRat103 : j0.band.rational ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N := by
      rw [hSp.2.2.2.2.2.1]; exact hLo103'
    have hHt : j0.band.height = MGrp N := hSp.2.2.2.2.2.2.2.2.1
    have hBaseEq : j0.band.base = LatePrivateCutoffs.units (B column) N := by
      have hEnc : List.Forall₂ (CofinalCommonBaseCm.carriesWithBase room.narrow room.algebraic
          room.parameters.base) room.chain.reverse column.descending := descEq.symm ▸ room.encoded
      have hRevLen : room.chain.reverse.length = column.descending.length := by
        rw [descEq]; exact room.encoded.length_eq
      have hCar := (List.forall₂_iff_get.mp hEnc).2 idx.val (hRevLen.symm ▸ idx.isLt) idx.isLt
      simp only [List.get_eq_getElem] at hCar
      obtain ⟨_, _, hSpecEq⟩ := hCar
      change (column.descending[idx.val]'idx.isLt).base.cutoff N = _
      rw [hSpecEq]; change room.parameters.base.cutoff N = _
      rw [ScaleBandJobCm.Coefficient.exact]
      change LatePrivateCutoffs.units (value room.parameters.base) N = _
      rw [room.baseValue, ← colEq]; rfl
    have hBaseSz : j0.band.base.size ≤ N.size := by rw [hBaseEq]; exact Nat.size_le.mpr (hBLt ())
    have hBW : j0.band.width ≤ 6 * (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size +
        (MGrp N).size + N.size + 10 := by
      unfold CompactSourceTemplateCm.Window.width; rw [hHt]
      have s1 := Nat.size_le_size hSrc103; have s2 := Nat.size_le_size hBlk103
      have s3 := Nat.size_le_size hRat103; have s4 := Nat.size_le_size hBandLo103
      have s5 := Nat.size_le_size hAnc103; have s6 : j0.band.prime.size = 0 := by change (0 : ℕ).size = 0; decide
      omega
    have hBlkW : (NarrowBandContextWireCm.bulk j0.band).width ≤
        6 * (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N).size +
        (MGrp N).size + N.size + 12 := by
      unfold NarrowBandContextWireCm.bulk CompactSourceTemplateCm.Window.width at hBW ⊢
      dsimp only [BandTargetWindowFramesCm.atKey]
      have h2sz : (2 : ℕ).size = 2 := by decide
      omega
    exact ⟨hBW.trans (by omega), Nat.size_le_size hLo103', Nat.size_le_size hUp103, hBlkW,
      Nat.size_le_size hBandLo103, Nat.size_le_size hAnc103⟩
  exact ⟨hPoly.mono (hEv.mono fun N hN x => (hN x).1),
    h103.mono (hEv.mono fun N hN x => (hN x).2.1),
    h103.mono (hEv.mono fun N hN x => (hN x).2.2.1),
    hPoly.mono (hEv.mono fun N hN x => (hN x).2.2.2.1),
    h103.mono (hEv.mono fun N hN x => (hN x).2.2.2.2.1),
    h103.mono (hEv.mono fun N hN x => (hN x).2.2.2.2.2)⟩

theorem oddNarrowBandL_rate
    {target : ℝ} {g : ℕ} (room : Room target g)
    {X : ℕ → Type} (column : Parameters) (margin : ℚ)
    (colEq : value column.base = room.common)
    (descEq : column.descending = room.parameters.descending)
    (mCap UCap : Cost X) (hMCap : Rate (13 / 100) mCap) (hU : Rate 0 UCap)
    (idx : Fin column.descending.length) :
    Rate 0 (fun N x => if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0) := by
  let c := Rate.c (X := X)
  obtain ⟨hBW, _, hUp, hBlkW, _, _⟩ := oddNarrowJobWidths_rate (X := X) room column margin colEq descEq idx
  have hNGrp : Rate (X := X) 0 (fun N _ => nGrp N) := by
    refine Rate.bits.mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      NativeProbeActualMetadata.degree_half_eventually Coppersmith.kappa_u_pos.le] with N hPos hHalf _
    have hEx := Wave3GExactAuxDegree.exact N hPos
    unfold nGrp; omega
  have hMGrpSz : Rate (X := X) 0 (fun N _ => (MGrp N).size) :=
    (Rate.bits (X := X)).mono (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      exact Nat.size_le_size (Wave3GConcreteGoldenStage1Cm.mGrp_le_self N hPos))
  let Wfn : Cost X := fun N _ =>
    if h : 0 < N then
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
        (column.descending[idx.val]'idx.isLt)
      (max (bandJob.band.width + bandJob.upper.size)
        (NarrowBandContextWireCm.bulk bandJob.band).width) +
        N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4
    else 0
  have hWCap : Rate 0 Wfn :=
    (((((rate_max (hBW.add hUp) hBlkW).add Rate.bits).add hNGrp.size).add hMGrpSz).add (hMGrpSz.add (c 4))).mono
      (Eventually.of_forall fun N _ => by
        dsimp only [Wfn]; split_ifs with h
        · omega
        · exact Nat.zero_le _)
  have hAll := Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit_rate hNGrp hMCap Rate.bits hU hWCap
  exact hAll.mono (Eventually.of_forall fun N x => by
    split_ifs with h
    · unfold oddNarrowBandL
      change Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) (mCap N x) N.size (UCap N x) _ ≤
        Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit (nGrp N) (mCap N x) N.size (UCap N x) (Wfn N x)
      have hW : Wfn N x =
          (max ((ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
              (column.descending[idx.val]'idx.isLt)).band.width +
            (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
              (column.descending[idx.val]'idx.isLt)).upper.size)
            (NarrowBandContextWireCm.bulk (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
              (column.descending[idx.val]'idx.isLt)).band).width) +
          N.size + (nGrp N).size + (MGrp N).size + (MGrp N).size + 4 := by
        dsimp only [Wfn]; rw [dite_eq_left h]
      rw [hW]
    · exact Nat.zero_le _)

theorem oddNarrowTotalParamsOf_rate
    {target : ℝ} {g : ℕ} (room : Room target g)
    (hSubdiv : Wave3GConcreteGoldenStage34InstCloseCm.RoomSubdivided room)
    {X : ℕ → Type}
    (column privateRates : Parameters) (z margin : ℚ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (descEq : column.descending = room.parameters.descending)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (hMainKRate : Rate (X := X) 0 (fun N _ => mainKeysCap N))
    (hWideWRate : Rate (X := X) 0 (fun N _ => wideWordCap N))
    (hMainFrmRate : Rate (X := X) 0 (fun N _ => mainFrameWCap N))
    (mCap rowsLenCap UCap hdrWCap bookWCap : Cost X)
    (hMCap : Rate (13 / 100) mCap)
    (hRowsLen : Rate (13 / 100) rowsLenCap)
    (hU : Rate 0 UCap)
    (hHdrW : Rate 0 hdrWCap)
    (hBookW : Rate (13 / 100) bookWCap) :
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N x =>
        if h : 0 < N then
          Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap
            (oddNarrowTotalParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
              N h (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x))
        else 0) := by
  let a : ℝ := 2 * (B privateRates : ℝ) + (z : ℝ) / 2
  let b : ℝ := (B privateRates : ℝ)
  let η : ℝ := 13 / 100
  let c := Rate.c (X := X)
  have hBprivGt : (room.common : ℝ) < b := by
    change (room.common : ℝ) < (value privateRates.base : ℝ)
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    linarith [h1, marginBase]
  have hb95 : (19 / 20 : ℝ) ≤ b := by
    linarith [Coppersmith.b_copp_bounds.1, room.narrowLower, room.wider, hBprivGt]
  have hbPos : 0 < b := by linarith
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have hba : b ≤ a := by dsimp only [a]; linarith
  have hη0 : 0 ≤ η := by norm_num
  have hEta13 : (value column.auxiliaryCount : ℝ) ≤ η := by
    rw [auxColEq, room.countValue]
    have hE := Wave3GProbeVisitRate.eta_room
    dsimp only [η]
    linarith [room.countHigh, room.marginPos, hE]
  have hAuxGrp : Rate (X := X) 0 (fun N _ => auxGroups N) := by
    unfold auxGroups GroupedAuxNumeralsCm.groups; exact (c 8).left Rate.bits
  have hAuxCnt : Rate (X := X) η (fun N _ => auxCount column N) := by
    have hu13 : Rate (X := X) (13 / 100) (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
      have h := RetimedMainFloorSharpRateCm.units_rate (X := X) (b := (13 / 100 : ℚ)) (by norm_num)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have hAuxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) := by
      have h' : (value column.auxiliaryCount : ℝ) ≤ ((13 / 100 : ℚ) : ℝ) := by simpa [η] using hEta13
      exact_mod_cast h'
    exact hu13.mono (Eventually.of_forall fun N _ => by
      unfold auxCount LatePrivateCutoffs.units
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAuxQ (Nat.cast_nonneg _)) (by norm_num)))
  have hWideCols : Rate (X := X) b (fun N _ => wideColumns privateRates N) := by
    unfold wideColumns
    exact (RetimedMainFloorSharpRateCm.units_rate (X := X) hbPos).mono (Eventually.of_forall fun _ _ => le_rfl)
  have hMainLen : Rate (X := X) b (fun N _ =>
      64 * wideColumns privateRates N + 64 * wideColumns privateRates N * mainKeysCap N) :=
    ((c 64).left hWideCols).add (((c 64).left hWideCols).right hMainKRate)
  have hSrcCap : Rate (X := X) (3 / 4) (fun N _ => NarrowGroupedStripTranscriptCm.scheduledCap N .source) :=
    NarrowScheduledCapsCm.source_rate
  have hBlkCap : Rate (X := X) (17 / 10) (fun N _ => NarrowGroupedStripTranscriptCm.scheduledCap N .evenBulk) :=
    NarrowScheduledCapsCm.bulk_rate
  have hBandLRate := fun idx => oddNarrowBandL_rate room column margin colEq descEq mCap UCap hMCap hU idx
  have hItemArchW : Rate 0 (fun N x =>
      if h : 0 < N then oddNarrowItemArchWCap column margin N h (mCap N x) (UCap N x) else 0) :=
    (rate_finset_sum (Finset.univ : Finset (Fin column.descending.length)) le_rfl
      (fun idx N x => narrowArchWCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0))
      (fun idx _ => narrowArchWCap_rate0 (hBandLRate idx))).mono (Eventually.of_forall fun N x => by
        split_ifs with h; exact le_rfl; exact Nat.zero_le _)
  have hItemFrameW : Rate 0 (fun N x =>
      if h : 0 < N then oddNarrowItemFrameWCap column margin N h (mCap N x) (UCap N x) else 0) :=
    (rate_finset_sum (Finset.univ : Finset (Fin column.descending.length)) le_rfl
      (fun idx N x => narrowFrameWCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0) (mCap N x))
      (fun idx _ => narrowFrameWCap_rate0 (hBandLRate idx) hMCap)).mono (Eventually.of_forall fun N x => by
        split_ifs with h; exact le_rfl; exact Nat.zero_le _)
  have hKeysMax : Rate 0 (fun N (_ : X N) => max (max (mainKeysCap N) (wideWordCap N)) (3 * N.size)) :=
    rate_max (rate_max hMainKRate hWideWRate) ((c 3).left Rate.bits)
  have hWTargetRate : ∀ idx : Fin column.descending.length,
      Rate 0 (fun N (_ : X N) =>
        if h : 0 < N then oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N h idx else 0) := by
    intro idx
    obtain ⟨_, _, hUp, _, _, _⟩ := oddNarrowJobWidths_rate (X := X) room column margin colEq descEq idx
    have hItems := bandItemsCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
    have hAll := ((hMainLen.add hItems).size.add ((hKeysMax.left (((c 4).left hUp).add (c 3))).add (c 1))).add (c 1)
    exact hAll.mono (Eventually.of_forall fun N _ => by
      split_ifs with h
      · unfold oddNarrowWTargetCap BitTape.Packing.Emit.space; dsimp only; simp only [h, ↓reduceDIte]; exact le_rfl
      · exact Nat.zero_le _)
  have hPairsRate : ∀ idx : Fin column.descending.length,
      Rate b (fun N (_ : X N) => oddNarrowPairsCap privateRates mainKeysCap wideWordCap N idx.val) := by
    intro idx
    have hItems := bandItemsCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
    exact (hMainLen.right (rate_max hMainKRate hWideWRate)).add (hItems.right ((c 3).left Rate.bits))
  have hPerWork : ∀ idx : Fin column.descending.length,
      Rate a (fun N x =>
        if h : 0 < N then
          Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap
            (oddNarrowSingleBandParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
              N h (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x) idx)
        else 0) := by
    intro idx
    let step := (room.chain.reverse)[idx.val]'(by
      rw [List.length_reverse]
      have hLen : column.descending.length = room.chain.length := by
        rw [descEq, ← room.encoded.length_eq, List.length_reverse]
      omega)
    have hStepMem : step ∈ room.chain := List.mem_reverse.mp (List.getElem_mem _)
    obtain ⟨hLoGe, hLoLtUp, _, _⟩ :=
      Wave3GConcreteGoldenStage34InstCloseCm.peelingChain_steps_valid room.chain room.valid step hStepMem
    have hLoPos : 0 < (step.lower : ℝ) := (Coppersmith.b_copp_pos.trans room.narrowLower).trans_le hLoGe
    have hNarrowPos : 0 < (room.narrow : ℝ) := Coppersmith.b_copp_pos.trans room.narrowLower
    have hWPos : 0 < ((step.upper : ℝ) + room.narrow) / 2 := by linarith [hLoGe, hLoLtUp, Coppersmith.b_copp_pos, room.narrowLower]
    have hSubStep := hSubdiv step hStepMem
    have hWindow : 2 * (((step.upper : ℝ) + room.narrow) / 2) - (step.lower : ℝ) ≤ b + (z : ℝ) / 8 := by
      linarith [hSubStep.2.1, hBprivGt, zp]
    let dfltJob : Job := ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩
    let bJob : ∀ N, X N → Job := fun N _ =>
      if h : 0 < N then
        ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric (column.descending[idx.val]'idx.isLt)
      else dfltJob
    obtain ⟨hBW0, hLo0, hUp0, hBlkW0, hBandLo0, hBandUp0⟩ :=
      oddNarrowJobWidths_rate (X := X) room column margin colEq descEq idx
    have hTasksR := bandTasksCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
    have hItemsR := bandItemsCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
    have hWTR := hWTargetRate idx
    have hPairsR := hPairsRate idx
    have hOrdRowR : Rate 0 (fun N x => UCap N x + 3) := hU.add (c 3)
    have hOrdMR : Rate 0 (fun N x => max (UCap N x + 3) (550 * ((mCap N x + 1).size + 2) + 300)) :=
      rate_max hOrdRowR (((c 550).left ((hMCap.add ((c 1).widen hη0)).size.add (c 2))).add (c 300))
    have hBoundsW : Rate 0 (fun N x => width (BandLowerDependenciesCm.bounds (bJob N x).lower (bJob N x).upper)) :=
      (((c 4).left (hLo0.add hUp0)).add (c 4)).mono (Eventually.of_forall fun N x => by
        unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
        have h1 := width_num_le_local (bJob N x).lower
        have h2 := width_num_le_local (bJob N x).upper
        dsimp only [bJob, dfltJob] at h1 h2 ⊢
        omega)
    have hCtxW0 : Rate 0 (fun N x => width (bJob N x).context) :=
      (hBoundsW.add (c 10)).mono (Eventually.of_forall fun N x => by
        unfold CorrectedRuntimeBandQueueCm.Job.context BitTape.Packing.Survey.state
        simp only [TreeIO.pair_width]
        have h0 : width (num 0) = 1 := rfl
        omega)
    have hPubFrm : Rate 0 (fun N x =>
        (if h : 0 < N then oddNarrowItemFrameWCap column margin N h (mCap N x) (UCap N x) else 0) + 12) :=
      hItemFrameW.add (c 12)
    have hRowFee : Rate 0 (fun N x => 38 * ((bJob N x).lower.size + (bJob N x).upper.size) + 320) :=
      ((c 38).left (hLo0.add hUp0)).add (c 320)
    have hMCapR : Rate 0 (fun N x =>
        if h : 0 < N then oddNarrowBandMCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap
          N h (mCap N x) (UCap N x) idx else 0) :=
      (rate_max hBoundsW
        (rate_max (hMainLen.add hItemsR).size
          (rate_max (rate_max hMainFrmRate hPubFrm)
            (rate_max ((hKeysMax.left (((c 4).left hUp0).add (c 3))).add (c 1))
              (rate_max ((hMainFrmRate.left hRowFee).add (c 88))
                ((((c 3).left Rate.bits).left hRowFee).add (c 50))))))).mono
        (Eventually.of_forall fun N x => by
          split_ifs with h
          · unfold oddNarrowBandMCap; dsimp only [bJob]; simp only [h, ↓reduceDIte]; exact le_rfl
          · exact Nat.zero_le _)
    have hWinWR : Rate 0 (fun N (_ : X N) =>
        if h : 0 < N then oddNarrowBandWinW column margin N h idx else 0) := by
      have hSuf : Rate 0 (fun N x => (BandTargetWindowFramesCm.suffix (bJob N x).band).length) :=
        (((c 4).left hBW0).add (c 60)).mono (Eventually.of_forall fun N x => by
          unfold BandTargetWindowFramesCm.suffix; rw [TreeIO.tape_len]
          exact (Wave3GConcreteGoldenSingleBandWorkBaseCm.width_right_le _).trans (window_tree_width_le _))
      exact (rate_max (((c 4).left (hBW0.add hUp0)).add (c 60))
        (rate_max hSuf (((c 4).left hUp0).add (c 1)))).mono
        (Eventually.of_forall fun N _ => by
          split_ifs with h
          · unfold oddNarrowBandWinW; dsimp only [bJob]; simp only [h, ↓reduceDIte]; exact le_rfl
          · exact Nat.zero_le _)
    have hMReqR : Rate 0 (fun N (_ : X N) =>
        if h : 0 < N then oddNarrowBandMReqCap column privateRates margin mainKeysCap wideWordCap N h idx else 0) :=
      (rate_max (((hUp0.add hTasksR.size).add hWTR).add (c 32))
        (rate_max hWinWR
          (rate_max ((((c 4).left (hTasksR.add ((c 1).widen hbPos.le)).size).add ((c 4).left hWTR.size)).add (c 8))
            (((c 2).left hWTR).add (c 3))))).mono
        (Eventually.of_forall fun N _ => by
          split_ifs with h
          · unfold oddNarrowBandMReqCap; dsimp only [bJob]; simp only [h, ↓reduceDIte]; exact le_rfl
          · exact Nat.zero_le _)
    have hPrepR : Rate b (fun N x =>
        if h : 0 < N then oddNarrowBandPrepCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap
          N h (mCap N x) (UCap N x) idx else 0) :=
      (bandPrepWorkCap_rate hbPos.le (((hCtxW0.add hBoundsW).add hMCapR).add hWTR)
        hMainLen hMainFrmRate hItemsR hItemsR hPubFrm hMCapR hWTR hPairsR hTasksR hWinWR hMReqR).mono
        (Eventually.of_forall fun N x => by
          split_ifs with h
          · unfold oddNarrowBandPrepCap; dsimp only [bJob]; simp only [h, ↓reduceDIte]; exact le_rfl
          · exact Nat.zero_le _)
    have hRawSrcRate : Rate (b + (z : ℝ) / 8)
        (fun N x => NarrowCarrierRankWalkCm.rawBudget (bJob N x).band.sourceSpan (max 1 (bJob N x).lower)) := by
      have hVRate : Rate (X := X) (((step.upper : ℝ) + room.narrow) / 2)
          (fun N _ => AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N) :=
        WideDirectScheduleRateCm.alphabet_rate Coppersmith.kappa_u_pos hWPos
      have hQRate : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ _ : X N,
          Real.exp (((step.lower : ℝ) - δ) * IntegerInputScales.H N) ≤
            (max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℝ) := by
        intro δ hδ
        filter_upwards [
          (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u step.lower Coppersmith.kappa_u_pos hLoPos).eventually
            (Ioi_mem_nhds (sub_lt_self (step.lower : ℝ) hδ)),
          FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hLog hHpos _
        have hAPos : (0 : ℝ) < (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N : ℝ) :=
          Nat.cast_pos.mpr (Nat.pow_pos (by decide))
        have hExpLe : Real.exp (((step.lower : ℝ) - δ) * IntegerInputScales.H N) ≤
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N : ℝ) := by
          rw [← Real.exp_log hAPos]; exact Real.exp_le_exp.mpr ((lt_div_iff₀ hHpos).mp hLog).le
        exact hExpLe.trans (by exact_mod_cast le_max_right 1 _)
      refine ⟨by linarith [hbPos, zp], fun ε hε => ?_⟩
      let δ := ε / 4
      have hδ : 0 < δ := by positivity
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        hVRate.bound δ hδ, hQRate δ hδ,
        FifthOwnRationalPopulation.timeTop.eventually_gt_atTop (4 * Real.log 8 / ε)] with N hPos hV hQ hH x
      have hSp := step_bandJob_specs room column margin N hPos descEq idx
      simp only [List.getElem_map] at hSp
      have hSrcEq : (bJob N x).band.sourceSpan =
          AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N := by
        dsimp only [bJob]; rw [dite_eq_left hPos]; exact hSp.2.2.2.1
      have hLoEq : (bJob N x).lower = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N := by
        dsimp only [bJob]; rw [dite_eq_left hPos]; exact hSp.2.1
      rw [hSrcEq, hLoEq]
      unfold NarrowCarrierRankWalkCm.rawBudget
      have hQPos : (0 : ℝ) < (max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hDiv : ((AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N ^ 2 /
          max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℕ) : ℝ) ≤
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N : ℝ) ^ 2 /
            (max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℝ) := by
        rw [le_div_iff₀ hQPos]; exact_mod_cast Nat.div_mul_le_self _ _
      have hV2 : (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N : ℝ) ^ 2 ≤
          Real.exp ((2 * (((step.upper : ℝ) + room.narrow) / 2) + 2 * δ) * IntegerInputScales.H N) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hV x) 2
        rw [← Real.exp_nat_mul] at h1; exact h1.trans_eq (by congr 1; ring)
      have hFrac : (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N : ℝ) ^ 2 /
          (max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℝ) ≤
          Real.exp ((2 * (((step.upper : ℝ) + room.narrow) / 2) - (step.lower : ℝ) + 3 * δ) * IntegerInputScales.H N) := by
        calc
          _ ≤ Real.exp ((2 * (((step.upper : ℝ) + room.narrow) / 2) + 2 * δ) * IntegerInputScales.H N) /
              Real.exp (((step.lower : ℝ) - δ) * IntegerInputScales.H N) :=
            (div_le_div_of_nonneg_right hV2 hQPos.le).trans
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (hQ x))
          _ = _ := by rw [← Real.exp_sub]; congr 1; ring
      have hHPos : 0 < IntegerInputScales.H N := lt_of_le_of_lt (by positivity) hH
      have hLog8 : Real.log 8 ≤ δ * IntegerInputScales.H N := by
        have h1 : 4 * Real.log 8 < IntegerInputScales.H N * ε := (div_lt_iff₀ hε).mp hH
        dsimp only [δ]; linarith
      have hEPos : 1 ≤ Real.exp ((b + (z : ℝ) / 8 + 3 * δ) * IntegerInputScales.H N) := by
        rw [Real.one_le_exp_iff]; nlinarith [hbPos, zp, hδ, hHPos]
      have hMono : Real.exp ((2 * (((step.upper : ℝ) + room.narrow) / 2) - (step.lower : ℝ) + 3 * δ) * IntegerInputScales.H N) ≤
          Real.exp ((b + (z : ℝ) / 8 + 3 * δ) * IntegerInputScales.H N) :=
        Real.exp_le_exp.mpr (by nlinarith [hWindow, hHPos])
      push_cast
      calc
        4 * ((AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N ^ 2 /
              max 1 (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N) : ℕ) : ℝ) + 2
          ≤ 4 * Real.exp ((b + (z : ℝ) / 8 + 3 * δ) * IntegerInputScales.H N) + 2 := by
            linarith [hDiv.trans (hFrac.trans hMono)]
        _ ≤ 8 * Real.exp ((b + (z : ℝ) / 8 + 3 * δ) * IntegerInputScales.H N) := by linarith [hEPos]
        _ = Real.exp (Real.log 8 + (b + (z : ℝ) / 8 + 3 * δ) * IntegerInputScales.H N) := by
            rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
        _ ≤ Real.exp ((b + (z : ℝ) / 8 + ε) * IntegerInputScales.H N) := by
            apply Real.exp_le_exp.mpr; dsimp only [δ] at hLog8 ⊢; linarith
    have hRawBlkRate : Rate (2 * b)
        (fun N x => NarrowCarrierRankWalkCm.rawBudget (bJob N x).band.bulkSpan 2) := by
      have hBulkV : Rate (X := X) b (fun N _ => AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N) :=
        (WideDirectScheduleRateCm.alphabet_rate Coppersmith.kappa_u_pos hNarrowPos).widen
          (room.wider.le.trans hBprivGt.le)
      have hSq := ((c 4).left (hBulkV.mul hBulkV)).add ((c 2).widen (by linarith))
      rw [show b + b = 2 * b by ring] at hSq
      refine hSq.mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos x
      have hSp := step_bandJob_specs room column margin N hPos descEq idx
      simp only [List.getElem_map] at hSp
      have hBlkEq : (bJob N x).band.bulkSpan = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N := by
        dsimp only [bJob]; rw [dite_eq_left hPos]; exact hSp.2.2.2.2.1
      rw [hBlkEq]; unfold NarrowCarrierRankWalkCm.rawBudget; rw [pow_two]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) _
    have hWork := concreteBandWorkParams_rate_gen column bJob
      mCap rowsLenCap UCap hdrWCap bookWCap
      (fun N x => UCap N x + 3)
      (fun N x => max (UCap N x + 3) (550 * ((mCap N x + 1).size + 2) + 300))
      (fun N _ => bandTasksCap privateRates mainKeysCap wideWordCap N idx.val)
      (fun N x => if h : 0 < N then oddNarrowBandPrepCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap
        N h (mCap N x) (UCap N x) idx else 0)
      (fun N _ => if h : 0 < N then oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap N h idx else 0)
      (fun N x => narrowSurveyOneFeeCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0) (mCap N x))
      (fun N x => narrowFrameWCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0) (mCap N x))
      (a := a) (b := b) (b_src := 3 / 4) (b_blk := 17 / 10) (η := η)
      hbPos.le (by norm_num) (by norm_num) hη0 hba
      (by dsimp only [a, b]; linarith [zp])
      (by dsimp only [a, b, η]; linarith [hb95, zp])
      (by dsimp only [a, b, η]; linarith [hb95, zp])
      (by dsimp only [a, b, η]; linarith [hb95, zp])
      hAuxGrp hAuxCnt hSrcCap hBlkCap hTasksR hPrepR
      hMCap hRowsLen hU hHdrW hBookW hOrdRowR hOrdMR hWTR
      (narrowSurveyOneFeeCap_rate hη0 (hBandLRate idx) hMCap)
      (narrowFrameWCap_rate0 (hBandLRate idx) hMCap)
      hBW0 hUp0 hBandLo0 hBandUp0
      ((hTasksR.mul (hAuxGrp.left hRawSrcRate)).widen (by dsimp only [a, b]; linarith [zp]))
      ((hAuxGrp.left hRawBlkRate).widen (by dsimp only [a, b]; linarith [zp]))
      ((hAuxGrp.left hRawBlkRate).widen (by dsimp only [a, b]; linarith [zp]))
      hRawSrcRate.size hRawBlkRate.size hRawBlkRate.size
    exact hWork.mono (Eventually.of_forall fun N x => by
      split_ifs with h
      · apply le_of_eq
        congr 1
        unfold oddNarrowSingleBandParamsOf
        dsimp only [bJob]
        rw [dite_eq_left h]
      · exact Nat.zero_le _)
  let Tfn : ∀ N, X N → Wave3GConcreteGoldenSingleBandWorkCm.OddNarrowTotalWorkParams := fun N x =>
    if h : 0 < N then
      oddNarrowTotalParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
        N h (mCap N x) (rowsLenCap N x) (UCap N x) (hdrWCap N x) (bookWCap N x)
    else ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  have hCountR : Rate 0 (fun N x => (Tfn N x).bandCount) :=
    (c column.descending.length).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs <;> simp [oddNarrowTotalParamsOf])
  have hWorkR : Rate a (fun N x => (Tfn N x).workCap) :=
    (rate_finset_sum Finset.univ ha0 _ (fun idx _ => hPerWork idx)).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs with h
      · unfold oddNarrowTotalParamsOf; dsimp only
        exact Finset.sum_le_sum fun idx _ => le_rfl
      · exact Nat.zero_le _)
  have hItemsSR : Rate a (fun N x => (Tfn N x).itemsStreamCap) :=
    (rate_finset_sum Finset.univ ha0 _ (fun (idx : Fin column.descending.length) _ =>
      let hIt := bandItemsCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
      let hTk := bandTasksCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
      ((rate_max hIt (hTk.right (((c 3).left Rate.bits).add (c 1)))).right (hItemFrameW.add (c 13))).widen hba)).mono
      (Eventually.of_forall fun N x => by
        dsimp only [Tfn]; split_ifs with h
        · unfold oddNarrowTotalParamsOf; dsimp only
          exact Finset.sum_le_sum fun idx _ => le_rfl
        · exact Nat.zero_le _)
  have hCtxSR : Rate a (fun N x => (Tfn N x).jobCtxWCap) :=
    (rate_finset_sum Finset.univ ha0
      (fun (idx : Fin column.descending.length) N _ =>
        if h : 0 < N then width (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
          (column.descending[idx.val]'idx.isLt)).context else 0)
      (fun (idx : Fin column.descending.length) _ =>
        let ⟨_, hLo, hUp, _, _, _⟩ := oddNarrowJobWidths_rate (X := X) room column margin colEq descEq idx
        ((((c 4).left (hLo.add hUp)).add (c 20)).widen ha0).mono (Eventually.of_forall fun N _ => by
          split_ifs with h
          · unfold CorrectedRuntimeBandQueueCm.Job.context BitTape.Packing.Survey.state BandLowerDependenciesCm.bounds
            simp only [TreeIO.pair_width]
            have h0 : width (num 0) = 1 := rfl
            have h1 := width_num_le_local (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric (column.descending[idx.val]'idx.isLt)).lower
            have h2 := width_num_le_local (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric (column.descending[idx.val]'idx.isLt)).upper
            simp only [h, ↓reduceDIte]; omega
          · exact Nat.zero_le _))).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs with h
      · unfold oddNarrowTotalParamsOf; dsimp only
        exact Finset.sum_le_sum fun idx _ => le_rfl
      · exact Nat.zero_le _)
  have hBandSR : Rate a (fun N x => (Tfn N x).jobBandWCap) :=
    (rate_finset_sum Finset.univ ha0
      (fun (idx : Fin column.descending.length) N _ =>
        if h : 0 < N then width (ExactAuxJobCodecCm.job (stockAuxPlan column margin N h).numeric
          (column.descending[idx.val]'idx.isLt)).band.tree.right else 0)
      (fun (idx : Fin column.descending.length) _ =>
        let ⟨hBW, _, _, _, _, _⟩ := oddNarrowJobWidths_rate (X := X) room column margin colEq descEq idx
        ((((c 4).left hBW).add (c 60)).widen ha0).mono (Eventually.of_forall fun N _ => by
          split_ifs with h
          · simp only [h, ↓reduceDIte]
            exact (Wave3GConcreteGoldenSingleBandWorkBaseCm.width_right_le _).trans (window_tree_width_le _)
          · exact Nat.zero_le _))).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs with h
      · unfold oddNarrowTotalParamsOf; dsimp only
        exact Finset.sum_le_sum fun idx _ => le_rfl
      · exact Nat.zero_le _)
  have hSizeSR : Rate a (fun N x => (Tfn N x).sizeLenCap) :=
    (rate_finset_sum Finset.univ ha0 _ (fun (idx : Fin column.descending.length) _ =>
      (((c 4).left (hWTargetRate idx).size).add (c 1)).widen ha0)).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs with h
      · unfold oddNarrowTotalParamsOf; dsimp only
        exact Finset.sum_le_sum fun idx _ => le_rfl
      · exact Nat.zero_le _)
  have hDemSR : Rate a (fun N x => (Tfn N x).demandsLenCap) :=
    (rate_finset_sum Finset.univ ha0 _ (fun (idx : Fin column.descending.length) _ =>
      ((hPairsRate idx).right (((c 2).left (hWTargetRate idx)).add (c 3))).widen hba)).mono (Eventually.of_forall fun N x => by
      dsimp only [Tfn]; split_ifs with h
      · unfold oddNarrowTotalParamsOf; dsimp only
        exact Finset.sum_le_sum fun idx _ => le_rfl
      · exact Nat.zero_le _)
  have hKeysSR : Rate a (fun N x => (Tfn N x).keysPerBandCap) :=
    (rate_finset_sum Finset.univ ha0 _ (fun (idx : Fin column.descending.length) _ =>
      let hTk := bandTasksCap_rate privateRates hbPos mainKeysCap wideWordCap hMainKRate hWideWRate idx.val
      ((hTk.right (((c 3).left Rate.bits).add (c 1))).right (((c 5).left hItemArchW).add (c 12))).widen hba)).mono
      (Eventually.of_forall fun N x => by
        dsimp only [Tfn]; split_ifs with h
        · unfold oddNarrowTotalParamsOf; dsimp only
          exact Finset.sum_le_sum fun idx _ => le_rfl
        · exact Nat.zero_le _)
  have hTotal := Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap_rate Tfn ha0
    hCountR hWorkR hItemsSR hCtxSR hBandSR hSizeSR hDemSR hKeysSR
  exact hTotal.mono (Eventually.of_forall fun N x => by
    dsimp only [Tfn]; split_ifs with h
    · exact le_rfl
    · exact Nat.zero_le _)

/-- Pointwise discharge of `hTBandCount`, `hTJobsGeom`, and `hTStepBound` for
`stage3_oddNarrow_exec_narrowBase_framed` using `oddNarrowTotalParamsOf`! -/
theorem oddNarrowTotalParamsOf_step_discharge
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (mainKeysCap wideWordCap mainFrameWCap : ℕ → ℕ)
    (rowCount : ℕ)
    (mainRecs : List (Record (u * v))) (wideOuts : List (Outcome (u * v) Word))
    (firstLo firstHi : ℕ)
    (hMainLen : mainRecs.length ≤ 64 * wideColumns privateRates (u * v))
    (hMainKeys : ∀ lo hi, ∀ r ∈ mainRecs, (HistoryDemandSurveyCm.mainKeys lo hi r).length ≤ mainKeysCap (u * v))
    (hWideLen : wideOuts.length = (WideMainDemandCm.primes (wideTop (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs).length)
    (hWideKeys : ∀ lo hi, ∀ r ∈ ((WideReachedQueueArchiveCm.items 1
        (WideAuxJobInputCm.origin rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
        receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record,
      (HistoryDemandSurveyCm.mainKeys lo hi r).length ≤ wideWordCap (u * v))
    (hMainAllFrmW : ∀ r ∈ mainRecs ++ ((WideReachedQueueArchiveCm.items 1
        (WideAuxJobInputCm.origin rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
        receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record,
      width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ mainFrameWCap (u * v))
    (hGrpProbeCnt : letI : NeZero (u * v) := ⟨pos.ne'⟩;
      ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
        NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ narrowProbeCntCap (u * v) ∧
        ∀ j, (setupOut.groupedProbe.bookGrp i j).val.p.size ≤ narrowProbePrimeSzCap (u * v)) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let outsGrp := (setupOut.groupedPool.gs.flatMap (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
    let rowsGrp := outsGrp.map Wave3GConcreteGoldenStage1LiteralCm.literalOutcomeTree
    let m := setupOut.groupedPool.aTailGrp.length
    let Ucap := rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
    let hdrW := width (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
      (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
    let bookW := width (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
    let itemArchW := oddNarrowItemArchWCap column margin (u * v) pos m Ucap
    let itemFrameW := oddNarrowItemFrameWCap column margin (u * v) pos m Ucap
    let T := oddNarrowTotalParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
      (u * v) pos m rowsGrp.length Ucap hdrW bookW
    let mainAll := mainRecs ++ ((WideReachedQueueArchiveCm.items 1
      (WideAuxJobInputCm.origin rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) wideOuts).map
      receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record
    column.descending.length ≤ T.bandCount ∧
    (∀ (idx : Fin column.descending.length),
      let j := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      width j.context ≤ T.jobCtxWCap ∧ width j.band.tree.right ≤ T.jobBandWCap) ∧
    (∀ (idx : Fin column.descending.length)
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
      (∀ it ∈ pastItems ++ frontItems,
        it.job.archive.rational.factors.length ≤ 3 * (u * v).size ∧
        (∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime) ∧
        width it.job.archive.tree ≤ itemArchW ∧
        width (CorrectedArchiveFrameCm.frame it.job) ≤ itemFrameW) →
      ∃ (P : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams),
        Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstLo firstHi bCanon P ∧
        Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap P ≤ T.workCap ∧
        Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
          (NarrowHistoryWidthMountCm.width (u * v)) ≤ itemArchW ∧
        P.frameWCap ≤ itemFrameW ∧
        (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows frontItems)).length ≤ T.itemsStreamCap ∧
        (∀ (bOut : BandReadOut),
          Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
            (m := m)
            (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
            (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
            (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
              (column.descending[idx.val]'idx.isLt)) bOut →
          bOut.items.length ≤ bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val * (3 * (u * v).size + 1) →
          (∀ it ∈ bOut.items, width it.job.archive.tree ≤
            Wave3GConcreteGoldenSingleBandWorkBaseCm.markedWitnessByteRoomCap P.archiveRoom
              (NarrowHistoryWidthMountCm.width (u * v))) →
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
         (tape (num info.u)).length ≤ T.sizeLenCap ∧ (Emit.stream info.u req 0).length ≤ T.demandsLenCap)) := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  intro outsGrp rowsGrp m Ucap hdrW bookW itemArchW itemFrameW TPar mainAll
  let psWide := WideMainDemandCm.primes (wideTop (u * v))
    (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs
  let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v)) psWide wideOuts
  let wideRecs := (wideItems.map receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record
  have hWideRecsLen : wideRecs.length ≤ 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v) := by
    have hItemsLen : ∀ (occ i : ℕ) (ps : List ℕ) (os : List (Outcome (u * v) Word)),
        os.length = ps.length → (WideReachedQueueArchiveCm.items occ i ps os).length = ps.length := by
      intro occ i ps
      induction ps generalizing i with
      | nil => intro os hos; cases os <;> simp_all [WideReachedQueueArchiveCm.items]
      | cons p pt ih =>
        intro os hos; cases os with
        | nil => simp at hos
        | cons o ot =>
          simp only [WideReachedQueueArchiveCm.items, List.length_cons]
          exact congrArg (· + 1) (ih (i + 1) ot (by simpa using hos))
    have h1 : wideRecs.length = psWide.length := by
      dsimp only [wideRecs, wideItems]
      rw [List.length_map, List.length_map, hItemsLen 1 _ psWide wideOuts hWideLen]
    rw [h1]
    have hPs : psWide.length ≤ mainRecs.length * mainKeysCap (u * v) := by
      let dummyJob : Job := ⟨wideTop (u * v), FifthOwnRationalPopulation.rationalCutoff (u * v),
        ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩
      have h1 := band_keys_length_le_of_bounds dummyJob mainRecs [] [] (mainKeysCap (u * v)) 0
        (fun r hr => hMainKeys _ _ r hr) (by simp)
      simp only [List.length_nil, Nat.add_zero, Nat.zero_mul] at h1
      have hReqEq : psWide = BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests dummyJob mainRecs [] []) := by
        simp [psWide, dummyJob, WideMainDemandCm.primes, WideMainDemandCm.demand, HistoryOpenedBandCm.requests,
          HistoryDemandNumberedCm.requests, CorrectedPublicLowerDemandCm.requests]
      rw [hReqEq]; exact h1
    exact hPs.trans (Nat.mul_le_mul_right _ hMainLen)
  have hMainAllLen : mainAll.length ≤
      64 * wideColumns privateRates (u * v) + 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v) := by
    change (mainRecs ++ wideRecs).length ≤ _; rw [List.length_append]; omega
  refine ⟨le_rfl, fun idx => ⟨?_, ?_⟩, fun idx pastItems frontItems bCanon hPred hLenPF hInvPF => ?_⟩
  · unfold TPar oddNarrowTotalParamsOf; dsimp only
    exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
      width (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric (column.descending[i.val]'i.isLt)).context)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
  · unfold TPar oddNarrowTotalParamsOf; dsimp only
    exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
      width (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric (column.descending[i.val]'i.isLt)).band.tree.right)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
  let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
    (column.descending[idx.val]'idx.isLt)
  let past := NarrowOddCertificateSurveyCm.rows pastItems
  let front := NarrowOddCertificateSurveyCm.rows frontItems
  let req := HistoryOpenedBandCm.requests bandJob mainAll past front
  let ps := BandDemandTargetMountCm.keys req
  let L := oddNarrowBandL column margin (u * v) pos m Ucap idx
  let P := oddNarrowSingleBandParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
    (u * v) pos m rowsGrp.length Ucap hdrW bookW idx
  have hKeysLe : ∀ p ∈ ps, p ≤ bandJob.upper := by
    intro p hp
    obtain ⟨row, hRow, hpRow⟩ := (BandDemandTargetMountCm.key_mem req p).mp hp
    rcases List.mem_append.mp hRow with hM | hPub
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hM
      cases hO : r.2 with
      | failed => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO] at hpRow
      | factor _ _ => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO] at hpRow
      | row recs =>
        simp only [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hO,
          PrivateDescendantTagsCm.recordKeys, PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hpRow
        obtain ⟨_, _, a, _, hP⟩ := hpRow
        exact ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p a.rational).mp hP).2.1
    · obtain ⟨pub, hPubMem, rfl⟩ := List.mem_map.mp hPub
      have hIn : pub ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
        simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hPubMem
      obtain ⟨it, _, rfl⟩ := List.mem_map.mp hIn
      unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels at hpRow
      exact ((BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hpRow).2.1
  have hMainAllKeys : ∀ r ∈ mainAll, (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r).length ≤
      max (mainKeysCap (u * v)) (wideWordCap (u * v)) := by
    intro r hr; rcases List.mem_append.mp hr with hM | hW
    · exact (hMainKeys _ _ r hM).trans (le_max_left _ _)
    · exact (hWideKeys _ _ r hW).trans (le_max_right _ _)
  have hPsLeTasks : ps.length ≤ bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
    have hK := band_keys_length_le_split bandJob mainRecs wideRecs pastItems frontItems
      (mainKeysCap (u * v)) (wideWordCap (u * v)) (3 * (u * v).size)
      (fun r hr => hMainKeys _ _ r hr) (fun r hr => hWideKeys _ _ r hr)
      (fun it hit => (hInvPF it hit).1)
    have hItemLen : pastItems.length + frontItems.length ≤
        bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
      simpa only [List.length_append] using hLenPF
    have hM1 := Nat.mul_le_mul_right (mainKeysCap (u * v)) hMainLen
    have hW1 := Nat.mul_le_mul_right (wideWordCap (u * v)) hWideRecsLen
    have hI1 := Nat.mul_le_mul_right (3 * (u * v).size) hItemLen
    have hEqPs : ps.length = (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob
        (mainRecs ++ wideRecs) (NarrowOddCertificateSurveyCm.rows pastItems)
        (NarrowOddCertificateSurveyCm.rows frontItems))).length := rfl
    rw [hEqPs]
    unfold bandTasksCap; dsimp only
    omega
  obtain ⟨hDemCapLe, hMainWrLe, hPubWrLe⟩ := bandDemandCap_le_explicit bandJob firstLo firstHi
    mainAll pastItems frontItems
    (64 * wideColumns privateRates (u * v) + 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v))
    (bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val)
    (mainFrameWCap (u * v)) itemFrameW (max (mainKeysCap (u * v)) (wideWordCap (u * v)))
    hMainAllLen hLenPF hMainAllFrmW hMainAllKeys
    (fun it hit => (hInvPF it hit).1) (fun it hit => (hInvPF it hit).2.2.2)
  have hReqLenLe : req.length ≤
      (64 * wideColumns privateRates (u * v) + 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v)) +
      bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
    change (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper) ++
      (past ++ front).map (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper)).length ≤ _
    simp only [List.length_append, List.length_map, past, front, NarrowOddCertificateSurveyCm.rows]
    rw [List.length_append] at hLenPF; omega
  have hLargestLe : BitTape.Packing.Survey.largest req ≤
      max (max (mainKeysCap (u * v)) (wideWordCap (u * v))) (3 * (u * v).size) *
        (4 * bandJob.upper.size + 3) + 1 := by
    rw [BitTape.Packing.Survey.largest_le]
    intro xs hxs
    rcases List.mem_append.mp hxs with hM | hPub
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hM
      have hSz : ∀ p ∈ HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r, p.size ≤ bandJob.upper.size := by
        intro p hp; exact Nat.size_le_size (hKeysLe p ((BandDemandTargetMountCm.key_mem req p).mpr ⟨_, hxs, hp⟩))
      exact (listTree_num_width_le _ _ hSz).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((hMainAllKeys r hr).trans (le_max_left _ _))) 1)
    · obtain ⟨pub, hPubMem, rfl⟩ := List.mem_map.mp hPub
      have hIn : pub ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
        simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hPubMem
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hIn
      have hSz : ∀ p ∈ CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper it.row, p.size ≤ bandJob.upper.size := by
        intro p hp; exact Nat.size_le_size (hKeysLe p ((BandDemandTargetMountCm.key_mem req p).mpr ⟨_, hxs, hp⟩))
      have hLen : (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper it.row).length ≤ 3 * (u * v).size := by
        unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels
        exact (primes_len_le_factors _ _ _).trans (hInvPF it hit).1
      exact (listTree_num_width_le _ _ hSz).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hLen.trans (le_max_right _ _))) 1)
  have hWTargetLe : AnchorBandBody.codeWidth req ≤
      oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap (u * v) pos idx := by
    unfold AnchorBandBody.codeWidth oddNarrowWTargetCap BitTape.Packing.Emit.space
    dsimp only
    have hSz := Nat.size_le_size hReqLenLe
    change req.length.size + Survey.largest req + 1 ≤ _
    dsimp only [bandJob] at hLargestLe
    omega
  have hPairsSumLe : (req.map List.length).sum ≤
      oddNarrowPairsCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
    have hSumList : ∀ {α : Type} (f : α → ℕ) (xs : List α) (B : ℕ),
        (∀ a ∈ xs, f a ≤ B) → (xs.map f).sum ≤ xs.length * B := by
      intro α f xs B hB; induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hB a List.mem_cons_self
        have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        omega
    change ((mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper) ++
      (past ++ front).map (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper)).map List.length).sum ≤ _
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have hM := (hSumList _ mainAll _ hMainAllKeys).trans (Nat.mul_le_mul_right _ hMainAllLen)
    have hP : ((past ++ front).map (List.length ∘ CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper)).sum ≤
        bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val * (3 * (u * v).size) := by
      have hEach : ∀ pub ∈ past ++ front,
          (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper pub).length ≤ 3 * (u * v).size := by
        intro pub hPub
        have hIn : pub ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
          simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hPub
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hIn
        unfold NarrowOddCertificateSurveyCm.Item.row CorrectedPublicLowerDemandCm.labels
        exact (primes_len_le_factors _ _ _).trans (hInvPF it hit).1
      have hPLen : (past ++ front).length ≤ bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val := by
        simpa only [past, front, NarrowOddCertificateSurveyCm.rows, ← List.map_append, List.length_map] using hLenPF
      exact (hSumList _ (past ++ front) _ hEach).trans (Nat.mul_le_mul_right _ hPLen)
    unfold oddNarrowPairsCap; dsimp only [Function.comp_def] at hM hP ⊢; omega
  have hWinWLe : ∀ w ∈ BandTargetWindowFramesCm.windows bandJob.band ps,
      width w.tree ≤ oddNarrowBandWinW column margin (u * v) pos idx := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have hpLe := Nat.size_le_size (hKeysLe p hp)
    have h1 := window_tree_width_le (BandTargetWindowFramesCm.atKey bandJob.band p)
    have hW : (BandTargetWindowFramesCm.atKey bandJob.band p).width ≤ bandJob.band.width + bandJob.upper.size := by
      unfold BandTargetWindowFramesCm.atKey CompactSourceTemplateCm.Window.width; dsimp only; omega
    exact (show width (BandTargetWindowFramesCm.atKey bandJob.band p).tree ≤
      4 * (bandJob.band.width + bandJob.upper.size) + 60 by omega).trans (le_max_left _ _)
  have hMReqLe : Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req ≤
      oddNarrowBandMReqCap column privateRates margin mainKeysCap wideWordCap (u * v) pos idx :=
    bandRequestCap_le_explicit bandJob req _ _ _ hWTargetLe hPsLeTasks hKeysLe hWinWLe
  have hPrepWorkLe :
      let M := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi mainAll past front
      let MReq := Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req
      NarrowHistoryDenseSearchCm.dispatchPrice
        (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M mainAll past front)
        (AnchorBandBody.codeWidth req) MReq (BandTargetWindowFramesCm.windows bandJob.band ps) ≤
      oddNarrowBandPrepCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap (u * v) pos m Ucap idx := by
    let mainLenCap := 64 * wideColumns privateRates (u * v) + 64 * wideColumns privateRates (u * v) * mainKeysCap (u * v)
    let itemsCap := bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val
    let tasksCap := bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val
    let pubFrameW := itemFrameW + 12
    let MCap := oddNarrowBandMCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap (u * v) pos m Ucap idx
    let wTarget := oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap (u * v) pos idx
    let pairsLen := oddNarrowPairsCap privateRates mainKeysCap wideWordCap (u * v) idx.val
    let winW := oddNarrowBandWinW column margin (u * v) pos idx
    let MReqCap := oddNarrowBandMReqCap column privateRates margin mainKeysCap wideWordCap (u * v) pos idx
    let ctxW := width bandJob.context + width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper) + MCap + wTarget
    change NarrowHistoryDenseSearchCm.dispatchPrice _ _ _ _ ≤
      bandPrepWorkCap ctxW mainLenCap (mainFrameWCap (u * v)) itemsCap itemsCap pubFrameW
        MCap wTarget pairsLen tasksCap winW MReqCap
    refine bandPrepWorkCap_le bandJob firstLo firstHi mainAll past front
      ctxW mainLenCap (mainFrameWCap (u * v)) itemsCap itemsCap pubFrameW
      MCap wTarget pairsLen tasksCap winW MReqCap
      (by dsimp only [ctxW]; omega)
      (by dsimp only [ctxW]; omega)
      hMainAllLen hMainAllFrmW
      (by
        have h1 : past.length ≤ (pastItems ++ frontItems).length := by
          simp only [past, NarrowOddCertificateSurveyCm.rows, List.length_map, List.length_append]; omega
        exact h1.trans hLenPF)
      (by
        have h1 : front.length ≤ (pastItems ++ frontItems).length := by
          simp only [front, NarrowOddCertificateSurveyCm.rows, List.length_map, List.length_append]; omega
        exact h1.trans hLenPF)
      (fun r hr => by
        have hIn : r ∈ NarrowOddCertificateSurveyCm.rows (pastItems ++ frontItems) := by
          simpa only [past, front, NarrowOddCertificateSurveyCm.rows, List.map_append] using hr
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hIn
        exact (public_frame_width_le_of_item it).trans (Nat.add_le_add_right (hInvPF it hit).2.2.2 12))
      hDemCapLe hWTargetLe
      (by rw [emit_pairs_len_le]; exact hPairsSumLe)
      hPsLeTasks hWinWLe
      ((le_max_left _ _).trans (le_max_right _ _))
      (fun p hp => by
        have hSz := Nat.size_le_size (hKeysLe p hp)
        have h1 : width (num p) ≤ 4 * bandJob.upper.size + 1 :=
          (width_num_le_local p).trans (by omega)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
      hMReqLe hMainWrLe hPubWrLe
  have hRowsU : ∀ r ∈ bCanon.rowsGrp, width r ≤ Ucap := by
    rw [hPred.2.1]
    have go : ∀ xs : List T, ∀ r ∈ xs, width r ≤ xs.foldr (fun y acc => max acc (TreeIO.width y)) 0 := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons a tl ih =>
        intro r hr; rcases List.mem_cons.mp hr with rfl | htl
        · exact le_max_right _ _
        · exact (ih r htl).trans (le_max_left _ _)
    exact go rowsGrp
  have hOrdFit : NarrowOrdinalPlanMountCm.fits
      (max (Ucap + 3) (550 * ((m + 1).size + 2) + 300))
      (AcceptedFieldArchiveCm.accepted bCanon.outsGrp).length bCanon.rowsGrp :=
    ordFit_of_cap hRowsU bCanon.hAccLen.le
  have hPFit : Wave3GConcreteGoldenSingleBandWorkCm.SingleBandParamsFit firstLo firstHi bCanon P :=
    concreteBandParamsFit_of_pred column firstLo firstHi hPred hKeysLe
      (Ucap + 3) (max (Ucap + 3) (550 * ((m + 1).size + 2) + 300))
      (bandTasksCap privateRates mainKeysCap wideWordCap (u * v) idx.val)
      (oddNarrowBandPrepCap column privateRates margin mainKeysCap wideWordCap mainFrameWCap (u * v) pos m Ucap idx)
      (oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap (u * v) pos idx)
      (narrowSurveyOneFeeCap (u * v) L m) (narrowFrameWCap (u * v) L m)
      (fun r hr => by
        unfold NarrowAcceptedOrdinalCm.raw; rw [TreeIO.pair_width]
        have h1 := hRowsU r hr; have hNil : width T.nil = 1 := rfl; omega)
      hOrdFit hPsLeTasks hWTargetLe hPrepWorkLe
  have hPArchEq : P.archiveRoom = Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom (u * v) L := by
    unfold P oddNarrowSingleBandParamsOf Wave3GConcreteGoldenSingleBandWorkCm.SingleBandWorkParams.archiveRoom
      concreteBandWorkParams oddNarrowBandL
    simp only [max_self]; rfl
  refine ⟨P, hPFit,
    by
      unfold TPar oddNarrowTotalParamsOf; dsimp only
      exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        Wave3GConcreteGoldenSingleBandWorkCm.singleBandWorkCap
          (oddNarrowSingleBandParamsOf column privateRates margin mainKeysCap wideWordCap mainFrameWCap
            (u * v) pos m rowsGrp.length Ucap hdrW bookW i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx),
    by
      rw [hPArchEq]; unfold itemArchW oddNarrowItemArchWCap
      exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        narrowArchWCap (u * v) (oddNarrowBandL column margin (u * v) pos m Ucap i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx),
    by
      unfold itemFrameW oddNarrowItemFrameWCap
      exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        narrowFrameWCap (u * v) (oddNarrowBandL column margin (u * v) pos m Ucap i) m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx), ?_, ?_, ?_⟩
  · have hFrLen : frontItems.length ≤ bandItemsCap privateRates mainKeysCap wideWordCap (u * v) idx.val :=
      (by simp only [List.length_append] at hLenPF; omega)
    have hSt := correctedArchive_stream_len_le frontItems itemFrameW
      (fun it hit => (hInvPF it (List.mem_append_right _ hit)).2.2.2)
    unfold TPar oddNarrowTotalParamsOf; dsimp only
    exact (hSt.trans (Nat.mul_le_mul_right _ (hFrLen.trans (le_max_left _ _)))).trans
      (Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        max (bandItemsCap privateRates mainKeysCap wideWordCap (u * v) i.val)
          (bandTasksCap privateRates mainKeysCap wideWordCap (u * v) i.val * (3 * (u * v).size + 1)) *
          (itemFrameW + 13))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx))
  · intro bOut hEvid hNewLen hNewArchW
    have hNewArchL : ∀ it ∈ bOut.items, width it.job.archive.tree ≤ narrowArchWCap (u * v) L := by
      intro it hit; unfold narrowArchWCap; rw [← hPArchEq]; exact hNewArchW it hit
    have hEach : ∀ it ∈ bOut.items,
        width (CorrectedArchiveFrameCm.frame it.job) ≤ narrowFrameWCap (u * v) L m ∧
        NarrowOddCertificateSurveyCm.oneFee it ≤ narrowSurveyOneFeeCap (u * v) L m := by
      intro it hit
      obtain ⟨hFldLo, hFldHi, hBookEq, _, _⟩ := hEvid.items it hit
      obtain ⟨hSlots, slotGrp, hCntEq, hPrEq⟩ :=
        item_probe_bounds_of_savedBook setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
          it hFldLo hFldHi hBookEq
      exact item_frameW_and_oneFee_le (u * v) L m it hSlots.le hFldHi (hNewArchL it hit)
        (hCntEq ▸ (hGrpProbeCnt slotGrp).1)
        (fun j => by
          obtain ⟨j', hEq⟩ := hPrEq j
          rw [hEq]; exact (hGrpProbeCnt slotGrp).2 j')
    have hFrmLeItem : narrowFrameWCap (u * v) L m ≤ itemFrameW := by
      unfold itemFrameW oddNarrowItemFrameWCap
      exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        narrowFrameWCap (u * v) (oddNarrowBandL column margin (u * v) pos m Ucap i) m)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
    have hArchLeItem : narrowArchWCap (u * v) L ≤ itemArchW := by
      unfold itemArchW oddNarrowItemArchWCap
      exact Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        narrowArchWCap (u * v) (oddNarrowBandL column margin (u * v) pos m Ucap i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
    refine ⟨?_, ?_, fun it hit => (hEach it hit).2, fun it hit => (hEach it hit).1⟩
    · have hSt := correctedArchive_stream_len_le bOut.items itemFrameW
        (fun it hit => (hEach it hit).1.trans hFrmLeItem)
      unfold TPar oddNarrowTotalParamsOf; dsimp only
      exact (hSt.trans (Nat.mul_le_mul_right _ (hNewLen.trans (le_max_right _ _)))).trans
        (Finset.single_le_sum (f := fun i : Fin column.descending.length =>
          max (bandItemsCap privateRates mainKeysCap wideWordCap (u * v) i.val)
            (bandTasksCap privateRates mainKeysCap wideWordCap (u * v) i.val * (3 * (u * v).size + 1)) *
            (itemFrameW + 13))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx))
    · have hCert := multi_certificates_len_le_items bOut itemArchW hEvid.itemsRawEq
        (fun it hit => (hNewArchL it hit).trans hArchLeItem)
      unfold TPar oddNarrowTotalParamsOf; dsimp only
      exact (hCert.trans (Nat.mul_le_mul_right _ hNewLen)).trans
        (Finset.single_le_sum (f := fun i : Fin column.descending.length =>
          bandTasksCap privateRates mainKeysCap wideWordCap (u * v) i.val * (3 * (u * v).size + 1) *
            (5 * itemArchW + 12))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx))
  · have hInfoUEq : (HistoryOpenedBandCm.metadata bandJob mainAll past front).u = AnchorBandBody.codeWidth req := by
      unfold HistoryOpenedBandCm.metadata HistoryDemandNumberedCm.info BitTape.Packing.Survey.Before.Info.u
        AnchorBandBody.codeWidth req HistoryOpenedBandCm.requests HistoryDemandNumberedCm.requests
        CorrectedPublicLowerDemandCm.requests
      simp only [List.length_append, List.length_map]
    refine ⟨?_, ?_⟩
    · rw [TreeIO.tape_len, hInfoUEq]
      have h1 := (width_num_le_local _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.size_le_size hWTargetLe)) 1)
      unfold TPar oddNarrowTotalParamsOf; dsimp only
      exact h1.trans (Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        4 * (oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap (u * v) pos i).size + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx))
    · rw [hInfoUEq]
      have h1 := (emit_stream_len_le _ req 0).trans
        (Nat.mul_le_mul hPairsSumLe (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hWTargetLe) 3))
      unfold TPar oddNarrowTotalParamsOf; dsimp only
      exact h1.trans (Finset.single_le_sum (f := fun i : Fin column.descending.length =>
        oddNarrowPairsCap privateRates mainKeysCap wideWordCap (u * v) i.val *
          (2 * oddNarrowWTargetCap column privateRates margin mainKeysCap wideWordCap (u * v) pos i + 3))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx))

/-! ### Section 2. Split-Budget `ConcreteFibreReplayDataFixedSplit` & `buildMemberOfAndAnchorEqFixedSplit` -/

open RetainedScalarViewCm (fast)
open private copyWorkBound_preResumeBase_le_cap wireOfMixedStore_input_eq_slots
  snapshotInput_buildPostScan2_fields afterNarrowRules_groupedArchive_eq
  afterNarrowRules_recipeSource_eq mirrored_afterNarrowRecipes_eq_postScan2 map_eqRec_rows
  from Wave3GConcreteGoldenFibreCloseBridgeCm
open private list_cut_eq mkExactMemberWithScan2
  from Wave3GConcreteGoldenFibreMemberCm

namespace InRowRecoveryHelperSplit
open Wave3GConcreteGoldenDriverWorkCm
open ExpandedLedgerSurveyCm (rows)
open DescendantExpandedSparseCm (sparseAnswer)
open PrivateMixedDriverTailCm (RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open private rationalExec tag_test closeReady sources closeRead close_exec rowTag tagIsRow
  succeed scalarExec recipeExec close from PrivateMixedRecoveryTailCm
open private recipeLink queueLink from ResidentRecipeRecoveryMountCm

theorem recoveryTail_reached_bounded_split {N k C K_prop : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (readySplit : ReadySplit F f C K_prop)
    (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRowSplit C K_prop big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D)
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
    have hRecEmit := reached_fast_split big slots readySplit D.recipeCtxM D.recipeItemM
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
end InRowRecoveryHelperSplit

namespace InRowDriverTailHelperSplit
open Wave3GConcreteGoldenDriverWorkCm
open ExpandedLedgerSurveyCm (rows)
open DescendantExpandedSparseCm (sparseAnswer gateFee frameFee)
open PrivateMixedDriverTailCm (SolveFit RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open private expandedSparse_price_le from Wave3GConcreteGoldenDriverWorkCm
open PrivateMixedDriverTailCm (mark reject)
open private mountedProducer runSparse quotaPassed solverPassed tailExec tailLink mark_bank finished closed recovery from PrivateMixedDriverTailCm
open private counts from PrivateMixedSparsePortCm

private theorem expandedSparse_start_nil_zero_len_split (sp : ExpandedSparseCm.Tape) :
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

theorem driverTail_reached_bounded_split {N k C K_prop : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (readySplit : ReadySplit F f C K_prop)
    (solveFits : SolveFit l solverLimit) (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRowSplit C K_prop big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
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
            have := expandedSparse_start_nil_zero_len_split sp; omega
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
        InRowRecoveryHelperSplit.recoveryTail_reached_bounded_split big F f l p seed c slots A q solverLimit M
          qPos fair cursor ready readySplit recoverFits first later eraseCost D hFit h prod solver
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
end InRowDriverTailHelperSplit

namespace InRowBandDriverHelperSplit
open Wave3GConcreteGoldenDriverWorkCm
open PrivateMixedDriverTailCm (SolveFit RecoverFit)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open ReachedBandPrivateDriverCm (tagAt)
open ExpandedRadixRecoveryCm (drawSub)
open PrivateMixedErasureDriverCm (start ports)
open private erasureLink driverLink from PrivateMixedErasureDriverCm
open private tailLink tailPort wired aside laterClear stop from ReachedBandPrivateDriverCm

theorem continued_bounded_split {N k C K_prop : ℕ} [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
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
    (ready : BitYFlag.Ready F f C) (readySplit : ReadySplit F f C K_prop)
    (solveFits : SolveFit l solverLimit) (recoverFits : RecoverFit l p slots big M)
    (D : DriverWorkBounds)
    (hFit : DriverWorkFitInRowSplit C K_prop big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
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
    InRowDriverTailHelperSplit.driverTail_reached_bounded_split big F f l p seed c slots A q solverLimit M qPos fair cursor
      ready readySplit solveFits recoverFits first later eraseCost D hFit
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
end InRowBandDriverHelperSplit

theorem driverExec_of_wire_split_bounded {N k : ℕ} [NeZero N]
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
    (eraseCost columns K_prop solverLimit recoveryLimit budget qQuota : ℕ)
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
    (readySplit : ReadySplit F body columns K_prop)
    (solveFits : PrivateMixedDriverTailCm.SolveFit ledgerT solverLimit)
    (recoverFitsOf : Common reference ledgerT →
      PrivateMixedDriverTailCm.RecoverFit ledgerT caps slots big recoveryLimit)
    (hCommon0 : Common reference ledgerT)
    (D : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds)
    (hDriverFit : DriverWorkFitInRowSplit columns K_prop big F body ledgerT caps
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
    InRowBandDriverHelperSplit.continued_bounded_split big F body ledgerT caps seed w0.scratch slots
      budget qQuota w0.solverLimit w0.recoveryLimit positive fair 0 w0.band w0.mask w0.requests
      w0.wide w0.firstMiss w0.first w0.later w0.clear w0.readFirst w0.readLater
      w0.sameBand w0.keptBand w0.erased w0.ready readySplit w0.solveFits w0.recoverFits D hDriverFit
  exact ⟨outDriver, driverWork, hWorkLe, fun _ => hRan, hCov, hTag, hComp, hSafe⟩

structure ConcreteFibreReplayDataFixedSplit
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
    (cols0 K_prop : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (readySplit : ReadySplit (concreteFamilyOfOpened setupOut) body cols0 K_prop)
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
  hDriverFit : DriverWorkFitInRowSplit cols0 K_prop big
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

private structure Stage4SideResultFixedSplit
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

private def buildStage4SideOfMirroredFixedSplit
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
    (cols0 K_prop : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (readySplit : ReadySplit (concreteFamilyOfOpened setupOut) body cols0 K_prop)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (cfd : ConcreteFibreReplayDataFixedSplit (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 K_prop ready0 readySplit flags cMainRef cWideRef cNarRef midS t)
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
    Stage4SideResultFixedSplit pos big x.1 reference cfd.ledgerT (concreteFamilyOfOpened setupOut) body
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
  have hDrv := driverExec_of_wire_split_bounded (concreteFamilyOfOpened setupOut) body big
    reference cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0)
    cfd.scratch (nStoreOfMix mMix) (oldBandOfMix mMix) (maskStoreOfMix mMix)
    (requestsStoreOfMix mMix) (wideStoreOfMix mMix)
    (cfd.dT.firstMulti.map Multi.certificate)
    (cfd.dT.laterMulti.map Multi.certificate)
    cfd.eraseCost cols0 K_prop (concreteSolverLimit cfd.ledgerT)
    (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0))
    (u * v).size qQuota positive ((canonPair x.1).a : A u v) midS
    hCerts.1 hCerts.2.1 hCerts.2.2.1 hSameBand hKeptBand hErased ready0 readySplit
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

attribute [local irreducible] buildStage4SideOfMirroredFixedSplit

private def buildExactMemberWithLedgerFixedSplit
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
    (cols0 K_prop : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (readySplit : ReadySplit (concreteFamilyOfOpened setupOut) body cols0 K_prop)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (cfd : ConcreteFibreReplayDataFixedSplit (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 K_prop ready0 readySplit flags cMainRef cWideRef cNarRef midS t) :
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
  let r := buildStage4SideOfMirroredFixedSplit rh grh column privateRates margin kClock odd pos big s x
    hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
    receipts mRecA reference body qQuota positive cols0 K_prop ready0 readySplit columns ready flags cMainRef cWideRef cNarRef midS t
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

def buildMemberOfAndAnchorEqFixedSplit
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
    (colsRef : ℕ)
    (readyRef : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) colsRef)
    (cols0 K_prop : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0)
    (readySplit : ReadySplit (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0 K_prop)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length colsRef ≤ countCall)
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
        colsRef countCall readyRef hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      q ≤ ref.count ∧
      Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ midS.length)
    (cfdOf : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q), q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
      let ref := buildStage4ConcreteLedger big setupOut body colsRef countCall readyRef
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert
      ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
        ConcreteFibreReplayDataFixedSplit (S := S) (U := U) (W := W) (top := top) (cap := cap)
          rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
          ref body q positive cols0 K_prop ready0 readySplit flags cMainRef cWideRef cNarRef midS t)
    (hAnchorLedger : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
      (cfdOf big q positive hq (selfFibre x.1 x.2.1)).ledgerT =
        buildStage4ConcreteLedger big setupOut
          (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
            st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
          colsRef countCall readyRef hCountCall erasure wideItems
          (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
          report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert) :
    let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
    { memberOf :
        ∀ (big : 1 < u * v) (columns : ℕ)
          (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
          (q : ℕ) (positive : 0 < q),
          q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
          let ref := buildStage4ConcreteLedger big setupOut body colsRef countCall readyRef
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
          buildStage4ConcreteLedger big setupOut body colsRef countCall readyRef
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert } :=
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  ⟨fun big columns ready q positive hq t =>
    (buildExactMemberWithLedgerFixedSplit rh grh column privateRates margin kClock odd pos big s x
      hA afterA setupOut hreadA hunit hnoEarlySlot wFirst wGrouped wPrelude wFeed st1
      readyRun paidRun inputFits outputFits lo hi M minRows rowCount countCall
      hCapEq hLoEq hHiEq rowsA hCapA afterWideProbe cMainRef tailMain cWideRef cNarRef midS
      receipts hObsA hSplitA hAfterAll completedA numberedA hRecsA hPrintedA hFitsFactorA hNoFactorA
      mRecA
      (buildStage4ConcreteLedger big setupOut body colsRef countCall readyRef
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert)
      body q positive (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
      cols0 K_prop ready0 readySplit columns ready flags t (cfdOf big q positive hq t)).1,
   fun big columns ready q positive hq =>
    (buildExactMemberWithLedgerFixedSplit rh grh column privateRates margin kClock odd pos big s x
      hA afterA setupOut hreadA hunit hnoEarlySlot wFirst wGrouped wPrelude wFeed st1
      readyRun paidRun inputFits outputFits lo hi M minRows rowCount countCall
      hCapEq hLoEq hHiEq rowsA hCapA afterWideProbe cMainRef tailMain cWideRef cNarRef midS
      receipts hObsA hSplitA hAfterAll completedA numberedA hRecsA hPrintedA hFitsFactorA hNoFactorA
      mRecA
      (buildStage4ConcreteLedger big setupOut body colsRef countCall readyRef
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert)
      body q positive (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
      cols0 K_prop ready0 readySplit columns ready flags (selfFibre x.1 x.2.1)
      (cfdOf big q positive hq (selfFibre x.1 x.2.1))).2.trans (hAnchorLedger big q positive hq)⟩


end Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
