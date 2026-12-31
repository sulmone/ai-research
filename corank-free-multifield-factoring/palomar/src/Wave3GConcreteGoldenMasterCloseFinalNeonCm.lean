/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
public import Batteries.Tactic.OpenPrivate
public import ReachedSignedEvaluatorCm
public import CappedPrivateDescendantWalkCm
import all CappedPrivateDescendantWalkCm
public import BandLowerDependenciesCm
import all BandLowerDependenciesCm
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
import all ResidentAcceptedFamilyCm
import all Wave3GConcreteGoldenStage2ReadyCm
import all Wave3GConcreteGoldenMasterCloseCm
import all MixedFamilyRouteCm
import all CofinalCRTResidentContextsCm
import all CompactSourceTemplateCm
import all Wave3GConcreteGoldenStage2ReadyBaseCm

public section

set_option maxHeartbeats 12000000
set_option linter.style.haveILetI false

/-! Final end-to-end conditional Coppersmith closure:
proves `stage34_concrete_inst_full`, `subdivided_ideal_floor_data`, and
`completeFactorisation_coppersmith_conditional` on top of
`Wave3GConcreteGoldenMasterCloseFinalMid2Cm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonCm

open ReachedSignedEvaluatorCm (metadata)
open private tick from CappedPrivateDescendantWalkCm
open private rowFee from BandLowerDependenciesCm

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
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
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

/-! ### Section 3. Stage 1–4 Fibre Bill Witness & Public-Budget Closure -/

/-- `Rate 0` bound on `2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2)` via
`BitYBinary.count_rate`! -/
theorem twoPow_fieldDegrees_rate0 {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (colEq : value column.base = room.common) :
    Rate (X := X) 0 (fun N _ =>
      2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2)) := by
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    change 0 < (value column.base : ℝ)
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider, h1]
  have hMainPos : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num
  have hWidePos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hGrpPos : (0 : ℝ) < Coppersmith.kappa_u := Coppersmith.kappa_u_pos
  have hR1 : Rate (X := X) 0 (fun N _ => 2 ^ ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N) :=
    BitYBinary.count_rate hMainPos
  have hR2 : Rate (X := X) 0 (fun N _ => 2 ^ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N) :=
    BitYBinary.count_rate hWidePos
  have hR3 : Rate (X := X) 0 (fun N _ => 2 ^ ActualFieldDegree.degree Coppersmith.kappa_u N) :=
    BitYBinary.count_rate hGrpPos
  have hR4 : Rate (X := X) 0 (fun N _ =>
      4 * (2 ^ ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N +
           2 ^ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N +
           2 ^ ActualFieldDegree.degree Coppersmith.kappa_u N)) :=
    (Rate.c 4).left ((hR1.add hR2).add hR3)
  refine hR4.mono ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
  have hM : nMain N ≤ ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N := by
    unfold nMain Wave3GPrivateTenMainInputs.degree; exact Nat.sub_le _ _
  have hW : nWide (B column) N ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
    unfold nWide; exact Nat.sub_le _ _
  have hG : nGrp N ≤ ActualFieldDegree.degree Coppersmith.kappa_u N := by
    unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; exact Nat.sub_le _ _
  have hPowAdd : ∀ a : ℕ, 2 ^ (a + 2) = 4 * 2 ^ a := fun a => by rw [pow_add]; ring
  rw [hPowAdd]
  have hMaxPow : ∀ a b c : ℕ, 2 ^ max a (max b c) ≤ 2 ^ a + 2 ^ b + 2 ^ c := fun a b c => by
    rcases le_total a (max b c) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total b c with h2 | h2
      · rw [max_eq_right h2]; exact Nat.le_add_left _ _
      · rw [max_eq_left h2]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · rw [max_eq_left h1]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  calc 4 * 2 ^ max (nMain N) (max (nWide (B column) N) (nGrp N))
      ≤ 4 * (2 ^ nMain N + 2 ^ nWide (B column) N + 2 ^ nGrp N) :=
        Nat.mul_le_mul_left 4 (hMaxPow _ _ _)
    _ ≤ 4 * (2 ^ ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N +
             2 ^ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N +
             2 ^ ActualFieldDegree.degree Coppersmith.kappa_u N) :=
        Nat.mul_le_mul_left 4 (Nat.add_le_add
          (Nat.add_le_add (Nat.pow_le_pow_right (by decide) hM) (Nat.pow_le_pow_right (by decide) hW))
          (Nat.pow_le_pow_right (by decide) hG))

/-- Every rational prime-power multiplicity `pe.2` in any returned Stage-3 Wide word
`c.top p coins = some (.row w, tail)` satisfies `pe.2 ≤ max 1 (c.field.r * a.point.2).size`! -/
theorem wide_word_rat_exp_le {N : ℕ} (c : RelaxedDispatchCm.Mount N) :
    ∀ (p : ℕ) (coins tail : List Bool) (w : Word),
      c.top p coins = some (.row w, tail) →
      ∀ a ∈ w, ∀ pe ∈ a.rational, pe.2 ≤ max 1 (c.field.r * a.point.2).size := by
  have hDesc : ∀ (d : ℕ) (rows : List BitAuxiliaryNumberSchedule.Frame), rows.length ≤ d →
      ∀ (m : AuxiliaryExecutedFrame.Mode) (coins tail : List Bool) (w : Word),
        c.descend m rows coins = some (.row w, tail) →
        ∀ a ∈ w, ∀ pe ∈ a.rational, pe.2 ≤ max 1 (c.field.r * a.point.2).size := by
    intro d
    induction d with
    | zero =>
      intro rows hLen m coins tail w hHit
      have hNil : rows = [] := List.length_eq_zero_iff.mp (by omega)
      subst rows; rw [RelaxedDispatchCm.Mount.descend] at hHit; cases hHit
    | succ d ih =>
      intro rows hLen m coins tail w hHit
      cases rows with
      | nil => rw [RelaxedDispatchCm.Mount.descend] at hHit; cases hHit
      | cons R rest =>
        obtain ⟨i, rat, alg, ch, _, _, hRatOk, _, hSh, hTr⟩ :=
          RelaxedAnchorWitnessCm.frame_trace hHit
        intro a ha pe hpe
        rw [hSh] at ha
        have hChFn : ∀ a0 ∈ ch.flatten, ∀ pe0 ∈ a0.rational, pe0.2 ≤ max 1 (c.field.r * a0.point.2).size :=
          fun a0 ha0 => AuxiliaryReturnedTrace.everyJoined _ hTr
            (fun b => ∀ q ∈ b.rational, q.2 ≤ max 1 (c.field.r * b.point.2).size)
            (fun q _ wd hR x hx => by
              obtain ⟨b1, l1, hF⟩ := hR
              change RelaxedDispatchCm.Mount.children c rest q _ b1 = some (.row wd, l1) at hF
              unfold RelaxedDispatchCm.Mount.children at hF
              split_ifs at hF with hInQ
              · exact ih (BitTape.Public.lookup q rest)
                  ((BitTape.Public.suffix q rest).length_le.trans (by simp at hLen; omega))
                  (.internal q _) b1 l1 wd hF x hx
              · cases hF) a0 ha0
        have hTaskA : (BitTape.Trial.Auxiliary.task (c.job R m rest)
            (BitTape.Trial.Auxiliary.inside m) i).a ≤
            c.field.r * (BitTape.Trial.Auxiliary.task (c.job R m rest)
              (BitTape.Trial.Auxiliary.inside m) i).v.2 := by
          change BitTape.Trial.Auxiliary.left (BitTape.Trial.Auxiliary.inside m) ((c.job R m rest).job i) ≤
            c.field.r * ((c.job R m rest).job i).v.2
          have hrEq : ((c.job R m rest).job i).p.r = c.field.r := rfl
          unfold BitTape.Trial.Auxiliary.left BitTape.Trial.Auxiliary.divide
          rw [hrEq]
          split_ifs <;> first | exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _) | exact Nat.zero_le _
        have hRatBnd : ∀ q ∈ rat, q.2 ≤ (c.field.r * (BitTape.Trial.Auxiliary.task (c.job R m rest)
            (BitTape.Trial.Auxiliary.inside m) i).v.2).size := fun q hq =>
          ((multiplicity_le_size_of_accepts hRatOk).2 q hq).2.2.2.trans (Nat.size_le_size hTaskA)
        cases m with
        | source p0 =>
          dsimp only [AuxiliaryExecutedFrame.restoreHead] at ha
          rcases List.mem_cons.mp ha with rfl | hOld
          · rcases List.mem_cons.mp hpe with rfl | hRest
            · exact le_max_left _ _
            · exact (hRatBnd pe hRest).trans (le_max_right _ _)
          · exact hChFn a hOld pe hpe
        | internal q0 s0 =>
          dsimp only [AuxiliaryExecutedFrame.restoreHead] at ha
          rcases List.mem_cons.mp ha with rfl | hOld
          · exact (hRatBnd pe hpe).trans (le_max_right _ _)
          · exact hChFn a hOld pe hpe
  intro p coins tail w hHit
  unfold RelaxedDispatchCm.Mount.top at hHit
  split_ifs at hHit with hIn
  · exact hDesc _ _ le_rfl (.source p) coins tail w hHit
  · cases hHit

/-- Elementary width / entry-length bounds for `WideReachedQueueArchiveCm.Item.raw`,
`WideAuxSignedCm.rule`, and `WideNarrowHistoryCm.Job.room` in terms of `wideWordCap`! -/
theorem wideItem_raw_rule_room_le {N : ℕ}
    (it : WideReachedQueueArchiveCm.Item N)
    (lo hi ordSz primeSz wordCap : ℕ)
    (hOcc : it.occurrence = 1)
    (hOrd : it.ordinal.size ≤ ordSz)
    (hPrime : it.prime.size ≤ primeSz)
    (hWord : ∀ w, it.reply = .row w → width (BitTape.Private.Log.wordTree w) ≤ wordCap) :
    let ruleCap := (wordCap + 1) * (wordCap + 4) * (20 * wordCap + 4 * ordSz + 4 * primeSz + 81) +
      8 * primeSz + 22
    let rawCap := ruleCap + wordCap + 4 * N.size + 4 * ordSz + 4 * primeSz + 60
    let frameCap := 4 * ordSz + wordCap + 4 * primeSz + 4 * N.size +
      wordCap * wordCap * (4 * hi.size + 2) + 80
    (∀ w, it.reply = .row w →
      (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2.length ≤
        (wordCap + 1) * (wordCap + 4) ∧
      width (OrderedPhysicalPeelCm.ruleTree atomTree
        (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w)) ≤ ruleCap) ∧
    width it.raw ≤ rawCap ∧
    width (HistoryDemandSurveyCm.mainFrame lo hi (receiptOfWideItem it).record) ≤ frameCap ∧
    (WideNarrowHistoryCm.Job.mk lo hi (receiptOfWideItem it)).room ≤
      (frameCap + 1) * (frameCap + 1) * (4 * lo.size + 4 * hi.size + frameCap + 60) +
      4 * lo.size + 4 * hi.size + rawCap + frameCap + 200 := by
  intro ruleCap rawCap frameCap
  have h1Sz : (1 : ℕ).size = 1 := by decide
  have hFacTree : ∀ (fs : SmallPart.Factors),
      fs.length ≤ width (BitTape.Private.Log.factorsTree fs) ∧
      ∀ pe ∈ fs, width (T.pair (num pe.1) (num pe.2)) ≤ width (BitTape.Private.Log.factorsTree fs) := fun fs => by
    unfold BitTape.Private.Log.factorsTree
    exact ⟨listTree_length_le_width _ fs, fun pe hpe => by
      have h := listTree_elem_width_le BitTape.Private.Log.pointTree fs pe hpe
      simpa [BitTape.Private.Log.pointTree, BitYPrivate.pairTree] using h⟩
  have hAtomInfo : ∀ (w : Word), width (BitTape.Private.Log.wordTree w) ≤ wordCap →
      w.length ≤ wordCap ∧
      ∀ a ∈ w, width (BitTape.Private.Log.atomTree a) ≤ wordCap ∧
        a.rational.length ≤ wordCap ∧
        ∀ pe ∈ a.rational, pe.1.size ≤ wordCap ∧ pe.2.size ≤ wordCap := by
    intro w hw
    have hWL : w.length ≤ wordCap := (listTree_length_le_width BitTape.Private.Log.atomTree w).trans hw
    refine ⟨hWL, fun a ha => ?_⟩
    have hAW : width (BitTape.Private.Log.atomTree a) ≤ wordCap :=
      (listTree_elem_width_le BitTape.Private.Log.atomTree w a ha).trans hw
    have hRatW : width (BitTape.Private.Log.factorsTree a.rational) ≤ wordCap := by
      unfold BitTape.Private.Log.atomTree at hAW
      simp only [TreeIO.pair_width] at hAW
      omega
    have hRL : a.rational.length ≤ wordCap := (hFacTree a.rational).1.trans hRatW
    refine ⟨hAW, hRL, fun pe hpe => ?_⟩
    have hPeW : width (T.pair (num pe.1) (num pe.2)) ≤ wordCap := (hFacTree a.rational).2 pe hpe |>.trans hRatW
    rw [TreeIO.pair_width] at hPeW
    have h1 := size_le_width_num_local pe.1
    have h2 := size_le_width_num_local pe.2
    omega
  have hAtomTreeW : ∀ a : Atom, width (BitTape.Private.Log.atomTree a) ≤ wordCap →
      width (atomTree ⟨it.occurrence, it.ordinal, a⟩) ≤ wordCap + 4 * ordSz + 20 := by
    intro a ha
    unfold atomTree
    simp only [TreeIO.pair_width]
    have hO := BitTape.Genus.width_num it.ordinal
    have hF : width (num it.occurrence) ≤ 6 := by rw [hOcc]; decide
    omega
  have hEntPrime : ∀ (q m : ℕ), q.size ≤ wordCap → m.size ≤ wordCap →
      width (PhysicalSignedPeelingCm.entryTree atomTree (.inl (.prime q), -(m : ℤ))) ≤
        20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
    intro q m hq hm
    have hCode : (LiteralPublicRational.code (.prime q)).size ≤ 2 * wordCap + 4 := by
      unfold LiteralPublicRational.code RetainedColumnCodes.rational
      dsimp only
      have h1 := nat_pair_size_le 1 q
      omega
    have hLab : width (PhysicalSignedPeelingCm.label atomTree (.inl (.prime q))) ≤ 12 * wordCap + 40 := by
      unfold PhysicalSignedPeelingCm.label BitYReconstruct.keyTree
      simp only [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num (LiteralPublicRational.code (.prime q))
      have h2 := BitTape.Genus.width_num q
      have hb : width (T.bit false) ≤ 3 := by decide
      have ht : width (T.tag 1) ≤ 12 := by decide
      omega
    have hE := entryTree_width_le atomTree (12 * wordCap + 40) (wordCap + 4 * ordSz + 20) wordCap
      (.inl (.prime q), -(m : ℤ))
      (fun k hk => by cases hk; exact hLab)
      (fun _ h => by cases h)
      (by simpa using hm)
    omega
  have hRuleBnd : ∀ (w : Word), width (BitTape.Private.Log.wordTree w) ≤ wordCap →
      (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2.length ≤
        (wordCap + 1) * (wordCap + 4) ∧
      width (OrderedPhysicalPeelCm.ruleTree atomTree
        (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w)) ≤ ruleCap := by
    intro w hw
    obtain ⟨hWL, hEachA⟩ := hAtomInfo w hw
    have hFac : ∀ (fs : SmallPart.Factors),
        (∀ pe ∈ fs, pe.1.size ≤ wordCap ∧ pe.2.size ≤ wordCap) →
        (InitialMainSignedRowCm.factors 1 fs).length = fs.length ∧
        ∀ e ∈ InitialMainSignedRowCm.factors 1 fs,
          width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤
            20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      intro fs hfs
      refine ⟨by unfold InitialMainSignedRowCm.factors; exact List.length_map .., fun e he => ?_⟩
      unfold InitialMainSignedRowCm.factors at he
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp he
      obtain ⟨hp1, hp2⟩ := hfs pe hpe
      have hZ : ((1 : ℕ) : ℤ) * -(pe.2 : ℤ) = -(pe.2 : ℤ) := by ring
      rw [hZ]
      exact hEntPrime pe.1 pe.2 hp1 hp2
    have hSignW : width (PhysicalSignedPeelingCm.entryTree atomTree (.inl .sign, (1 : ℤ))) ≤
        20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      have h : width (PhysicalSignedPeelingCm.entryTree atomTree (.inl .sign, (1 : ℤ))) ≤ 50 := by decide
      omega
    have hDenW : width (PhysicalSignedPeelingCm.entryTree atomTree
        (.inl (.denominator it.occurrence), (1 : ℤ))) ≤
        20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      rw [hOcc]
      have h : width (PhysicalSignedPeelingCm.entryTree atomTree
          (.inl (.denominator 1), (1 : ℤ))) ≤ 70 := by decide
      omega
    have hAtomEnt : ∀ a : Atom, width (BitTape.Private.Log.atomTree a) ≤ wordCap →
        width (PhysicalSignedPeelingCm.entryTree atomTree
          (.inr ⟨it.occurrence, it.ordinal, a⟩, (1 : ℤ))) ≤
          20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      intro a ha
      have hE := entryTree_width_le atomTree 0 (wordCap + 4 * ordSz + 20) 1
        (.inr ⟨it.occurrence, it.ordinal, a⟩, (1 : ℤ))
        (fun _ h => by cases h)
        (fun sa hsa => by cases hsa; exact hAtomTreeW a ha)
        (by simp)
      omega
    have hOneTerms : ∀ a : Atom, width (BitTape.Private.Log.atomTree a) ≤ wordCap →
        a.rational.length ≤ wordCap →
        (∀ pe ∈ a.rational, pe.1.size ≤ wordCap ∧ pe.2.size ≤ wordCap) →
        (InitialMainSignedRowCm.terms it.occurrence it.ordinal 1 a).length ≤ wordCap + 4 ∧
        ∀ e ∈ InitialMainSignedRowCm.terms it.occurrence it.ordinal 1 a,
          width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤
            20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      intro a ha hRL hR
      obtain ⟨hFL, hFE⟩ := hFac a.rational hR
      unfold InitialMainSignedRowCm.terms
      refine ⟨by simp [hFL]; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | h1
      · exact hSignW
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hDenW
        · rcases List.mem_append.mp h2 with hF | hS
          · exact hFE e hF
          · rw [List.mem_singleton.mp hS]; exact hAtomEnt a ha
    have hWordsBnd : ∀ (ws : Word),
        (∀ a ∈ ws, width (BitTape.Private.Log.atomTree a) ≤ wordCap ∧ a.rational.length ≤ wordCap ∧
          ∀ pe ∈ a.rational, pe.1.size ≤ wordCap ∧ pe.2.size ≤ wordCap) →
        (InitialMainSignedRowCm.words it.occurrence it.ordinal 1 ws).length ≤ ws.length * (wordCap + 4) ∧
        ∀ e ∈ InitialMainSignedRowCm.words it.occurrence it.ordinal 1 ws,
          width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤
            20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      intro ws hws
      induction ws with
      | nil => simp [InitialMainSignedRowCm.words]
      | cons a tl ih =>
        obtain ⟨h1, h2, h3⟩ := hws a List.mem_cons_self
        obtain ⟨hTL, hTE⟩ := hOneTerms a h1 h2 h3
        obtain ⟨hIL, hIE⟩ := ih (fun b hb => hws b (List.mem_cons_of_mem _ hb))
        unfold InitialMainSignedRowCm.words at hIL hIE ⊢
        refine ⟨by simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega, fun e he => ?_⟩
        rw [List.flatMap_cons] at he
        rcases List.mem_append.mp he with hA | hB
        · exact hTE e hA
        · exact hIE e hB
    have hTermsBnd : (WideAuxSignedCm.terms it.occurrence it.ordinal w).length ≤
          (wordCap + 1) * (wordCap + 4) ∧
        ∀ e ∈ WideAuxSignedCm.terms it.occurrence it.ordinal w,
          width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤
            20 * wordCap + 4 * ordSz + 4 * primeSz + 80 := by
      cases w with
      | nil => simp [WideAuxSignedCm.terms]
      | cons a rest =>
        obtain ⟨h1, h2, h3⟩ := hEachA a List.mem_cons_self
        have hTailR : ∀ pe ∈ a.rational.tail, pe.1.size ≤ wordCap ∧ pe.2.size ≤ wordCap :=
          fun pe hpe => h3 pe (List.mem_of_mem_tail hpe)
        obtain ⟨hFL, hFE⟩ := hFac a.rational.tail hTailR
        obtain ⟨hWL', hWE'⟩ := hWordsBnd rest (fun b hb => hEachA b (List.mem_cons_of_mem _ hb))
        have hHeadL : (WideAuxSignedCm.headTerms it.occurrence it.ordinal a a.rational.tail).length ≤ wordCap + 4 := by
          unfold WideAuxSignedCm.headTerms
          simp only [List.length_cons, List.length_append, List.length_nil, hFL]
          have : a.rational.tail.length ≤ a.rational.length := by simp
          omega
        have hRestL : rest.length ≤ wordCap := by simp only [List.length_cons] at hWL; omega
        refine ⟨?_, ?_⟩
        · unfold WideAuxSignedCm.terms
          rw [List.length_append]
          have hM : rest.length * (wordCap + 4) ≤ wordCap * (wordCap + 4) := Nat.mul_le_mul_right _ hRestL
          calc (WideAuxSignedCm.headTerms it.occurrence it.ordinal a a.rational.tail).length +
              (InitialMainSignedRowCm.words it.occurrence it.ordinal 1 rest).length
              ≤ (wordCap + 4) + wordCap * (wordCap + 4) := Nat.add_le_add hHeadL (hWL'.trans hM)
            _ = (wordCap + 1) * (wordCap + 4) := by ring
        · intro e he
          unfold WideAuxSignedCm.terms at he
          rcases List.mem_append.mp he with hHd | hTl
          · unfold WideAuxSignedCm.headTerms at hHd
            rcases List.mem_cons.mp hHd with rfl | h1'
            · exact hSignW
            · rcases List.mem_cons.mp h1' with rfl | h2'
              · exact hDenW
              · rcases List.mem_append.mp h2' with hF | hS
                · exact hFE e hF
                · rw [List.mem_singleton.mp hS]; exact hAtomEnt a h1
          · exact hWE' e hTl
    refine ⟨hTermsBnd.1, ?_⟩
    unfold OrderedPhysicalPeelCm.ruleTree WideAuxSignedCm.rule
    have hCodeP : (LiteralPublicRational.code (.prime it.prime)).size ≤ 2 * primeSz + 4 := by
      unfold LiteralPublicRational.code RetainedColumnCodes.rational
      dsimp only
      have h1 := nat_pair_size_le 1 it.prime
      omega
    have hKeyW : width (num (LiteralPublicRational.code (.prime it.prime))) ≤ 8 * primeSz + 20 := by
      have := BitTape.Genus.width_num (LiteralPublicRational.code (.prime it.prime))
      omega
    have hWT := (wordTree_width_le atomTree (20 * wordCap + 4 * ordSz + 4 * primeSz + 80) _
      hTermsBnd.2).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hTermsBnd.1) 1)
    have hEq81 : 20 * wordCap + 4 * ordSz + 4 * primeSz + 80 + 1 =
        20 * wordCap + 4 * ordSz + 4 * primeSz + 81 := by omega
    rw [hEq81] at hWT
    change width (T.pair (num (LiteralPublicRational.code (.prime it.prime)))
      (PhysicalSignedPeelingCm.wordTree atomTree (WideAuxSignedCm.terms it.occurrence it.ordinal w))) ≤ ruleCap
    rw [TreeIO.pair_width]
    dsimp only [ruleCap]
    omega
  have hOutTreeW : width (BitTape.Private.Source.outTree it.reply) ≤ wordCap + 4 * N.size + 20 := by
    cases hRep : it.reply with
    | failed =>
      unfold BitTape.Private.Source.outTree
      dsimp only
      have : width (T.pair (T.tag 0) .nil) ≤ 20 := by decide
      omega
    | factor d hd =>
      unfold BitTape.Private.Source.outTree
      simp only [TreeIO.pair_width]
      have hdLe : d.size ≤ N.size := Nat.size_le_size (Nat.le_of_lt hd.2.1)
      have h1 := BitTape.Genus.width_num d
      have ht : width (T.tag 2) ≤ 12 := by decide
      omega
    | row w =>
      unfold BitTape.Private.Source.outTree
      simp only [TreeIO.pair_width]
      have ht : width (T.tag 1) ≤ 12 := by decide
      have hw := hWord w hRep
      omega
  have hRawW : width it.raw ≤ rawCap := by
    unfold WideReachedQueueArchiveCm.Item.raw WideAuxSignedCm.output WideAuxSourceCm.receipt
    simp only [TreeIO.pair_width]
    have hO := BitTape.Genus.width_num it.ordinal
    have hP := BitTape.Genus.width_num it.prime
    have hF : width (num it.occurrence) ≤ 6 := by rw [hOcc]; decide
    cases hRep : it.reply with
    | failed =>
      rw [hRep] at hOutTreeW
      simp only [TreeIO.nil_width]
      dsimp only [rawCap, ruleCap]
      omega
    | factor d hd =>
      rw [hRep] at hOutTreeW
      simp only [TreeIO.nil_width]
      dsimp only [rawCap, ruleCap]
      omega
    | row w =>
      simp only [TreeIO.pair_width, TreeIO.nil_width]
      have hRB := (hRuleBnd w (hWord w hRep)).2
      rw [hRep] at hOutTreeW
      dsimp only [rawCap]
      omega
  have hPrimesProps : ∀ (fs : SmallPart.Factors),
      (BandLowerDependenciesCm.primes lo hi fs).length ≤ fs.length ∧
      ∀ p ∈ BandLowerDependenciesCm.primes lo hi fs, p ≤ hi := by
    intro fs; induction fs with
    | nil => simp [BandLowerDependenciesCm.primes]
    | cons pe tl ih =>
      unfold BandLowerDependenciesCm.primes
      split_ifs with hIn
      · have hLe : pe.1 ≤ hi := by
          unfold BandLowerDependenciesCm.within at hIn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn; exact hIn.2
        refine ⟨by simp only [List.length_cons]; omega, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hLe
        · exact ih.2 p htl
      · exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩
  have hRowW : width (HistoryDemandSurveyCm.mainFrame lo hi (receiptOfWideItem it).record) ≤ frameCap := by
    unfold HistoryDemandSurveyCm.mainFrame CappedPrivateDescendantDemandCm.frame
      PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output
    simp only [TreeIO.pair_width]
    have hO := BitTape.Genus.width_num it.ordinal
    have hRec2 : (receiptOfWideItem it).record.1 = it.ordinal ∧
        (receiptOfWideItem it).record.2 = WideNarrowReceiptCm.group it.prime it.reply := ⟨rfl, rfl⟩
    rw [hRec2.1, hRec2.2]
    cases hRep : it.reply with
    | failed =>
      simp only [WideNarrowReceiptCm.group, PrivateDescendantTagsCm.keys,
        BitTape.Private.FactorScan.tree, BitYPrivate.listTree, List.foldr_nil, TreeIO.nil_width]
      have ht1 : width (T.bit false) ≤ 3 := by decide
      have ht2 : width (T.pair (T.tag 0) .nil) ≤ 20 := by decide
      dsimp only [frameCap]; omega
    | factor d hd =>
      simp only [WideNarrowReceiptCm.group, PrivateDescendantTagsCm.keys,
        BitTape.Private.FactorScan.tree, BitYPrivate.listTree, List.foldr_nil, TreeIO.pair_width, TreeIO.nil_width]
      have hdLe : d.size ≤ N.size := Nat.size_le_size (Nat.le_of_lt hd.2.1)
      have h1 := BitTape.Genus.width_num d
      have ht : width (T.tag 2) ≤ 12 := by decide
      dsimp only [frameCap]; omega
    | row w =>
      simp only [WideNarrowReceiptCm.group]
      have hw := hWord w hRep
      obtain ⟨hWL, hEachA⟩ := hAtomInfo w hw
      have hFST : width (BitTape.Private.FactorScan.tree (N := N) (.row [((it.prime, 1), w)])) ≤
          wordCap + 4 * primeSz + 40 := by
        unfold BitTape.Private.FactorScan.tree BitTape.Private.Log.recordsTree
          BitTape.Private.Log.recordTree BitTape.Private.Log.pointTree
          BitYPrivate.listTree BitYPrivate.pairTree
        simp only [List.foldr_cons, List.foldr_nil, TreeIO.pair_width, TreeIO.nil_width]
        have hP := BitTape.Genus.width_num it.prime
        have h1W : width (num 1) ≤ 6 := by decide
        have ht : width (T.tag 1) ≤ 12 := by decide
        omega
      have hKeysLen : (PrivateDescendantTagsCm.keys lo hi (N := N) (.row [((it.prime, 1), w)])).length ≤
          wordCap * wordCap := by
        unfold PrivateDescendantTagsCm.keys PrivateDescendantTagsCm.recordKeys
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        unfold PrivateDescendantTagsCm.wordKeys
        rw [List.length_flatMap]
        have hEach : ∀ a ∈ w, (BandLowerDependenciesCm.primes lo hi a.rational).length ≤ wordCap := fun a ha =>
          (hPrimesProps a.rational).1.trans (hEachA a ha).2.1
        exact (sum_list_le_mul_max (fun a : Atom => (BandLowerDependenciesCm.primes lo hi a.rational).length)
          w wordCap hEach).trans (Nat.mul_le_mul_right _ hWL)
      have hKeysW : width (BitYPrivate.listTree num
          (PrivateDescendantTagsCm.keys lo hi (N := N) (.row [((it.prime, 1), w)]))) ≤
          wordCap * wordCap * (4 * hi.size + 2) + 1 := by
        rw [listTree_width_eq_sum]
        have hEachK : ∀ p ∈ PrivateDescendantTagsCm.keys lo hi (N := N) (.row [((it.prime, 1), w)]),
            width (num p) + 1 ≤ 4 * hi.size + 2 := fun p hp => by
          unfold PrivateDescendantTagsCm.keys PrivateDescendantTagsCm.recordKeys PrivateDescendantTagsCm.wordKeys at hp
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
          obtain ⟨a, _, hpa⟩ := List.mem_flatMap.mp hp
          have hpLe := (hPrimesProps a.rational).2 p hpa
          have h1 := BitTape.Genus.width_num p
          have h2 := Nat.size_le_size hpLe
          omega
        exact Nat.add_le_add_right ((sum_list_le_mul_max _ _ _ hEachK).trans (Nat.mul_le_mul_right _ hKeysLen)) 1
      dsimp only [frameCap]; omega
  have hCostBnd : PrivateDescendantTagsCm.cost lo hi (receiptOfWideItem it).record.2 ≤
      (frameCap + 1) * (frameCap + 1) * (4 * lo.size + 4 * hi.size + frameCap + 60) := by
    have hMF := mainFee_le_of_mainFrame_width lo hi lo hi (receiptOfWideItem it).record
    unfold HistoryDemandSurveyCm.mainFee at hMF
    have hMul : width (HistoryDemandSurveyCm.mainFrame lo hi (receiptOfWideItem it).record) *
        (38 * (lo.size + hi.size) + 320) ≤
        frameCap * (38 * (lo.size + hi.size) + 320) := Nat.mul_le_mul_right _ hRowW
    have hQuad : frameCap * (38 * (lo.size + hi.size) + 320) + 88 ≤
        (frameCap + 1) * (frameCap + 1) * (4 * lo.size + 4 * hi.size + frameCap + 60) := by
      have hFC80 : 80 ≤ frameCap := by dsimp only [frameCap]; omega
      nlinarith
    omega
  refine ⟨fun w hw => hRuleBnd w (hWord w hw), hRawW, hRowW, ?_⟩
  unfold WideNarrowHistoryCm.Job.room WideNarrowHistoryCm.Job.context
    WideNarrowHistoryCm.Job.archive WideNarrowHistoryCm.Job.row WideNarrowReceiptCm.fee
  dsimp only
  have hCtx : width (BandLowerDependenciesCm.bounds lo hi) ≤ 4 * lo.size + 4 * hi.size + 4 := by
    unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
    have h1 := BitTape.Genus.width_num lo; have h2 := BitTape.Genus.width_num hi; omega
  have hArch : width (receiptOfWideItem it).signed ≤ rawCap := hRawW
  omega

/-- Deterministic `Rate 0` upper bound on `stage2FrameCap` depending ONLY on
`(column, privateRates, margin, kClock, N)` (so `oddNarrowTotalParamsOf_rate` and
`bandItemsCap_rate` apply directly without pointwise monotonicity!). -/
@[expose] def stage2MCap (column privateRates : Parameters) (margin : ℚ) (kClock N : ℕ) : ℕ :=
  if h : 0 < N then
    stage2FrameCap N (stage2ConcreteW column privateRates margin kClock N h)
      (stage2ArchWCap N)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
      (FifthOwnRationalPopulation.rationalCutoff N)
      (FifthOwnRationalPopulation.rationalCutoff N)
  else 0

theorem stage2MCap_rate0 {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base) :
    Rate (X := X) 0 (fun N _ => stage2MCap column privateRates margin kClock N) := by
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    change 0 < (value column.base : ℝ)
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider, h1]
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCeil : Rate (X := X) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) (fun N _ =>
      CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
    RetimedMainFloorSharpRateCm.units_rate hCeilPos
  obtain ⟨_, _, _, hFieldMR0, hKeyWR0, _, _⟩ :=
    stage2_poly_caps_and_DB_eventual room column privateRates margin kClock colEq
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by
    have hBcolEq : (B column : ℝ) = (room.common : ℝ) := by
      change (value column.base : ℝ) = _; exact_mod_cast colEq
    push_cast; linarith [Coppersmith.b_copp_bounds.1, room.narrowLower, room.wider, hBcolEq]
  let XPos : ℕ → Type := fun N => PLift (0 < N)
  let sOfPos : ∀ N, XPos N → MainLevelTapeNumbersCm.Input := fun N h =>
    MainCofinalLevelMountCm.query (splitQuery column privateRates margin N h.down)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
  obtain ⟨_, _, hWPos⟩ := stage2_SUW_rates hBcolSubPos sOfPos (fun _ _ => rfl) (fun _ _ => rfl)
    (Rate.c column.base.numerator.size) (Rate.c column.base.denominator.size)
    (hFieldMR0.pull (fun _ _ => ())) (hKeyWR0.pull (fun _ _ => ()))
  have hWUnit : Rate (X := X) 0 (fun N _ =>
      if h : 0 < N then stage2ConcreteW column privateRates margin kClock N h else 0) := by
    refine ⟨le_rfl, fun ε hε => ?_⟩
    filter_upwards [hWPos.2 ε hε, eventually_gt_atTop 0] with N hB hPos _
    simp only [dite_eq_left hPos]
    exact hB ⟨hPos⟩
  have hF := stage2FrameCap_rate (X := X) hWUnit stage2ArchWCap_rate0 hCeil
    rationalCutoff_rate_1100 rationalCutoff_rate_1100
  refine hF.mono (Eventually.of_forall fun N _ => ?_)
  dsimp only [stage2MCap]
  split_ifs with h
  · exact le_rfl
  · exact Nat.zero_le _

/-- `Rate 0` bound on `HistoryDemandSurveyCm.mainFrame` across BOTH `mainRecs` and `wideRecs`! -/
@[expose] def stage23MainAllFrameWCap (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    (wideWordCap : ℕ → ℕ) (N : ℕ) : ℕ :=
  stage2MCap column privateRates margin kClock N +
    (wideWordCap N + 1) * (wideWordCap N + 1) *
      (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 20) +
    100 * N.size + 400

/-- `oddNarrowItemArchWCap` and `oddNarrowItemFrameWCap` are `Rate 0`! -/
theorem oddNarrowItemArchFrame_rate0 {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ)
    (colEq : value column.base = room.common)
    (descEq : column.descending = room.parameters.descending)
    (mCap UCap : Cost X) (hMCap : Rate (13 / 100) mCap) (hU : Rate 0 UCap) :
    Rate 0 (fun N x => if h : 0 < N then oddNarrowItemArchWCap column margin N h (mCap N x) (UCap N x) else 0) ∧
    Rate 0 (fun N x => if h : 0 < N then oddNarrowItemFrameWCap column margin N h (mCap N x) (UCap N x) else 0) := by
  have hBandLRate := fun idx => oddNarrowBandL_rate room column margin colEq descEq mCap UCap hMCap hU idx
  refine ⟨(rate_finset_sum (Finset.univ : Finset (Fin column.descending.length)) le_rfl
      (fun idx N x => narrowArchWCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0))
      (fun idx _ => narrowArchWCap_rate0 (hBandLRate idx))).mono (Eventually.of_forall fun N x => by
        dsimp only [oddNarrowItemArchWCap]; split_ifs with h
        · exact Finset.sum_le_sum fun idx _ => le_rfl
        · exact Nat.zero_le _),
    (rate_finset_sum (Finset.univ : Finset (Fin column.descending.length)) le_rfl
      (fun idx N x => narrowFrameWCap N (if h : 0 < N then oddNarrowBandL column margin N h (mCap N x) (UCap N x) idx else 0) (mCap N x))
      (fun idx _ => narrowFrameWCap_rate0 (hBandLRate idx) hMCap)).mono (Eventually.of_forall fun N x => by
        dsimp only [oddNarrowItemFrameWCap]; split_ifs with h
        · exact Finset.sum_le_sum fun idx _ => le_rfl
        · exact Nat.zero_le _)⟩

/-- Bundled witness at `N` for `stage1234_fibre_bill_fits_publicBudget_eventual`!
Carries the exact Stage 1–4 objects of a fibre replay (matching `ConcreteFibreReplayDataFixedSplit`)
together with the elementary structural caps proved deterministically during replay. -/
@[expose] def encBookSlotW (N : ℕ) : ℕ :=
  width BitTape.Probe.Cache.dispatch +
    (N.size ^ 8 * (width BitTape.Probe.Cache.dispatch + (8 * ((20 * N.size ^ 6) ^ 8 + 1) + 30) + 6) + 1) +
    (6 + width BitTape.Probe.Cache.choose + 20)

structure FibreBillWitnessCore
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ) where
  -- Core & Stage 1
  u : ℕ
  v : ℕ
  hu : Fact (2 < u)
  hv : Fact (2 < v)
  odd : Odd (u * v)
  pos : 0 < u * v
  big : 1 < u * v
  s : ConcreteSetup rh grh column privateRates margin kClock odd pos
  hSc : SetupScales rh grh column kClock (u * v)
  x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
    (s.toAdmitted.before + s.toAdmitted.fresh)
  hA : History
  hT : History
  afterA : List Bool
  drawsT : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v
  coinsT : List Bool
  afterHT : List Bool
  hReadT : letI := hu; letI := hv
    (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (drawsT i)) empty).read coinsT =
        some (.complete hT, afterHT)
  setupOut : @SetupOpened rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    s.toAdmitted.before s.toAdmitted.fresh x hA afterA
  hMatch : @SetupProposalsMatched rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    s.toAdmitted.before s.toAdmitted.fresh x hA afterA setupOut
  st1 :
    let pt : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (u * v) :=
      ⟨u, v, hu, hv, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh, hSc, x, hA, afterA, setupOut⟩
    Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)
  hQSplitEq : st1.qSplit = splitQuery column privateRates margin (u * v) pos
  hPStockEq : st1.pStock = stockAuxPlan column margin (u * v) pos
  hKeyW : width st1.aKey.key ≤ stage2KeyW column kClock (u * v)
  hSeedsEq : st1.MMainSeed = MMain (u * v) ∧ st1.MWideSeed = MWide (B column) (u * v) ∧
    st1.MGrpSeed = MGrp (u * v) ∧ st1.QN = 0 ∧ st1.rN = 0 ∧ st1.QW = 0 ∧ st1.rW = 0
  hRowsMainEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    st1.rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
      setupOut.main.leafMain.coefficients setupOut.main.leafMain.field]
  hRowsWideEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    st1.rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
      setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field]
  hRowsGrpEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    st1.rowsGrp = ((setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map literalOutcomeTree
  hOutsEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    st1.outsMain = [.row setupOut.main.leafMain] ∧
    st1.outsWide = [.row setupOut.wide.leafWide] ∧
    st1.outsGrp = (setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
  hGrpCountLe : setupOut.groupedPool.aTailGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) ∧
    st1.rowsGrp.length ≤ auxGroups (u * v) * auxCount column (u * v)
  hGrpAddr : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
      a.Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)) ∧ a.r ∈ FifthIncoming.offsets (MGrp (u * v))
  hGrpCoeff : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
      ∀ j, (a.field j).natAbs ≤ u * v
  hMainCoeff : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ j, (setupOut.main.leafMain.field j).natAbs ≤ u * v
  hWideCoeff : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ j, (setupOut.wide.leafWide.field j).natAbs ≤ u * v
  hProposalTape : letI : NeZero (u * v) := ⟨pos.ne'⟩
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
  -- Stage 2
  W : ℕ
  top : ℕ
  archW : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  minRows : ℕ
  rowCount : ℕ
  rowsT : List (Row st1.qSplit.N)
  numberedA : List (Record st1.qSplit.N)
  receipts : List T
  overheadT : ℕ
  hWEq : W = stage2ConcreteW column privateRates margin kClock (u * v) pos
  hTopEq :
    let sLvl := MainCofinalLevelMountCm.query (splitQuery column privateRates margin (u * v) pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
    top = Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl (stage2FieldM column (u * v))
      (stage2KeyW column kClock (u * v))
  hArchWEq : archW = stage2ArchWCap (u * v)
  hLoEq : lo = st1.firstJob.lower
  hHiEq : hi = st1.firstJob.upper
  hMEq : M = stage2FrameCap st1.qSplit.N W archW rowsT.length lo hi
  hMinEq : minRows = Wave3GPrivateTenRows32.target (u * v)
    (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))
  hRowCntEq : rowCount = rowsT.length
  hRowsLenLe : rowsT.length ≤ PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)
  hNumLen : numberedA.length = rowsT.length
  hRcpLen : receipts.length = rowsT.length
  hRowBounds : ∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N ∧ width row.archive ≤ archW
  hFrameW : ∀ r ∈ numberedA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M
  hOutSegW : ∀ r ∈ canonicalCompleted0 rowsT numberedA,
    (Packing.segment (r.output 0 lo hi)).length ≤ M + 1 ∧
    (Packing.segment (r.receipt lo hi)).length ≤ M + 1
  hOvEq : overheadT = Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
    MainSettledSettingCm.coordinates st1.qSplit.N W (width st1.aKey.key)
    archW lo hi rowsT.length st1.aKey.s.Q st1.aKey.s.r 20
  hMainQRLe : st1.aKey.s.Q ≤ MMain (u * v) ∧ st1.aKey.s.r ≤ MMain (u * v)
  hLoHiCut : lo ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
    hi ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)
  -- Stage 3
  mPrepT : Store Tape Cell
  inpT : PostStage2Stage3Inputs (N := st1.qSplit.N) column margin mPrepT
  dT : TwoPassOddNarrowData (u * v)
  wideItems : List (WideReachedQueueArchiveCm.Item (u * v))
  hWideInp :
    inpT.qWide = qWideBase column privateRates margin (u * v) pos ∧
    inpT.xWide.row.N = u * v ∧
    inpT.xWide.row.occurrence = 1 ∧
    inpT.xWide.row.ordinal = WideAuxJobInputCm.origin rowCount (u * v) ∧
    (CofinalWideResidentGeometryCm.resident ⟨inpT.xWide, rfl⟩).d =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) (u * v) ∧
    (CofinalWideResidentGeometryCm.resident ⟨inpT.xWide, rfl⟩).S.height =
      AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) (u * v) ∧
    (WideReachedResidentRowCm.bad inpT.xWide.row).natAbs.size ≤ (u * v).size ^ 3 + 1 ∧
    inpT.xWide.row.raw = WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
      setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field ∧
    inpT.xWide.row.B = (u * v).size ∧
    inpT.xWide.row.height = MWide (B column) (u * v) ∧
    inpT.uWide = WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)) ∧
    inpT.loWide = wideTop (u * v) ∧
    inpT.hiWide = FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
    inpT.firstLoWide = lo ∧
    inpT.firstHiWide = hi ∧
    inpT.KWide = wideDemandCap lo hi (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) inpT.mainWide ∧
    inpT.mainWide.length ≤ 2 * minRows ∧
    (∀ r ∈ inpT.mainWide, TreeIO.width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M) ∧
    (st1.hqN ▸ inpT.xs1 : List (WideReachedQueueArchiveCm.Item (u * v))) = wideItems ∧
    (st1.hqN ▸ inpT.xs2 : List (WideReachedQueueArchiveCm.Item (u * v))) = wideItems ∧
    inpT.B1 = widePickCap wideItems ∧
    inpT.B2 = widePickCap wideItems ∧
    inpT.mWide CofinalPostNarrowRulesCm.historyReceipt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) inpT.mainWide).reverse ∧
    inpT.loInst = lo ∧
    inpT.hiInst = hi ∧
    inpT.roomInst = wideNarrowRoomCap inpT.loInst inpT.hiInst inpT.rsInst ∧
    (st1.hqN ▸ inpT.rsInst : List (WideNarrowReceiptCm.Receipt (u * v))) = wideItems.map receiptOfWideItem
  mainRecs : List (Record (u * v))
  hMainRecsEq : inpT.mainWide ≍ mainRecs ∧
    mainRecs.length = inpT.mainWide.length ∧
    ∀ r ∈ mainRecs, TreeIO.width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M
  hWideItemsProps :
    wideItems.length ≤ inpT.mainWide.length * M ∧
    ∀ it ∈ wideItems,
      it.occurrence = 1 ∧
      it.ordinal ≤ WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length ∧
      it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      (∀ w, it.reply = .row w → TreeIO.width (BitTape.Private.Log.wordTree w) ≤ wideWordCap (u * v))
  pastItems : List NarrowOddCertificateSurveyCm.Item
  frontItems : List NarrowOddCertificateSurveyCm.Item
  report : List Bool
  narArchCap : ℕ
  narFrmCap : ℕ
  hNarCapsEq :
    let Ucap := st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
    narArchCap = oddNarrowItemArchWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap ∧
    narFrmCap = oddNarrowItemFrameWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
  hNarWorkLe : letI : NeZero (u * v) := ⟨pos.ne'⟩
    let hdrW := TreeIO.width (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
      (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
    let bookW := TreeIO.width (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
    let Ucap := st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
    CofinalOddNarrowReachedClockCm.work inpT.narrow ≤
      Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap
        (oddNarrowTotalParamsOf column privateRates margin
          (stage2MCap column privateRates margin kClock) wideWordCap
          (stage23MainAllFrameWCap column privateRates margin kClock wideWordCap) (u * v) pos
          setupOut.groupedPool.aTailGrp.length st1.rowsGrp.length Ucap hdrW bookW)
  hNarCounts :
    let itemsCap := (column.descending.length + 1) *
      bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap (u * v)
        column.descending.length
    pastItems.length + frontItems.length ≤ itemsCap ∧
    (dT.firstMulti ++ dT.laterMulti).length ≤ itemsCap ∧
    ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) ≤ itemsCap ∧
    report.length ≤ itemsCap ∧
    dT.pastEnd = NarrowOddCertificateSurveyCm.rows pastItems ∧
    dT.frontEnd = NarrowOddCertificateSurveyCm.rows frontItems ∧
    (∀ it ∈ pastItems ++ frontItems,
      TreeIO.width it.job.archive.tree ≤ narArchCap ∧
      TreeIO.width (CorrectedArchiveFrameCm.frame it.job) ≤ narFrmCap) ∧
    (∀ m ∈ dT.firstMulti ++ dT.laterMulti,
      m.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      m.archives.length ≤ narArchCap ∧
      TreeIO.width m.source.tree ≤ narArchCap ∧
      ∀ a ∈ m.archives, TreeIO.width a.tree ≤ narArchCap)
  -- Stage 4
  src : Store Tape Cell
  mMir : Store Tape Cell
  snap : Snapshot (u * v) mMir
  ma : FieldTrace (u * v) mMir .main
  wi : FieldTrace (u * v) mMir .wide
  na : FieldTrace (u * v) mMir .narrow
  σM : ℕ
  σW : ℕ
  σN : ℕ
  roomRules : ℕ
  ref : Ledger (u * v)
  ledgerT : Ledger (u * v)
  hCommon : Common ref ledgerT
  qQuota : ℕ
  qPos : 0 < qQuota
  cols0 : ℕ
  K_prop : ℕ
  ready0 : letI : NeZero (u * v) := ⟨pos.ne'⟩
    BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0
  midS : List Bool
  scratch : ReachedRecoverStageCm.Scratch
  eraseCost : ℕ
  erasureMaxCap : ℕ
  inputMaxCap : ℕ
  mixedStepsCap : ℕ
  maxFlagCap : ℕ
  hSrcWide : src CofinalPostNarrowRulesCm.wideSource =
    OrderedPhysicalPeelCm.frames atomTree (WideReachedQueueArchiveCm.rules wideItems)
  hMirWideCert : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      Wave3GConcreteGoldenFibreCloseBridgeCm.wideCertPort =
    (PrivateCompletionDictionaryCm.frames (WideReachedQueueArchiveCm.certificates wideItems)).reverse
  hRoomRules :
    (∀ r ∈ st1.rowsGrp, TreeIO.width (NarrowAcceptedOrdinalCm.raw r) ≤ roomRules) ∧
    roomRules ≤
      (TreeIO.width (CappedPrivateDescendantWalkCm.context (u * v) lo hi st1.aKey.key rowCount) +
        narFrmCap + narArchCap + wideWordCap (u * v) + M +
        (FifthOwnRationalPopulation.rationalCutoff (u * v)).size +
        (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length +
          (column.descending.length + 1) * bandItemsCap privateRates
            (stage2MCap column privateRates margin kClock) wideWordCap (u * v) column.descending.length).size +
        (setupOut.groupedPool.aTailGrp.length + 3).size +
        (st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width (NarrowAcceptedOrdinalCm.raw y))) 0) + 200) ^ 5
  hSnapFields : letI : NeZero (u * v) := ⟨pos.ne'⟩
    let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
    σM = RetimedMainExactSetupCm.sigma (u * v) (B column) ∧
    σW = AuxiliaryPrintedScales.noise (u * v) ∧
    σN = AuxiliaryPrintedScales.noise (u * v) ∧
    snap.M = MixedResidentFamilyCm.compact setupOut.main.PMain setupOut.main.bookMain ∧
    snap.W = MixedResidentFamilyCm.compact setupOut.wide.PWide setupOut.wide.bookWide ∧
    snap.A = MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp ∧
    snap.commonLo = wideLower column (u * v) ∧
    snap.firstLo = lo ∧ snap.firstHi = hi ∧ snap.privateCount = rowCount ∧
    snap.key = st1.aKey.key ∧
    snap.past = dT.pastEnd ∧ snap.frontier = dT.frontEnd ∧
    snap.records = mainRecs ∧
    snap.seedA = (canonPair x.1).a ∧
    snap.seedModel = PrivateSharedBootCm.model
      (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (u * v) pos)))
      PrivatePlanInputCm.caps (classEquiv.symm x.1) ∧
    ma.degree = nMain (u * v) ∧ ma.Q = setupOut.main.QMain ∧ ma.r = setupOut.main.rMain ∧
    ma.cap = 1 ∧ ma.seed = WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v)) ∧
    HEq ma.outs st1.outsMain ∧ ma.rows = st1.rowsMain ∧
    wi.degree = nWide (B column) (u * v) ∧ wi.Q = 0 ∧ wi.r = 0 ∧
    wi.cap = 1 ∧ wi.seed = WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)) ∧
    HEq wi.outs st1.outsWide ∧ wi.rows = st1.rowsWide ∧
    na.degree = nGrp (u * v) ∧ na.Q = 0 ∧ na.r = 0 ∧
    na.cap = st1.rowsGrp.length ∧ na.seed = WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)) ∧
    HEq na.outs st1.outsGrp ∧ na.rows = st1.rowsGrp ∧
    mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σM (u * v) ma.degree ma.Q ma.r ma.seed) ∧
    mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => T.pair y .nil) ∧
    mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σW (u * v) wi.degree wi.Q wi.r wi.seed) ∧
    mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => T.pair y .nil) ∧
    mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σN (u * v) na.degree na.Q na.r na.seed) ∧
    mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => T.pair y .nil) ∧
    CofinalCRTResidentContextsCm.family
      (ResidentAcceptedFamilyCm.output (u * v) ma.degree (projectedPayload ma.outs ma.rows) ma.seed)
      (ResidentAcceptedFamilyCm.output (u * v) wi.degree (projectedPayload wi.outs wi.rows) wi.seed)
      (ResidentAcceptedFamilyCm.output (u * v) na.degree (projectedPayload na.outs na.rows) na.seed)
      snap.M snap.W snap.A = body ∧
    snap.countCall ≤ concreteCountCall setupOut.groupedPool.aTailGrp.length cols0
  hLedgerSpecs : letI : NeZero (u * v) := ⟨pos.ne'⟩
    qQuota = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ∧
    cols0 = concreteColsExplicit setupOut ∧
    K_prop = concretePropExplicit setupOut ∧
    scratch.index.length + scratch.limit.length + scratch.clock.length ≤ 12 * (u * v).size + 40 ∧
    ledgerT.context = .nil ∧
    ledgerT.resident.aux = .nil ∧
    ledgerT.windows.field = 0 ∧ ledgerT.windows.low = lo ∧ ledgerT.windows.high = hi ∧
    ledgerT.windows.limit = Wave3GConcreteGoldenExecInstCm.concreteWindowsLimit (u * v) big 0 lo hi ledgerT.original ∧
    ledgerT.report = report ∧
    ledgerT.resident.wide = WideReachedQueueArchiveCm.rules wideItems ∧
    ledgerT.resident.narrow = ReachedNarrowMultiRuleFramesCm.rules rowCount (dT.firstMulti ++ dT.laterMulti) ∧
    ledgerT.resident.probes.base = rowCount ∧
    ledgerT.resident.probes.wideBase = WideAuxJobInputCm.origin rowCount (u * v) ∧
    ledgerT.resident.probes.archive = dT.pastEnd ++ dT.frontEnd ∧
    TreeIO.width ledgerT.resident.probes.mixed.tree ≤
      TreeIO.width (concreteMergedBook setupOut).left.left +
      TreeIO.width (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) +
      TreeIO.width (CofinalCRTResidentContextsCm.counts .nil) + 20 ∧
    ledgerT.resident.probes.mixed.cost ≤ concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ∧
    ledgerT.original.length ≤ 2 * minRows ∧
    (∀ r ∈ ledgerT.original, TreeIO.width (r.output 0 lo hi) ≤ M ∧
      (RetainedScalarViewCm.emitted ⟨u * v, pos, 0, lo, hi, r⟩).length ≤ M + 4 * (u * v).size + 40) ∧
    (∀ r ∈ ledgerT.retained, TreeIO.width (ReachedMixedLedgerCm.Ready.raw lo hi r) ≤ M ∧
      TreeIO.width (RetainedMainSignedJobCm.identity r.source) ≤ M) ∧
    (∀ r ∈ ledgerT.records,
      r.bound = r.expanded.terms.foldr (fun e acc => max e.1.size acc) 0) ∧
    ledgerT.peelLimit = concretePeelLimit
      (WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++ ledgerT.resident.narrow)
      (DescendantExpandedSparseCm.selected ledgerT.original ledgerT.mask) ∧
    eraseCost ≤ wideErasureCostCap mainRecs.length M
      (WideReachedQueueArchiveCm.certificates wideItems).length
      ((dT.firstMulti ++ dT.laterMulti).map Multi.certificate).length
      (max ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
            (20 * wideWordCap (u * v) + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
              4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
            16 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + wideWordCap (u * v) +
            4 * (u * v).size + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size + 90)
        (4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + (narArchCap + 2) * (narArchCap + 2) + 20))
      report.length
      (erasureMCap (wideLower column (u * v)) lo hi
        (CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info (wideLower column (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs, (u * v).size⟩)
        mainRecs (WideReachedQueueArchiveCm.certificates wideItems)
        ((dT.firstMulti ++ dT.laterMulti).map Multi.certificate) report)
      (CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs, (u * v).size⟩)
      (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) 0).length ∧
    erasureMaxCap ≤ eraseCost + mainRecs.length * (M + 1) +
      (WideReachedQueueArchiveCm.certificates wideItems).length *
        ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
          (20 * wideWordCap (u * v) + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
          16 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + wideWordCap (u * v) +
          4 * (u * v).size + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size + 100) +
      ((dT.firstMulti ++ dT.laterMulti).map Multi.certificate).length *
        (4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + (narArchCap + 2) * (narArchCap + 2) + 30) +
      report.length + 200 ∧
    inputMaxCap ≤ erasureMaxCap +
      ledgerT.original.length * (M + 1) +
      (OrderedPhysicalPeelCm.frames atomTree ledgerT.resident.wide).length +
      (OrderedPhysicalPeelCm.frames atomTree ledgerT.resident.narrow).length +
      TreeIO.width ledgerT.resident.probes.mixed.tree +
      (dT.pastEnd ++ dT.frontEnd).length * (narFrmCap + 8 * (WideAuxJobInputCm.origin rowCount (u * v)).size + 40) +
        16 * (WideAuxJobInputCm.origin rowCount (u * v)).size + 200
  -- Peeling & post-peel caps (derived in Section 4 from `concretePeelLimit_le_cap` + `mainTerminalSteps_le_explicit`)
  peelBands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom))
  hPeelBands :
    let allRules := WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++ ledgerT.resident.narrow
    let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
      (setupOut.groupedPool.aTailGrp.length + 3).size) + 40
    let atomW := 4 * max M (max (wideWordCap (u * v)) narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
      8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
    let ruleMaxW := max
      ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
        (20 * wideWordCap (u * v) + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
        8 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 22)
      (((narArchCap + 1) * (narArchCap + 4) + 1) * (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) + 16 * codeSz + 200)
    let maxRuleLen := max ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4))
      ((narArchCap + 1) * (narArchCap + 4))
    let maxRuleExp := max (u * v).size (max (wideWordCap (u * v)) narArchCap) + (u * v).size + 4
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
    (∀ raw ∈ DescendantExpandedSparseCm.selected ledgerT.original ledgerT.mask,
      ∀ row, raw.sparse 0 = some row →
        TreeIO.width row.identity ≤ M ∧
        row.entries.length ≤ (M + 1) * (M + 4) ∧
        (∀ e ∈ row.entries, e.2.natAbs ≤ (u * v).size + M + 4 ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, e.1 = .inr a → TreeIO.width (atomTree a) ≤ atomW)))
  hPostPeelFlags :
    let atomW := 4 * max M (max (wideWordCap (u * v)) narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
      8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
    let maxColCodeSz := 32 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
      (max (setupOut.groupedPool.aTailGrp.length + 3).size (max (u * v).size atomW))) + 100
    let maxExpFinal := (max (u * v).size (max (wideWordCap (u * v)) narArchCap) + (u * v).size + 4) ^
      (1 + column.descending.length) * ((u * v).size + M + 4)
    let probeCntCap := (u * v).size ^ 8
    let probePrimeSzCap := (20 * (u * v).size ^ 6) ^ 8 + 1
    maxFlagCap ≤ 4 * atomW + 4 * probeCntCap + 40 ∧
    mixedStepsCap ≤ BitYProbeCount.access (setupOut.groupedPool.aTailGrp.length + 3) +
      15 * (setupOut.groupedPool.aTailGrp.length + 3).size +
      ((setupOut.groupedPool.aTailGrp.length + 3).size + (16 * atomW + 60) + probeCntCap +
        probeCntCap * probePrimeSzCap + 3) ^ MainTerminalCharacterCm.selectedOutExp +
      ((16 * atomW + 60) + (setupOut.groupedPool.aTailGrp.length + 3).size + probeCntCap + 3) ^
        Wave3GConcreteGoldenMasterCloseWorkCm.mainFrameFastExp +
      525 * maxExpFinal.size + 220 ∧
    (∀ r ∈ ref.records,
      r.expanded.terms.length ≤
        (max ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4))
          ((narArchCap + 1) * (narArchCap + 4))) ^
          (1 + column.descending.length) * ((M + 1) * (M + 4)) * (maxFlagCap + 1) ∧
      ∀ e ∈ r.expanded.terms, e.1.size ≤ maxColCodeSz)

attribute [instance] FibreBillWitnessCore.hu FibreBillWitnessCore.hv

structure FibreBillWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ)
    (N : ℕ) extends FibreBillWitnessCore rh grh room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap where
  huv : u * v = N

@[expose] instance {rh grh target g room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N}
    (w : FibreBillWitness rh grh (target := target) (g := g) room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap N) : Fact (2 < w.u) := w.hu

@[expose] instance {rh grh target g room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N}
    (w : FibreBillWitness rh grh (target := target) (g := g) room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap N) : Fact (2 < w.v) := w.hv

/-- Every prime in `HistoryDemandSurveyCm.mainKeys lo hi a` satisfies `p ≤ hi`. -/
theorem mainKeys_mem_le_hi {N : ℕ} (lo hi : ℕ) (a : Record N) :
    ∀ p ∈ HistoryDemandSurveyCm.mainKeys lo hi a, p ≤ hi := by
  have hPrimes : ∀ (fs : SmallPart.Factors), ∀ p ∈ BandLowerDependenciesCm.primes lo hi fs, p ≤ hi := by
    intro fs; induction fs with
    | nil => intro _ h; cases h
    | cons pe tl ih =>
      intro p hp; unfold BandLowerDependenciesCm.primes at hp
      split_ifs at hp with hIn
      · rcases List.mem_cons.mp hp with rfl | htl
        · unfold BandLowerDependenciesCm.within at hIn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn; exact hIn.2
        · exact ih p htl
      · exact ih p hp
  intro p hp
  unfold HistoryDemandSurveyCm.mainKeys PrivateDescendantTagsCm.keys at hp
  cases h2 : a.2 with
  | failed => rw [h2] at hp; cases hp
  | factor _ _ => rw [h2] at hp; cases hp
  | row rs =>
    rw [h2] at hp
    obtain ⟨rec, _, hrec⟩ := List.mem_flatMap.mp hp
    unfold PrivateDescendantTagsCm.wordKeys at hrec
    obtain ⟨at0, _, hat⟩ := List.mem_flatMap.mp hrec
    exact hPrimes at0.rational p hat

/-- Helper 3a: Stage-2 rates (`M`, `receipts.length`, `wMainCap`, `wRecCap`, `wPrepCap`,
`rowsT.length`, `minRows`, `lo.size`, `hi.size`, `width st1.aKey.key`, `width (saved qSplit)`)
on `FibreBillWitness`! -/
private theorem fibreBill_stage2_rates
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (_mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (_descEq : column.descending = room.parameters.descending)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (hFirst : Rate (15 / 8) wFirst) (hGrouped : Rate (15 / 8) wGrouped)
    (hPrelude : Rate (15 / 8) wPrelude) (hFeed : Rate 0 wFeed)
    (wideWordCap : ℕ → ℕ) :
    let X := FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap
    let ptOf : ∀ {N} (w : X N), Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (w.u * w.v) :=
      fun w => ⟨w.u, w.v, w.hu, w.hv, rfl, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
        w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
    Rate 0 (fun N (w : X N) => w.M) ∧
    Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.receipts.length) ∧
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := w.st1.qSplit.N)
        (wFeed (w.u * w.v) (ptOf w)) (CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi)
        (CappedPrivateDescendantBatchCm.loadPrice w.rowsT) w.rowsT.length w.overheadT w.top w.W (fuel w.st1.qSplit.N)) ∧
    Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap w.rowsT.length w.M) ∧
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      @fibreWPrepCap rh grh column privateRates margin kClock
        (wFirst (w.u * w.v) (ptOf w)) (wGrouped (w.u * w.v) (ptOf w))
        (wPrelude (w.u * w.v) (ptOf w)) (wFeed (w.u * w.v) (ptOf w))
        w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut w.st1
        w.lo w.hi w.M w.minRows w.rowsT w.numberedA w.hT) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) => w.minRows) ∧
    Rate 0 (fun N (w : X N) => w.lo.size) ∧
    Rate 0 (fun N (w : X N) => w.hi.size) ∧
    Rate 0 (fun N (w : X N) => width w.st1.aKey.key) ∧
    Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.rowsT.length) := by
  intro X ptOf
  have hPull : ∀ {r : ℝ} {f : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock)},
      Rate r f → Rate (X := X) r (fun _ w => f (w.u * w.v) (ptOf w)) := fun hf =>
    (hf.pull fun _ w => ⟨w.u, w.v, w.hu, w.hv, w.huv, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
      w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩).mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl)
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  obtain ⟨hlow, _, hBcol2425Q, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcol9508 : (9508 / 10000 : ℝ) ≤ (B column : ℝ) := hlow
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hBprivLo : (9508 / 10000 : ℝ) ≤ (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hRowsLenR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.rowsT.length) := by
    have hU : Rate (X := X) (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ))
        (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    refine (hU.widen (by push_cast; rw [hZetaEq])).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    have h1 := w.hRowsLenLe
    rw [PrivateOversamplePortsCm.ceiling_eq] at h1
    exact h1
  have hRcpLenR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.receipts.length) :=
    hRowsLenR.mono (Eventually.of_forall fun N w => le_of_eq w.hRcpLen)
  have hMinR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.minRows) := by
    have hU : Rate (X := X) (B privateRates : ℝ) (fun N _ => 32 * LatePrivateCutoffs.units (B privateRates) N) :=
      (c 32).left (RetimedMainFloorSharpRateCm.units_rate hBprivPos)
    refine hU.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rw [w.hMinEq]; exact le_rfl
  obtain ⟨_, _, _, hFieldMR0, hKeyWR0, _, _⟩ :=
    stage2_poly_caps_and_DB_eventual room column privateRates margin kClock colEq
  have hFieldMR : Rate (X := X) 0 (fun N _ => stage2FieldM column N) := hFieldMR0.pull (fun _ _ => ())
  have hKeyWR : Rate (X := X) 0 (fun N _ => stage2KeyW column kClock N) := hKeyWR0.pull (fun _ _ => ())
  have hKeyW : Rate 0 (fun N (w : X N) => width w.st1.aKey.key) :=
    hKeyWR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hKeyW)
  let sLvlOf : ∀ N, X N → MainLevelTapeNumbersCm.Input := fun N w =>
    MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.u * w.v) w.pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
  have hsN : ∀ N (w : X N), (sLvlOf N w).N = N := fun N w => w.huv
  have hsB : ∀ N (w : X N), MainLevelTapeNumbersCm.B (sLvlOf N w) = B column := fun _ _ => rfl
  obtain ⟨_, _, hWR0⟩ := stage2_SUW_rates (X := X) hBcolSubPos sLvlOf hsN hsB
    (c column.base.numerator.size) (c column.base.denominator.size) hFieldMR hKeyWR
  have hWR : Rate 0 (fun N (w : X N) => w.W) :=
    hWR0.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨w, rfl⟩
      rw [w.hWEq]; unfold stage2ConcreteW; dsimp only [sLvlOf]; exact le_rfl)
  have hArchR : Rate 0 (fun N (w : X N) => w.archW) :=
    (stage2ArchWCap_rate0 (X := X)).mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; rw [w.hArchWEq])
  -- `lo.size` and `hi.size` have `Rate 0` (since `lo ≤ hi ≤ rationalCutoff N`, which has `Rate 1100`)
  have hLoVal : Rate (1100 : ℝ) (fun N (w : X N) => w.lo) :=
    (rationalCutoff_rate_1100 (X := X)).mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hLoHiCut.1)
  have hHiVal : Rate (1100 : ℝ) (fun N (w : X N) => w.hi) :=
    (rationalCutoff_rate_1100 (X := X)).mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hLoHiCut.2)
  have hLoHiR : Rate 0 (fun N (w : X N) => w.lo.size) ∧ Rate 0 (fun N (w : X N) => w.hi.size) :=
    ⟨hLoVal.size, hHiVal.size⟩
  have hMR : Rate 0 (fun N (w : X N) => w.M) := by
    have h1 := stage2FrameCap_rate (X := X) hWR hArchR hRowsLenR hLoVal hHiVal
    refine h1.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rw [w.hMEq]
    exact le_of_eq (congrArg (fun a => stage2FrameCap a w.W w.archW w.rowsT.length w.lo w.hi) w.st1.hqN)
  have hSavedW : Rate 0 (fun N (w : X N) => width (ProbePlanNumbersCm.saved w.st1.qSplit)) := by
    refine (((c 4).left bits).add
        (c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) + 20))).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    dsimp only
    rw [w.hQSplitEq, Wave3GConcreteGoldenStage1Cm.splitQuery_saved]
    unfold EnumeratedScheduleCm.packet; rw [TreeIO.pair_width]
    have hLin : ∀ a b : ℕ, a ≤ 4 * (w.u * w.v).size + 1 →
        a + b + 1 ≤ 4 * (w.u * w.v).size + (b + 20) := fun _ _ h => by omega
    exact hLin (width (num (w.u * w.v)))
      (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin))
      (BitTape.Genus.width_num (w.u * w.v))
  have hFareR : Rate 0 (fun N (w : X N) =>
      CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi) :=
    Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate (X := X)
      (fun N w => w.st1.qSplit) (fun N w => w.st1.aKey.key) (fun N w => w.lo) (fun N w => w.hi)
      (fun N w => w.st1.hqN.trans w.huv) hSavedW hKeyW hLoHiR.1 hLoHiR.2
  have hLoadR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N (w : X N) => CappedPrivateDescendantBatchCm.loadPrice w.rowsT) := by
    have hSrcR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2)
        (fun N (w : X N) => (CappedPrivateDescendantWalkCm.source w.rowsT).length) := by
      have hDom := hRowsLenR.right (hArchR.add (c 2))
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      have h1 : ∀ rs : List (Row w.st1.qSplit.N),
          (∀ r ∈ rs, width r.archive ≤ w.archW) →
          (CappedPrivateDescendantWalkCm.source rs).length ≤ rs.length * (w.archW + 2) := by
        intro rs hrs
        unfold CappedPrivateDescendantWalkCm.source
        exact (batch_length Row.archive rs hrs).trans (Nat.mul_le_mul_left _ (by omega))
      exact h1 w.rowsT (fun r hr => (w.hRowBounds r hr).2)
    refine (((c 4).left hSrcR).add ((c 6).widen hSrcR.sign)).mono (Eventually.of_forall fun N w => ?_)
    unfold CappedPrivateDescendantBatchCm.loadPrice; omega
  have hOvR : Rate 0 (fun N (w : X N) => w.overheadT) := by
    have hMLeN : ∀ N : ℕ, 1 ≤ N → MMain N ≤ N := fun N hN1 => by
      unfold MMain Wave3GPrivateTenMainInputs.fieldHeight AuxiliaryPrintedScales.height
      apply Nat.floor_le_of_le
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N : ℝ) := by
        unfold ActualFieldDegree.degree ActualFieldDegree.rounded
        exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N - 1) / 2⌉₊ + 1)
      exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one])
    have hQSz : Rate 0 (fun N (w : X N) => w.st1.aKey.s.Q.size) :=
      bits.mono (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 w
        exact Nat.size_le_size (w.hMainQRLe.1.trans (by rw [w.huv]; exact hMLeN N hN1)))
    have hrSz : Rate 0 (fun N (w : X N) => w.st1.aKey.s.r.size) :=
      bits.mono (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 w
        exact Nat.size_le_size (w.hMainQRLe.2.trans (by rw [w.huv]; exact hMLeN N hN1)))
    have hR : Rate 0 (fun N (w : X N) => BitTape.Private.FactorScan.bound N w.W) :=
      BitTape.Private.FactorScan.bound_rate (X := X) hWR
    have hIdxB : Rate 0 (fun N (w : X N) => w.rowsT.length.size) := hRowsLenR.size
    have hLim : Rate 0 (fun N (w : X N) => w.lo.size + w.hi.size) := hLoHiR.1.add hLoHiR.2
    have hCtxB : Rate 0 (fun N (w : X N) =>
        4 * N.size + 4 * w.rowsT.length.size + width w.st1.aKey.key + 4 * (w.lo.size + w.hi.size) + 40) :=
      (((((c 4).left bits).add ((c 4).left hIdxB)).add hKeyW).add ((c 4).left hLim)).add (c 40)
    have hInB : Rate 0 (fun N (w : X N) =>
        4 * N.size + 4 * w.rowsT.length.size + width w.st1.aKey.key + w.archW + 4 * (w.lo.size + w.hi.size) + 60) :=
      ((((((c 4).left bits).add ((c 4).left hIdxB)).add hKeyW).add hArchR).add ((c 4).left hLim)).add (c 60)
    have hTagW : Rate 0 (fun N (w : X N) =>
        2 * BitTape.Private.FactorScan.bound N w.W + 4 * w.rowsT.length.size + 20) :=
      (((c 2).left hR).add ((c 4).left hIdxB)).add (c 20)
    have hSgnW : Rate 0 (fun N (w : X N) =>
        Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
          (BitTape.Private.FactorScan.bound N w.W) w.rowsT.length.size) := by
      unfold Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
      exact ((hR.left ((((c 16).left hR).add ((c 4).left hIdxB)).add (c 260))).add
        ((c 8).left hIdxB)).add (c 20)
    have hOutW : Rate 0 (fun N (w : X N) =>
        w.archW + (2 * BitTape.Private.FactorScan.bound N w.W + 4 * w.rowsT.length.size + 20) +
        Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
          (BitTape.Private.FactorScan.bound N w.W) w.rowsT.length.size + 10) :=
      ((hArchR.add hTagW).add hSgnW).add (c 10)
    have hTest : Rate 0 (fun N (w : X N) =>
        BitTape.Private.FactorScan.testPrice N w.st1.aKey.s.Q w.st1.aKey.s.r N
          (BitTape.Private.FactorScan.bound N w.W)) := by
      unfold BitTape.Private.FactorScan.testPrice
      exact ((((((bits.add hQSz).add hrSz).add bits).add hR).add (c 2)).pow _).add (c 50)
    have hVerB : Rate 0 (fun N (w : X N) =>
        20 + BitTape.Private.FactorScan.testPrice N w.st1.aKey.s.Q w.st1.aKey.s.r N
          (BitTape.Private.FactorScan.bound N w.W) + 160) :=
      ((c 20).add hTest).add (c 160)
    have hTraf : Rate 0 (fun N (w : X N) => CofinalMainSurveyWidthCm.traffic w.lo w.hi) := by
      unfold CofinalMainSurveyWidthCm.traffic
      exact ((c 38).left hLim).add (c 335)
    have hArith : Rate 0 (fun N (w : X N) =>
        BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N w.W)) := by
      unfold BitYReconstructEncounter.arith
      exact ((((hR.add (c 2)).left (((c 64).left (hR.add (c 2))).add (c 60))).add
        ((c 500).left hR)).add (c 1000))
    have hComB : Rate 0 (fun N (w : X N) =>
        BitTape.Private.FactorScan.bound N w.W * CofinalMainSurveyWidthCm.traffic w.lo w.hi + 80 +
        (BitTape.Private.FactorScan.bound N w.W *
          (2 * BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N w.W) + 2600) + 120) + 75) :=
      (((hR.left hTraf).add (c 80)).add
        ((hR.left (((c 2).left hArith).add (c 2600))).add (c 120))).add (c 75)
    have hMSlot := (((((hInB.add hKeyW).add hArchR).add hR).add ((c 4).left hIdxB)).add hVerB).add (c 50)
    have hMRow := ((((hInB.add hOutW).add hR).add ((c 4).left hIdxB)).add hComB).add (c 50)
    have hPrepFee := BitTape.Public.fee_rate (X := X) (Wave3GConcreteGoldenStage2ReadyCm.LapPriv.ledgerPrepare 0)
      ((((hCtxB.add hArchR).add (c 1)).add hInB).add (c 45))
    have hRowSusp := BitTape.Public.susp_rate (X := X) Wave3GConcreteGoldenStage2ReadyCm.RowPriv.rowPrepare
      Wave3GConcreteGoldenStage2ReadyCm.RowPriv.rowCommit hMRow
    have hSlotSusp := BitTape.Public.susp_rate (X := X) Wave3GConcreteGoldenStage2ReadyCm.SlotPriv.slotPrepare
      (Wave3GConcreteGoldenStage2ReadyCm.SlotPriv.slotCommit MainSettledSettingCm.coordinates) hMSlot
    have hScanExp : Rate 0 (fun N (w : X N) =>
        (N.size + w.W + width w.st1.aKey.key + 2) ^ BitTape.Private.FactorScan.exponent) :=
      (((bits.add hWR).add hKeyW).add (c 2)).pow _
    have hTickFee := (c 2).add (BitTape.Public.fee_rate (X := X) tick
      ((((c 2).left hCtxB).add ((c 15).left hIdxB)).add (c 50)))
    have hLapDom : Rate 0 (fun N (w : X N) =>
        Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
          N w.W (width w.st1.aKey.key) w.archW w.lo w.hi w.rowsT.length w.st1.aKey.s.Q w.st1.aKey.s.r 20) := by
      unfold Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
      exact (((((((((((((c 2).left hArchR).add ((c 2).left hCtxB)).add (c 4)).add
        (c 1)).add hPrepFee).add (c 1)).add hRowSusp).add hSlotSusp).add hScanExp).add
        (c 1)).add (hOutW.add (c 1))).add (c 1)).add hTickFee |>.add (c 2)
    refine hLapDom.mono (Eventually.of_forall fun N w =>
      le_of_eq (w.hOvEq.trans (congrArg
        (fun a => Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
          a w.W (width w.st1.aKey.key) w.archW w.lo w.hi w.rowsT.length w.st1.aKey.s.Q w.st1.aKey.s.r 20)
        (w.st1.hqN.trans w.huv))))
  have hTopFixedR : Rate (B column : ℝ) (fun N (w : X N) =>
      w.top + MainResidentFloorWorkCm.fixed w.W (fuel w.st1.qSplit.N)) := by
    have h1 := stage2Top_rate (X := X) hBcol9508 hBcol2425Q sLvlOf hsN hsB
      (c column.base.numerator.size) (c column.base.denominator.size) hFieldMR hKeyWR
    refine h1.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rw [w.hTopEq, w.hWEq, w.st1.hqN]
    unfold stage2ConcreteW; dsimp only [sLvlOf]; exact le_rfl
  have hMainCapR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := w.st1.qSplit.N)
        (wFeed (w.u * w.v) (ptOf w)) (CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi)
        (CappedPrivateDescendantBatchCm.loadPrice w.rowsT) w.rowsT.length w.overheadT w.top w.W (fuel w.st1.qSplit.N)) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    have h1 := stage2MainWorkCap_rate (X := X)
      (a := 2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (b := (B privateRates : ℝ) + (z : ℝ) / 2)
      (b_top := (B column : ℝ))
      (top := fun _ w => w.top) (W := fun _ w => w.W) (fuelC := fun N _ => fuel N)
      (by linarith) (by linarith)
      (hPull hFeed) hFareR hLoadR hRowsLenR hOvR
      (hTopFixedR.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        have hF : fuel w.st1.qSplit.N = fuel (w.u * w.v) := congrArg fuel w.st1.hqN
        dsimp only; rw [hF]))
    refine h1.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    exact le_of_eq (congrArg (fun a =>
      Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := a)
        (wFeed (w.u * w.v) (ptOf ⟨w, rfl⟩))
        (CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi)
        (CappedPrivateDescendantBatchCm.loadPrice w.rowsT) w.rowsT.length w.overheadT w.top w.W
        (fuel a)) w.st1.hqN)
  have hRecCapR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap w.rowsT.length w.M) :=
    stage2RecWorkCap_rate (X := X) hRowsLenR hMR
  have hPrepCapR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      @fibreWPrepCap rh grh column privateRates margin kClock
        (wFirst (w.u * w.v) (ptOf w)) (wGrouped (w.u * w.v) (ptOf w))
        (wPrelude (w.u * w.v) (ptOf w)) (wFeed (w.u * w.v) (ptOf w))
        w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut w.st1
        w.lo w.hi w.M w.minRows w.rowsT w.numberedA w.hT) :=
    fibreWPrepCap_rate (X := X) rh grh column privateRates z margin kClock
      zp zSmall (by linarith [hBprivLo] : (19 / 20 : ℝ) ≤ (B privateRates : ℝ)) privateSlack
      (fun _ w => w.u) (fun _ w => w.v) (fun _ w => w.hu) (fun _ w => w.hv)
      (fun _ w => w.huv) (fun _ w => w.odd) (fun _ w => w.pos)
      (fun _ w => w.s) (fun _ w => w.x) (fun _ w => w.hA) (fun _ w => w.afterA)
      (fun _ w => w.setupOut)
      (fun _ w => wFirst (w.u * w.v) (ptOf w)) (fun _ w => wGrouped (w.u * w.v) (ptOf w))
      (fun _ w => wPrelude (w.u * w.v) (ptOf w)) (fun _ w => wFeed (w.u * w.v) (ptOf w))
      (fun _ w => w.st1) (fun _ w => w.hQSplitEq) (fun _ w => w.hPStockEq)
      (fun _ w => w.lo) (fun _ w => w.hi) (fun _ w => w.M) (fun _ w => w.minRows)
      (fun _ w => w.rowsT) (fun _ w => w.numberedA) (fun _ w => w.hT)
      (fun _ w => w.drawsT) (fun _ w => w.coinsT) (fun _ w => w.afterHT) (fun _ w => w.hReadT)
      (hPull hFirst) (hPull hGrouped) (hPull hPrelude)
      hLoHiR.1 hLoHiR.2 hMR hMinR hKeyW hSavedW hRowsLenR
      (fun _ w => w.hNumLen) (fun _ w => w.hFrameW) (fun _ w => w.hOutSegW)
  exact ⟨hMR, hRcpLenR, hMainCapR, hRecCapR, hPrepCapR, hMinR, hLoHiR.1, hLoHiR.2, hKeyW, hRowsLenR⟩

/-- Helper 3b: Stage-3 rates (`wWideVal`, `wScan1Val`, `wMirVal`, `wInstVal`, `wNarVal`, `wScan2Val`)
plus shared `Rate 0` / `Rate η` / `Rate b` caps on `FibreBillWitness`! -/
private theorem fibreBill_stage3_rates
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (hSubdiv : RoomSubdivided room)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (_zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (_mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ) (hWideWordCapR : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N))
    (hMR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.M))
    (hMinR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.minRows))
    (hLoR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.lo.size))
    (hHiR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.hi.size))
    (hRowsLenR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.rowsT.length)) :
    let X := FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        w.inpT.qWide ⟨w.inpT.xWide, rfl⟩ w.inpT.uWide w.inpT.loWide w.inpT.hiWide
        w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide w.inpT.mainWide) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) =>
      WideReachedFactorReturnCm.inspectFee w.inpT.xs1 w.inpT.B1 + 1 + 3) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) =>
      3 * (w.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) =>
      CofinalWideUniformDemandAppendCm.cost w.inpT.loInst w.inpT.hiInst w.inpT.roomInst w.inpT.rsInst) ∧
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      CofinalOddNarrowReachedClockCm.work w.inpT.narrow) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) =>
      WideReachedFactorReturnCm.inspectFee w.inpT.xs2 w.inpT.B2 + 1 + 3) ∧
    Rate (13 / 100 : ℝ) (fun N (w : X N) => w.setupOut.groupedPool.aTailGrp.length) ∧
    Rate (13 / 100 : ℝ) (fun N (w : X N) => w.st1.rowsGrp.length) ∧
    Rate 0 (fun N (w : X N) => w.st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) => w.wideItems.length) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) => w.inpT.mainWide.length) ∧
    Rate 0 (fun N (w : X N) =>
      (wideWordCap N + 1) * (wideWordCap N + 4) *
        (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
        16 * (FifthOwnRationalPopulation.rationalCutoff N).size + wideWordCap N +
        4 * N.size + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size + 90) := by
  intro X
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    change 0 < (value column.base : ℝ)
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider, h1]
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hb0 : (0 : ℝ) ≤ (B privateRates : ℝ) := hBprivPos.le
  have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hAuxProdR : Rate (X := X) (13 / 100 : ℝ) (fun N _ => auxGroups N * auxCount column N) := by
    have hG : Rate (X := X) 0 (fun N _ => auxGroups N) := by
      unfold auxGroups GroupedAuxNumeralsCm.groups
      exact (c 8).left bits
    have hC : Rate (X := X) (13 / 100 : ℝ) (fun N _ => auxCount column N) := by
      have hU : Rate (X := X) ((13 / 100 : ℚ) : ℝ)
          (fun N _ => LatePrivateCutoffs.units (13 / 100 : ℚ) N) :=
        RetimedMainFloorSharpRateCm.units_rate (by norm_num)
      refine (hU.widen (by norm_num)).mono ?_
      filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (0 : ℝ)] with N hH _
      unfold auxCount LatePrivateCutoffs.units
      have hAuxLe' : (value column.auxiliaryCount : ℚ) ≤ (13 / 100 : ℚ) := by
        have hR : ((value column.auxiliaryCount : ℚ) : ℝ) ≤ ((13 / 100 : ℚ) : ℝ) := by
          push_cast; exact hAuxLe
        exact Rat.cast_le.mp hR
      exact Nat.pow_le_pow_right (by decide) (Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAuxLe' (Nat.cast_nonneg _)) (by norm_num)))
    exact hG.left hC
  have hmGrpR : Rate (13 / 100 : ℝ) (fun N (w : X N) => w.setupOut.groupedPool.aTailGrp.length) :=
    hAuxProdR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hGrpCountLe.1)
  have hRowsGrpLenR : Rate (13 / 100 : ℝ) (fun N (w : X N) => w.st1.rowsGrp.length) :=
    hAuxProdR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hGrpCountLe.2)
  have hWWCap : Rate (X := X) 0 (fun N _ => wideWordCap N) := hWideWordCapR.pull (fun _ _ => ())
  have hNMainR : Rate (X := X) 0 (fun N _ => nMain N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
        (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N h _
      unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega)
  have hNWideR : Rate (X := X) 0 (fun N _ => nWide (B column) N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually
        (δ := RetimedWideGeometryCm.degreeRate (B column))
        (by unfold RetimedWideGeometryCm.degreeRate; linarith)] with N h _
      unfold nWide at *; omega)
  have hNGrpR : Rate (X := X) 0 (fun N _ => nGrp N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
        Coppersmith.kappa_u_pos.le, eventually_gt_atTop (0 : ℕ)] with N h hPos _
      unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; omega)
  have hHeightLeN : ∀ (δ : ℝ) (N : ℕ), 1 ≤ N → AuxiliaryPrintedScales.height δ N ≤ N := fun δ N hN1 => by
    unfold AuxiliaryPrintedScales.height
    apply Nat.floor_le_of_le
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree δ N : ℝ) := by
      unfold ActualFieldDegree.degree ActualFieldDegree.rounded
      exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target δ N - 1) / 2⌉₊ + 1)
    exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one])
  have hMWideSz : Rate (X := X) 0 (fun N _ => (MWide (B column) N).size) :=
    bits.mono (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 _; exact Nat.size_le_size (hHeightLeN _ N hN1))
  have hMGrpSz : Rate (X := X) 0 (fun N _ => (MGrp N).size) :=
    bits.mono (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 _; exact Nat.size_le_size (hHeightLeN _ N hN1))
  have hMainWideLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.inpT.mainWide.length) :=
    ((c 2).left hMinR).mono (Eventually.of_forall fun _ w => w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hWideItemsLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.wideItems.length) :=
    (hMainWideLenR.right hMR).mono (Eventually.of_forall fun _ w => w.hWideItemsProps.1)
  have hRowCntR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.rowCount) :=
    hRowsLenR.mono (Eventually.of_forall fun _ w => le_of_eq w.hRowCntEq)
  have hOriginSz : Rate 0 (fun N (w : X N) => (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size) := by
    have hDom : Rate 0 (fun N (w : X N) => w.rowCount.size + N.size + w.wideItems.length.size + 10) :=
      (((hRowCntR.size.add bits).add hWideItemsLenR.size).add (c 10))
    refine hDom.mono (Eventually.of_forall fun N w => ?_)
    unfold WideAuxJobInputCm.origin
    have h1 := nat_size_add_le (w.rowCount + 2 * N) w.wideItems.length
    have h2 := nat_size_add_le w.rowCount (2 * N)
    have h3 : (2 * N).size ≤ N.size + 2 := by
      have h := BitYArithmetic.size_mul 2 N
      have : (2 : ℕ).size = 2 := by decide
      omega
    omega
  have hCutSz : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    rationalCutoff_rate_1100.size
  have hRowWCapR : Rate (X := X) 0 (fun N _ =>
      let nMax := max (nMain N) (max (nWide (B column) N) (nGrp N))
      let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10
      32 * N.size + (nMax + 6) * (16 * tBits + 16 * N.size + 60) + 200 + width BitYSetup.Field.fetch) := by
    have hNMaxR : Rate (X := X) 0 (fun N _ => max (nMain N) (max (nWide (B column) N) (nGrp N))) :=
      ((hNMainR.add hNWideR).add hNGrpR).mono (Eventually.of_forall fun _ _ => by omega)
    have hSigMainSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size) := by
      have hUB : Rate (X := X) 0 (fun N _ => (LatePrivateCutoffs.units (B column) N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      have hDom : Rate (X := X) 0 (fun N _ => 10020 * N.size + 10200 * (LatePrivateCutoffs.units (B column) N).size + 20050) :=
        (((c 10020).left bits).add ((c 10200).left hUB)).add (c 20050)
      refine hDom.mono (Eventually.of_forall fun N _ => ?_)
      unfold FiniteGaussianCost.radius RetimedMainExactSetupCm.sigma Wave3GPrivateTenMainInputs.sigma
        Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top Wave3GPrivateTenMainInputs.base
        FifthWindowCase.boxBits FifthWindowCase.topBits
      have h0 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2 * N.size ^ 10) (N.size ^ 10)
      have h1 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2) (N.size ^ 10)
      have h2 : ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2).size =
          2 * ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000) + 1 := by
        rw [← pow_mul, mul_comm, Nat.size_pow]
      have h3 := BitYArithmetic.size_pow N.size 10
      have h4 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h5 : (N.size - 5) / (2 * FifthWindowCase.kTop N) - 1 ≤ N.size :=
        (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5))
      have h6 : (5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000 ≤
          5001 * N.size + 5099 * (LatePrivateCutoffs.units (B column) N).size + 9999 :=
        (Nat.div_le_self _ _).trans (by omega)
      omega
    have hSigAuxSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size) := by
      have hDom : Rate (X := X) 0 (fun N _ => 30 * N.size + 40) := ((c 30).left bits).add (c 40)
      refine hDom.mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      unfold FiniteGaussianCost.radius AuxiliaryPrintedScales.noise
      have h0 := BitYArithmetic.size_mul (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊) (N.size ^ 10)
      have h1 := BitYArithmetic.size_pow N.size 10
      have h2 : (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊).size = ⌈Real.sqrt (N.size : ℝ)⌉₊ + 1 := Nat.size_pow
      have h3 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h4 : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hPos)
      have hc : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size :=
        Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ h4 (by decide : (2 : ℕ) ≠ 0)⟩)
      omega
    have hTBits : Rate (X := X) 0 (fun N _ =>
        max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) :=
      ((hSigMainSz.add hSigAuxSz).add (c 10)).mono (Eventually.of_forall fun _ _ => by omega)
    dsimp only
    exact ((((c 32).left bits).add ((hNMaxR.add (c 6)).left ((((c 16).left hTBits).add ((c 16).left bits)).add (c 60)))).add (c 200)).add (c (width BitYSetup.Field.fetch))
  have hFoldrLe : ∀ {α : Type} (f : α → ℕ) (xs : List α) (K : ℕ),
      (∀ y ∈ xs, f y ≤ K) → xs.foldr (fun y acc => max acc (f y)) 0 ≤ K := by
    intro α f xs K hxs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      exact max_le (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (hxs a List.mem_cons_self)
  have hUCapR : Rate 0 (fun N (w : X N) => w.st1.rowsGrp.foldr (fun y acc => max acc (width y)) 0) :=
    hRowWCapR.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨w, rfl⟩
      exact hFoldrLe width w.st1.rowsGrp _ (fun y hy => w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.1 y hy))
  -- 1. `wWideVal`: via `wide_prefix_work_rate_at_priv`!
  have hKWideR : Rate 0 (fun N (w : X N) => w.inpT.KWide) := by
    have hDom : Rate 0 (fun N (w : X N) =>
        (4 * (wideTop N).size + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 10) +
        w.inpT.mainWide.length.size +
        (w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2) +
          (w.M * (38 * ((wideTop N).size + (FifthOwnRationalPopulation.rationalCutoff N).size) + 320) + 88))) := by
      have hWT : Rate (X := X) 0 (fun N _ => (wideTop N).size) := by
        unfold wideTop
        exact (WideDirectScheduleRateCm.alphabet_rate (X := X) Coppersmith.kappa_u_pos (by norm_num : (0 : ℝ) < (103 / 100 : ℝ))).size
      exact (((((c 4).left hWT).add ((c 4).left hCutSz)).add (c 10)).add hMainWideLenR.size).add
        ((hMR.add (((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2))).add
          ((hMR.left (((c 38).left (hWT.add hCutSz)).add (c 320))).add (c 88)))
    refine hDom.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only at *
    rw [w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    unfold wideDemandCap
    have hB : width (BandLowerDependenciesCm.bounds (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))) ≤
        4 * (wideTop (w.u * w.v)).size + 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 10 := by
      unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num (wideTop (w.u * w.v))
      have h2 := BitTape.Genus.width_num (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)); omega
    have hFld := hFoldrLe
      (fun a : Record w.inpT.xWide.row.N => max (width (HistoryDemandSurveyCm.mainFrame w.lo w.hi a))
        (max (Survey.wr (HistoryDemandSurveyCm.mainKeys (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a))
          (HistoryDemandSurveyCm.mainFee (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a)))
      w.inpT.mainWide
      (w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2) +
        (w.M * (38 * ((wideTop (w.u * w.v)).size + (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size) + 320) + 88))
      (fun a ha => by
        have hFW := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha
        have hKL := (keys_len_le_mainFrame_width (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a).trans hFW
        have hWr : Survey.wr (HistoryDemandSurveyCm.mainKeys (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a) ≤
            (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2 := by
          unfold Survey.wr
          rw [listTree_width_eq_sum]
          have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a,
              width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
            have hpLe := mainKeys_mem_le_hi (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a p hp
            have h1 := BitTape.Genus.width_num p
            have h2 := Nat.size_le_size hpLe; omega
          have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
          have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
              (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega
        have hFee0 := mainFee_le_of_mainFrame_width (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a
        have hFee : HistoryDemandSurveyCm.mainFee (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a ≤
            w.M * (38 * ((wideTop (w.u * w.v)).size + (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size) + 320) + 88 :=
          hFee0.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFW) 88)
        omega)
    omega
  have hWideValR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        w.inpT.qWide ⟨w.inpT.xWide, rfl⟩ w.inpT.uWide w.inpT.loWide w.inpT.hiWide
        w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide w.inpT.mainWide) := by
    have hGeomW : Rate 0 (fun N (w : X N) => width (WideDirectContextBlockCm.payload w.inpT.xWide w.inpT.uWide)) := by
      refine (WideActualFreshSetupGeometryCm.rate (X := X) hNWideR hMWideSz).mono
        (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only at *
      unfold WideDirectContextBlockCm.payload
      have hN1 : w.inpT.xWide.row.N = w.u * w.v := w.hWideInp.2.1
      have hH1 : w.inpT.xWide.row.height = MWide (B column) (w.u * w.v) :=
        w.hWideInp.2.2.2.2.2.2.2.2.2.1
      have hU1 : w.inpT.uWide = WideActualFreshSetupGeometryCm.closure (w.u * w.v)
          (nWide (B column) (w.u * w.v)) (MWide (B column) (w.u * w.v)) :=
        w.hWideInp.2.2.2.2.2.2.2.2.2.2.1
      have hDeg1 : w.inpT.xWide.row.n = nWide (B column) (w.u * w.v) := by
        have hD := w.hWideInp.2.2.2.2.1
        have hD2 := Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin (w.u * w.v)
        change w.inpT.xWide.row.n + 2 = _ at hD
        change nWide (B column) (w.u * w.v) + 2 = _ at hD2
        omega
      rw [hN1, hDeg1, hH1, hU1]
    have hArchW : Rate 0 (fun N (w : X N) => width w.inpT.xWide.row.raw) :=
      hRowWCapR.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        rw [w.hWideInp.2.2.2.2.2.2.2.1]
        have hMem : WideLiteralSetupArchiveCm.rowTree w.setupOut.wide.leafWide.Q w.setupOut.wide.leafWide.r
            w.setupOut.wide.leafWide.coefficients w.setupOut.wide.leafWide.field ∈ w.st1.rowsWide := by
          rw [w.hRowsWideEq]; exact List.mem_cons_self
        exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.1 _ hMem)
    have hB0 : Rate 0 (fun N (w : X N) => w.inpT.xWide.row.B) :=
      bits.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; rw [w.hWideInp.2.2.2.2.2.2.2.2.1])
    have hOrd0 : Rate 0 (fun N (w : X N) => w.inpT.xWide.row.ordinal.size) :=
      hOriginSz.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; rw [w.hWideInp.2.2.2.1]
        exact Nat.size_le_size (Nat.le_add_right _ _))
    have hOcc0 : Rate 0 (fun N (w : X N) => w.inpT.xWide.row.occurrence.size) :=
      (c 2).mono (Eventually.of_forall fun N w => by
        rw [w.hWideInp.2.2.1]; decide)
    let hZW : ∀ N (w : X N), CofinalWideResidentGeometryCm.Reached N := fun N w =>
      ⟨w.inpT.xWide, w.inpT.hxN.trans (w.st1.hqN.trans w.huv)⟩
    let hMainN : ∀ N (w : X N), List (Record N) := fun N w =>
      w.huv ▸ w.mainRecs
    have hPriceEq : ∀ N (w : X N),
        CofinalWideSharpPrefixRateCm.price (wideRates column margin)
          w.inpT.qWide ⟨w.inpT.xWide, rfl⟩ w.inpT.uWide w.inpT.loWide w.inpT.hiWide
          w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide w.inpT.mainWide =
        CofinalWideSharpPrefixRateCm.price (wideRates column margin)
          w.inpT.qWide (hZW N w) w.inpT.uWide w.inpT.loWide w.inpT.hiWide
          w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide (hMainN N w) := by
      intro N w; rcases w with ⟨w, rfl⟩
      dsimp only [hZW, hMainN]
      have hCong : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (q : ProbePlanNumbersCm.Query)
          (x : WideReachedContextCodecCm.Input) (h1 : x.row.N = M₁) (h2 : x.row.N = M₂)
          (u : T) (lo hi fLo fHi K : ℕ) (m₁ : List (Record M₁)) (m₂ : List (Record M₂)),
          m₁ ≍ m₂ →
          CofinalWideSharpPrefixRateCm.price (wideRates column margin) q ⟨x, h1⟩ u lo hi fLo fHi K m₁ =
          CofinalWideSharpPrefixRateCm.price (wideRates column margin) q ⟨x, h2⟩ u lo hi fLo fHi K m₂ := by
        rintro M _ rfl q x h1 h2 u lo hi fLo fHi K m₁ m₂ hm
        cases eq_of_heq hm; rfl
      exact hCong (w.inpT.hxN.trans w.st1.hqN) w.inpT.qWide w.inpT.xWide rfl _ w.inpT.uWide w.inpT.loWide w.inpT.hiWide
        w.inpT.firstLoWide w.inpT.firstHiWide w.inpT.KWide w.inpT.mainWide w.mainRecs w.hMainRecsEq.1
    have hWP := wide_prefix_work_rate_at_priv (X := X) room column privateRates z margin
      zp mp mSmall colEq marginBase
      (fun _ w => w.inpT.qWide) hZW (fun _ w => w.inpT.uWide) hMainN
      (fun _ w => w.inpT.loWide) (fun _ w => w.inpT.hiWide)
      (fun _ w => w.inpT.firstLoWide) (fun _ w => w.inpT.firstHiWide)
      (fun _ w => w.inpT.KWide) (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)
      (fun N w => by rw [w.hWideInp.1]; exact w.huv)
      (fun N w => by
        rw [w.hWideInp.1, attach_qWideBase_eq_splitQuery]
        exact Wave3GConcreteGoldenStage1Cm.splitQuery_mainFixed column privateRates margin (w.u * w.v) w.pos)
      (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hZW] at *
        have hC : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (x : WideReachedContextCodecCm.Input)
            (h1 : x.row.N = M₁) (h2 : x.row.N = M₂),
            (CofinalWideResidentGeometryCm.resident ⟨x, h1⟩).d =
            (CofinalWideResidentGeometryCm.resident ⟨x, h2⟩).d := by
          rintro M _ rfl x h1 h2; rfl
        rw [← hC w.hWideInp.2.1 w.inpT.xWide rfl _]
        exact w.hWideInp.2.2.2.2.1)
      (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hZW] at *
        have hC : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (x : WideReachedContextCodecCm.Input)
            (h1 : x.row.N = M₁) (h2 : x.row.N = M₂),
            (CofinalWideResidentGeometryCm.resident ⟨x, h1⟩).S.height =
            (CofinalWideResidentGeometryCm.resident ⟨x, h2⟩).S.height := by
          rintro M _ rfl x h1 h2; rfl
        rw [← hC w.hWideInp.2.1 w.inpT.xWide rfl _]
        exact w.hWideInp.2.2.2.2.2.1)
      (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hZW] at *
        exact w.hWideInp.2.2.2.2.2.2.1)
      (hArchW.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl))
      (hB0.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl))
      (hMWideSz.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hZW]
        rw [w.hWideInp.2.2.2.2.2.2.2.2.2.1]))
      (hGeomW.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl))
      (hOcc0.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl))
      (hOrd0.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl))
      (Eventually.of_forall fun N w => by rw [w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.1, w.huv])
      (hMainWideLenR.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hMainN]; exact le_of_eq w.hMainRecsEq.2.1))
      hKWideR
      (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [hMainN]
        have hF := wideDemandCap_fits w.lo w.hi (wideTop (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs
        have hKeq : wideDemandCap w.lo w.hi (wideTop (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.inpT.mainWide =
            wideDemandCap w.lo w.hi (wideTop (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs := by
          have hC : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (m₁ : List (Record M₁)) (m₂ : List (Record M₂)),
              m₁ ≍ m₂ →
              wideDemandCap w.lo w.hi (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) m₁ =
              wideDemandCap w.lo w.hi (wideTop (w.u * w.v)) (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) m₂ := by
            rintro M _ rfl m₁ m₂ hm; cases eq_of_heq hm; rfl
          exact hC (w.inpT.hxN.trans w.st1.hqN) w.inpT.mainWide w.mainRecs w.hMainRecsEq.1
        rw [w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.1, w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.1,
          w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hKeq]
        exact ⟨hF.1, hF.2.1, fun y hy => ⟨(hF.2.2 y hy).1, (hF.2.2 y hy).2.1⟩⟩)
    exact hWP.mono (Eventually.of_forall fun N w => le_of_eq (hPriceEq N w))
  -- 2. Shared `wideRawCap` (`Rate 0`) and `wScan1Val`, `wScan2Val`, `wMirVal`, `wInstVal` (`Rate b`)!
  let wideRawCap : Cost X := fun N w =>
    (wideWordCap N + 1) * (wideWordCap N + 4) *
      (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
        4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
      16 * (FifthOwnRationalPopulation.rationalCutoff N).size + wideWordCap N +
      4 * N.size + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size + 90
  have hWideRawCapR : Rate 0 wideRawCap :=
    (((((((hWWCap.add (c 1)).left (hWWCap.add (c 4))).left
      (((((c 20).left hWWCap).add ((c 4).left hOriginSz)).add ((c 4).left hCutSz)).add (c 81))).add
      ((c 16).left hCutSz)).add hWWCap).add ((c 4).left bits)).add
      ((c 4).left hOriginSz)).add (c 90)
  have hEachWideRaw : ∀ N (w : X N), ∀ it ∈ w.wideItems, width it.raw ≤ wideRawCap N w := by
    intro N w it hit
    have hP := w.hWideItemsProps.2 it hit
    have hR := (wideItem_raw_rule_room_le it (wideLower column (w.u * w.v))
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
      (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
      (wideWordCap (w.u * w.v))
      hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).2.1
    dsimp only [wideRawCap]
    have h1 : wideWordCap N = wideWordCap (w.u * w.v) := congrArg wideWordCap w.huv.symm
    have h2 : WideAuxJobInputCm.origin w.rowCount N = WideAuxJobInputCm.origin w.rowCount (w.u * w.v) :=
      congrArg (WideAuxJobInputCm.origin w.rowCount) w.huv.symm
    have h3 : FifthOwnRationalPopulation.rationalCutoff N = FifthOwnRationalPopulation.rationalCutoff (w.u * w.v) :=
      congrArg FifthOwnRationalPopulation.rationalCutoff w.huv.symm
    have h4 : N.size = (w.u * w.v).size := congrArg Nat.size w.huv.symm
    rw [h1, h2, h3, h4]
    omega
  have hPickCapR : Rate 0 (fun N (w : X N) => widePickCap w.wideItems) := by
    have hDom : Rate 0 (fun N (w : X N) => wideRawCap N w + 4 * N.size + 80) :=
      (hWideRawCapR.add ((c 4).left bits)).add (c 80)
    refine hDom.mono (Eventually.of_forall fun N w => ?_)
    have hFold : ∀ xs : List (WideReachedQueueArchiveCm.Item (w.u * w.v)),
        (∀ it ∈ xs, width it.raw ≤ wideRawCap N w) →
        widePickCap xs ≤ wideRawCap N w + 4 * N.size + 80 := by
      intro xs hxs
      induction xs with
      | nil => unfold widePickCap; simp
      | cons a tl ih =>
        unfold widePickCap at ih ⊢
        simp only [List.foldr_cons]
        have h1 := hxs a List.mem_cons_self
        have h2 : width (MainFactorPickCm.saved (WideReachedFactorPickCm.pick a)) ≤ 4 * N.size + 30 := by
          cases hP : WideReachedFactorPickCm.pick a with
          | none =>
            have hN0 : width (MainFactorPickCm.saved (N := w.u * w.v) none) = 1 := rfl
            omega
          | some d =>
            change width (BitTape.Private.Capture.Slot.discovered .nil d.val) ≤ 4 * N.size + 30
            unfold BitTape.Private.Capture.Slot.discovered BitTape.Private.Capture.Slot.closed
            simp only [TreeIO.pair_width, TreeIO.nil_width]
            have hT : width (T.tag 2) ≤ 10 := by decide
            have hD : d.val.size ≤ N.size := Nat.size_le_size (d.property.2.1.le.trans_eq w.huv)
            have hW := BitTape.Genus.width_num d.val
            omega
        have h3 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        omega
    exact hFold w.wideItems (hEachWideRaw N w)
  have hWideBatchLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (batch WideReachedQueueArchiveCm.Item.raw w.wideItems).length) := by
    refine (hWideItemsLenR.right (hWideRawCapR.add (c 1))).mono (Eventually.of_forall fun N w => ?_)
    exact batch_length WideReachedQueueArchiveCm.Item.raw w.wideItems (hEachWideRaw N w)
  have hEqXs : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (xs : List (WideReachedQueueArchiveCm.Item M₁)),
      (batch WideReachedQueueArchiveCm.Item.raw (hM ▸ xs)).length =
        (batch WideReachedQueueArchiveCm.Item.raw xs).length ∧
      (hM ▸ xs).length = xs.length ∧
      WideReachedFactorReturnCm.inspectFee (hM ▸ xs) = WideReachedFactorReturnCm.inspectFee xs := by
    rintro M _ rfl xs; exact ⟨rfl, rfl, rfl⟩
  have hEqRs : ∀ {M₁ M₂ : ℕ} (hM : M₁ = M₂) (loI hiI : ℕ) (rs : List (WideNarrowReceiptCm.Receipt M₁)),
      wideNarrowRoomCap loI hiI (hM ▸ rs) = wideNarrowRoomCap loI hiI rs ∧
      (WideNarrowHistoryCm.output loI hiI (hM ▸ rs)).length =
        (WideNarrowHistoryCm.output loI hiI rs).length ∧
      (hM ▸ rs).length = rs.length ∧
      (batch WideNarrowReceiptCm.Receipt.signed (hM ▸ rs)).length =
        (batch WideNarrowReceiptCm.Receipt.signed rs).length := by
    rintro M _ rfl loI hiI rs; exact ⟨rfl, rfl, rfl, rfl⟩
  have hScan1R : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      WideReachedFactorReturnCm.inspectFee w.inpT.xs1 w.inpT.B1 + 1 + 3) := by
    have hW := Walk.price_rate (X := X) WideReachedFactorPickCm.program hPickCapR hWideItemsLenR
    refine ((((c 4).left hWideBatchLenR).add hW).add ((c 20).widen hb0)).mono (Eventually.of_forall fun N w => ?_)
    have h1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hEq1 : (batch WideReachedQueueArchiveCm.Item.raw w.inpT.xs1).length =
        (batch WideReachedQueueArchiveCm.Item.raw w.wideItems).length := by
      rw [← (hEqXs w.st1.hqN w.inpT.xs1).1, h1]
    have hEqL : w.inpT.xs1.length = w.wideItems.length := by
      rw [← (hEqXs w.st1.hqN w.inpT.xs1).2.1, h1]
    unfold WideReachedFactorReturnCm.inspectFee
    rw [hEq1, hEqL, w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    generalize Walk.price WideReachedFactorPickCm.program (widePickCap w.wideItems) w.wideItems.length = wp
    omega
  have hScan2R : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      WideReachedFactorReturnCm.inspectFee w.inpT.xs2 w.inpT.B2 + 1 + 3) :=
    hScan1R.mono (Eventually.of_forall fun N w => by
      have h1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hB1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hB2 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hFeeEq : WideReachedFactorReturnCm.inspectFee w.inpT.xs2 =
          WideReachedFactorReturnCm.inspectFee w.inpT.xs1 := by
        rw [← (hEqXs w.st1.hqN w.inpT.xs2).2.2, ← (hEqXs w.st1.hqN w.inpT.xs1).2.2, h1, h2]
      rw [hFeeEq, hB1, hB2])
  have hMirR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      3 * (w.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4) := by
    refine (((c 3).left (hMainWideLenR.right (hMR.add (c 1)))).add ((c 4).widen hb0)).mono
      (Eventually.of_forall fun N w => ?_)
    rw [w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, List.length_reverse]
    have hB := batch_length (HistoryDemandSurveyCm.mainFrame w.lo w.hi) w.inpT.mainWide
      w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hInstR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      CofinalWideUniformDemandAppendCm.cost w.inpT.loInst w.inpT.hiInst w.inpT.roomInst w.inpT.rsInst) := by
    let frameCap : Cost X := fun N w =>
      4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
        wideWordCap N + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size +
        4 * N.size + wideWordCap N * wideWordCap N * (4 * w.hi.size + 2) + 80
    have hFrameCapR : Rate 0 frameCap :=
      ((((((c 4).left hOriginSz).add hWWCap).add ((c 4).left hCutSz)).add ((c 4).left bits)).add
        ((hWWCap.left hWWCap).left (((c 4).left hHiR).add (c 2)))).add (c 80)
    let roomCap : Cost X := fun N w =>
      (frameCap N w + 1) * (frameCap N w + 1) *
        (4 * w.lo.size + 4 * w.hi.size + frameCap N w + 60) +
      4 * w.lo.size + 4 * w.hi.size +
      wideRawCap N w + frameCap N w + 200
    have hRoomCapR : Rate 0 roomCap :=
      (((((((hFrameCapR.add (c 1)).left (hFrameCapR.add (c 1))).left
        (((((c 4).left hLoR).add ((c 4).left hHiR)).add hFrameCapR).add (c 60))).add
        ((c 4).left hLoR)).add ((c 4).left hHiR)).add hWideRawCapR).add hFrameCapR).add (c 200)
    have hRoomLe : ∀ N (w : X N), w.inpT.roomInst ≤ roomCap N w := by
      intro N w
      rcases w with ⟨w, rfl⟩; dsimp only
      have h1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ← (hEqRs w.st1.hqN w.inpT.loInst w.inpT.hiInst w.inpT.rsInst).1,
        h1,
        w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold wideNarrowRoomCap
      refine hFoldrLe _ _ _ (fun r hr => ?_)
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hr
      have hP := w.hWideItemsProps.2 it hit
      have hRR := (wideItem_raw_rule_room_le it w.lo w.hi
        (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
        (wideWordCap (w.u * w.v))
        hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).2.2.2
      have hRawLe :
          ((wideWordCap (w.u * w.v) + 1) * (wideWordCap (w.u * w.v) + 4) *
              (20 * wideWordCap (w.u * w.v) +
                4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size +
                4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 81) +
            8 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 22) +
          wideWordCap (w.u * w.v) + 4 * (w.u * w.v).size +
          4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 60 ≤
          wideRawCap (w.u * w.v) ⟨w, rfl⟩ := by
        dsimp only [wideRawCap]; omega
      exact hRR.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hRawLe _) _) 200)
    have hFeeR : Rate 0 (fun N (w : X N) => CofinalWideUniformHistoryCm.writer.fee w.inpT.roomInst) :=
      (CofinalWideUniformHistoryCm.writer.fee_rate (X := X) hRoomCapR).mono (Eventually.of_forall fun N w =>
        Wave3GConcreteGoldenSingleBandWorkBaseCm.emits_fee_mono CofinalWideUniformHistoryCm.writer (hRoomLe N w))
    have hWalkR := Walk.price_rate (X := X) CofinalWideUniformHistoryCm.writer.code hFeeR hWideItemsLenR
    have hOutLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (WideNarrowHistoryCm.output w.inpT.loInst w.inpT.hiInst w.inpT.rsInst).length) := by
      refine (hWideItemsLenR.right (hFrameCapR.add (c 1))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩
      have h1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [← (hEqRs w.st1.hqN w.inpT.loInst w.inpT.hiInst w.inpT.rsInst).2.1,
        h1,
        w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold WideNarrowHistoryCm.output
      have hB := batch_length (HistoryDemandSurveyCm.mainFrame w.lo w.hi)
        ((w.wideItems.map receiptOfWideItem).map WideNarrowReceiptCm.Receipt.record)
        (fun rec hrec => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrec
          obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hr
          have hP := w.hWideItemsProps.2 it hit
          exact (wideItem_raw_rule_room_le it w.lo w.hi
            (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
            (wideWordCap (w.u * w.v))
            hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).2.2.1)
      simpa only [List.length_map] using hB
    have hCtxLenR : Rate 0 (fun N (w : X N) =>
        (tape (BandLowerDependenciesCm.bounds w.lo w.hi)).length) := by
      refine ((((c 4).left hLoR).add ((c 4).left hHiR)).add (c 10)).mono (Eventually.of_forall fun N w => ?_)
      rw [TreeIO.tape_len]; unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num w.lo
      have h2 := BitTape.Genus.width_num w.hi; omega
    refine (((((c 4).left hWideBatchLenR).add (((c 4).left hCtxLenR).widen hb0)).add hWalkR).add
        hOutLenR |>.add ((c 30).widen hb0)).mono (Eventually.of_forall fun N w => ?_)
    have h1 := w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hRsLen : w.inpT.rsInst.length = w.wideItems.length := by
      rw [← (hEqRs w.st1.hqN w.inpT.loInst w.inpT.hiInst w.inpT.rsInst).2.2.1, h1, List.length_map]
    have hBytes : (batch WideNarrowReceiptCm.Receipt.signed w.inpT.rsInst).length =
        (batch WideReachedQueueArchiveCm.Item.raw w.wideItems).length := by
      rw [← (hEqRs w.st1.hqN w.inpT.loInst w.inpT.hiInst w.inpT.rsInst).2.2.2, h1]
      have h2 := congrArg List.length (Wave3GConcreteGoldenWideExecBridgeCm.batch_receiptOfWideItem_signed w.wideItems)
      simpa only [List.length_reverse] using h2
    unfold CofinalWideUniformDemandAppendCm.cost
    dsimp only
    rw [hBytes, hRsLen]
    have hLoEqI : w.inpT.loInst = w.lo :=
      w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hHiEqI : w.inpT.hiInst = w.hi :=
      w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCtxEq : (tape (BandLowerDependenciesCm.bounds w.inpT.loInst w.inpT.hiInst)).length =
        (tape (BandLowerDependenciesCm.bounds w.lo w.hi)).length := by rw [hLoEqI, hHiEqI]
    rw [hCtxEq]
    generalize Walk.price CofinalWideUniformHistoryCm.writer.code
      (CofinalWideUniformHistoryCm.writer.fee w.inpT.roomInst) w.wideItems.length = wp
    omega
  -- 3. `wNarVal`: via our `oddNarrowTotalParamsOf_rate`!
  have hNarR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      CofinalOddNarrowReachedClockCm.work w.inpT.narrow) := by
    have hHdrW : Rate (X := X) 0 (fun N _ =>
        width (CompactSourceArchivePlanCm.savedHeader N (nGrp N) 0 0
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N)))) := by
      have hP := WideActualFreshSetupGeometryCm.rate hNGrpR hMGrpSz
      have hClo : Rate (X := X) 0 (fun N _ => width (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))) :=
        hP.mono (Eventually.of_forall fun N _ => by
          have h1 : width (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N)) ≤
              width (FreshSetupPacketCm.payload N (nGrp N) (MGrp N) 1
                (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))) := by
            unfold FreshSetupPacketCm.payload AddressPoolCm.seed
            simp only [TreeIO.pair_width]; omega
          exact h1)
      refine (((((c 160).left bits).add ((c 8).left hNGrpR.size)).add hClo).add (c 120)).mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPosN _
      unfold CompactSourceArchivePlanCm.savedHeader SharedSlotTapeCm.header
        BitTape.ScanReader.buffer BitYGaussian.settings BitYGaussian.params
      simp only [TreeIO.pair_width]
      have a1 := BitTape.Genus.width_num N
      have a2 := BitTape.Genus.width_num (nGrp N)
      have a3 := BitTape.Genus.width_num (N.size ^ 3)
      have a4 := BitTape.Genus.width_num (N.size ^ 2)
      have a5 := BitTape.Genus.width_num (SharedRootDrawCm.noise N)
      have a6 := BitTape.Genus.width_num N.size
      have a7 := BitTape.Genus.width_num (N.size ^ 24)
      have a8 := BitTape.Genus.width_num (nGrp N + 2)
      have hHV : width (BitYSetup.Field.headValue 0 0) ≤ 30 := by decide
      have hB0 : width (T.bits [].reverse) = 1 := rfl
      have hSzS : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have hSz2 : (N.size ^ 2).size ≤ 2 * N.size + 1 :=
        (BitYArithmetic.size_pow N.size 2).trans (by omega)
      have hSz3 : (N.size ^ 3).size ≤ 3 * N.size + 1 :=
        (BitYArithmetic.size_pow N.size 3).trans (by omega)
      have hSz24 : (N.size ^ 24).size ≤ 24 * N.size + 1 :=
        (BitYArithmetic.size_pow N.size 24).trans (by omega)
      have hSzN2 : (nGrp N + 2).size ≤ (nGrp N).size + 3 := by
        have hA := nat_size_add_le (nGrp N) 2
        have h2 : (2 : ℕ).size = 2 := by decide
        omega
      have hSzNoise : (SharedRootDrawCm.noise N).size ≤ N.size + 1 := by
        have h1 : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hPosN)
        have h0 : (0 : ℝ) ≤ (N.size : ℝ) := Nat.cast_nonneg _
        have hc : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size :=
          Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨h0, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0)⟩)
        unfold SharedRootDrawCm.noise AuxiliaryPrintedScales.noise; rw [Nat.size_pow]; omega
      omega
    have hBookW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
        letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        width (Wave3GCompactProbeMount.encoded w.setupOut.groupedProbe.PGrp (some w.setupOut.groupedProbe.bookGrp))) := by
      have hUnit : Rate (X := X) 0 (fun N _ => encBookSlotW N) :=
        ((c (width BitTape.Probe.Cache.dispatch)).add
          (((bits.pow 8).left (((c (width BitTape.Probe.Cache.dispatch)).add
            (((c 8).left ((((c 20).left (bits.pow 6)).pow 8).add (c 1))).add (c 30))).add (c 6))).add (c 1))).add
          (c (6 + width BitTape.Probe.Cache.choose + 20))
      refine ((hmGrpR.add ((c 1).widen (by norm_num))).right hUnit).mono
        (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩
          exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hMCapR : Rate (X := X) 0 (fun N _ => stage2MCap column privateRates margin kClock N) :=
      stage2MCap_rate0 room column privateRates z margin kClock zp colEq privateSlack marginBase
    have hMainAllFrmR : Rate (X := X) 0 (fun N _ =>
        stage23MainAllFrameWCap column privateRates margin kClock wideWordCap N) :=
      ((hMCapR.add (((hWWCap.add (c 1)).left (hWWCap.add (c 1))).left
        (((c 4).left hCutSz).add (c 20)))).add ((c 100).left bits)).add (c 400)
    have hONR := oddNarrowTotalParamsOf_rate (X := X) room hSubdiv column privateRates z margin
      zp colEq auxColEq descEq marginBase
      (stage2MCap column privateRates margin kClock) wideWordCap
      (stage23MainAllFrameWCap column privateRates margin kClock wideWordCap) hMCapR
      (hWideWordCapR.pull (fun _ _ => ())) hMainAllFrmR
      (fun _ w => w.setupOut.groupedPool.aTailGrp.length)
      (fun _ w => w.st1.rowsGrp.length)
      (fun _ w => w.st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0)
      (fun N _ => TreeIO.width (CompactSourceArchivePlanCm.savedHeader N (nGrp N) 0 0
        (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))))
      (fun _ w => letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        TreeIO.width (Wave3GCompactProbeMount.encoded w.setupOut.groupedProbe.PGrp (some w.setupOut.groupedProbe.bookGrp)))
      hmGrpR hRowsGrpLenR hUCapR hHdrW hBookW
    refine hONR.mono (Eventually.of_forall fun N w => ?_)
    have h1 := w.hNarWorkLe
    rcases w with ⟨w, rfl⟩
    simp only [w.pos, ↓reduceDIte]
    exact h1
  exact ⟨hWideValR, hScan1R, hMirR, hInstR, hNarR, hScan2R, hmGrpR, hRowsGrpLenR, hUCapR,
    hWideItemsLenR, hMainWideLenR, hWideRawCapR⟩

set_option maxHeartbeats 32000000 in
/-- Helper 3c: Stage-4 pre-driver rates (`wideFirstMixedWorkBound src firstCap mixCap`,
`resumeCopyWorkCap dT rowCount accCount`, plus `body` width `Rate η` and `dT` items `Rate b`)! -/
private theorem fibreBill_stage4_preDriver_rates
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (_zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (_mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (_auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ) (hWideWordCapR : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N))
    (hMR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.M))
    (hMinR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.minRows))
    (hLoR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.lo.size))
    (hHiR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.hi.size))
    (hKeyW : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => width w.st1.aKey.key))
    (hRowsLenR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.rowsT.length))
    (hmGrpR : Rate (13 / 100 : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.setupOut.groupedPool.aTailGrp.length))
    (hRowsGrpLenR : Rate (13 / 100 : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.st1.rowsGrp.length))
    (hUCapR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) =>
      w.st1.rowsGrp.foldr (fun y acc => max acc (width y)) 0))
    (hWideItemsLenR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.wideItems.length))
    (hWideRawCapR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) =>
      (wideWordCap N + 1) * (wideWordCap N + 4) *
        (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
        16 * (FifthOwnRationalPopulation.rationalCutoff N).size + wideWordCap N +
        4 * N.size + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size + 90)) :
    let X := FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      let accCount := (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length
      let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (w.u * w.v) w.lo w.hi
        w.rowCount w.roomRules w.st1.aKey.key w.dT.firstMulti w.dT.laterMulti w.st1.rowsGrp accCount
      let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit w.snap)
        w.snap w.ma w.wi w.na w.σM w.σW w.σN
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound w.src firstCap mixCap) ∧
    Rate (B privateRates : ℝ) (fun N (w : X N) =>
      resumeCopyWorkCap w.dT w.rowCount (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length) ∧
    Rate (B privateRates : ℝ) (fun N (_w : X N) =>
      (column.descending.length + 1) *
        bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap N
          column.descending.length) ∧
    Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
        w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp)) ∧
    Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteMergedBook w.setupOut).left.left) ∧
    Rate 0 (fun N (w : X N) => w.narArchCap) ∧
    Rate 0 (fun N (w : X N) => w.narFrmCap) := by
  intro X
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    change 0 < (value column.base : ℝ)
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider, h1]
  have hBprivLo : (9508 / 10000 : ℝ) ≤ (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    have h1 : (B column : ℝ) = (room.common : ℝ) := by
      change (value column.base : ℝ) = (room.common : ℝ); exact_mod_cast colEq
    linarith [Coppersmith.b_copp_bounds.1, room.narrowLower, room.wider, hGap, h1]
  have hb0 : (0 : ℝ) ≤ (B privateRates : ℝ) := by linarith
  have hη : (0 : ℝ) ≤ 13 / 100 := by norm_num
  have h3ηb : 3 * (13 / 100 : ℝ) ≤ (B privateRates : ℝ) := by linarith
  have hηb : (13 / 100 : ℝ) ≤ (B privateRates : ℝ) := by linarith
  have hba : (B privateRates : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hMCapR : Rate (X := fun _ => Unit) 0 (fun N _ => stage2MCap column privateRates margin kClock N) :=
    stage2MCap_rate0 room column privateRates z margin kClock zp colEq privateSlack marginBase
  have hItemsCapR : Rate (X := X) (B privateRates : ℝ) (fun N _ =>
      (column.descending.length + 1) *
        bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap N
          column.descending.length) := by
    have h1 := bandItemsCap_rate (X := X) privateRates (by linarith)
      (stage2MCap column privateRates margin kClock) wideWordCap
      (hMCapR.pull (fun _ _ => ())) (hWideWordCapR.pull (fun _ _ => ())) column.descending.length
    exact (c (column.descending.length + 1)).left h1
  have hNMainR : Rate (X := X) 0 (fun N _ => nMain N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
        (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N h _
      unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega)
  have hNWideR : Rate (X := X) 0 (fun N _ => nWide (B column) N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually
        (δ := RetimedWideGeometryCm.degreeRate (B column))
        (by unfold RetimedWideGeometryCm.degreeRate; linarith)] with N h _
      unfold nWide at *; omega)
  have hNGrpR : Rate (X := X) 0 (fun N _ => nGrp N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
        Coppersmith.kappa_u_pos.le, eventually_gt_atTop (0 : ℕ)] with N h hPos _
      unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; omega)
  have hHeightLeN : ∀ (δ : ℝ) (N : ℕ), 1 ≤ N → AuxiliaryPrintedScales.height δ N ≤ N := fun δ N hN1 => by
    unfold AuxiliaryPrintedScales.height
    apply Nat.floor_le_of_le
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree δ N : ℝ) := by
      unfold ActualFieldDegree.degree ActualFieldDegree.rounded
      exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target δ N - 1) / 2⌉₊ + 1)
    exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one])
  have hMMainSz : Rate (X := X) 0 (fun N _ => (MMain N).size) :=
    bits.mono (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 _; exact Nat.size_le_size (hHeightLeN _ N hN1))
  have hMWideSz : Rate (X := X) 0 (fun N _ => (MWide (B column) N).size) :=
    bits.mono (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 _; exact Nat.size_le_size (hHeightLeN _ N hN1))
  have hMGrpSz : Rate (X := X) 0 (fun N _ => (MGrp N).size) :=
    bits.mono (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 _; exact Nat.size_le_size (hHeightLeN _ N hN1))
  have hSlotsSz : Rate 0 (fun N (w : X N) => (w.setupOut.groupedPool.aTailGrp.length + 3).size) :=
    (hmGrpR.add ((c 3).widen hη)).size
  obtain ⟨hNarArch0, hNarFrm0⟩ := oddNarrowItemArchFrame_rate0 room column margin colEq descEq
    (fun _ (w : X _) => w.setupOut.groupedPool.aTailGrp.length)
    (fun _ (w : X _) => w.st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0) hmGrpR hUCapR
  have hNarArchR : Rate 0 (fun N (w : X N) => w.narArchCap) :=
    hNarArch0.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨w, rfl⟩
      simp only [dite_eq_left w.pos]
      exact le_of_eq w.hNarCapsEq.1)
  have hNarFrmR : Rate 0 (fun N (w : X N) => w.narFrmCap) :=
    hNarFrm0.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨w, rfl⟩
      simp only [dite_eq_left w.pos]
      exact le_of_eq w.hNarCapsEq.2)
  have hCutSz : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    rationalCutoff_rate_1100.size
  have hRowCntR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.rowCount) :=
    hRowsLenR.mono (Eventually.of_forall fun _ w => le_of_eq w.hRowCntEq)
  -- `accCount = aTailGrp.length + 1` (`Rate η`)
  have hAccLenR : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length) :=
    (hmGrpR.add ((c 1).widen hη)).mono (Eventually.of_forall fun N w => by
      haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      rw [w.st1.hAccGrp]; simp)
  -- 1. `firstWorkCap` (`Rate b`)
  have hFirstCapR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (w.u * w.v) w.lo w.hi
        w.rowCount w.roomRules w.st1.aKey.key w.dT.firstMulti w.dT.laterMulti w.st1.rowsGrp
        (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length) := by
    have hRoomR : Rate 0 (fun N (w : X N) => w.roomRules) := by
      have hCtxW : Rate 0 (fun N (w : X N) =>
          width (CappedPrivateDescendantWalkCm.context N w.lo w.hi w.st1.aKey.key w.rowCount)) :=
        pair_width_rate (num_width_rate bits)
          (pair_width_rate (pair_width_rate (num_width_rate hRowCntR.size) hKeyW)
            (pair_width_rate (num_width_rate hLoR) (num_width_rate hHiR)))
      have hRowRaw : Rate 0 (fun N (w : X N) =>
          w.st1.rowsGrp.foldr (fun y acc => max acc (width (NarrowAcceptedOrdinalCm.raw y))) 0) := by
        refine (hUCapR.add (c 4)).mono (Eventually.of_forall fun N w => ?_)
        have go : ∀ ys : List T,
            ys.foldr (fun y acc => max acc (TreeIO.width (NarrowAcceptedOrdinalCm.raw y))) 0 ≤
              ys.foldr (fun y acc => max acc (TreeIO.width y)) 0 + 4 := by
          intro ys; induction ys with
          | nil => simp
          | cons a tl ih =>
            simp only [List.foldr_cons]
            have ha : TreeIO.width (NarrowAcceptedOrdinalCm.raw a) ≤ TreeIO.width a + 2 := by
              unfold NarrowAcceptedOrdinalCm.raw; rw [TreeIO.pair_width, TreeIO.nil_width]
            omega
        exact go w.st1.rowsGrp
      have hBandJobSumSz : Rate 0 (fun N (w : X N) =>
          (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length +
            (column.descending.length + 1) * bandItemsCap privateRates
              (stage2MCap column privateRates margin kClock) wideWordCap N column.descending.length).size) := by
        refine ((((hRowCntR.size.add bits).add hWideItemsLenR.size).add hItemsCapR.size).add (c 14)).mono
          (Eventually.of_forall fun N w => ?_)
        unfold WideAuxJobInputCm.origin
        have h1 := nat_size_add_le (w.rowCount + 2 * N + w.wideItems.length)
          ((column.descending.length + 1) * bandItemsCap privateRates
            (stage2MCap column privateRates margin kClock) wideWordCap N column.descending.length)
        have h2 := nat_size_add_le (w.rowCount + 2 * N) w.wideItems.length
        have h3 := nat_size_add_le w.rowCount (2 * N)
        have h4 : (2 * N).size ≤ N.size + 2 := by
          have h := BitYArithmetic.size_mul 2 N
          have : (2 : ℕ).size = 2 := by decide
          omega
        omega
      have hWW : Rate (X := X) 0 (fun N _ => wideWordCap N) := hWideWordCapR.pull (fun _ _ => ())
      have hBase : Rate 0 (fun N (w : X N) =>
          width (CappedPrivateDescendantWalkCm.context N w.lo w.hi w.st1.aKey.key w.rowCount) +
            w.narFrmCap + w.narArchCap + wideWordCap N + w.M +
            (FifthOwnRationalPopulation.rationalCutoff N).size +
            (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length +
              (column.descending.length + 1) * bandItemsCap privateRates
                (stage2MCap column privateRates margin kClock) wideWordCap N column.descending.length).size +
            (w.setupOut.groupedPool.aTailGrp.length + 3).size +
            (w.st1.rowsGrp.foldr (fun y acc => max acc (width (NarrowAcceptedOrdinalCm.raw y))) 0) + 200) :=
        (((((((((hCtxW.add hNarFrmR).add hNarArchR).add hWW).add hMR).add hCutSz).add
          hBandJobSumSz).add hSlotsSz).add hRowRaw).add (c 200))
      exact (hBase.pow 5).mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only at *; exact w.hRoomRules.2)
    let narCertWCap : Cost X := fun N w =>
      4 * (FifthOwnRationalPopulation.rationalCutoff N).size + (w.narArchCap + 2) * (w.narArchCap + 2) + 20
    have hNarCertWR : Rate 0 narCertWCap :=
      (((c 4).left hCutSz).add ((hNarArchR.add (c 2)).left (hNarArchR.add (c 2)))).add (c 20)
    have hNarRecBound : ∀ N (w : X N), ∀ c0 ∈ (w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate,
        width (PrivateCompletionDictionaryCm.record c0) ≤ narCertWCap N w := by
      intro N w c0 hc0
      rcases w with ⟨w, rfl⟩; dsimp only at *
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc0
      have hM := w.hNarCounts.2.2.2.2.2.2.2 m hm
      unfold PrivateCompletionDictionaryCm.record Multi.certificate
      rw [TreeIO.pair_width, listTree_width_eq_sum]
      have hW0 : width (num m.source.parent) ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 1 :=
        (BitTape.Genus.width_num m.source.parent).trans (by have := Nat.size_le_size hM.1; omega)
      have hSum : ((m.source :: m.archives).map (fun (a : BandArchiveRationalParityCm.Archive) => width a.tree + 1)).sum ≤
          (w.narArchCap + 2) * (w.narArchCap + 2) := by
        have hEach : ∀ a ∈ m.source :: m.archives, width a.tree + 1 ≤ w.narArchCap + 1 := fun a ha => by
          rcases List.mem_cons.mp ha with rfl | htl
          · exact Nat.add_le_add_right hM.2.2.1 1
          · exact Nat.add_le_add_right (hM.2.2.2 a htl) 1
        have h1 := sum_list_le_mul_max (fun a : BandArchiveRationalParityCm.Archive => width a.tree + 1)
          (m.source :: m.archives) (w.narArchCap + 1) hEach
        have h2 : (m.source :: m.archives).length ≤ w.narArchCap + 2 := by simp only [List.length_cons]; omega
        exact h1.trans (Nat.mul_le_mul h2 (by omega))
      simp only [List.map_cons, List.sum_cons] at hSum
      dsimp only [narCertWCap]; omega
    have hFirstCerts : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (PrivateCompletionDictionaryCm.frames (w.dT.firstMulti.map Multi.certificate)).length) := by
      refine (hItemsCapR.right (hNarCertWR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩
      have hB := batch_length PrivateCompletionDictionaryCm.record (w.dT.firstMulti.map Multi.certificate)
        (fun c0 hc0 => hNarRecBound (w.u * w.v) ⟨w, rfl⟩ c0 (by rw [List.map_append]; exact List.mem_append_left _ hc0))
      have hLen : w.dT.firstMulti.length ≤ (w.dT.firstMulti ++ w.dT.laterMulti).length := by simp
      have hC := w.hNarCounts.2.1
      unfold PrivateCompletionDictionaryCm.frames; rw [List.length_map] at hB
      exact hB.trans (Nat.mul_le_mul (hLen.trans hC) (by omega))
    have hLaterCerts : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (PrivateCompletionDictionaryCm.frames (w.dT.laterMulti.map Multi.certificate)).length) := by
      refine (hItemsCapR.right (hNarCertWR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩
      have hB := batch_length PrivateCompletionDictionaryCm.record (w.dT.laterMulti.map Multi.certificate)
        (fun c0 hc0 => hNarRecBound (w.u * w.v) ⟨w, rfl⟩ c0 (by rw [List.map_append]; exact List.mem_append_right _ hc0))
      have hLen : w.dT.laterMulti.length ≤ (w.dT.firstMulti ++ w.dT.laterMulti).length := by simp
      have hC := w.hNarCounts.2.1
      unfold PrivateCompletionDictionaryCm.frames; rw [List.length_map] at hB
      exact hB.trans (Nat.mul_le_mul (hLen.trans hC) (by omega))
    have hRulesLen : Rate (B privateRates : ℝ) (fun N (w : X N) => (w.dT.firstMulti ++ w.dT.laterMulti).length) :=
      hItemsCapR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hNarCounts.2.1)
    have hRulesCnt : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        ReachedNarrowMultiRuleFramesCm.count (w.dT.firstMulti ++ w.dT.laterMulti)) :=
      hItemsCapR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact w.hNarCounts.2.2.1)
    have hFC := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap_rate (X := X) (a := (B privateRates : ℝ))
      (fun _ w => w.lo) (fun _ w => w.hi) (fun _ w => w.rowCount) (fun _ w => w.roomRules)
      (fun _ w => (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length)
      (fun _ w => w.st1.aKey.key) (fun _ w => w.dT.firstMulti) (fun _ w => w.dT.laterMulti)
      (fun _ w => w.st1.rowsGrp)
      hLoR hHiR hRowCntR.size hRoomR hKeyW hFirstCerts hLaterCerts hRulesLen hRulesCnt
      (hRowsGrpLenR.widen hηb) hAccLenR.size
      (Eventually.of_forall fun N w r hr => w.hRoomRules.1 r hr)
    refine hFC.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl)
  -- 2. `mirrorWorkBound w.src` (`Rate b`) & `resumeCopyWorkCap` (`Rate b`)
  have hWideRulesLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (OrderedPhysicalPeelCm.frames atomTree (WideReachedQueueArchiveCm.rules w.wideItems)).length) := by
    refine (hWideItemsLenR.right (hWideRawCapR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only at *
    have hEach : ∀ rl ∈ WideReachedQueueArchiveCm.rules w.wideItems,
        width (OrderedPhysicalPeelCm.ruleTree atomTree rl) ≤
          (wideWordCap (w.u * w.v) + 1) * (wideWordCap (w.u * w.v) + 4) *
            (20 * wideWordCap (w.u * w.v) + 4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size +
              4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 81) +
            16 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + wideWordCap (w.u * w.v) +
            4 * (w.u * w.v).size + 4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size + 90 := by
      intro rl hrl
      obtain ⟨it, hit, hEq⟩ := List.mem_filterMap.mp hrl
      cases hRep : it.reply with
      | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hEq
      | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hEq
      | row wd =>
        simp only [WideReachedQueueArchiveCm.Item.rule, hRep, Option.some.injEq] at hEq
        subst rl
        have hP := w.hWideItemsProps.2 it hit
        have hR := ((wideItem_raw_rule_room_le it (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
          (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
          (wideWordCap (w.u * w.v))
          hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).1 wd hRep).2
        omega
    have hB := batch_length (OrderedPhysicalPeelCm.ruleTree atomTree)
      (WideReachedQueueArchiveCm.rules w.wideItems) hEach
    have hLen : (WideReachedQueueArchiveCm.rules w.wideItems).length ≤ w.wideItems.length := by
      unfold WideReachedQueueArchiveCm.rules; exact List.length_filterMap_le _ _
    unfold OrderedPhysicalPeelCm.frames
    exact hB.trans (Nat.mul_le_mul_right _ hLen) |>.trans (Nat.mul_le_mul_left _ (by omega))
  have hMirrorSrcR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      Wave3GConcreteMultiMixedExecCm.mirrorWorkBound w.src) :=
    (((c 3).left hWideRulesLenR).add ((c 4).widen hb0)).mono (Eventually.of_forall fun N w => by
      unfold Wave3GConcreteMultiMixedExecCm.mirrorWorkBound; rw [w.hSrcWide])
  have hCopyR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      resumeCopyWorkCap w.dT w.rowCount (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length) := by
    have hWideCertsLen : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (PrivateCompletionDictionaryCm.frames (WideReachedQueueArchiveCm.certificates w.wideItems)).length) := by
      refine (hWideItemsLenR.right ((hWideRawCapR.add ((c 8).left hCutSz)).add (c 40))).mono
        (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only at *
      have hEach : ∀ c0 ∈ WideReachedQueueArchiveCm.certificates w.wideItems,
          width (PrivateCompletionDictionaryCm.record c0) ≤
            ((wideWordCap (w.u * w.v) + 1) * (wideWordCap (w.u * w.v) + 4) *
              (20 * wideWordCap (w.u * w.v) + 4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size +
                4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 81) +
              16 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + wideWordCap (w.u * w.v) +
              4 * (w.u * w.v).size + 4 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size + 90) +
            8 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 39 := by
        intro c0 hc0
        obtain ⟨it, hit, hEq⟩ := List.mem_filterMap.mp hc0
        cases hRep : it.reply with
        | failed => simp [WideReachedQueueArchiveCm.Item.cert, hRep] at hEq
        | factor _ _ => simp [WideReachedQueueArchiveCm.Item.cert, hRep] at hEq
        | row wd =>
          simp only [WideReachedQueueArchiveCm.Item.cert, hRep, Option.some.injEq] at hEq
          subst c0
          have hP := w.hWideItemsProps.2 it hit
          have hRaw := (wideItem_raw_rule_room_le it (wideLower column (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
            (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
            (wideWordCap (w.u * w.v))
            hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).2.1
          unfold PrivateCompletionDictionaryCm.record
          dsimp only
          rw [TreeIO.pair_width]
          have h1 := BitTape.Genus.width_num it.prime
          have h2 := Nat.size_le_size hP.2.2.1
          omega
      have hB := batch_length PrivateCompletionDictionaryCm.record
        (WideReachedQueueArchiveCm.certificates w.wideItems) hEach
      have hLen : (WideReachedQueueArchiveCm.certificates w.wideItems).length ≤ w.wideItems.length := by
        unfold WideReachedQueueArchiveCm.certificates; exact List.length_filterMap_le _ _
      unfold PrivateCompletionDictionaryCm.frames
      exact hB.trans (Nat.mul_le_mul_right _ hLen)
    have hNarCertsLen : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (PrivateCompletionDictionaryCm.frames (w.dT.firstMulti.map Multi.certificate)).length +
        (PrivateCompletionDictionaryCm.frames (w.dT.laterMulti.map Multi.certificate)).length) := by
      let narCertWCap : Cost X := fun N w =>
        4 * (FifthOwnRationalPopulation.rationalCutoff N).size + (w.narArchCap + 2) * (w.narArchCap + 2) + 20
      have hNarCertWR : Rate 0 narCertWCap :=
        (((c 4).left hCutSz).add ((hNarArchR.add (c 2)).left (hNarArchR.add (c 2)))).add (c 20)
      refine (hItemsCapR.right (((c 2).left hNarCertWR).add (c 4))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only at *
      have hEach : ∀ c0 ∈ (w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate,
          width (PrivateCompletionDictionaryCm.record c0) ≤ narCertWCap (w.u * w.v) ⟨w, rfl⟩ := by
        intro c0 hc0
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc0
        have hM := w.hNarCounts.2.2.2.2.2.2.2 m hm
        unfold PrivateCompletionDictionaryCm.record Multi.certificate
        rw [TreeIO.pair_width, listTree_width_eq_sum]
        have hW0 : width (num m.source.parent) ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 1 :=
          (BitTape.Genus.width_num m.source.parent).trans (by have := Nat.size_le_size hM.1; omega)
        have hSum : ((m.source :: m.archives).map (fun (a : BandArchiveRationalParityCm.Archive) => width a.tree + 1)).sum ≤
            (w.narArchCap + 2) * (w.narArchCap + 2) := by
          have hEachA : ∀ a ∈ m.source :: m.archives, width a.tree + 1 ≤ w.narArchCap + 1 := fun a ha => by
            rcases List.mem_cons.mp ha with rfl | htl
            · exact Nat.add_le_add_right hM.2.2.1 1
            · exact Nat.add_le_add_right (hM.2.2.2 a htl) 1
          have h1 := sum_list_le_mul_max (fun a : BandArchiveRationalParityCm.Archive => width a.tree + 1)
            (m.source :: m.archives) (w.narArchCap + 1) hEachA
          have h2 : (m.source :: m.archives).length ≤ w.narArchCap + 2 := by simp only [List.length_cons]; omega
          exact h1.trans (Nat.mul_le_mul h2 (by omega))
        simp only [List.map_cons, List.sum_cons] at hSum
        dsimp only [narCertWCap]; omega
      have hB1 := batch_length PrivateCompletionDictionaryCm.record (w.dT.firstMulti.map Multi.certificate)
        (fun c0 hc0 => hEach c0 (by rw [List.map_append]; exact List.mem_append_left _ hc0))
      have hB2 := batch_length PrivateCompletionDictionaryCm.record (w.dT.laterMulti.map Multi.certificate)
        (fun c0 hc0 => hEach c0 (by rw [List.map_append]; exact List.mem_append_right _ hc0))
      have hC := w.hNarCounts.2.1
      have hL1 : w.dT.firstMulti.length + w.dT.laterMulti.length = (w.dT.firstMulti ++ w.dT.laterMulti).length :=
        (List.length_append ..).symm
      unfold PrivateCompletionDictionaryCm.frames
      simp only [List.length_map] at hB1 hB2
      have hMul := Nat.mul_le_mul (hL1.le.trans hC)
        (show narCertWCap (w.u * w.v) ⟨w, rfl⟩ + 1 ≤ 2 * narCertWCap (w.u * w.v) ⟨w, rfl⟩ + 4 by omega)
      nlinarith
    refine ((((c 3).left hNarCertsLen).add ((c 3).left hWideCertsLen)).add ((c 40).widen hb0)).mono
      (Eventually.of_forall fun N w => ?_)
    unfold resumeCopyWorkCap
    rw [w.hMirWideCert, List.length_reverse]
    omega
  -- 3. `body` & `mergedBook` widths (`Rate η`) and `mixWorkCap` (`Rate (max (3 * η) b) ≤ Rate a`)!
  have hBookUnit : Rate (X := X) 0 (fun N _ => encBookSlotW N) :=
    ((c (width BitTape.Probe.Cache.dispatch)).add
      (((bits.pow 8).left (((c (width BitTape.Probe.Cache.dispatch)).add
        (((c 8).left ((((c 20).left (bits.pow 6)).pow 8).add (c 1))).add (c 30))).add (c 6))).add (c 1))).add
      (c (6 + width BitTape.Probe.Cache.choose + 20))
  have hBooksW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      width w.snap.M + width w.snap.W + width w.snap.A) := by
    refine (((hmGrpR.add ((c 3).widen hη)).right hBookUnit).add ((c 100).widen hη)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only at *
    have hM := w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW := w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hG := w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hSM : w.snap.M = Wave3GCompactProbeMount.encoded w.setupOut.main.PMain (some w.setupOut.main.bookMain) := by
      rw [w.hSnapFields.2.2.2.1]; rfl
    have hSW : w.snap.W = Wave3GCompactProbeMount.encoded w.setupOut.wide.PWide (some w.setupOut.wide.bookWide) := by
      rw [w.hSnapFields.2.2.2.2.1]; rfl
    have hSA : w.snap.A = Wave3GCompactProbeMount.encoded w.setupOut.groupedProbe.PGrp (some w.setupOut.groupedProbe.bookGrp) := by
      rw [w.hSnapFields.2.2.2.2.2.1]; rfl
    rw [hSM, hSW, hSA]
    have hMul : (w.setupOut.groupedPool.aTailGrp.length + 1) * encBookSlotW (w.u * w.v) +
        encBookSlotW (w.u * w.v) + encBookSlotW (w.u * w.v) =
        (w.setupOut.groupedPool.aTailGrp.length + 3) * encBookSlotW (w.u * w.v) := by ring
    omega
  have hMergedBookW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteMergedBook w.setupOut).left.left) := by
    let Cmb := width BitTape.Probe.Cache.choose + 2 * width BitTape.Probe.Cache.dispatch + 50
    refine (((c 2).left hBooksW).add ((c Cmb).widen hη)).mono (Eventually.of_forall fun N w => ?_)
    haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    have hLeft : width (concreteMergedBook w.setupOut).left.left ≤ width (concreteMergedBook w.setupOut) :=
      (width_left_le _).trans (width_left_le _)
    have hMB : width (concreteMergedBook w.setupOut) ≤
        2 * (width w.snap.M + width w.snap.W + width w.snap.A) + Cmb := by
      unfold concreteMergedBook MixedProbeBooksCm.merged MixedProbeBooksCm.packet BitTape.Probe.Cache.cons
      rw [← w.hSnapFields.2.2.2.1, ← w.hSnapFields.2.2.2.2.1, ← w.hSnapFields.2.2.2.2.2.1]
      dsimp only [Cmb]
      simp only [TreeIO.pair_width]
      have h1 : width w.snap.M.left.left.right.left ≤ width w.snap.M :=
        (width_left_le _).trans ((width_right_le _).trans ((width_left_le _).trans (width_left_le _)))
      have h2 : width w.snap.W.left.left.right.left ≤ width w.snap.W :=
        (width_left_le _).trans ((width_right_le _).trans ((width_left_le _).trans (width_left_le _)))
      have h3 : width w.snap.A.left.left.right.left ≤ width w.snap.A :=
        (width_left_le _).trans ((width_right_le _).trans ((width_left_le _).trans (width_left_le _)))
      have h4 : width w.snap.A.left.left.right.right ≤ width w.snap.A :=
        (width_right_le _).trans ((width_right_le _).trans ((width_left_le _).trans (width_left_le _)))
      have hNil : width T.nil = 1 := rfl
      omega
    omega
  -- Family output widths (`Rate η`) & `body` width (`Rate η`)
  have hCloW : ∀ (n : ℕ → ℕ) (M : ℕ → ℕ),
      Rate (X := X) 0 (fun N _ => n N) → Rate (X := X) 0 (fun N _ => (M N).size) →
      Rate (X := X) 0 (fun N _ => width (WideActualFreshSetupGeometryCm.closure N (n N) (M N))) := by
    intro n M hn hM
    exact (WideActualFreshSetupGeometryCm.rate (X := X) hn hM).mono (Eventually.of_forall fun N _ => by
      have h1 : width (WideActualFreshSetupGeometryCm.closure N (n N) (M N)) ≤
          width (FreshSetupPacketCm.payload N (n N) (M N) 1
            (WideActualFreshSetupGeometryCm.closure N (n N) (M N))) := by
        unfold FreshSetupPacketCm.payload AddressPoolCm.seed
        simp only [TreeIO.pair_width]; omega
      exact h1)
  have hCloMainR := hCloW nMain MMain hNMainR hMMainSz
  have hCloWideR := hCloW (nWide (B column)) (MWide (B column)) hNWideR hMWideSz
  have hCloGrpR := hCloW nGrp MGrp hNGrpR hMGrpSz
  have hListTreeRows : ∀ (rows : ∀ N, X N → List T) {r : ℝ} (hLen : Rate r (fun N w => (rows N w).length))
      (rowCap : Cost X) (hCap : Rate 0 rowCap)
      (hMem : ∀ N w, ∀ y ∈ rows N w, width y ≤ rowCap N w),
      Rate r (fun N w => width (FieldArchiveDecodeCm.listTree ((rows N w).map fun y => T.pair y .nil))) ∧
      Rate r (fun N w => (FieldArchiveDecodeCm.archive ((rows N w).map fun y => T.pair y .nil)).length) := by
    intro rows r hLen rowCap hCap hMem
    refine ⟨((hLen.right (hCap.add (c 4))).add ((c 4).widen hLen.sign)).mono (Eventually.of_forall fun N w => ?_),
      ((hLen.right (hCap.add (c 4))).add ((c 4).widen hLen.sign)).mono (Eventually.of_forall fun N w => ?_)⟩
    · have go : ∀ ys : List T, (∀ y ∈ ys, width y ≤ rowCap N w) →
          width (FieldArchiveDecodeCm.listTree (ys.map fun y => T.pair y .nil)) ≤ ys.length * (rowCap N w + 4) + 1 := by
        intro ys hys; induction ys with
        | nil => simp [FieldArchiveDecodeCm.listTree, TreeIO.nil_width]
        | cons a tl ih =>
          simp only [List.map_cons, FieldArchiveDecodeCm.listTree, List.foldr_cons, TreeIO.pair_width,
            TreeIO.nil_width, List.length_cons, Nat.succ_mul] at ih ⊢
          have h1 := hys a List.mem_cons_self
          have h2 := ih (fun b hb => hys b (List.mem_cons_of_mem _ hb))
          omega
      have h1 := go (rows N w) (hMem N w); omega
    · have go : ∀ ys : List T, (∀ y ∈ ys, width y ≤ rowCap N w) →
          (FieldArchiveDecodeCm.archive (ys.map fun y => T.pair y .nil)).length ≤ ys.length * (rowCap N w + 4) := by
        intro ys hys; induction ys with
        | nil => simp [FieldArchiveDecodeCm.archive]
        | cons a tl ih =>
          simp only [List.map_cons, FieldArchiveDecodeCm.archive, List.flatMap_cons, List.length_append,
            TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, List.length_cons, Nat.succ_mul] at ih ⊢
          have h1 := hys a List.mem_cons_self
          have h2 := ih (fun b hb => hys b (List.mem_cons_of_mem _ hb))
          omega
      have h1 := go (rows N w) (hMem N w); omega
  have hProjW : ∀ {n : ℕ → ℕ} (outs : ∀ N (w : X N), List (Outcome N (Accepted (n N))))
      (rows : ∀ N, X N → List T) {r : ℝ} (hLen : Rate r (fun N w => (rows N w).length))
      (rowCap : Cost X) (hCap : Rate 0 rowCap)
      (hMem : ∀ N w, ∀ y ∈ rows N w, width y ≤ rowCap N w),
      Rate r (fun N w => width (projectedPayload (outs N w) (rows N w))) := by
    intro n outs rows r hLen rowCap hCap hMem
    refine ((hLen.right (hCap.add (c 4))).add ((c 4).widen hLen.sign)).mono (Eventually.of_forall fun N w => ?_)
    have go : ∀ (os : List (Outcome N (Accepted (n N)))) (ys : List T),
        (∀ y ∈ ys, width y ≤ rowCap N w) →
        width (projectedPayload os ys) ≤ ys.length * (rowCap N w + 4) + 1 := by
      intro os
      induction os with
      | nil => intro ys _; simp [projectedPayload, TreeIO.nil_width]
      | cons o otl ih =>
        intro ys hys
        cases ys with
        | nil => simp [projectedPayload, TreeIO.nil_width]
        | cons y ytl =>
          have h1 := hys y List.mem_cons_self
          have h2 := ih ytl (fun b hb => hys b (List.mem_cons_of_mem _ hb))
          cases o with
          | failed =>
            simp only [projectedPayload, List.length_cons, Nat.succ_mul]; omega
          | factor _ _ =>
            simp only [projectedPayload, List.length_cons, Nat.succ_mul]; omega
          | row _ =>
            simp only [projectedPayload, TreeIO.pair_width, List.length_cons, Nat.succ_mul]
            have h3 : width y.right.left ≤ width y := (width_left_le _).trans (width_right_le _)
            omega
    have h1 := go (outs N w) (rows N w) (hMem N w); omega
  let hRowCapN : Cost X := fun N _ =>
    let nMax := max (nMain N) (max (nWide (B column) N) (nGrp N))
    let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
      (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10
    32 * N.size + (nMax + 6) * (16 * tBits + 16 * N.size + 60) + 200 + width BitYSetup.Field.fetch
  have hRowCapR : Rate 0 hRowCapN := by
    have hNMaxR : Rate (X := X) 0 (fun N _ => max (nMain N) (max (nWide (B column) N) (nGrp N))) :=
      ((hNMainR.add hNWideR).add hNGrpR).mono (Eventually.of_forall fun _ _ => by omega)
    have hSigMainSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size) := by
      have hUB : Rate (X := X) 0 (fun N _ => (LatePrivateCutoffs.units (B column) N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      refine ((((c 10020).left bits).add ((c 10200).left hUB)).add (c 20050)).mono
        (Eventually.of_forall fun N _ => ?_)
      unfold FiniteGaussianCost.radius RetimedMainExactSetupCm.sigma Wave3GPrivateTenMainInputs.sigma
        Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top Wave3GPrivateTenMainInputs.base
        FifthWindowCase.boxBits FifthWindowCase.topBits
      have h0 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2 * N.size ^ 10) (N.size ^ 10)
      have h1 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2) (N.size ^ 10)
      have h2 : ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2).size =
          2 * ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000) + 1 := by
        rw [← pow_mul, mul_comm, Nat.size_pow]
      have h3 := BitYArithmetic.size_pow N.size 10
      have h4 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h5 : (N.size - 5) / (2 * FifthWindowCase.kTop N) - 1 ≤ N.size :=
        (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5))
      have h6 : (5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000 ≤
          5001 * N.size + 5099 * (LatePrivateCutoffs.units (B column) N).size + 9999 :=
        (Nat.div_le_self _ _).trans (by omega)
      omega
    have hSigAuxSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size) := by
      refine (((c 30).left bits).add (c 40)).mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      unfold FiniteGaussianCost.radius AuxiliaryPrintedScales.noise
      have h0 := BitYArithmetic.size_mul (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊) (N.size ^ 10)
      have h1 := BitYArithmetic.size_pow N.size 10
      have h2 : (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊).size = ⌈Real.sqrt (N.size : ℝ)⌉₊ + 1 := Nat.size_pow
      have h3 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h4 : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hPos)
      have hc : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size :=
        Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ h4 (by decide : (2 : ℕ) ≠ 0)⟩)
      omega
    have hTBits : Rate (X := X) 0 (fun N _ =>
        max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) :=
      ((hSigMainSz.add hSigAuxSz).add (c 10)).mono (Eventually.of_forall fun _ _ => by omega)
    dsimp only [hRowCapN]
    exact ((((c 32).left bits).add ((hNMaxR.add (c 6)).left ((((c 16).left hTBits).add ((c 16).left bits)).add (c 60)))).add (c 200)).add (c (width BitYSetup.Field.fetch))
  have hMainList := hListTreeRows (fun _ w => w.st1.rowsMain)
    ((c 1).mono (Eventually.of_forall fun _ w => by rw [w.hRowsMainEq]; simp))
    hRowCapN hRowCapR (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.1 y hy)
  have hWideList := hListTreeRows (fun _ w => w.st1.rowsWide)
    ((c 1).mono (Eventually.of_forall fun _ w => by rw [w.hRowsWideEq]; simp))
    hRowCapN hRowCapR (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.1 y hy)
  have hGrpList := hListTreeRows (fun _ w => w.st1.rowsGrp) hRowsGrpLenR
    hRowCapN hRowCapR (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.1 y hy)
  have hFamOutW : ∀ (n : ℕ → ℕ) (outs : ∀ N (w : X N), List (Outcome N (Accepted (n N))))
      (rows : ∀ N, X N → List T) (seed : ∀ N, X N → T) {r : ℝ},
      Rate (X := X) 0 (fun N _ => n N) →
      Rate r (fun N w => (rows N w).length) →
      Rate 0 (fun N w => width (seed N w)) →
      (∀ N w, ∀ y ∈ rows N w, width y ≤ hRowCapN N w) →
      Rate r (fun N w => width (ResidentAcceptedFamilyCm.output N (n N) (projectedPayload (outs N w) (rows N w)) (seed N w))) := by
    intro n outs rows seed r hn hLen hSd hMem
    have hP := hProjW outs rows hLen hRowCapN hRowCapR hMem
    let Cf := width (ResidentAcceptedFamilyCm.output 0 0 .nil .nil) + 40
    refine ((((c 10).left hP).add (((c 10).left hSd).widen hLen.sign)).add
        (((((c 40).left bits).add ((c 40).left hn.size)).add (c Cf)).widen hLen.sign)).mono
      (Eventually.of_forall fun N w => ?_)
    unfold ResidentAcceptedFamilyCm.output AcceptedProposalAccessCm.accessor
      AcceptedProposalAccessCm.selector SharedProbeTablesCm.degrees SharedProbeTablesCm.sizes BitYSetup.σ
    dsimp only [Cf, ResidentAcceptedFamilyCm.output, AcceptedProposalAccessCm.accessor,
      AcceptedProposalAccessCm.selector, SharedProbeTablesCm.degrees, SharedProbeTablesCm.sizes, BitYSetup.σ]
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    have h1 := BitTape.Genus.width_num N
    have h2 := BitTape.Genus.width_num (n N)
    omega
  have hFamMainOut := hFamOutW nMain (fun N w => w.huv ▸ w.st1.outsMain) (fun _ w => w.st1.rowsMain)
    (fun N _ => WideActualFreshSetupGeometryCm.closure N (nMain N) (MMain N))
    hNMainR ((c 1).mono (Eventually.of_forall fun _ w => by rw [w.hRowsMainEq]; simp)) hCloMainR
    (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.1 y hy)
  have hFamWideOut := hFamOutW (nWide (B column)) (fun N w => w.huv ▸ w.st1.outsWide) (fun _ w => w.st1.rowsWide)
    (fun N _ => WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) (MWide (B column) N))
    hNWideR ((c 1).mono (Eventually.of_forall fun _ w => by rw [w.hRowsWideEq]; simp)) hCloWideR
    (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.1 y hy)
  have hFamGrpOut := hFamOutW nGrp (fun N w => w.huv ▸ w.st1.outsGrp) (fun _ w => w.st1.rowsGrp)
    (fun N _ => WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))
    hNGrpR hRowsGrpLenR hCloGrpR
    (fun N w y hy => by rcases w with ⟨w, rfl⟩; exact w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.1 y hy)
  have hFamsOutSum : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      width (ResidentAcceptedFamilyCm.output N (nMain N)
        (projectedPayload (w.huv ▸ w.st1.outsMain) w.st1.rowsMain)
        (WideActualFreshSetupGeometryCm.closure N (nMain N) (MMain N))) +
      width (ResidentAcceptedFamilyCm.output N (nWide (B column) N)
        (projectedPayload (w.huv ▸ w.st1.outsWide) w.st1.rowsWide)
        (WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) (MWide (B column) N))) +
      width (ResidentAcceptedFamilyCm.output N (nGrp N)
        (projectedPayload (w.huv ▸ w.st1.outsGrp) w.st1.rowsGrp)
        (WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N)))) :=
    ((hFamMainOut.widen hη).add (hFamWideOut.widen hη)).add hFamGrpOut
  have hBodyW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
        w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp)) := by
    let Cbd := width (MixedFamilyRouteCm.output .nil .nil .nil .nil) + 50
    refine ((((c 4).left hFamsOutSum).add hMergedBookW).add ((c Cbd).widen hη)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    unfold concreteBodyOfOpened MixedFamilyRouteCm.output
    rw [w.hSeedsEq.1, w.hSeedsEq.2.1, w.hSeedsEq.2.2.1]
    dsimp only [Cbd, MixedFamilyRouteCm.output, MixedFamilyRouteCm.route]
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    have hSub : ∀ t : T, width t.left ≤ width t ∧ width t.right.left ≤ width t ∧
        width t.right.right.left ≤ width t ∧ width t.right.right.right.left ≤ width t := fun t =>
      ⟨width_left_le t, (width_left_le _).trans (width_right_le t),
        (width_left_le _).trans ((width_right_le _).trans (width_right_le t)),
        (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans (width_right_le t)))⟩
    have h1 := hSub (ResidentAcceptedFamilyCm.output (w.u * w.v) (nMain (w.u * w.v))
      (projectedPayload w.st1.outsMain w.st1.rowsMain)
      (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nMain (w.u * w.v)) (MMain (w.u * w.v))))
    have h2 := hSub (ResidentAcceptedFamilyCm.output (w.u * w.v) (nWide (B column) (w.u * w.v))
      (projectedPayload w.st1.outsWide w.st1.rowsWide)
      (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nWide (B column) (w.u * w.v)) (MWide (B column) (w.u * w.v))))
    have h3 := hSub (ResidentAcceptedFamilyCm.output (w.u * w.v) (nGrp (w.u * w.v))
      (projectedPayload w.st1.outsGrp w.st1.rowsGrp)
      (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nGrp (w.u * w.v)) (MGrp (w.u * w.v))))
    omega
  -- Now prove `mixWorkCap` has `Rate (max (3 * η) b) ≤ Rate a` via `mixWorkCap_rate_eta`!
  have hMixCapR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit w.snap)
        w.snap w.ma w.wi w.na w.σM w.σW w.σN) := by
    have hSigMR : Rate (X := X) 0 (fun N _ => (RetimedMainExactSetupCm.sigma N (B column)).size) := by
      have hUB : Rate (X := X) 0 (fun N _ => (LatePrivateCutoffs.units (B column) N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      refine ((((c 10020).left bits).add ((c 10200).left hUB)).add (c 20050)).mono
        (Eventually.of_forall fun N _ => ?_)
      unfold RetimedMainExactSetupCm.sigma Wave3GPrivateTenMainInputs.sigma
        Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top Wave3GPrivateTenMainInputs.base
        FifthWindowCase.boxBits FifthWindowCase.topBits
      have h1 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2) (N.size ^ 10)
      have h2 : ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2).size =
          2 * ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000) + 1 := by
        rw [← pow_mul, mul_comm, Nat.size_pow]
      have h3 := BitYArithmetic.size_pow N.size 10
      have h4 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h5 : (N.size - 5) / (2 * FifthWindowCase.kTop N) - 1 ≤ N.size :=
        (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5))
      have h6 : (5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000 ≤
          5001 * N.size + 5099 * (LatePrivateCutoffs.units (B column) N).size + 9999 :=
        (Nat.div_le_self _ _).trans (by omega)
      omega
    have hSigAuxR : Rate (X := X) 0 (fun N _ => (AuxiliaryPrintedScales.noise N).size) := by
      refine (bits.add (c 4)).mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      have h1 : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hPos)
      have h0 : (0 : ℝ) ≤ (N.size : ℝ) := Nat.cast_nonneg _
      have hc : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size :=
        Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨h0, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0)⟩)
      unfold AuxiliaryPrintedScales.noise; rw [Nat.size_pow]; omega
    have hHdrW : ∀ (σSz nSz QSz rSz : Cost X) (seed : ∀ N, X N → T),
        Rate 0 σSz → Rate 0 nSz → Rate 0 QSz → Rate 0 rSz → Rate 0 (fun N w => width (seed N w)) →
        ∀ (σ n Q r : Cost X), (∀ N w, (σ N w).size ≤ σSz N w) → (∀ N w, (n N w).size ≤ nSz N w) →
        (∀ N w, (Q N w).size ≤ QSz N w) → (∀ N w, (r N w).size ≤ rSz N w) →
        Rate 0 (fun N w => (tape (RetimedMainNoiseResidentCm.header (σ N w) N (n N w) (Q N w) (r N w) (seed N w))).length) := by
      intro σSz nSz QSz rSz seed hσ hn hQ hr hSd σ n Q r h1 h2 h3 h4
      refine (((((((c 4).left hσ).add ((c 120).left bits)).add ((c 8).left hn)).add
        ((c 4).left hQ)).add ((c 4).left hr)).add hSd).add (c 120) |>.mono (Eventually.of_forall fun N w => ?_)
      rw [TreeIO.tape_len]
      unfold RetimedMainNoiseResidentCm.header BitTape.ScanReader.buffer RetimedMainNoiseSlotCm.header
        BitYGaussian.settings BitYGaussian.params BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
      simp only [TreeIO.pair_width]
      have a1 := BitTape.Genus.width_num (σ N w); have a2 := BitTape.Genus.width_num N
      have a3 := BitTape.Genus.width_num (n N w); have a4 := BitTape.Genus.width_num (Q N w)
      have a5 := BitTape.Genus.width_num (r N w)
      have a6 := BitTape.Genus.width_num (n N w + 2)
      have a7 := BitTape.Genus.width_num N.size
      have a8 := BitTape.Genus.width_num (N.size ^ 24)
      have hSzN2 : (n N w + 2).size ≤ (n N w).size + 3 := by
        have hAdd := nat_size_add_le (n N w) 2
        have hTwo : (2 : ℕ).size = 2 := by decide
        omega
      have hSzNs : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have hSz24 : (N.size ^ 24).size ≤ 24 * N.size + 1 :=
        (BitYArithmetic.size_pow N.size 24).trans (by omega)
      have hTag1 : width (T.tag 1) ≤ 20 := by decide
      have hBits0 : width (T.bits [].reverse) = 1 := rfl
      have hNil : width T.nil = 1 := rfl
      have b1 := h1 N w; have b2 := h2 N w; have b3 := h3 N w; have b4 := h4 N w; omega
    have hFPle : ∀ {M Q : ℕ}, Q ∈ FifthIncoming.fieldPrimes M → Q ≤ M := fun hQ =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).2
    have hOffle : ∀ {M r : ℕ}, r ∈ FifthIncoming.offsets M → r ≤ M := fun hr =>
      (Finset.mem_Ioc.mp hr).2.trans (by omega)
    have hQMSz : Rate 0 (fun N (w : X N) => w.setupOut.main.QMain.size) :=
      bits.mono (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 w
        rcases w with ⟨w, rfl⟩
        exact Nat.size_le_size ((hFPle w.setupOut.main.hQMain).trans (hHeightLeN _ _ hN1)))
    have hRMSz : Rate 0 (fun N (w : X N) => w.setupOut.main.rMain.size) :=
      bits.mono (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1 w
        rcases w with ⟨w, rfl⟩
        exact Nat.size_le_size ((hOffle w.setupOut.main.hrMain).trans (hHeightLeN _ _ hN1)))
    have hInWOf : ∀ (n : ℕ → ℕ) (σ Q r : Cost X) (seed : ∀ N, X N → T) (rows : ∀ N, X N → List T) {rt : ℝ},
        Rate 0 (fun N w => (tape (RetimedMainNoiseResidentCm.header (σ N w) N (n N) (Q N w) (r N w) (seed N w))).length) →
        Rate rt (fun N w => width (FieldArchiveDecodeCm.listTree ((rows N w).map fun y => T.pair y .nil))) →
        Rate rt (fun N w => width (CofinalNativeFieldFamilyCm.inputWith (σ N w) N (n N) (Q N w) (r N w) (seed N w) (rows N w))) := by
      intro n σ Q r seed rows rt hH hL
      refine ((hH.widen hL.sign).add hL).add ((c 4).widen hL.sign) |>.mono (Eventually.of_forall fun N w => ?_)
      unfold CofinalNativeFieldFamilyCm.inputWith AcceptedFieldArchiveCm.cells
      rw [TreeIO.pair_width, TreeIO.tape_len]; omega
    -- Transport `mMir, snap, ma, wi, na` from `w.u * w.v` to `N` along `w.huv`
    let mMirN : ∀ N, X N → Store Tape Cell := fun _ w => w.mMir
    let snapN : ∀ N (w : X N), Snapshot N (mMirN N w) := fun _ w => by rcases w with ⟨w, rfl⟩; exact w.snap
    let maN : ∀ N (w : X N), FieldTrace N (mMirN N w) .main := fun _ w => by rcases w with ⟨w, rfl⟩; exact w.ma
    let wiN : ∀ N (w : X N), FieldTrace N (mMirN N w) .wide := fun _ w => by rcases w with ⟨w, rfl⟩; exact w.wi
    let naN : ∀ N (w : X N), FieldTrace N (mMirN N w) .narrow := fun _ w => by rcases w with ⟨w, rfl⟩; exact w.na
    have hFFWCongr : ∀ {N d1 d2 : ℕ} (hdrLen archLen cap σ Q r : ℕ) (seed : T)
        (o1 : List (Outcome N (Accepted d1))) (o2 : List (Outcome N (Accepted d2))) (rs1 rs2 : List T),
        d1 = d2 → HEq o1 o2 → rs1 = rs2 →
        Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork hdrLen archLen cap σ Q r seed o1 rs1 =
        Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork hdrLen archLen cap σ Q r seed o2 rs2 := by
      rintro N d _ hdrLen archLen cap σ Q r seed o1 o2 rs _ rfl hO rfl
      cases eq_of_heq hO; rfl
    have hMainHdr : Rate 0 (fun N (w : X N) =>
        (mMirN N w (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length) := by
      have h0 := hHdrW _ _ _ _ (fun N _ => WideActualFreshSetupGeometryCm.closure N (nMain N) (MMain N))
        hSigMR hNMainR.size hQMSz hRMSz hCloMainR
        (fun N _ => RetimedMainExactSetupCm.sigma N (B column)) (fun N _ => nMain N)
        (fun _ w => w.setupOut.main.QMain) (fun _ w => w.setupOut.main.rMain)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      refine h0.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
      have hS := w.hSnapFields
      rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hWideHdr : Rate 0 (fun N (w : X N) =>
        (mMirN N w (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length) := by
      have h0 := hHdrW _ _ _ _ (fun N _ => WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) (MWide (B column) N))
        hSigAuxR hNWideR.size (c 0) (c 0) hCloWideR
        (fun N _ => AuxiliaryPrintedScales.noise N) (fun N _ => nWide (B column) N)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      refine h0.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
      have hS := w.hSnapFields
      rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hGrpHdr : Rate 0 (fun N (w : X N) =>
        (mMirN N w (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length) := by
      have h0 := hHdrW _ _ _ _ (fun N _ => WideActualFreshSetupGeometryCm.closure N (nGrp N) (MGrp N))
        hSigAuxR hNGrpR.size (c 0) (c 0) hCloGrpR
        (fun N _ => AuxiliaryPrintedScales.noise N) (fun N _ => nGrp N)
        (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      refine h0.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
      have hS := w.hSnapFields
      rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hMainFam : Rate (3 * (13 / 100 : ℝ)) (fun N (w : X N) => Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork
        (mMirN N w (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
        (mMirN N w (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
        (maN N w).cap w.σM (maN N w).Q (maN N w).r (maN N w).seed (maN N w).outs (maN N w).rows) := by
      have h1 := fieldFamilyWork_rate_eta (X := X) (η := 13 / 100) nMain
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length)
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length)
        (fun _ w => (maN _ w).cap) (fun _ w => w.σM) (fun _ w => (maN _ w).Q) (fun _ w => (maN _ w).r)
        (fun _ w => (maN _ w).seed) (fun N w => w.huv ▸ w.st1.outsMain) (fun _ w => w.st1.rowsMain)
        (hMainHdr.widen hη)
        (hMainList.2.widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        ((c 1).widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [maN]; exact le_of_eq w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
        ((c 1).widen hη |>.mono (Eventually.of_forall fun _ w => by rw [w.hRowsMainEq]; simp))
        (hInWOf nMain (fun _ w => w.σM) (fun _ w => (maN _ w).Q) (fun _ w => (maN _ w).r)
          (fun _ w => (maN _ w).seed) (fun _ w => w.st1.rowsMain)
          (hMainHdr.mono (Eventually.of_forall fun N w => by
            rcases w with ⟨w, rfl⟩; dsimp only [mMirN, maN]
            have hS := w.hSnapFields
            rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
          (hMainList.1.widen hη))
        (hFamMainOut.widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [maN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        (hMainList.1.widen hη)
      refine h1.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN, maN]
      have hS := w.hSnapFields
      exact le_of_eq (hFFWCongr _ _ _ _ _ _ _ w.ma.outs w.st1.outsMain w.ma.rows w.st1.rowsMain
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hWideFam : Rate (3 * (13 / 100 : ℝ)) (fun N (w : X N) => Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork
        (mMirN N w (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
        (mMirN N w (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
        (wiN N w).cap w.σW (wiN N w).Q (wiN N w).r (wiN N w).seed (wiN N w).outs (wiN N w).rows) := by
      have h1 := fieldFamilyWork_rate_eta (X := X) (η := 13 / 100) (nWide (B column))
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length)
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length)
        (fun _ w => (wiN _ w).cap) (fun _ w => w.σW) (fun _ w => (wiN _ w).Q) (fun _ w => (wiN _ w).r)
        (fun _ w => (wiN _ w).seed) (fun N w => w.huv ▸ w.st1.outsWide) (fun _ w => w.st1.rowsWide)
        (hWideHdr.widen hη)
        (hWideList.2.widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        ((c 1).widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [wiN]; exact le_of_eq w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
        ((c 1).widen hη |>.mono (Eventually.of_forall fun _ w => by rw [w.hRowsWideEq]; simp))
        (hInWOf (nWide (B column)) (fun _ w => w.σW) (fun _ w => (wiN _ w).Q) (fun _ w => (wiN _ w).r)
          (fun _ w => (wiN _ w).seed) (fun _ w => w.st1.rowsWide)
          (hWideHdr.mono (Eventually.of_forall fun N w => by
            rcases w with ⟨w, rfl⟩; dsimp only [mMirN, wiN]
            have hS := w.hSnapFields
            rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
          (hWideList.1.widen hη))
        (hFamWideOut.widen hη |>.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [wiN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        (hWideList.1.widen hη)
      refine h1.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN, wiN]
      have hS := w.hSnapFields
      exact le_of_eq (hFFWCongr _ _ _ _ _ _ _ w.wi.outs w.st1.outsWide w.wi.rows w.st1.rowsWide
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hNarFam : Rate (3 * (13 / 100 : ℝ)) (fun N (w : X N) => Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork
        (mMirN N w (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
        (mMirN N w (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
        (naN N w).cap w.σN (naN N w).Q (naN N w).r (naN N w).seed (naN N w).outs (naN N w).rows) := by
      have h1 := fieldFamilyWork_rate_eta (X := X) (η := 13 / 100) nGrp
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length)
        (fun N w => (mMirN N w (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length)
        (fun _ w => (naN _ w).cap) (fun _ w => w.σN) (fun _ w => (naN _ w).Q) (fun _ w => (naN _ w).r)
        (fun _ w => (naN _ w).seed) (fun N w => w.huv ▸ w.st1.outsGrp) (fun _ w => w.st1.rowsGrp)
        (hGrpHdr.widen hη)
        (hGrpList.2.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [mMirN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        (hRowsGrpLenR.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [naN]
          exact le_of_eq w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
        hRowsGrpLenR
        (hInWOf nGrp (fun _ w => w.σN) (fun _ w => (naN _ w).Q) (fun _ w => (naN _ w).r)
          (fun _ w => (naN _ w).seed) (fun _ w => w.st1.rowsGrp)
          (hGrpHdr.mono (Eventually.of_forall fun N w => by
            rcases w with ⟨w, rfl⟩; dsimp only [mMirN, naN]
            have hS := w.hSnapFields
            rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
          hGrpList.1)
        (hFamGrpOut.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [naN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]))
        hGrpList.1
      refine h1.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [mMirN, naN]
      have hS := w.hSnapFields
      exact le_of_eq (hFFWCongr _ _ _ _ _ _ _ w.na.outs w.st1.outsGrp w.na.rows w.st1.rowsGrp
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hLimR : Rate 0 (fun N (w : X N) =>
        Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit (snapN N w)) := by
      have hLoISz : Rate (X := X) 0 (fun N _ => (wideLower column N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      have hDom : Rate 0 (fun N (w : X N) =>
          (4 * (wideLower column N).size + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 10) +
          (2 * w.minRows).size +
          (w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2) +
            (w.M * (38 * ((wideLower column N).size + (FifthOwnRationalPopulation.rationalCutoff N).size) + 320) + 88))) :=
        (((((c 4).left hLoISz).add ((c 4).left hCutSz)).add (c 10)).add ((c 2).left hMinR).size).add
          ((hMR.add (((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2))).add
            ((hMR.left (((c 38).left (hLoISz.add hCutSz)).add (c 320))).add (c 88)))
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN]
      unfold Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit
      have hS := w.hSnapFields
      rw [hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hB : width (BandLowerDependenciesCm.bounds (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))) ≤
          4 * (wideLower column (w.u * w.v)).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 10 := by
        unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
        have h1 := BitTape.Genus.width_num (wideLower column (w.u * w.v))
        have h2 := BitTape.Genus.width_num (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)); omega
      have hMLen : w.mainRecs.length ≤ 2 * w.minRows := by
        rw [w.hMainRecsEq.2.1]; exact w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hMLenSz := Nat.size_le_size hMLen
      have hFold : ∀ rs : List (Record (w.u * w.v)),
          (∀ a ∈ rs, width (HistoryDemandSurveyCm.mainFrame w.lo w.hi a) ≤ w.M) →
          rs.foldr (fun r acc => max acc (max (width (HistoryDemandSurveyCm.mainFrame w.lo w.hi r))
            (max (Survey.wr (HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) r))
              (HistoryDemandSurveyCm.mainFee (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) r)))) 0 ≤
          w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2) +
            (w.M * (38 * ((wideLower column (w.u * w.v)).size + (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size) + 320) + 88) := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons]
          have hFW := hrs a List.mem_cons_self
          have hKL := (keys_len_le_mainFrame_width (wideLower column (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a).trans hFW
          have hWr : Survey.wr (HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a) ≤
              (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2 := by
            unfold Survey.wr; rw [listTree_width_eq_sum]
            have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a,
                width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
              have hpLe := mainKeys_mem_le_hi (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a p hp
              have h1 := BitTape.Genus.width_num p; have h2 := Nat.size_le_size hpLe; omega
            have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
            have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
                (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            omega
          have hFee0 := mainFee_le_of_mainFrame_width (wideLower column (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a
          have hFee := hFee0.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFW) 88)
          have hTl := ih (fun b hb => hrs b (List.mem_cons_of_mem _ hb))
          omega
      have hF := hFold w.mainRecs w.hMainRecsEq.2.2
      omega
    have hArcLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => ((snapN N w).past ++ (snapN N w).frontier).length) :=
      hItemsCapR.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [snapN]
        rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.1, w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.1,
          w.hNarCounts.2.2.2.2.1, w.hNarCounts.2.2.2.2.2.1]
        unfold NarrowOddCertificateSurveyCm.rows
        rw [List.length_append, List.length_map, List.length_map]
        exact w.hNarCounts.1)
    have hArcElemW : ∀ N (w : X N), ∀ y ∈ (snapN N w).past ++ (snapN N w).frontier,
        width (CorrectedPublicLowerDemandCm.frame y) ≤ w.narFrmCap := by
      intro N w y hy
      rcases w with ⟨w, rfl⟩; dsimp only [snapN] at hy
      rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.1, w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.1,
        w.hNarCounts.2.2.2.2.1, w.hNarCounts.2.2.2.2.2.1] at hy
      have hMap : NarrowOddCertificateSurveyCm.rows w.pastItems ++
          NarrowOddCertificateSurveyCm.rows w.frontItems =
          (w.pastItems ++ w.frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
        unfold NarrowOddCertificateSurveyCm.rows; exact (List.map_append ..).symm
      rw [hMap] at hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact (w.hNarCounts.2.2.2.2.2.2.1 it hit).2
    have hPastStr : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (CorrectedArchiveLedgerAppendCm.stream (snapN N w).past).length) := by
      refine (hArcLenR.right (hNarFrmR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
      unfold CorrectedArchiveLedgerAppendCm.stream
      have hB := batch_length CorrectedPrivateSurveyCm.input ((snapN N w).past.map Sum.inr)
        (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hArcElemW N w z (List.mem_append_left _ hz))
      rw [List.length_map] at hB
      have hLen : (snapN N w).past.length ≤ ((snapN N w).past ++ (snapN N w).frontier).length := by simp
      exact hB.trans (Nat.mul_le_mul hLen (Nat.add_le_add_left (by decide : 1 ≤ 2) _))
    have hFrontStr : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (CorrectedArchiveLedgerAppendCm.stream (snapN N w).frontier).length) := by
      refine (hArcLenR.right (hNarFrmR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
      unfold CorrectedArchiveLedgerAppendCm.stream
      have hB := batch_length CorrectedPrivateSurveyCm.input ((snapN N w).frontier.map Sum.inr)
        (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hArcElemW N w z (List.mem_append_right _ hz))
      rw [List.length_map] at hB
      have hLen : (snapN N w).frontier.length ≤ ((snapN N w).past ++ (snapN N w).frontier).length := by simp
      exact hB.trans (Nat.mul_le_mul hLen (Nat.add_le_add_left (by decide : 1 ≤ 2) _))
    have hArcRowsW : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        width (ReversePublicFrontierTreeCm.rows ((snapN N w).past ++ (snapN N w).frontier))) := by
      refine ((hArcLenR.right (hNarFrmR.add (c 2))).add ((c 4).widen hb0)).mono (Eventually.of_forall fun N w => ?_)
      have go : ∀ xs : List CorrectedPrivateSurveyCm.Public,
          (∀ y ∈ xs, width (CorrectedPublicLowerDemandCm.frame y) ≤ w.narFrmCap) →
          width (ReversePublicFrontierTreeCm.rows xs) ≤ xs.length * (w.narFrmCap + 2) + 1 := by
        intro xs hxs; induction xs with
        | nil => simp [ReversePublicFrontierTreeCm.rows, TreeIO.nil_width]
        | cons a tl ih =>
          simp only [ReversePublicFrontierTreeCm.rows, List.foldr_cons, TreeIO.pair_width,
            List.length_cons, Nat.succ_mul] at ih ⊢
          have h1 := hxs a List.mem_cons_self
          have h2 := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
          omega
      have h1 := go ((snapN N w).past ++ (snapN N w).frontier) (hArcElemW N w)
      omega
    have hArcTblW : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        width (PairedArchiveParityOrdinalCm.table 0 ((snapN N w).past ++ (snapN N w).frontier))) :=
      hArcRowsW
    have hRecLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => (snapN N w).records.length) :=
      ((c 2).left hMinR).mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [snapN]
        rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.hMainRecsEq.2.1]
        exact w.hWideInp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hRecDataR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (batch (HistoryDemandSurveyCm.mainFrame (snapN N w).firstLo (snapN N w).firstHi) (snapN N w).records).length) := by
      refine (hRecLenR.right (hMR.add (c 1))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN]
      have hS := w.hSnapFields
      rw [hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact batch_length (HistoryDemandSurveyCm.mainFrame w.lo w.hi) w.mainRecs w.hMainRecsEq.2.2
    have hReqLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
        (Survey.records (CappedPrivateDescendantDemandCm.requests (snapN N w).commonLo
          (FifthOwnRationalPopulation.rationalCutoff N) (snapN N w).records) 0).length) := by
      refine (hRecLenR.right (((((c 4).left hRecLenR.size).add
        ((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6)))).add (c 20)))).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN] at *
      have hS := w.hSnapFields
      let hReq := CappedPrivateDescendantDemandCm.requests w.snap.commonLo
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.snap.records
      have hWrBound : ∀ r ∈ hReq, width (BitYPrivate.listTree num r) ≤
          (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2 := by
        intro r hr
        obtain ⟨rec, hRecIn, rfl⟩ := List.mem_map.mp hr
        rw [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hRecIn
        have hFW := w.hMainRecsEq.2.2 rec hRecIn
        have hKL := (keys_len_le_mainFrame_width w.snap.commonLo
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi rec).trans hFW
        rw [listTree_width_eq_sum]
        have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys w.snap.commonLo
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec,
            width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
          have hpLe := mainKeys_mem_le_hi w.snap.commonLo (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec p hp
          have h1 := BitTape.Genus.width_num p; have h2 := Nat.size_le_size hpLe; omega
        have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
        unfold HistoryDemandSurveyCm.mainKeys at hSum
        have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
            (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      let K := (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6)
      have go : ∀ (k0 : ℕ) (rs : List (List ℕ)),
          (∀ r ∈ rs, width (BitYPrivate.listTree num r) ≤ K + 2) →
          (Survey.records rs k0).length ≤ rs.length * (4 * (k0 + rs.length).size + K + 20) := by
        intro k0 rs
        induction rs generalizing k0 with
        | nil => intro _; simp [Survey.records, batch]
        | cons r tl ih =>
          intro hrs
          have hStep : (Survey.records (r :: tl) k0).length =
              width (Survey.numbered k0 r) + 1 + (Survey.records tl (k0 + 1)).length := by
            unfold Survey.records batch Packing.segment
            simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil, TreeIO.tape_len]
          have h1 : width (Survey.numbered k0 r) ≤ 4 * (k0 + (tl.length + 1)).size + K + 19 := by
            unfold Survey.numbered; rw [TreeIO.pair_width]
            have hK := BitTape.Genus.width_num k0
            have hKSz : k0.size ≤ (k0 + (tl.length + 1)).size := Nat.size_le_size (by omega)
            have hW := hrs r List.mem_cons_self
            omega
          have h2 := ih (k0 + 1) (fun b hb => hrs b (List.mem_cons_of_mem _ hb))
          have hSh : k0 + 1 + tl.length = k0 + (tl.length + 1) := by omega
          rw [hSh] at h2
          rw [List.length_cons, Nat.add_mul, one_mul]
          omega
      have hG := go 0 hReq hWrBound
      have hRL : hReq.length = w.snap.records.length := List.length_map ..
      simp only [Nat.zero_add, hRL] at hG
      exact hG
    have hSeedModelR : Rate 0 (fun N (w : X N) => width (snapN N w).seedModel) := by
      let Ccap := width (BitTape.Private.Capture.config PrivatePlanInputCm.caps) +
        width (BitTape.Private.Capture.counts MainPrivateScreenScan.zeroCounts) + 100
      have hRawSz : Rate (X := X) 0 (fun N _ =>
          (Wave3GPrivateTenCenteredVisit.raw N (B privateRates) (ζ privateRates)).size) := by
        have hRawPos : (0 : ℝ) < ((Wave3GPrivateTenCenteredVisit.rawRate (B privateRates) (ζ privateRates) : ℚ) : ℝ) := by
          unfold Wave3GPrivateTenCenteredVisit.rawRate
          have hZ : (ζ privateRates : ℝ) = (z : ℝ) := by
            change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
          push_cast; linarith
        exact (RetimedMainFloorSharpRateCm.units_rate (X := X) hRawPos).size
      refine ((((c 20).left bits).add ((c 4).left hRawSz)).add (c Ccap)).mono
        (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN] at *
      rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold PrivateSharedBootCm.model BitTape.Private.Capture.Slot.model BitTape.Private.Capture.packet
        BitYPrivate.pairCodeTree PrivatePlanInputCm.context
      simp only [TreeIO.pair_width, TreeIO.nil_width]
      have h1 := BitTape.Genus.width_num (w.u * w.v)
      obtain ⟨hASz, hRSz⟩ := BitTape.Private.Class.class_width (classEquiv.symm w.x.1)
      have h2 := BitTape.Genus.width_num (classEquiv.symm w.x.1).a
      have h3 := BitTape.Private.Class.width_int (classEquiv.symm w.x.1).r
      have h4 := BitTape.Genus.width_num (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (w.u * w.v) w.pos))
      have hRawEq : PrivateArrayQuotaMountCm.raw (privateQuery privateRates (w.u * w.v) w.pos) =
          Wave3GPrivateTenCenteredVisit.raw (w.u * w.v) (B privateRates) (ζ privateRates) :=
        PrivateArrayQuotaMountCm.raw_eq (privateQuery privateRates (w.u * w.v) w.pos)
      rw [hRawEq] at h4 ⊢
      have h5 : width (num 1) ≤ 6 := by decide
      have h6 : width (num 0) ≤ 6 := by decide
      dsimp only [Ccap, PrivateCanonicalProduct.PairCode.ofAccepted]; omega
    have hSeedAR : Rate 0 (fun N (w : X N) => (snapN N w).seedA.size) :=
      bits.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [snapN] at *
        rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        exact Nat.size_le_size (stage1_seed_properties .nil PrivatePlanInputCm.caps w.x.1).1.le)
    have hScalarParams : Rate 0 (fun N (w : X N) =>
        (snapN N w).commonLo.size + (snapN N w).firstLo.size + (snapN N w).firstHi.size +
        (snapN N w).privateCount.size + width (snapN N w).key +
        width (WideMainDemandCm.info (snapN N w).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snapN N w).records).h +
        (WideMainDemandCm.info (snapN N w).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snapN N w).records).d) := by
      have hLoISz : Rate (X := X) 0 (fun N _ => (wideLower column N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      have hInfoD : Rate 0 (fun N (w : X N) =>
          (WideMainDemandCm.info (snapN N w).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snapN N w).records).d) :=
        (((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2)).mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN] at *
          unfold WideMainDemandCm.info Survey.Before.Info.d WideMainDemandCm.demand
          refine Survey.largest_le.mpr fun y hy => ?_
          obtain ⟨rec, hRecIn, rfl⟩ := List.mem_map.mp hy
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hRecIn
          have hFW := w.hMainRecsEq.2.2 rec hRecIn
          have hKL := (keys_len_le_mainFrame_width w.snap.commonLo
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi rec).trans hFW
          unfold Survey.wr; rw [listTree_width_eq_sum]
          have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys w.snap.commonLo
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec,
              width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
            have hpLe := mainKeys_mem_le_hi w.snap.commonLo (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec p hp
            have h1 := BitTape.Genus.width_num p; have h2 := Nat.size_le_size hpLe; omega
          have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
          have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
              (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega)
      have hInfoH : Rate 0 (fun N (w : X N) =>
          width (WideMainDemandCm.info (snapN N w).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snapN N w).records).h) :=
        ((((((c 4).left hRecLenR.size).add ((c 4).left hInfoD.size)).add
          (((c 4).left hLoISz).add ((c 4).left hCutSz))).add (c 20))).mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN] at *
          unfold WideMainDemandCm.info Survey.Before.Info.h Survey.state BandLowerDependenciesCm.bounds
          simp only [TreeIO.pair_width, WideMainDemandCm.demand]
          have h1 := BitTape.Genus.width_num w.snap.records.length
          have h2 := BitTape.Genus.width_num (Survey.largest (List.map
            (HistoryDemandSurveyCm.mainKeys w.snap.commonLo (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))) w.snap.records))
          have h3 := BitTape.Genus.width_num w.snap.commonLo
          have h4 := BitTape.Genus.width_num (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
          rw [w.hSnapFields.2.2.2.2.2.2.1] at h2 h3 ⊢
          omega)
      have hCLo : Rate 0 (fun N (w : X N) => (snapN N w).commonLo.size) :=
        hLoISz.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN]
          rw [w.hSnapFields.2.2.2.2.2.2.1])
      have hFLo : Rate 0 (fun N (w : X N) => (snapN N w).firstLo.size) :=
        hLoR.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.1])
      have hFHi : Rate 0 (fun N (w : X N) => (snapN N w).firstHi.size) :=
        hHiR.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.1])
      have hPCnt : Rate 0 (fun N (w : X N) => (snapN N w).privateCount.size) :=
        hRowsLenR.size.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.1, w.hRowCntEq])
      have hKeyR : Rate 0 (fun N (w : X N) => width (snapN N w).key) :=
        hKeyW.mono (Eventually.of_forall fun N w => by
          rcases w with ⟨w, rfl⟩; dsimp only [snapN]
          rw [w.hSnapFields.2.2.2.2.2.2.2.2.2.2.1])
      exact (((((hCLo.add hFLo).add hFHi).add hPCnt).add hKeyR).add hInfoH).add hInfoD
    have hResCntW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
        let aE := projectedPayload (maN N w).outs (maN N w).rows
        let bE := projectedPayload (wiN N w).outs (wiN N w).rows
        let cE := projectedPayload (naN N w).outs (naN N w).rows
        let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((naN N w)))
        width (snapshotInput (snapN N w) (maN N w) (wiN N w) (naN N w) aE bE cE cpE).resident.mixed.counts) := by
      let Ccnt := width (CofinalCRTResidentContextsCm.counts .nil) + 10
      refine (hBodyW.add ((c Ccnt).widen hη)).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN, maN, wiN, naN] at *
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      dsimp only [snapshotInput, CofinalMixedInstallExecCm.Input.resident, MixedExpandedFlagsCm.Resident.mixed,
        CofinalMixedInstallExecCm.Input.packet, CofinalMixedInstallExecCm.Input.k, CofinalMixedInstallExecCm.Input.family,
        CofinalMixedInstallExecCm.Input.main, CofinalMixedInstallExecCm.Input.narrow]
      have hFam := w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hFam]
      unfold CofinalCRTResidentContextsCm.counts
      dsimp only [Ccnt, CofinalCRTResidentContextsCm.counts]
      simp only [TreeIO.pair_width]
      have hSub : width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
          w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp).right.right.right.left ≤
          width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
            w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp) :=
        (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans (width_right_le _)))
      omega
    have hPktW : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
        let aE := projectedPayload (maN N w).outs (maN N w).rows
        let bE := projectedPayload (wiN N w).outs (wiN N w).rows
        let cE := projectedPayload (naN N w).outs (naN N w).rows
        let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((naN N w)))
        width (snapshotInput (snapN N w) (maN N w) (wiN N w) (naN N w) aE bE cE cpE).packet) := by
      let Cpkt := width (CofinalCRTResidentContextsCm.output 0 0 0 .nil) + 80
      refine ((((c 4).left hBodyW).add ((((c 20).left bits).add ((c 8).left hAccLenR.size)).widen hη)).add
          ((c Cpkt).widen hη)).mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only [snapN, maN, wiN, naN] at *
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      dsimp only [snapshotInput, CofinalMixedInstallExecCm.Input.resident, MixedExpandedFlagsCm.Resident.mixed,
        CofinalMixedInstallExecCm.Input.packet, CofinalMixedInstallExecCm.Input.k, CofinalMixedInstallExecCm.Input.family,
        CofinalMixedInstallExecCm.Input.main, CofinalMixedInstallExecCm.Input.narrow]
      have hFam := w.hSnapFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hFam]
      unfold CofinalCRTResidentContextsCm.output ResidentRecipeQueueCm.context
        metadata CofinalCRTResidentContextsCm.counts
        CofinalCRTResidentContextsCm.book
      dsimp only [Cpkt, CofinalCRTResidentContextsCm.output, ResidentRecipeQueueCm.context,
        metadata, CofinalCRTResidentContextsCm.counts,
        CofinalCRTResidentContextsCm.book]
      simp only [TreeIO.pair_width, TreeIO.nil_width]
      have hN1 := BitTape.Genus.width_num (w.u * w.v)
      have hN2 := BitTape.Genus.width_num (w.u * w.v).size
      have hN2Sz : (w.u * w.v).size.size ≤ (w.u * w.v).size := Nat.size_le.mpr Nat.lt_two_pow_self
      have hKLen : (AcceptedFieldArchiveCm.accepted w.na.outs).length =
          (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length := by
        have hC : ∀ {N d1 d2 : ℕ} (o1 : List (Outcome N (Accepted d1))) (o2 : List (Outcome N (Accepted d2))),
            d1 = d2 → HEq o1 o2 → (AcceptedFieldArchiveCm.accepted o1).length = (AcceptedFieldArchiveCm.accepted o2).length := by
          rintro N d _ o1 o2 rfl hO; cases eq_of_heq hO; rfl
        have hS := w.hSnapFields
        exact hC w.na.outs w.st1.outsGrp
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hKLen]
      have hK0 := BitTape.Genus.width_num ((AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length + 1)
      have hK0Sz := nat_size_add_le (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length 1
      have h1Sz : (1 : ℕ).size = 1 := by decide
      have hK1 := BitTape.Genus.width_num ((AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length + 2)
      have hKSz := nat_size_add_le (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length 2
      have h2Sz : (2 : ℕ).size = 2 := by decide
      have hS1 : width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
          w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp).right.right.right.left ≤ _ :=
        (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans (width_right_le _)))
      have hS2 : width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
          w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp).right.right.right.right.left ≤ _ :=
        (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans ((width_right_le _).trans (width_right_le _))))
      omega
    have hResFamCongr : ∀ {N d1 d2 : ℕ} (o1 : List (Outcome N (Accepted d1))) (o2 : List (Outcome N (Accepted d2)))
        (rs1 rs2 : List T) (s1 s2 : T), d1 = d2 → HEq o1 o2 → rs1 = rs2 → s1 = s2 →
        ResidentAcceptedFamilyCm.output N d1 (projectedPayload o1 rs1) s1 =
        ResidentAcceptedFamilyCm.output N d2 (projectedPayload o2 rs2) s2 := by
      rintro N d _ o1 o2 rs _ s _ rfl hO rfl rfl; cases eq_of_heq hO; rfl
    have hAccLenCongr : ∀ {N d1 d2 : ℕ} (o1 : List (Outcome N (Accepted d1))) (o2 : List (Outcome N (Accepted d2))),
        d1 = d2 → HEq o1 o2 → (AcceptedFieldArchiveCm.accepted o1).length = (AcceptedFieldArchiveCm.accepted o2).length := by
      rintro N d _ o1 o2 rfl hO; cases eq_of_heq hO; rfl
    have hM0 := mixWorkCap_rate_eta (X := X) (η := 13 / 100) (b := (B privateRates : ℝ))
      (fun N w => Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit (snapN N w))
      (fun _ w => w.σM) (fun _ w => w.σW) (fun _ w => w.σN)
      mMirN snapN maN wiN naN hLimR hMainFam hWideFam hNarFam
      (hBooksW.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [snapN]; exact le_rfl))
      (hFamsOutSum.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [maN, wiN, naN]
        have hS := w.hSnapFields
        have h1 := hResFamCongr w.ma.outs w.st1.outsMain w.ma.rows w.st1.rowsMain w.ma.seed
          (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nMain (w.u * w.v)) (MMain (w.u * w.v)))
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 := hResFamCongr w.wi.outs w.st1.outsWide w.wi.rows w.st1.rowsWide w.wi.seed
          (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nWide (B column) (w.u * w.v)) (MWide (B column) (w.u * w.v)))
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h3 := hResFamCongr w.na.outs w.st1.outsGrp w.na.rows w.st1.rowsGrp w.na.seed
          (WideActualFreshSetupGeometryCm.closure (w.u * w.v) (nGrp (w.u * w.v)) (MGrp (w.u * w.v)))
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [h1, h2, h3]))
      (hAccLenR.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [naN]
        have hS := w.hSnapFields
        exact le_of_eq (hAccLenCongr w.na.outs w.st1.outsGrp
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
      hSeedModelR hSeedAR hScalarParams hPastStr hFrontStr hArcLenR hArcRowsW hArcTblW
      hRecLenR hRecDataR hReqLenR hResCntW hPktW
    refine (hM0.widen (max_le h3ηb le_rfl)).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only [snapN, maN, wiN, naN]; exact le_rfl
  have hWideFirstMixR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      let accCount := (AcceptedFieldArchiveCm.accepted w.st1.outsGrp).length
      let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (w.u * w.v) w.lo w.hi
        w.rowCount w.roomRules w.st1.aKey.key w.dT.firstMulti w.dT.laterMulti w.st1.rowsGrp accCount
      let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit w.snap)
        w.snap w.ma w.wi w.na w.σM w.σW w.σN
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound w.src firstCap mixCap) :=
    (((hFirstCapR.add hMirrorSrcR).add ((c 2).left hMixCapR)).add ((c 10).widen hb0)).widen hba |>.mono
      (Eventually.of_forall fun N w => by
        unfold Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
          Wave3GConcreteMultiMixedExecCm.mixedWorkBound
        dsimp only; omega)
  exact ⟨hWideFirstMixR, hCopyR, hItemsCapR, hBodyW, hMergedBookW, hNarArchR, hNarFrmR⟩

set_option maxHeartbeats 32000000 in
/-- Helper 3d: Stage-4 `driverWorkCap` has `Rate (2 * B privateRates + z / 2)` on `FibreBillWitness`! -/
private theorem fibreBill_stage4_driver_rate
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (_hSubdiv : RoomSubdivided room)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (_zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (_mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (_descEq : column.descending = room.parameters.descending)
    (_auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (wideWordCap : ℕ → ℕ)
    (hWideWordCapR : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N))
    (hMR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.M))
    (hMinR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.minRows))
    (hRowsLenR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.rowsT.length))
    (hmR : Rate (13 / 100 : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.setupOut.groupedPool.aTailGrp.length))
    (hWideItemsLenR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.wideItems.length))
    (hMainWideLenR : Rate (B privateRates : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.inpT.mainWide.length))
    (hItemsCapR : Rate (B privateRates : ℝ) (fun N (_w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) =>
      (column.descending.length + 1) *
        bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap N
          column.descending.length))
    (hBodyW : Rate (13 / 100 : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
        w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp)))
    (hMergedBookW : Rate (13 / 100 : ℝ) (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      width (concreteMergedBook w.setupOut).left.left))
    (hNarArchR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.narArchCap))
    (hNarFrmR : Rate 0 (fun N (w : FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap N) => w.narFrmCap)) :
    let X := FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      let F := concreteFamilyOfOpened w.setupOut
      let body := concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
        w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp
      let slots := concreteRecipeSlots F body w.cols0 w.ready0
      let solverLim := concreteSolverLimit w.ledgerT
      let pCaps := concreteCaps F w.ref
      let D := exactDriverWorkBoundsSplit w.cols0 w.K_prop F body w.ledgerT pCaps w.scratch slots
        (w.u * w.v).size w.qQuota solverLim w.qPos (Wave3GSparseFiniteLossCm.streamOfBits w.midS) 0
        (w.dT.firstMulti.map Multi.certificate) (w.dT.laterMulti.map Multi.certificate)
        w.eraseCost w.erasureMaxCap w.inputMaxCap w.mixedStepsCap w.maxFlagCap
      Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (w.setupOut.groupedPool.aTailGrp.length + 2) w.ledgerT D) := by
  intro X
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hWWCap : Rate (X := X) 0 (fun N _ => wideWordCap N) := hWideWordCapR.pull (fun _ _ => ())
  obtain ⟨hlow, _, hBcol2425Q, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcol9508 : (9508 / 10000 : ℝ) ≤ (B column : ℝ) := hlow
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by linarith
  have hBcolBpriv : (B column : ℝ) < (B privateRates : ℝ) := marginBase
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by linarith
  have hb0 : (0 : ℝ) ≤ (B privateRates : ℝ) := hBprivPos.le
  have hη : (0 : ℝ) ≤ 13 / 100 := by norm_num
  have ha0 : (0 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have h2b : 2 * (B privateRates : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hb3η : (B privateRates : ℝ) + 3 * (13 / 100 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have h4η : 4 * (13 / 100 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hbη : (B privateRates : ℝ) + (13 / 100 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hba : (B privateRates : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hηb : (13 / 100 : ℝ) ≤ (B privateRates : ℝ) := by linarith
  -- Elementary `Rate 0` / `Rate η` / `Rate b` pieces
  have hCutSz : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    rationalCutoff_rate_1100.size
  have hNMainR : Rate (X := X) 0 (fun N _ => nMain N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
        (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N h _
      unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega)
  have hNWideR : Rate (X := X) 0 (fun N _ => nWide (B column) N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually
        (δ := RetimedWideGeometryCm.degreeRate (B column))
        (by unfold RetimedWideGeometryCm.degreeRate; linarith)] with N h _
      unfold nWide at *; omega)
  have hNGrpR : Rate (X := X) 0 (fun N _ => nGrp N) :=
    bits.mono (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
        Coppersmith.kappa_u_pos.le, eventually_gt_atTop (0 : ℕ)] with N h hPos _
      unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; omega)
  let nMaxF : Cost X := fun N _ => max (nMain N) (max (nWide (B column) N) (nGrp N))
  have hNMaxR : Rate 0 nMaxF :=
    ((hNMainR.add hNWideR).add hNGrpR).mono (Eventually.of_forall fun _ _ => by dsimp only [nMaxF]; omega)
  have hTwoPowR : Rate (X := X) 0 (fun N _ => 2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2)) :=
    twoPow_fieldDegrees_rate0 (X := X) room column colEq
  have hOriginSz : Rate 0 (fun N (w : X N) =>
      (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size) := by
    have hRowCntR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) => w.rowCount) :=
      hRowsLenR.mono (Eventually.of_forall fun _ w => le_of_eq w.hRowCntEq)
    have hDom : Rate 0 (fun N (w : X N) => w.rowCount.size + N.size + w.wideItems.length.size + 10) :=
      (((hRowCntR.size.add bits).add hWideItemsLenR.size).add (c 10))
    refine hDom.mono (Eventually.of_forall fun N w => ?_)
    unfold WideAuxJobInputCm.origin
    have h1 := nat_size_add_le (w.rowCount + 2 * N) w.wideItems.length
    have h2 := nat_size_add_le w.rowCount (2 * N)
    have h3 : (2 * N).size ≤ N.size + 2 := by
      have h := BitYArithmetic.size_mul 2 N
      have : (2 : ℕ).size = 2 := by decide
      omega
    omega
  -- 1. `cols0` (`Rate η`), `K_prop` (`Rate 0`), and `concreteFamilyOfOpened` transported to `N`!
  have hQSzCap : Rate (X := X) 0 (fun N _ => N.size) := bits
  have hTBitsR : Rate (X := X) 0 (fun N _ =>
      max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) := by
    have hSigMainSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size) := by
      have hUB : Rate (X := X) 0 (fun N _ => (LatePrivateCutoffs.units (B column) N).size) :=
        (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
      refine ((((c 10020).left bits).add ((c 10200).left hUB)).add (c 20050)).mono
        (Eventually.of_forall fun N _ => ?_)
      unfold FiniteGaussianCost.radius RetimedMainExactSetupCm.sigma Wave3GPrivateTenMainInputs.sigma
        Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top Wave3GPrivateTenMainInputs.base
        FifthWindowCase.boxBits FifthWindowCase.topBits
      have h0 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2 * N.size ^ 10) (N.size ^ 10)
      have h1 := BitYArithmetic.size_mul ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
        5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2) (N.size ^ 10)
      have h2 : ((2 ^ ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000)) ^ 2).size =
          2 * ((5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000) + 1 := by
        rw [← pow_mul, mul_comm, Nat.size_pow]
      have h3 := BitYArithmetic.size_pow N.size 10
      have h4 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h5 : (N.size - 5) / (2 * FifthWindowCase.kTop N) - 1 ≤ N.size :=
        (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5))
      have h6 : (5001 * ((N.size - 5) / (2 * FifthWindowCase.kTop N) - 1) +
          5099 * ((LatePrivateCutoffs.units (B column) N).size - 1) + 9999) / 10000 ≤
          5001 * N.size + 5099 * (LatePrivateCutoffs.units (B column) N).size + 9999 :=
        (Nat.div_le_self _ _).trans (by omega)
      omega
    have hSigAuxSz : Rate (X := X) 0 (fun N _ =>
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size) := by
      refine (((c 30).left bits).add (c 40)).mono ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
      unfold FiniteGaussianCost.radius AuxiliaryPrintedScales.noise
      have h0 := BitYArithmetic.size_mul (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊) (N.size ^ 10)
      have h1 := BitYArithmetic.size_pow N.size 10
      have h2 : (2 ^ ⌈Real.sqrt (N.size : ℝ)⌉₊).size = ⌈Real.sqrt (N.size : ℝ)⌉₊ + 1 := Nat.size_pow
      have h3 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      have h4 : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hPos)
      have hc : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size :=
        Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ h4 (by decide : (2 : ℕ) ≠ 0)⟩)
      omega
    exact ((hSigMainSz.add hSigAuxSz).add (c 10)).mono (Eventually.of_forall fun _ _ => by omega)
  have hHeightLeN : ∀ (δ : ℝ) (N : ℕ), 1 ≤ N → AuxiliaryPrintedScales.height δ N ≤ N := fun δ N hN1 => by
    unfold AuxiliaryPrintedScales.height
    apply Nat.floor_le_of_le
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree δ N : ℝ) := by
      unfold ActualFieldDegree.degree ActualFieldDegree.rounded
      exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target δ N - 1) / 2⌉₊ + 1)
    exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one])
  have hFPle : ∀ {M Q : ℕ}, Q ∈ FifthIncoming.fieldPrimes M → Q ≤ M := fun hQ =>
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).2
  have hOffle : ∀ {M r : ℕ}, r ∈ FifthIncoming.offsets M → r ≤ M := fun hr =>
    (Finset.mem_Ioc.mp hr).2.trans (by omega)
  have hCols0R : Rate (13 / 100 : ℝ) (fun N (w : X N) => w.cols0) := by
    have hCap := colsExplicitCap_rate (X := X) (η := 13 / 100) hNMaxR hmR hQSzCap
      (hNMaxR.add (c 2)) hTBitsR (bits.pow 8)
    refine hCap.mono ?_
    filter_upwards [eventually_ge_atTop (2 ^ 64 : ℕ),
      NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
        (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num),
      NativeProbeActualMetadata.degree_half_eventually (δ := RetimedWideGeometryCm.degreeRate (B column))
        (by unfold RetimedWideGeometryCm.degreeRate; linarith),
      NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u) Coppersmith.kappa_u_pos.le]
      with N hN64 hHalfM hHalfW hHalfG w
    rcases w with ⟨w, rfl⟩; dsimp only at *
    haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    have hSz64 : 64 ≤ (w.u * w.v).size := by
      have h1 : (2 ^ 64 : ℕ).size ≤ (w.u * w.v).size := Nat.size_le_size hN64
      rw [Nat.size_pow] at h1; omega
    have hN2 : 2 ≤ w.u * w.v := le_trans (by decide : 2 ≤ 2 ^ 64) hN64
    rw [w.hLedgerSpecs.2.1]
    have hQM : w.setupOut.main.leafMain.Q.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.main.hleafMainQ]
      exact Nat.size_le_size ((hFPle w.setupOut.main.hQMain).trans (hHeightLeN _ _ (by omega)))
    have hRM : w.setupOut.main.leafMain.r.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.main.hleafMainR]
      exact Nat.size_le_size ((hOffle w.setupOut.main.hrMain).trans (hHeightLeN _ _ (by omega)))
    have hQW : w.setupOut.wide.leafWide.Q.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.wide.hleafWideQ]
      exact Nat.size_le_size ((hFPle w.setupOut.wide.hQWide).trans (hHeightLeN _ _ (by omega)))
    have hRW : w.setupOut.wide.leafWide.r.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.wide.hleafWideR]
      exact Nat.size_le_size ((hOffle w.setupOut.wide.hrWide).trans (hHeightLeN _ _ (by omega)))
    have hQG : ∀ i : FieldSlot w.setupOut.groupedPool.aTailGrp.length,
        (SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i).Q.size ≤
          (w.u * w.v).size := fun i => by
      have hMem : SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i ∈
          w.setupOut.groupedPool.a0Grp :: w.setupOut.groupedPool.aTailGrp := by
        cases i with
        | none => exact List.mem_cons_self
        | some j => exact List.mem_cons_of_mem _ (List.get_mem _ _)
      exact Nat.size_le_size ((hFPle (w.hGrpAddr _ hMem).1).trans (hHeightLeN _ _ (by omega)))
    have hRG : ∀ i : FieldSlot w.setupOut.groupedPool.aTailGrp.length,
        (SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i).r.size ≤
          (w.u * w.v).size := fun i => by
      have hMem : SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i ∈
          w.setupOut.groupedPool.a0Grp :: w.setupOut.groupedPool.aTailGrp := by
        cases i with
        | none => exact List.mem_cons_self
        | some j => exact List.mem_cons_of_mem _ (List.get_mem _ _)
      exact Nat.size_le_size ((hOffle (w.hGrpAddr _ hMem).2).trans (hHeightLeN _ _ (by omega)))
    have hPMQ : (w.setupOut.main.PMain none).Q.size ≤ (w.u * w.v).size := by
      simpa [w.hMatch.main.Q] using hQM
    have hPMR : (w.setupOut.main.PMain none).r.size ≤ (w.u * w.v).size := by
      simpa [w.hMatch.main.r] using hRM
    have hPWQ : (w.setupOut.wide.PWide none).Q.size ≤ (w.u * w.v).size := by
      simpa [w.hMatch.wide.Q] using hQW
    have hPWR : (w.setupOut.wide.PWide none).r.size ≤ (w.u * w.v).size := by
      simpa [w.hMatch.wide.r] using hRW
    have hPGQ : ∀ i, (w.setupOut.groupedProbe.PGrp i).Q.size ≤ (w.u * w.v).size := fun i => by
      simpa [(w.hMatch.grp i).1.Q] using hQG i
    have hPGR : ∀ i, (w.setupOut.groupedProbe.PGrp i).r.size ≤ (w.u * w.v).size := fun i => by
      simpa [(w.hMatch.grp i).1.r] using hRG i
    have hPT := w.hProposalTape
    have hHalfM' : 2 * (nMain (w.u * w.v) + 2) ≤ (w.u * w.v).size := by
      unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega
    have hHalfW' : 2 * (nWide (B column) (w.u * w.v) + 2) ≤ (w.u * w.v).size := by
      unfold nWide at *; omega
    have hHalfG' : 2 * (nGrp (w.u * w.v) + 2) ≤ (w.u * w.v).size := by
      unfold nGrp; rw [Wave3GExactAuxDegree.exact (w.u * w.v) w.pos]; omega
    exact concreteColsExplicit_le_cap w.setupOut (nMaxF (w.u * w.v) ⟨w, rfl⟩) w.setupOut.groupedPool.aTailGrp.length
      (w.u * w.v).size (nMaxF (w.u * w.v) ⟨w, rfl⟩ + 2)
      (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (w.u * w.v) (B column)) (w.u * w.v).size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (w.u * w.v)) (w.u * w.v).size).size + 10)
      ((w.u * w.v).size ^ 8)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      le_rfl hQM hRM hQW hRW hQG hRG hPMQ hPMR hPWQ hPWR hPGQ hPGR
      hPT.1 hPT.2.1 hPT.2.2.1 hPT.2.2.2.1 hPT.2.2.2.2.1 hPT.2.2.2.2.2.1
      hPT.2.2.2.2.2.2.1 hPT.2.2.2.2.2.2.2.1 hPT.2.2.2.2.2.2.2.2.1
      (proposal_probe_bounds (w.setupOut.main.PMain none) hSz64 hHalfM' (w.setupOut.main.hPMainCoeff none)).1
      (proposal_probe_bounds (w.setupOut.wide.PWide none) hSz64 hHalfW' (w.setupOut.wide.hPWideCoeff none)).1
      (fun i => (proposal_probe_bounds (w.setupOut.groupedProbe.PGrp i) hSz64 hHalfG' (w.setupOut.groupedProbe.hPGrpCoeff i)).1)
  have hKPropR : Rate 0 (fun N (w : X N) => w.K_prop) := by
    have hCap := propExplicitCap_rate0 (X := X) hNMaxR hQSzCap (hNMaxR.add (c 2)) hTBitsR
    refine hCap.mono ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN2 w
    rcases w with ⟨w, rfl⟩; dsimp only at *
    haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    rw [w.hLedgerSpecs.2.2.1]
    have hQM : w.setupOut.main.leafMain.Q.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.main.hleafMainQ]
      exact Nat.size_le_size ((hFPle w.setupOut.main.hQMain).trans (hHeightLeN _ _ (by omega)))
    have hRM : w.setupOut.main.leafMain.r.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.main.hleafMainR]
      exact Nat.size_le_size ((hOffle w.setupOut.main.hrMain).trans (hHeightLeN _ _ (by omega)))
    have hQW : w.setupOut.wide.leafWide.Q.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.wide.hleafWideQ]
      exact Nat.size_le_size ((hFPle w.setupOut.wide.hQWide).trans (hHeightLeN _ _ (by omega)))
    have hRW : w.setupOut.wide.leafWide.r.size ≤ (w.u * w.v).size := by
      rw [w.setupOut.wide.hleafWideR]
      exact Nat.size_le_size ((hOffle w.setupOut.wide.hrWide).trans (hHeightLeN _ _ (by omega)))
    have hQG : ∀ i : FieldSlot w.setupOut.groupedPool.aTailGrp.length,
        (SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i).Q.size ≤
          (w.u * w.v).size := fun i => by
      have hMem : SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i ∈
          w.setupOut.groupedPool.a0Grp :: w.setupOut.groupedPool.aTailGrp := by
        cases i with
        | none => exact List.mem_cons_self
        | some j => exact List.mem_cons_of_mem _ (List.get_mem _ _)
      exact Nat.size_le_size ((hFPle (w.hGrpAddr _ hMem).1).trans (hHeightLeN _ _ (by omega)))
    have hRG : ∀ i : FieldSlot w.setupOut.groupedPool.aTailGrp.length,
        (SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i).r.size ≤
          (w.u * w.v).size := fun i => by
      have hMem : SharedProbeTablesCm.field (w.setupOut.groupedPool.a0Grp, w.setupOut.groupedPool.aTailGrp) rfl i ∈
          w.setupOut.groupedPool.a0Grp :: w.setupOut.groupedPool.aTailGrp := by
        cases i with
        | none => exact List.mem_cons_self
        | some j => exact List.mem_cons_of_mem _ (List.get_mem _ _)
      exact Nat.size_le_size ((hOffle (w.hGrpAddr _ hMem).2).trans (hHeightLeN _ _ (by omega)))
    have hPT := w.hProposalTape
    exact concretePropExplicit_le_cap w.setupOut (nMaxF (w.u * w.v) ⟨w, rfl⟩) (w.u * w.v).size
      (nMaxF (w.u * w.v) ⟨w, rfl⟩ + 2)
      (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (w.u * w.v) (B column)) (w.u * w.v).size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (w.u * w.v)) (w.u * w.v).size).size + 10)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      hQM hRM hQW hRW hQG hRG
      (by simpa [w.hMatch.main.Q] using hQM) (by simpa [w.hMatch.main.r] using hRM)
      (by simpa [w.hMatch.wide.Q] using hQW) (by simpa [w.hMatch.wide.r] using hRW)
      (fun i => by simpa [(w.hMatch.grp i).1.Q] using hQG i)
      (fun i => by simpa [(w.hMatch.grp i).1.r] using hRG i)
      hPT.1 hPT.2.1 hPT.2.2.1 hPT.2.2.2.1 hPT.2.2.2.2.1 hPT.2.2.2.2.2.1
      hPT.2.2.2.2.2.2.1 hPT.2.2.2.2.2.2.2.1 hPT.2.2.2.2.2.2.2.2.1
  -- 2. Peeling caps (`peelLimit`, `maxEntries`, `maxExp`, `codeSz`, `atomW`, `signedFrameW`) — all `Rate 0`!
  let numBands : ℕ := 1 + column.descending.length
  let codeSzC : Cost X := fun N w =>
    8 * (max (FifthOwnRationalPopulation.rationalCutoff N).size
      (w.setupOut.groupedPool.aTailGrp.length + 3).size) + 40
  let atomWC : Cost X := fun N w =>
    4 * max w.M (max (wideWordCap N) w.narArchCap) +
      8 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
      8 * (w.setupOut.groupedPool.aTailGrp.length + 3).size + 100
  let ruleMaxWC : Cost X := fun N w =>
    max ((wideWordCap N + 1) * (wideWordCap N + 4) *
      (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
        4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
      8 * (FifthOwnRationalPopulation.rationalCutoff N).size + 22)
    (((w.narArchCap + 1) * (w.narArchCap + 4) + 1) *
      (16 * codeSzC N w + 2 * atomWC N w + 4 * w.narArchCap + 100) + 16 * codeSzC N w + 200)
  let maxRuleLenC : Cost X := fun N w =>
    max ((wideWordCap N + 1) * (wideWordCap N + 4))
      ((w.narArchCap + 1) * (w.narArchCap + 4))
  let maxRuleExpC : Cost X := fun N w =>
    max N.size (max (wideWordCap N) w.narArchCap) + N.size + 4
  let initRowLenC : Cost X := fun _ w => (w.M + 1) * (w.M + 4)
  let initRowExpC : Cost X := fun N w => N.size + w.M + 4
  let maxEntriesC : Cost X := fun N w => (maxRuleLenC N w) ^ numBands * initRowLenC N w
  let maxExpC : Cost X := fun N w => (maxRuleExpC N w) ^ numBands * initRowExpC N w
  let wordTreeCapC : Cost X := fun N w =>
    maxEntriesC N w * (max (8 * codeSzC N w + 30) (atomWC N w + 5) + 4 * (maxExpC N w).size + 16) + 1
  have hm3SzR : Rate 0 (fun N (w : X N) => (w.setupOut.groupedPool.aTailGrp.length + 3).size) :=
    (hmR.add ((c 3).widen hη)).size
  have hCodeSzR : Rate 0 codeSzC :=
    (((c 8).left (hCutSz.add hm3SzR)).add (c 40)).mono
      (Eventually.of_forall fun _ _ => by dsimp only [codeSzC]; omega)
  have hAtomWR : Rate 0 atomWC :=
    (((((c 4).left ((hMR.add hWWCap).add hNarArchR)).add ((c 8).left hOriginSz)).add ((c 8).left hm3SzR)).add (c 100)).mono
      (Eventually.of_forall fun _ _ => by dsimp only [atomWC]; omega)
  have hRuleMaxWR : Rate 0 ruleMaxWC := by
    have hL : Rate 0 (fun N (w : X N) =>
        (wideWordCap N + 1) * (wideWordCap N + 4) *
          (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
          8 * (FifthOwnRationalPopulation.rationalCutoff N).size + 22) :=
      ((((hWWCap.add (c 1)).left (hWWCap.add (c 4))).left
        (((((c 20).left hWWCap).add ((c 4).left hOriginSz)).add ((c 4).left hCutSz)).add (c 81))).add
        ((c 8).left hCutSz)).add (c 22)
    have hR : Rate 0 (fun N (w : X N) =>
        ((w.narArchCap + 1) * (w.narArchCap + 4) + 1) *
          (16 * codeSzC N w + 2 * atomWC N w + 4 * w.narArchCap + 100) + 16 * codeSzC N w + 200) :=
      ((((((hNarArchR.add (c 1)).left (hNarArchR.add (c 4))).add (c 1)).left
        (((((c 16).left hCodeSzR).add ((c 2).left hAtomWR)).add ((c 4).left hNarArchR)).add (c 100))).add
        ((c 16).left hCodeSzR)).add (c 200))
    exact (hL.add hR).mono (Eventually.of_forall fun _ _ => by dsimp only [ruleMaxWC]; omega)
  have hMaxRuleLenR : Rate 0 maxRuleLenC :=
    (((hWWCap.add (c 1)).left (hWWCap.add (c 4))).add
      ((hNarArchR.add (c 1)).left (hNarArchR.add (c 4)))).mono
      (Eventually.of_forall fun _ _ => by dsimp only [maxRuleLenC]; omega)
  have hMaxRuleExpR : Rate 0 maxRuleExpC :=
    ((((bits.add hWWCap).add hNarArchR).add bits).add (c 4)).mono
      (Eventually.of_forall fun _ _ => by dsimp only [maxRuleExpC]; omega)
  have hInitRowLenR : Rate 0 initRowLenC := (hMR.add (c 1)).left (hMR.add (c 4))
  have hInitRowExpR : Rate 0 initRowExpC := (bits.add hMR).add (c 4)
  have hMaxEntR : Rate 0 maxEntriesC := (hMaxRuleLenR.pow numBands).left hInitRowLenR
  have hMaxExpR : Rate 0 maxExpC := (hMaxRuleExpR.pow numBands).left hInitRowExpR
  have hWordTreeCapR : Rate 0 wordTreeCapC :=
    (hMaxEntR.left ((((((c 8).left hCodeSzR).add (c 30)).add (hAtomWR.add (c 5))).add
      ((c 4).left hMaxExpR.size)).add (c 16))).add (c 1) |>.mono
      (Eventually.of_forall fun _ _ => by
        dsimp only [wordTreeCapC]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  have hPeelRes : ∀ N (w : X N),
      w.ledgerT.peelLimit ≤
        peelLimitCap numBands (ruleMaxWC N w) (maxRuleLenC N w) (maxRuleExpC N w)
          (initRowLenC N w) (initRowExpC N w) w.M (codeSzC N w) (atomWC N w) ∧
      ∀ raw ∈ DescendantExpandedSparseCm.selected w.ledgerT.original w.ledgerT.mask,
        ∀ row, raw.sparse 0 = some row →
          let peeled := SignedPeelingSubstitutionCm.peel
            (WideCompletionGateCm.eligible w.ledgerT.report w.ledgerT.resident.wide ++ w.ledgerT.resident.narrow)
            row.entries
          peeled.length ≤ maxEntriesC N w ∧
          (∀ e ∈ peeled, e.2.natAbs ≤ maxExpC N w ∧
            (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSzC N w) ∧
            (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomWC N w)) ∧
          width (PhysicalSignedPeelingCm.wordTree atomTree peeled) ≤ wordTreeCapC N w := by
    intro N w
    rcases w with ⟨w, rfl⟩; dsimp only at *
    have hPB := w.hPeelBands
    have hCap := concretePeelLimit_le_cap w.ledgerT.original w.ledgerT.mask w.peelBands
      (WideCompletionGateCm.eligible w.ledgerT.report w.ledgerT.resident.wide ++ w.ledgerT.resident.narrow)
      hPB.2.1 (ruleMaxWC (w.u * w.v) ⟨w, rfl⟩) (maxRuleLenC (w.u * w.v) ⟨w, rfl⟩) (maxRuleExpC (w.u * w.v) ⟨w, rfl⟩)
      (initRowLenC (w.u * w.v) ⟨w, rfl⟩) (initRowExpC (w.u * w.v) ⟨w, rfl⟩) w.M
      (codeSzC (w.u * w.v) ⟨w, rfl⟩) (atomWC (w.u * w.v) ⟨w, rfl⟩)
      (by dsimp only [maxRuleLenC]; exact le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (le_max_left _ _))
      (by dsimp only [maxRuleExpC]; omega)
      hPB.2.2.1 hPB.2.2.2
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPeelEq, _, _, _⟩
    rw [hPB.1] at hCap
    rw [hPeelEq]
    exact hCap
  have hPeelLimR : Rate 0 (fun N (w : X N) => w.ledgerT.peelLimit) :=
    (peelLimitCap_rate0 (X := X) numBands hRuleMaxWR hMaxRuleLenR hMaxRuleExpR
      hInitRowLenR hInitRowExpR hMR hCodeSzR hAtomWR).mono
      (Eventually.of_forall fun N w => (hPeelRes N w).1)
  -- Per-row bounds on `w.ledgerT.retained` and `w.ledgerT.signed` (both via `hPeelRes`!)
  have hRetainedPeeled : ∀ N (w : X N), ∀ r ∈ w.ledgerT.retained,
      (PrivateMixedLedgersCm.result r).entries.length ≤ maxEntriesC N w ∧
      (∀ e ∈ (PrivateMixedLedgersCm.result r).entries, e.2.natAbs ≤ maxExpC N w ∧
        (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSzC N w) ∧
        (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomWC N w)) ∧
      width (PhysicalSignedPeelingCm.wordTree atomTree (PrivateMixedLedgersCm.result r).entries) ≤ wordTreeCapC N w := by
    intro N w r hr
    have hMem : r.source ∈ DescendantExpandedSparseCm.selected w.ledgerT.original w.ledgerT.mask := by
      have hSub : w.ledgerT.retained.map ReachedMixedLedgerCm.Ready.source =
          DescendantExpandedSparseCm.selected w.ledgerT.original w.ledgerT.mask := w.ledgerT.selected
      rw [← hSub]; exact List.mem_map_of_mem hr
    have hSp : r.source.sparse 0 = some r.signed := by
      rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, hWinF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rw [← hWinF]; exact r.valid
    exact (hPeelRes N w).2 r.source hMem r.signed hSp
  have hResIdLe : ∀ N (w : X N), ∀ r ∈ w.ledgerT.retained,
      width (PrivateMixedLedgersCm.result r).identity ≤ 2 * w.M + 1 := by
    intro N w r hr
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetBounds, _, _, _, _, _⟩
    have hSrcId : width (num r.source.index) ≤ w.M := by
      have h1 := (hRetBounds r hr).2
      unfold RetainedMainSignedJobCm.identity at h1
      rw [TreeIO.pair_width] at h1; omega
    have hVal := r.valid
    unfold ReachedRow.sparse at hVal
    cases hAns : r.source.answer with
    | failed => rw [hAns] at hVal; cases hVal
    | factor _ _ => rw [hAns] at hVal; cases hVal
    | row rs =>
      rw [hAns] at hVal
      have hEqS : r.signed = InitialMainSignedRowCm.signedRow w.ledgerT.windows.field r.source.index rs :=
        Option.some.inj hVal.symm
      have hResId : (PrivateMixedLedgersCm.result r).identity = T.pair (num r.source.index) (num r.source.index) := by
        unfold PrivateMixedLedgersCm.result OrderedPhysicalPeelCm.peeled PhysicalSignedPeelingCm.Row.identity
        rw [hEqS]; rfl
      rw [hResId, TreeIO.pair_width]; omega
  have hSignedRows : ∀ N (w : X N), ∀ s ∈ w.ledgerT.signed,
      width (PostPeelSignedArchiveCm.frame s) ≤ 2 * w.M + wordTreeCapC N w + 4 * N.size + 20 ∧
      s.entries.length ≤ maxEntriesC N w ∧
      ∀ e ∈ s.entries, e.2.natAbs ≤ maxExpC N w ∧
        (∀ rk, e.1 = .inl rk → (LiteralPublicRational.code rk).size ≤ codeSzC N w) ∧
        (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomWC N w) := by
    intro N w s hs
    unfold Ledger.signed at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hEL, hEach, hWT⟩ := hRetainedPeeled N w r hr
    have hIdW := hResIdLe N w r hr
    have hFrmW : width (PostPeelSignedArchiveCm.frame (PrivateMixedLedgersCm.result r)) ≤
        2 * w.M + wordTreeCapC N w + 4 * N.size + 20 := by
      unfold PostPeelSignedArchiveCm.frame PhysicalSignedPeelingCm.Row.tree
      simp only [TreeIO.pair_width]
      omega
    exact ⟨hFrmW, hEL, hEach⟩
  have hSignedFrameWR : Rate 0 (fun N (w : X N) => 2 * w.M + wordTreeCapC N w + 4 * N.size + 20) :=
    ((((c 2).left hMR).add hWordTreeCapR).add ((c 4).left bits)).add (c 20)
  have hOrigLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.original.length) :=
    ((c 2).left hMinR).mono (Eventually.of_forall fun _ w => by
      rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOrigLen, _, _, _, _, _, _, _⟩
      exact hOrigLen)
  have hRetLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.retained.length) :=
    hOrigLenR.mono (Eventually.of_forall fun _ w => by
      have h1 : w.ledgerT.retained.length = (DescendantExpandedSparseCm.selected w.ledgerT.original w.ledgerT.mask).length := by
        rw [← w.ledgerT.selected, List.length_map]
      rw [h1]
      unfold DescendantExpandedSparseCm.selected
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact Nat.min_le_left _ _))
  have hSignedLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.signed.length) :=
    hRetLenR.mono (Eventually.of_forall fun _ w => by unfold Ledger.signed; rw [List.length_map])
  -- 3. `common_signed_and_solverLimit_le` -> `solverLimit`, `records.length`, `count`, `wr`, `expFrameW`, `edges`, `cols`!
  let maxFlagCapC : Cost X := fun N w => 4 * atomWC N w + 4 * N.size ^ 8 + 40
  have hMaxFlagCapCR : Rate 0 maxFlagCapC := (((c 4).left hAtomWR).add ((c 4).left (bits.pow 8))).add (c 40)
  have hMaxFlagR : Rate 0 (fun N (w : X N) => w.maxFlagCap) :=
    hMaxFlagCapCR.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨w, rfl⟩; exact w.hPostPeelFlags.1)
  let maxTermsC : Cost X := fun N w => maxEntriesC N w * (maxFlagCapC N w + 1)
  let maxColCodeSzC : Cost X := fun N w =>
    32 * (max (FifthOwnRationalPopulation.rationalCutoff N).size
      (max (w.setupOut.groupedPool.aTailGrp.length + 3).size (max N.size (atomWC N w)))) + 100
  have hMaxTermsR : Rate 0 maxTermsC :=
    hMaxEntR.left (hMaxFlagCapCR.add (c 1))
  have hMaxColCodeR : Rate 0 maxColCodeSzC :=
    (((c 32).left (((hCutSz.add hm3SzR).add bits).add hAtomWR)).add (c 100)).mono
      (Eventually.of_forall fun _ _ => by dsimp only [maxColCodeSzC]; omega)
  have hCommonRes : ∀ N (w : X N),
      w.ledgerT.signed = w.ref.signed ∧
      ExpandedLedgerSurveyCm.rows w.ledgerT.records = ExpandedLedgerSurveyCm.rows w.ref.records ∧
      w.ledgerT.count = w.ref.count ∧
      w.ledgerT.records.length = w.ref.records.length ∧
      (∀ r ∈ w.ledgerT.records,
        r.expanded.terms.length ≤ maxTermsC N w ∧
        r.bound ≤ maxColCodeSzC N w ∧
        BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤
          (maxTermsC N w + 1) * (4 * (2 * maxColCodeSzC N w + 6) + 5) + 1 ∧
        width (ExpandedLedgerSurveyCm.frame r) ≤
          w.M + maxTermsC N w * (4 * (2 * maxColCodeSzC N w + 6) + 10) + 4 * maxColCodeSzC N w + 20) ∧
      concreteSolverLimit w.ledgerT ≤
        max 1 (max w.ref.records.length.size
          (max (BitYFlag.reduceCost (maxTermsC N w) (maxColCodeSzC N w) + 35)
            (max ((maxTermsC N w + 1) * (4 * (2 * maxColCodeSzC N w + 6) + 5) + 1)
              (w.M + maxTermsC N w * (4 * (2 * maxColCodeSzC N w + 6) + 10) + 4 * maxColCodeSzC N w + 20)))) := by
    intro N w
    rcases w with ⟨w, rfl⟩
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetBounds, hRecBound, _, _, _, _⟩
    refine common_signed_and_solverLimit_le w.ref w.ledgerT w.hCommon
      (maxTermsC (w.u * w.v) ⟨w, rfl⟩) (maxColCodeSzC (w.u * w.v) ⟨w, rfl⟩) w.M
      (fun r hr => ?_) (fun r hr hAll => ?_) (fun r hr => ?_)
    · have hP := w.hPostPeelFlags.2.2 r hr
      refine ⟨hP.1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right w.hPostPeelFlags.1 1)), hP.2⟩
    · rw [hRecBound r hr]
      have go : ∀ ts : List (ℕ × ZMod 2), (∀ e ∈ ts, e.1.size ≤ maxColCodeSzC (w.u * w.v) ⟨w, rfl⟩) →
          ts.foldr (fun e acc => max e.1.size acc) 0 ≤ maxColCodeSzC (w.u * w.v) ⟨w, rfl⟩ := by
        intro ts hts; induction ts with
        | nil => exact Nat.zero_le _
        | cons a tl ih => exact max_le (hts a List.mem_cons_self) (ih fun y hy => hts y (List.mem_cons_of_mem _ hy))
      exact go _ hAll
    · unfold Ledger.records at hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (hRetBounds r0 hr0).2
  let wrCapC : Cost X := fun N w => (maxTermsC N w + 1) * (4 * (2 * maxColCodeSzC N w + 6) + 5) + 1
  let expFrmCapC : Cost X := fun N w =>
    w.M + maxTermsC N w * (4 * (2 * maxColCodeSzC N w + 6) + 10) + 4 * maxColCodeSzC N w + 20
  have hWrCapR : Rate 0 wrCapC :=
    ((hMaxTermsR.add (c 1)).left ((((c 4).left (((c 2).left hMaxColCodeR).add (c 6))).add (c 5)))).add (c 1)
  have hExpFrmCapR : Rate 0 expFrmCapC :=
    (((hMR.add (hMaxTermsR.left ((((c 4).left (((c 2).left hMaxColCodeR).add (c 6))).add (c 10))))).add
      ((c 4).left hMaxColCodeR)).add (c 20))
  have hRecLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.records.length) :=
    hRetLenR.mono (Eventually.of_forall fun _ w => by unfold Ledger.records; rw [List.length_map])
  have hSolverLimR : Rate 0 (fun N (w : X N) => concreteSolverLimit w.ledgerT) := by
    have hRedR : Rate 0 (fun N (w : X N) => BitYFlag.reduceCost (maxTermsC N w) (maxColCodeSzC N w)) := by
      refine (((((hMaxTermsR.add (c 1)).left (hMaxTermsR.add (c 1))).left
        ((((c 80).left (hMaxColCodeR.add (c 1))).add (c 200)))).add (c 200))).mono
        (Eventually.of_forall fun N w => by
          unfold BitYFlag.reduceCost BitYSparseMount.unit
          nlinarith)
    refine ((((((c 1).add hRecLenR.size).add (hRedR.add (c 35))).add hWrCapR).add hExpFrmCapR)).mono
      (Eventually.of_forall fun N w => ?_)
    have h1 := (hCommonRes N w).2.2.2.2.2
    have h2 : w.ref.records.length = w.ledgerT.records.length := (hCommonRes N w).2.2.2.1.symm
    rw [h2] at h1
    dsimp only [wrCapC, expFrmCapC]
    omega
  have hEdgesR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      ((ExpandedLedgerSurveyCm.rows w.ledgerT.records).map List.length).sum) := by
    refine (hRecLenR.right (hMaxTermsR.add (c 1))).mono (Eventually.of_forall fun N w => ?_)
    unfold ExpandedLedgerSurveyCm.rows
    rw [List.map_map]
    have hS := sum_list_le_mul_max (fun r : ExpandedLedgerSurveyCm.Record => (ExpandedLedgerSurveyCm.row r).length)
      w.ledgerT.records (maxTermsC N w + 1) (fun r hr => by
        have hT := ((hCommonRes N w).2.2.2.2.1 r hr).1
        have hSub : (ExpandedLedgerSurveyCm.row r).length ≤ r.expanded.terms.length + 1 := by
          unfold ExpandedLedgerSurveyCm.row ExpandedRelationParityCm.codes ExpandedRelationParityCm.keys
          have hFL : (SparseParityRuns.flags id r.expanded.terms).length ≤ r.expanded.terms.length := by
            have hCombLen : ∀ (xs : List (SparseParityRuns.Entry ℕ)), (SparseParityRuns.combine id xs).length ≤ xs.length := by
              intro xs; induction xs with
              | nil => simp [SparseParityRuns.combine]
              | cons a tl ih =>
                unfold SparseParityRuns.combine
                cases hC : SparseParityRuns.combine id tl with
                | nil => simp
                | cons q next =>
                  rw [hC] at ih
                  dsimp only
                  split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega
            unfold SparseParityRuns.flags
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans ((hCombLen _).trans (by rw [List.length_mergeSort]))
          split_ifs <;> simp <;> omega
        omega)
    simpa only [Function.comp_def] using hS
  have hColsSpR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows w.ledgerT.records)).length) :=
    hEdgesR.mono (Eventually.of_forall fun _ w => by
      unfold LatePublicSparseErasure.keys SparseOrderedColumns.ordered
      exact (List.destutter_sublist _ _).length_le.trans (by rw [List.length_mergeSort, List.length_flatten]))
  have hSurvRes := surveyPrice_and_width_rate (X := X) hb0
    (fun N (w : X N) => w.ledgerT.records) (fun _ w => concreteSolverLimit w.ledgerT) wrCapC
    hRecLenR hEdgesR hSolverLimR hWrCapR
    (Eventually.of_forall fun N w r hr => ((hCommonRes N w).2.2.2.2.1 r hr).2.2.1)
  have hDimR := dimMountPrice_rate (X := X) hb0
    (fun N (w : X N) => w.ledgerT.records)
    (fun _ w => (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows w.ledgerT.records)).length)
    wrCapC hRecLenR hColsSpR hWrCapR
    (Eventually.of_forall fun N w r hr => ((hCommonRes N w).2.2.2.2.1 r hr).2.2.1)
  -- 4. `ratArchive_total_and_payload_rate` and `concreteCaps_bounds_le`
  have hRatArch := ratArchive_total_and_payload_rate (X := X) hb0
    (fun N (w : X N) => w.ledgerT.signed)
    (fun N w => 2 * w.M + wordTreeCapC N w + 4 * N.size + 20)
    maxEntriesC maxExpC codeSzC
    hSignedLenR hSignedFrameWR hMaxEntR hMaxExpR hCodeSzR
    (Eventually.of_forall fun N w s hs => by
      obtain ⟨h1, h2, h3⟩ := hSignedRows N w s hs
      exact ⟨h1, h2, fun e he => ⟨(h3 e he).1, (h3 e he).2.1⟩⟩)
  have hRatCapsR :
      Rate 0 (fun N (w : X N) => letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).budget.size) ∧
      Rate 0 (fun N (w : X N) => letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).width) ∧
      Rate 0 (fun N (w : X N) => letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).rowLength) := by
    have hB : ∀ N (w : X N), letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).budget = (w.u * w.v).size ∧
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).rowLength ≤ maxEntriesC N w ∧
        (concreteCaps (concreteFamilyOfOpened w.setupOut) w.ref).width ≤
          max (max 1 (codeSzC N w)) ((w.ref.signed.length * maxEntriesC N w * maxExpC N w).size) := by
      intro N w
      haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      refine concreteCaps_bounds_le (concreteFamilyOfOpened w.setupOut) w.ref
        (maxEntriesC N w) (maxExpC N w) (codeSzC N w) (fun s hs => ?_)
      have hsT : s ∈ w.ledgerT.signed := (hCommonRes N w).1.symm ▸ hs
      obtain ⟨_, h2, h3⟩ := hSignedRows N w s hsT
      exact ⟨h2, fun e he => ⟨(h3 e he).1, (h3 e he).2.1⟩⟩
    refine ⟨bits.size.mono (Eventually.of_forall fun N w => by rw [(hB N w).1, w.huv]),
      (((c 1).add hCodeSzR).add (((hSignedLenR.right hMaxEntR).right hMaxExpR).size)).mono
        (Eventually.of_forall fun N w => by
          have hSL : w.ref.signed.length = w.ledgerT.signed.length := congrArg List.length (hCommonRes N w).1.symm
          have hW := (hB N w).2.2; rw [hSL] at hW; omega),
      hMaxEntR.mono (Eventually.of_forall fun N w => (hB N w).2.1)⟩
  -- 5. `recipeSlots_caps_split_rate` and `fieldExecSum_and_crt_rate` (transported to `N`!)
  letI hNeN : ∀ N (w : X N), NeZero N := fun N w => ⟨by rw [← w.huv]; exact w.pos.ne'⟩
  let mC : Cost X := fun _ w => w.setupOut.groupedPool.aTailGrp.length
  let F_N : ∀ N (w : X N), Family N (mC N w + 2) := fun _ w => by
    rcases w with ⟨w, rfl⟩
    letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    exact concreteFamilyOfOpened w.setupOut
  let body_N : ∀ N, X N → T := fun _ w =>
    letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
      w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp
  let ready_N : ∀ N (w : X N), BitYFlag.Ready (F_N N w) (body_N N w) w.cols0 := fun N w => by
    rcases w with ⟨w, rfl⟩; dsimp only [F_N, body_N]; exact w.ready0
  let l_N : ∀ N, X N → Ledger N := fun _ w => w.huv ▸ w.ledgerT
  let dMaxC : Cost X := fun N w => nMaxF N w + 2
  let vMaxC : Cost X := fun N w => (nMaxF N w + 3) * N.size + 20
  let hLeadC : Cost X := fun N _ => N.size
  have hdMaxR : Rate 0 dMaxC := hNMaxR.add (c 2)
  have hvMaxR : Rate 0 vMaxC := ((hNMaxR.add (c 3)).left bits).add (c 20)
  have hRecSlots := recipeSlots_caps_split_rate (X := X) hη mC (fun _ w => w.cols0) (fun _ w => w.K_prop)
    dMaxC vMaxC hLeadC F_N body_N ready_N hmR hCols0R hKPropR hBodyW hdMaxR hvMaxR bits
    (Eventually.of_forall fun N w j => by
      rcases w with ⟨w, rfl⟩; dsimp only [F_N, mC, dMaxC, vMaxC, hLeadC]
      haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      have hP := w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.1 j
      have hLvl : (concreteFamilyOfOpened w.setupOut).level j + 2 =
          (LiteralPhysicalFieldData.low ((concreteFamilyOfOpened w.setupOut).proposal j)).length :=
        (LiteralPhysicalFieldData.width _).symm
      rw [hLvl]
      exact ⟨hP.2.1, hP.2.2.1, hP.2.2.2⟩)
  have hQQuotaR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.qQuota) :=
    ((c 32).left (RetimedMainFloorSharpRateCm.units_rate hBprivPos)).mono
      (Eventually.of_forall fun N w => by rw [w.hLedgerSpecs.1, w.huv])
  have hFieldCrt := fieldExecSum_and_crt_rate (X := X) hb0 hη h2b hbη
    mC (fun _ w => w.cols0) (fun _ w => w.qQuota) (fun _ _ => 0)
    dMaxC vMaxC hLeadC (fun N _ => 2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2))
    (fun N w => 2 * w.M + wordTreeCapC N w + 4 * N.size + 20) maxEntriesC maxExpC atomWC
    (fun _ w => w.qPos) F_N body_N ready_N l_N (fun _ w => Wave3GSparseFiniteLossCm.streamOfBits w.midS)
    hmR
    (hSignedLenR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [l_N]; exact le_rfl))
    (hSurvRes.1.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [l_N]; exact le_rfl))
    hdMaxR hvMaxR bits hTwoPowR hSignedFrameWR hMaxEntR hMaxExpR hAtomWR
    (Eventually.of_forall fun N w j => by
      rcases w with ⟨w, rfl⟩; dsimp only [F_N, mC, dMaxC, vMaxC, hLeadC]
      haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      have hP := w.hProposalTape.2.2.2.2.2.2.2.2.2.2.2.2.1 j
      exact ⟨hP.1, hP.2.1, Nat.pow_le_pow_right (by decide) hP.2.1, hP.2.2.1, hP.2.2.2⟩)
    (Eventually.of_forall fun N w s hs => by
      rcases w with ⟨w, rfl⟩; dsimp only [l_N] at hs
      obtain ⟨h1, h2, h3⟩ := hSignedRows (w.u * w.v) ⟨w, rfl⟩ s hs
      exact ⟨h1, h2, fun e he => ⟨(h3 e he).1, (h3 e he).2.2⟩⟩)
  -- 6. Erasure cost, `erasureMaxCap`, `inputMaxCap`, `mixedStepsCap`, and `exactLedgersBounds` fields!
  let wideCertWCapC : Cost X := fun N w =>
    (wideWordCap N + 1) * (wideWordCap N + 4) *
      (20 * wideWordCap N + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size +
        4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 81) +
      16 * (FifthOwnRationalPopulation.rationalCutoff N).size + wideWordCap N +
      4 * N.size + 4 * (WideAuxJobInputCm.origin w.rowCount N + w.wideItems.length).size + 90
  have hWideCertWCapR : Rate 0 wideCertWCapC :=
    (((((((hWWCap.add (c 1)).left (hWWCap.add (c 4))).left
      (((((c 20).left hWWCap).add ((c 4).left hOriginSz)).add ((c 4).left hCutSz)).add (c 81))).add
      ((c 16).left hCutSz)).add hWWCap).add ((c 4).left bits)).add ((c 4).left hOriginSz)).add (c 90)
  have hWideCertsLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (WideReachedQueueArchiveCm.certificates w.wideItems).length) :=
    hWideItemsLenR.mono (Eventually.of_forall fun _ w => by
      unfold WideReachedQueueArchiveCm.certificates; exact List.length_filterMap_le _ _)
  have hNarCertsLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      ((w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate).length) :=
    hItemsCapR.mono (Eventually.of_forall fun _ w => by
      rcases w with ⟨w, rfl⟩; rw [List.length_map]; exact w.hNarCounts.2.1)
  have hRepLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.report.length) :=
    hItemsCapR.mono (Eventually.of_forall fun _ w => by
      rcases w with ⟨w, rfl⟩; exact w.hNarCounts.2.2.2.1)
  have hWRadR : Rate 0 (fun N (w : X N) =>
      CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info (wideLower column (w.u * w.v))
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs, (w.u * w.v).size⟩) := by
    refine (((((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2)).add bits).add (c 10)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only
    unfold CofinalMeasuredRadixWidthCm.chosen; dsimp only
    have hD : (WideMainDemandCm.info (wideLower column (w.u * w.v))
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs).d ≤
        (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2 := by
      unfold WideMainDemandCm.info WideMainDemandCm.demand
      dsimp only
      refine Survey.largest_le.mpr fun y hy => ?_
      obtain ⟨rec, hRecIn, rfl⟩ := List.mem_map.mp hy
      have hFW : width (HistoryDemandSurveyCm.mainFrame w.lo w.hi rec) ≤ w.M := w.hMainRecsEq.2.2 rec hRecIn
      have hKL := (keys_len_le_mainFrame_width (wideLower column (w.u * w.v))
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi rec).trans hFW
      unfold Survey.wr; rw [listTree_width_eq_sum]
      have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec,
          width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
        have hpLe := mainKeys_mem_le_hi (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) rec p hp
        have h1 := BitTape.Genus.width_num p; have h2 := Nat.size_le_size hpLe; omega
      have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
      have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
          (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    omega
  have hKeysLenR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (w.u * w.v))
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs) 0).length) := by
    refine (hMainWideLenR.right (hMR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩; dsimp only
    let hReq := CappedPrivateDescendantDemandCm.requests (wideLower column (w.u * w.v))
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs
    have hEach : ∀ r ∈ hReq, r.length ≤ w.M := by
      intro r hr; obtain ⟨rec, hRecIn, rfl⟩ := List.mem_map.mp hr
      exact (keys_len_le_mainFrame_width (wideLower column (w.u * w.v))
        (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi rec).trans (w.hMainRecsEq.2.2 rec hRecIn)
    have go : ∀ (k0 : ℕ) (rs : List (List ℕ)), (∀ r ∈ rs, r.length ≤ w.M) →
        (PrivateRadixQueriesCm.keys rs k0).length ≤ rs.length * (w.M + 2) := by
      intro k0 rs; induction rs generalizing k0 with
      | nil => intro _; simp [PrivateRadixQueriesCm.keys]
      | cons r tl ih =>
        intro hrs
        rw [PrivateRadixQueriesCm.keys_cons]
        unfold PrivateRadixQueriesCm.rowKeys
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, Nat.succ_mul]
        have h1 := hrs r List.mem_cons_self
        have h2 := ih (k0 + 1) (fun b hb => hrs b (List.mem_cons_of_mem _ hb))
        omega
    have h1 := go 0 hReq hEach
    have h2 : hReq.length = w.inpT.mainWide.length :=
      (List.length_map _).trans w.hMainRecsEq.2.1
    dsimp only [hReq] at h1 h2
    rw [h2] at h1; exact h1
  let narCertWCapC : Cost X := fun N w =>
    4 * (FifthOwnRationalPopulation.rationalCutoff N).size +
      (w.narArchCap + 2) * (w.narArchCap + 2) + 20
  have hNarCertWCapR : Rate 0 narCertWCapC :=
    (((c 4).left hCutSz).add ((hNarArchR.add (c 2)).left (hNarArchR.add (c 2)))).add (c 20)
  have hWideCertRecW : ∀ N (w : X N), ∀ c0 ∈ WideReachedQueueArchiveCm.certificates w.wideItems,
      width (PrivateCompletionDictionaryCm.record c0) ≤ wideCertWCapC N w := by
    intro N w c0 hc0
    unfold WideReachedQueueArchiveCm.certificates at hc0
    obtain ⟨it, hit, hOpt⟩ := List.mem_filterMap.mp hc0
    have hP := w.hWideItemsProps.2 it hit
    have hR := (wideItem_raw_rule_room_le it (wideLower column (w.u * w.v))
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
      (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
      (wideWordCap (w.u * w.v)) hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).2.1
    unfold WideReachedQueueArchiveCm.Item.cert at hOpt
    cases hRep : it.reply with
    | failed => rw [hRep] at hOpt; cases hOpt
    | factor _ _ => rw [hRep] at hOpt; cases hOpt
    | row wd =>
      rw [hRep] at hOpt; cases Option.some.inj hOpt
      unfold PrivateCompletionDictionaryCm.record
      rw [TreeIO.pair_width]
      have hW0 : width (num it.prime) ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 1 :=
        (BitTape.Genus.width_num it.prime).trans (by have := Nat.size_le_size hP.2.2.1; omega)
      dsimp only [wideCertWCapC]
      have h1 : wideWordCap N = wideWordCap (w.u * w.v) := congrArg wideWordCap w.huv.symm
      have h2 : WideAuxJobInputCm.origin w.rowCount N = WideAuxJobInputCm.origin w.rowCount (w.u * w.v) :=
        congrArg (WideAuxJobInputCm.origin w.rowCount) w.huv.symm
      have h3 : FifthOwnRationalPopulation.rationalCutoff N = FifthOwnRationalPopulation.rationalCutoff (w.u * w.v) :=
        congrArg FifthOwnRationalPopulation.rationalCutoff w.huv.symm
      have h4 : N.size = (w.u * w.v).size := congrArg Nat.size w.huv.symm
      rw [h1, h2, h3, h4]
      omega
  have hNarCertRecW : ∀ N (w : X N), ∀ c0 ∈ (w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate,
      width (PrivateCompletionDictionaryCm.record c0) ≤ narCertWCapC N w := by
    intro N w c0 hc0
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc0
    have hM := w.hNarCounts.2.2.2.2.2.2.2 m hm
    unfold PrivateCompletionDictionaryCm.record Multi.certificate
    dsimp only
    rw [TreeIO.pair_width, listTree_width_eq_sum]
    have hW0 : width (num m.source.parent) ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 1 :=
      (BitTape.Genus.width_num m.source.parent).trans (by have := Nat.size_le_size hM.1; omega)
    have hSum : (m.archives.map (fun a : BandArchiveRationalParityCm.Archive => width a.tree + 1)).sum ≤ (w.narArchCap + 2) * (w.narArchCap + 2) := by
      have hEach : ∀ a ∈ m.archives, width a.tree + 1 ≤ w.narArchCap + 1 := fun a ha =>
        Nat.add_le_add_right (hM.2.2.2 a ha) 1
      have h1 := sum_list_le_mul_max (fun a : BandArchiveRationalParityCm.Archive => width a.tree + 1)
        m.archives (w.narArchCap + 1) hEach
      have h2 : m.archives.length ≤ w.narArchCap + 2 := hM.2.1.trans (by omega)
      exact h1.trans (Nat.mul_le_mul h2 (by omega))
    have hCutEq : (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size =
        (FifthOwnRationalPopulation.rationalCutoff N).size :=
      congrArg (fun x => (FifthOwnRationalPopulation.rationalCutoff x).size) w.huv
    dsimp only [narCertWCapC]; omega
  have hErasureMR : Rate 0 (fun N (w : X N) =>
      erasureMCap (wideLower column (w.u * w.v)) w.lo w.hi
        (CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs, (w.u * w.v).size⟩)
        w.mainRecs (WideReachedQueueArchiveCm.certificates w.wideItems)
        ((w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate) w.report) := by
    have hLoISz : Rate (X := X) 0 (fun N _ => (wideLower column N).size) :=
      (RetimedMainFloorSharpRateCm.units_rate hBcolPos).size
    have hWideDemR : Rate 0 (fun N (w : X N) =>
        wideDemandCap w.lo w.hi (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.mainRecs) := by
      have hDom : Rate 0 (fun N (w : X N) =>
          (4 * (wideLower column N).size + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 10) +
          w.inpT.mainWide.length.size +
          (w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2) +
            (w.M * (38 * ((wideLower column N).size + (FifthOwnRationalPopulation.rationalCutoff N).size) + 320) + 88))) :=
        (((((c 4).left hLoISz).add ((c 4).left hCutSz)).add (c 10)).add hMainWideLenR.size).add
          ((hMR.add (((hMR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2))).add
            ((hMR.left (((c 38).left (hLoISz.add hCutSz)).add (c 320))).add (c 88)))
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      rcases w with ⟨w, rfl⟩; dsimp only
      unfold wideDemandCap
      have hB : width (BandLowerDependenciesCm.bounds (wideLower column (w.u * w.v))
          (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))) ≤
          4 * (wideLower column (w.u * w.v)).size + 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 10 := by
        unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
        have h1 := BitTape.Genus.width_num (wideLower column (w.u * w.v))
        have h2 := BitTape.Genus.width_num (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)); omega
      rw [w.hMainRecsEq.2.1]
      have hFold : ∀ rs : List (Record (w.u * w.v)),
          (∀ a ∈ rs, width (HistoryDemandSurveyCm.mainFrame w.lo w.hi a) ≤ w.M) →
          rs.foldr (fun r acc => max acc (max (width (HistoryDemandSurveyCm.mainFrame w.lo w.hi r))
            (max (Survey.wr (HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) r))
              (HistoryDemandSurveyCm.mainFee (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) r)))) 0 ≤
          w.M + ((w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2) +
            (w.M * (38 * ((wideLower column (w.u * w.v)).size + (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size) + 320) + 88) := by
        intro rs hrs; induction rs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons]
          have hFW := hrs a List.mem_cons_self
          have hKL := (keys_len_le_mainFrame_width (wideLower column (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a).trans hFW
          have hWr : Survey.wr (HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a) ≤
              (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) + 2 := by
            unfold Survey.wr; rw [listTree_width_eq_sum]
            have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a,
                width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6 := fun p hp => by
              have hpLe := mainKeys_mem_le_hi (wideLower column (w.u * w.v))
                (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a p hp
              have h1 := BitTape.Genus.width_num p; have h2 := Nat.size_le_size hpLe; omega
            have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
            have hStep : w.M * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) ≤
                (w.M + 1) * (4 * (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size + 6) :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
            omega
          have hFee0 := mainFee_le_of_mainFrame_width (wideLower column (w.u * w.v))
            (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) w.lo w.hi a
          have hFee : HistoryDemandSurveyCm.mainFee (wideLower column (w.u * w.v))
              (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)) a ≤
              w.M * (38 * ((wideLower column (w.u * w.v)).size + (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size) + 320) + 88 :=
            hFee0.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFW) 88)
          have hTl := ih (fun b hb => hrs b (List.mem_cons_of_mem _ hb))
          omega
      have hF := hFold _ w.hMainRecsEq.2.2
      omega
    refine ((((c 30).add hWRadR).add hWideDemR).add (hWideCertWCapR.add hNarCertWCapR)).mono
      (Eventually.of_forall fun N w => ?_)
    unfold erasureMCap
    have hFoldBase : ∀ {α : Type} (g : α → ℕ) (xs : List α) (b0 K : ℕ),
        b0 ≤ K → (∀ y ∈ xs, g y ≤ K) → xs.foldr (fun y acc => max acc (g y)) b0 ≤ K := by
      intro α g xs b0 K hb0 hxs; induction xs with
      | nil => exact hb0
      | cons a tl ih => exact max_le (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (hxs a List.mem_cons_self)
    refine hFoldBase (fun c0 => width (PrivateCompletionDictionaryCm.record c0)) _ _ _ (by omega) (fun c0 hc0 => ?_)
    unfold WideCompletionGateCm.qualified WideCompletionGateCm.eligible at hc0
    rcases List.mem_append.mp hc0 with hW | hN
    · split_ifs at hW with hMiss
      · cases hW
      · exact (hWideCertRecW N w c0 hW).trans (by omega)
    · exact (hNarCertRecW N w c0 hN).trans (by omega)
  have hEraseCostR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.eraseCost) := by
    have hCertMaxR : Rate 0 (fun N (w : X N) => max (wideCertWCapC N w) (narCertWCapC N w)) :=
      (hWideCertWCapR.add hNarCertWCapR).mono (Eventually.of_forall fun _ _ => by omega)
    have hMainRecsLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.mainRecs.length) :=
      hMainWideLenR.mono (Eventually.of_forall fun _ w => le_of_eq w.hMainRecsEq.2.1)
    have hCap := wideErasureCostCap_rate_repB (X := X) hb0 hMainRecsLenR hMR hWideCertsLenR hNarCertsLenR
      hCertMaxR hRepLenR hErasureMR hWRadR hKeysLenR
    refine hCap.mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEraseLe, _, _⟩
    exact hEraseLe
  have hErMaxR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.erasureMaxCap) := by
    refine (((((hEraseCostR.add (hMainWideLenR.right (hMR.add (c 1)))).add
      (hWideCertsLenR.right (hWideCertWCapR.add (c 10)))).add
      (hNarCertsLenR.right (hNarCertWCapR.add (c 10)))).add hRepLenR).add ((c 200).widen hb0)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hErMaxLe, _⟩
    rw [w.hMainRecsEq.2.1] at hErMaxLe
    dsimp only [wideCertWCapC, narCertWCapC]; omega
  have hWideRulesLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.resident.wide.length) :=
    hWideItemsLenR.mono (Eventually.of_forall fun _ w => by
      rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, hResWide, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rw [hResWide]
      unfold WideReachedQueueArchiveCm.rules; exact List.length_filterMap_le _ _)
  have hNarRulesLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.resident.narrow.length) :=
    hItemsCapR.mono (Eventually.of_forall fun _ w => by
      rcases w with ⟨w, rfl⟩
      rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hResNar, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rw [hResNar]
      have hRL : ∀ (i0 : ℕ) (ms : List Multi),
          (ReachedNarrowMultiRuleFramesCm.rules i0 ms).length = ms.length := by
        intro i0 ms; induction ms generalizing i0 with
        | nil => rfl
        | cons r rest ih => simp [ReachedNarrowMultiRuleFramesCm.rules, ih]
      rw [hRL]
      exact w.hNarCounts.2.1)
  have hWideCellsR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (OrderedPhysicalPeelCm.frames atomTree w.ledgerT.resident.wide).length) := by
    refine (hWideRulesLenR.right (hRuleMaxWR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    unfold OrderedPhysicalPeelCm.frames
    refine (batch_length (OrderedPhysicalPeelCm.ruleTree atomTree) w.ledgerT.resident.wide
      (m := ruleMaxWC (w.u * w.v) ⟨w, rfl⟩) (fun r hr => ?_)).trans (Nat.mul_le_mul_left _ (by omega))
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, hResWide, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [hResWide] at hr
    unfold WideReachedQueueArchiveCm.rules at hr
    obtain ⟨it, hit, hOpt⟩ := List.mem_filterMap.mp hr
    have hP := w.hWideItemsProps.2 it hit
    have hR := (wideItem_raw_rule_room_le it (wideLower column (w.u * w.v))
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v))
      (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size
      (FifthOwnRationalPopulation.rationalCutoff (w.u * w.v)).size
      (wideWordCap (w.u * w.v)) hP.1 (Nat.size_le_size hP.2.1) (Nat.size_le_size hP.2.2.1) hP.2.2.2).1
    unfold WideReachedQueueArchiveCm.Item.rule at hOpt
    cases hRep : it.reply with
    | failed => rw [hRep] at hOpt; cases hOpt
    | factor _ _ => rw [hRep] at hOpt; cases hOpt
    | row wd =>
      rw [hRep] at hOpt; cases Option.some.inj hOpt
      have h1 := hR wd hRep; dsimp only [ruleMaxWC]; omega
  have hNarCellsR : Rate (B privateRates : ℝ) (fun N (w : X N) =>
      (OrderedPhysicalPeelCm.frames atomTree w.ledgerT.resident.narrow).length) := by
    refine (hNarRulesLenR.right (hRuleMaxWR.add (c 2))).mono (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    unfold OrderedPhysicalPeelCm.frames
    refine (batch_length (OrderedPhysicalPeelCm.ruleTree atomTree) w.ledgerT.resident.narrow
      (m := ruleMaxWC (w.u * w.v) ⟨w, rfl⟩) (fun r hr => ?_)).trans (Nat.mul_le_mul_left _ (by omega))
    have hInAll : r ∈ w.peelBands.flatMap Prod.snd := by
      rw [← w.hPeelBands.2.1]; exact List.mem_append_right _ hr
    obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.mp hInAll
    exact (w.hPeelBands.2.2.1 b hb r hrb).2.1
  have hMixTreeWR : Rate (13 / 100 : ℝ) (fun N (w : X N) => width w.ledgerT.resident.probes.mixed.tree) :=
    (((hMergedBookW.add hBodyW).add
      ((c (width (CofinalCRTResidentContextsCm.counts .nil))).widen hη)).add
      ((c 20).widen hη)).mono
      (Eventually.of_forall fun _ w => by
        rcases w with ⟨w, rfl⟩
        haveI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMixTree, _, _, _, _, _, _, _, _, _⟩
        exact hMixTree)
  have hArcLenR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.ledgerT.resident.probes.archive.length) :=
    hItemsCapR.mono (Eventually.of_forall fun _ w => by
      rcases w with ⟨w, rfl⟩
      rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hProbesArc, _, _, _, _, _, _, _, _, _, _⟩
      rw [hProbesArc, w.hNarCounts.2.2.2.2.1, w.hNarCounts.2.2.2.2.2.1]
      unfold NarrowOddCertificateSurveyCm.rows
      rw [List.length_append, List.length_map, List.length_map]; exact w.hNarCounts.1)
  have hInMaxR : Rate (B privateRates : ℝ) (fun N (w : X N) => w.inputMaxCap) := by
    refine (((((((hErMaxR.add (hOrigLenR.right (hMR.add (c 1)))).add hWideCellsR).add hNarCellsR).add
      (hMixTreeWR.widen hηb)).add
      (hArcLenR.right ((hNarFrmR.add ((c 8).left hOriginSz)).add (c 40)))).add
      (((c 16).left hOriginSz).widen hb0)).add ((c 200).widen hb0)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hProbesArc, _, _, _, _, _, _, _, _, _, hInMaxLe⟩
    have hOSz : (WideAuxJobInputCm.origin w.rowCount (w.u * w.v)).size ≤
        (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size :=
      Nat.size_le_size (Nat.le_add_right _ _)
    rw [← hProbesArc] at hInMaxLe
    have hMul : w.ledgerT.resident.probes.archive.length *
          (w.narFrmCap + 8 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v)).size + 40) ≤
        w.ledgerT.resident.probes.archive.length *
          (w.narFrmCap + 8 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size + 40) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hOSz) _) 40)
    have h16 : 16 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v)).size ≤
        16 * (WideAuxJobInputCm.origin w.rowCount (w.u * w.v) + w.wideItems.length).size :=
      Nat.mul_le_mul_left 16 hOSz
    exact hInMaxLe.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hMul _) h16) 200)
  have hMixCostR : Rate (13 / 100 : ℝ) (fun N (w : X N) => w.ledgerT.resident.probes.mixed.cost) :=
    ((hCols0R.add (((c 15).left hm3SzR).widen hη)).add ((c 60).widen hη)).mono
      (Eventually.of_forall fun _ w => by
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMixCost, _, _, _, _, _, _, _, _⟩
        exact hMixCost.trans (by unfold concreteCountCall; omega))
  have hMixStepsR : Rate (13 / 100 : ℝ) (fun N (w : X N) => w.mixedStepsCap) := by
    have hAccR : Rate (13 / 100 : ℝ) (fun N (w : X N) =>
        BitYProbeCount.access (w.setupOut.groupedPool.aTailGrp.length + 3)) :=
      bitYProbeCount_access_rate (hmR.add ((c 3).widen hη))
    have hProbeCntR : Rate (X := X) 0 (fun N _ => N.size ^ 8) := bits.pow 8
    have hProbePrimeSzR : Rate (X := X) 0 (fun N _ => (20 * N.size ^ 6) ^ 8 + 1) :=
      (((c 20).left (bits.pow 6)).pow 8).add (c 1)
    have hSelPow : Rate 0 (fun N (w : X N) =>
        ((w.setupOut.groupedPool.aTailGrp.length + 3).size + (16 * atomWC N w + 60) +
          N.size ^ 8 + N.size ^ 8 * ((20 * N.size ^ 6) ^ 8 + 1) + 3) ^ MainTerminalCharacterCm.selectedOutExp) :=
      ((((hm3SzR.add (((c 16).left hAtomWR).add (c 60))).add hProbeCntR).add
        (hProbeCntR.left hProbePrimeSzR)).add (c 3)).pow _
    have hFrmPow : Rate 0 (fun N (w : X N) =>
        ((16 * atomWC N w + 60) + (w.setupOut.groupedPool.aTailGrp.length + 3).size + N.size ^ 8 + 3) ^
          Wave3GConcreteGoldenMasterCloseWorkCm.mainFrameFastExp) :=
      ((((((c 16).left hAtomWR).add (c 60)).add hm3SzR).add hProbeCntR).add (c 3)).pow _
    refine (((((hAccR.add (((c 15).left hm3SzR).widen hη)).add (hSelPow.widen hη)).add
      (hFrmPow.widen hη)).add (((c 525).left hMaxExpR.size).widen hη)).add ((c 220).widen hη)).mono
      (Eventually.of_forall fun N w => ?_)
    rcases w with ⟨w, rfl⟩
    exact w.hPostPeelFlags.2.1
  -- Remaining `LedgersBounds` fields (`jobW`, `outW`, `skelW`, `ratKeyCap`, `arcW`, `expFrameW`, `scalarLimit`)
  have hRowMaxLe : ∀ {α : Type} (xs : List α) (g : α → ℕ) (K : ℕ),
      (∀ y ∈ xs, g y ≤ K) → rowMax xs g ≤ K := fun _ _ _ h => rowMax_le h
  have hRatKeyCapR : Rate 0 (fun N (w : X N) =>
      rowMax w.ledgerT.retained fun r =>
        rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries) fun e => keyFee e.1) := by
    let kfCap : Cost X := fun N w =>
      ((codeSzC N w + 3) * (64 * (codeSzC N w + 3) + 60) + 500 * (codeSzC N w + 1) + 1000) +
      15 * (2 * codeSzC N w + 20) + 54
    have hKfCapR : Rate 0 kfCap :=
      ((((((hCodeSzR.add (c 3)).left ((((c 64).left (hCodeSzR.add (c 3))).add (c 60)))).add
        ((c 500).left (hCodeSzR.add (c 1)))).add (c 1000)).add
        ((c 15).left (((c 2).left hCodeSzR).add (c 20)))).add (c 54))
    refine hKfCapR.mono (Eventually.of_forall fun N w => ?_)
    refine hRowMaxLe w.ledgerT.retained _ _ fun r hr => hRowMaxLe _ _ _ fun e he => ?_
    have hCodeLe : (LiteralPublicRational.code e.1).size ≤ codeSzC N w := by
      have hSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
          ∀ p ∈ ExpandedSignedSplitCm.rationalPart es, ∃ e0 ∈ es, e0.1 = .inl p.1 := by
        intro es; induction es with
        | nil => intro _ h; cases h
        | cons a tl ih =>
          rcases a with ⟨(rk | at0), z0⟩
          · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨(.inl rk, z0), List.mem_cons_self, rfl⟩
            · obtain ⟨e0, he0, hk0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
          · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
            obtain ⟨e0, he0, hk0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
      obtain ⟨e0, he0, hk0⟩ := hSub _ e he
      exact ((hRetainedPeeled N w r hr).2.1 e0 he0).2.1 e.1 hk0
    unfold keyFee BitYReconstructEncounter.arith
    have hLW : labelWidth e.1 ≤ codeSzC N w := by
      cases hk : e.1 with
      | sign => dsimp only [labelWidth, codeSzC]; omega
      | prime p =>
        dsimp only [labelWidth]
        have h1 : (Nat.pair 1 p).size ≤ codeSzC N w := by
          simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCodeLe
        exact (Nat.size_le_size (Nat.right_le_pair 1 p)).trans h1
      | denominator j =>
        dsimp only [labelWidth]
        have h1 : (Nat.pair 2 j).size ≤ codeSzC N w := by
          simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCodeLe
        exact (Nat.size_le_size (Nat.right_le_pair 2 j)).trans h1
    have hBC : (Wave3GCRTParityLabels.bareCode (Wave3GCRTParityLabels.rational e.1)).size ≤ 2 * codeSzC N w + 20 := by
      cases hk : e.1 with
      | sign =>
        have : (Wave3GCRTParityLabels.bareCode (Wave3GCRTParityLabels.rational .sign)).size ≤ 20 := by decide
        omega
      | prime p =>
        have hp : p.size ≤ codeSzC N w := by
          have h1 : (Nat.pair 1 p).size ≤ codeSzC N w := by
            simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCodeLe
          exact (Nat.size_le_size (Nat.right_le_pair 1 p)).trans h1
        have hPair : (Nat.pair 0 p).size ≤ 2 * p.size + 4 := by
          have h0 := nat_pair_size_le 0 p
          have hZ : (0 : ℕ).size = 0 := by decide
          omega
        simpa [Wave3GCRTParityLabels.rational, Wave3GCRTParityLabels.bareCode] using hPair.trans (by omega)
      | denominator j =>
        have hj : j.size ≤ codeSzC N w := by
          have h1 : (Nat.pair 2 j).size ≤ codeSzC N w := by
            simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCodeLe
          exact (Nat.size_le_size (Nat.right_le_pair 2 j)).trans h1
        have hPair : (Nat.pair 4 j).size ≤ 2 * j.size + 12 := by
          have h0 := nat_pair_size_le 4 j
          have h4 : (4 : ℕ).size = 3 := by decide
          omega
        simpa [Wave3GCRTParityLabels.rational, Wave3GCRTParityLabels.bareCode] using hPair.trans (by omega)
    dsimp only [kfCap]
    have hQ : (labelWidth e.1 + 1 + 2) * (64 * (labelWidth e.1 + 1 + 2) + 60) ≤
        (codeSzC N w + 3) * (64 * (codeSzC N w + 3) + 60) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Assemble `driverWorkCap_rate_repB` (transported to `N`)!
  let D_N : ∀ N, X N → Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds := fun N w =>
    letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    let F := concreteFamilyOfOpened w.setupOut
    let body := concreteBodyOfOpened w.setupOut w.st1.MMainSeed w.st1.MWideSeed w.st1.MGrpSeed
      w.st1.outsMain w.st1.rowsMain w.st1.outsWide w.st1.rowsWide w.st1.outsGrp w.st1.rowsGrp
    let slots := concreteRecipeSlots F body w.cols0 w.ready0
    let solverLim := concreteSolverLimit w.ledgerT
    let pCaps := concreteCaps F w.ref
    exactDriverWorkBoundsSplit w.cols0 w.K_prop F body w.ledgerT pCaps w.scratch slots
      (w.u * w.v).size w.qQuota solverLim w.qPos (Wave3GSparseFiniteLossCm.streamOfBits w.midS) 0
      (w.dT.firstMulti.map Multi.certificate)
      (w.dT.laterMulti.map Multi.certificate)
      w.eraseCost w.erasureMaxCap w.inputMaxCap w.mixedStepsCap w.maxFlagCap
  have hDrvN : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N (w : X N) =>
      Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (mC N w + 2) (l_N N w) (D_N N w)) := by
    refine driverWorkCap_rate_repB (X := X) (fun N w => mC N w + 2) l_N D_N
      (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (B privateRates : ℝ) (13 / 100 : ℝ)
      hb0 hη h2b hb3η h4η
      hOrigLenR hRetLenR
      -- rawW
      (hMR.mono (Eventually.of_forall fun _ w => by
        rcases w with ⟨w, rfl⟩
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, hWinF, hWinLo, hWinHi, _, _, _, _, _, _, _, _, _, _, hOrigBounds, hRetBounds, _, _, _, _, _⟩
        refine max_le ?_ ?_
        · rw [hWinF, hWinLo, hWinHi]; exact hRowMaxLe _ _ _ fun r hr => (hOrigBounds r hr).1
        · rw [hWinLo, hWinHi]; exact hRowMaxLe _ _ _ fun r hr => (hRetBounds r hr).1))
      -- ctxW (`ledgerT.context = .nil`)
      ((c 1).widen hη |>.mono (Eventually.of_forall fun _ w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, hCtxEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
        rw [hCtxEq]; decide))
      -- jobW
      (((c 2).left hMR).add (c 4) |>.mono (Eventually.of_forall fun _ w =>
        hRowMaxLe _ _ _ fun r hr => by
          rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, hWinF, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetBounds, _, _, _, _, _⟩
          have hRaw := (hRetBounds r hr).1
          have hId := (hRetBounds r hr).2
          have hSignW : width (r.signed.tree atomTree) ≤ w.M := by
            have hV : r.source.sparse 0 = some r.signed := hWinF ▸ r.valid
            unfold ReachedMixedLedgerCm.Ready.raw at hRaw
            have hOut : width (r.source.output 0 w.lo w.hi) ≤ w.M := by
              rw [← hWinF]; exact hRaw
            unfold InitialMainSignedLedgerCm.ReachedRow.output at hOut
            cases hA : r.source.answer with
            | failed => simp [InitialMainSignedLedgerCm.ReachedRow.sparse, hA] at hV
            | factor _ _ => simp [InitialMainSignedLedgerCm.ReachedRow.sparse, hA] at hV
            | row es =>
              have hEqS : InitialMainSignedRowCm.signedRow 0 r.source.index es = r.signed := by
                simpa [InitialMainSignedLedgerCm.ReachedRow.sparse, hA] using hV
              rw [hA] at hOut; unfold InitialMainSignedRowCm.output InitialMainSignedRowCm.signed at hOut
              dsimp only at hOut
              rw [hEqS] at hOut; simp only [TreeIO.pair_width] at hOut; omega
          unfold RetainedMainSignedJobCm.job; rw [TreeIO.pair_width]; omega))
      -- outW
      ((((c 2).left hMR).add hWordTreeCapR).add (c 4) |>.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => by
          unfold PhysicalSignedPeelingCm.Row.tree; rw [TreeIO.pair_width]
          have h1 := hResIdLe N w r hr
          have h2 := (hRetainedPeeled N w r hr).2.2
          omega))
      -- oidW
      (hMR.mono (Eventually.of_forall fun _ w => by
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetBounds, _, _, _, _, _⟩
        exact hRowMaxLe _ _ _ fun r hr => (hRetBounds r hr).2))
      -- skelW
      ((((c 3).left hMR).add ((c 2).left (hMaxEntR.left (((((c 12).left hCodeSzR).add hAtomWR).add
        ((c 4).left hMaxExpR.size)).add (c 120))))).add (c 20) |>.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => by
          rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetBounds, _, _, _, _, _⟩
          unfold PrivateMixedLedgersCm.rowSkeleton ExpandedSignedSplitCm.output
            ExpandedSignedSplitCm.rationalTree ExpandedSignedSplitCm.atomsTree
          simp only [TreeIO.pair_width]
          have h1 := (hRetBounds r hr).2
          have hIdW := hResIdLe N w r hr
          obtain ⟨hEL, hEachE, _⟩ := hRetainedPeeled N w r hr
          let es := (PrivateMixedLedgersCm.result r).entries
          let perCap := 12 * codeSzC N w + atomWC N w + 4 * (maxExpC N w).size + 120
          have hIntW : ∀ z : ℤ, z.natAbs ≤ maxExpC N w → width (BitXCode.integer z) ≤ 4 * (maxExpC N w).size + 6 := by
            intro z hz
            cases z with
            | ofNat n =>
              unfold BitXCode.integer; rw [TreeIO.pair_width]
              have hB : width (T.bit false) ≤ 3 := by decide
              have hN := BitTape.Genus.width_num n
              have hS := Nat.size_le_size (show n ≤ maxExpC N w from hz)
              omega
            | negSucc n =>
              unfold BitXCode.integer; rw [TreeIO.pair_width]
              have hB : width (T.bit true) ≤ 3 := by decide
              have hN := BitTape.Genus.width_num n
              have hS := Nat.size_le_size (show n ≤ maxExpC N w by change n + 1 ≤ _ at hz; omega)
              omega
          have hRatW : width (BitYPrivate.listTree BitYReconstruct.entryTree
              (ExpandedSignedSplitCm.rationalPart es)) ≤ maxEntriesC N w * perCap + 1 := by
            rw [listTree_width_eq_sum]
            have hLenR : (ExpandedSignedSplitCm.rationalPart es).length ≤ maxEntriesC N w :=
              (List.length_filterMap_le _ _).trans hEL
            have hSub : ∀ (us : List (SignedPeelingSubstitutionCm.Entry StampedAtom)),
                ∀ p ∈ ExpandedSignedSplitCm.rationalPart us, ∃ e0 ∈ us, e0 = (.inl p.1, p.2) := by
              intro us; induction us with
              | nil => intro _ h; cases h
              | cons x tl ih =>
                rcases x with ⟨(rk | at0), z0⟩
                · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
                  rcases List.mem_cons.mp hp with rfl | htl
                  · exact ⟨(.inl rk, z0), List.mem_cons_self, rfl⟩
                  · obtain ⟨e0, he0, hk0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
                · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
                  obtain ⟨e0, he0, hk0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
            have hEachR : ∀ p ∈ ExpandedSignedSplitCm.rationalPart es,
                width (BitYReconstruct.entryTree p) + 1 ≤ perCap := fun p hp => by
              obtain ⟨e0, he0, hEq0⟩ := hSub es p hp
              have hE := hEachE e0 he0
              have hZ : p.2.natAbs ≤ maxExpC N w := by rw [hEq0] at hE; exact hE.1
              have hCL : (LiteralPublicRational.code p.1).size ≤ codeSzC N w := by
                rw [hEq0] at hE; exact hE.2.1 p.1 rfl
              have hIW := hIntW p.2 hZ
              unfold BitYReconstruct.entryTree
              simp only [TreeIO.pair_width]
              have hCodeW : width (num (LiteralPublicRational.code p.1)) ≤ 4 * codeSzC N w + 1 :=
                (BitTape.Genus.width_num (LiteralPublicRational.code p.1)).trans (by omega)
              have hKTW : width (BitYReconstruct.keyTree p.1) ≤ 4 * codeSzC N w + 30 := by
                cases hk : p.1 with
                | sign =>
                  have : width (BitYReconstruct.keyTree .sign) ≤ 20 := by decide
                  omega
                | prime pr =>
                  have hpr : pr.size ≤ codeSzC N w :=
                    (Nat.size_le_size (Nat.right_le_pair 1 pr)).trans
                      (by simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCL)
                  unfold BitYReconstruct.keyTree; rw [TreeIO.pair_width]
                  have hTag : width (T.tag 1) ≤ 12 := by decide
                  have hW2 := BitTape.Genus.width_num pr
                  omega
                | denominator j =>
                  have hj : j.size ≤ codeSzC N w :=
                    (Nat.size_le_size (Nat.right_le_pair 2 j)).trans
                      (by simpa [hk, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCL)
                  unfold BitYReconstruct.keyTree; rw [TreeIO.pair_width]
                  have hTag : width (T.tag 2) ≤ 12 := by decide
                  have hW2 := BitTape.Genus.width_num j
                  omega
              dsimp only [perCap]; omega
            exact Nat.add_le_add_right
              ((sum_list_le_mul_max _ _ perCap hEachR).trans (Nat.mul_le_mul_right perCap hLenR)) 1
          have hAtomW : width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
              (ExpandedSignedSplitCm.atomPart es)) ≤ maxEntriesC N w * perCap + 1 := by
            rw [listTree_width_eq_sum]
            have hLenA : (ExpandedSignedSplitCm.atomPart es).length ≤ maxEntriesC N w :=
              (List.length_filterMap_le _ _).trans hEL
            have hSub : ∀ (us : List (SignedPeelingSubstitutionCm.Entry StampedAtom)),
                ∀ p ∈ ExpandedSignedSplitCm.atomPart us, ∃ e0 ∈ us, e0 = (.inr p.1, p.2) := by
              intro us; induction us with
              | nil => intro _ h; cases h
              | cons x tl ih =>
                rcases x with ⟨(rk | at0), z0⟩
                · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                  obtain ⟨e0, he0, hk0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
                · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                  rcases List.mem_cons.mp hp with rfl | htl
                  · exact ⟨(.inr at0, z0), List.mem_cons_self, rfl⟩
                  · obtain ⟨e0, he0, hk0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
            have hEachA : ∀ p ∈ ExpandedSignedSplitCm.atomPart es,
                width (ExpandedSignedSplitCm.signedAtomTree p) + 1 ≤ perCap := fun p hp => by
              obtain ⟨e0, he0, hEq0⟩ := hSub es p hp
              have hE := hEachE e0 he0
              have hZ : p.2.natAbs ≤ maxExpC N w := by rw [hEq0] at hE; exact hE.1
              have hAW : width (atomTree p.1) ≤ atomWC N w := by
                rw [hEq0] at hE; exact hE.2.2 p.1 rfl
              have hIW := hIntW p.2 hZ
              unfold ExpandedSignedSplitCm.signedAtomTree
              rw [TreeIO.pair_width]; dsimp only [perCap]; omega
            exact Nat.add_le_add_right
              ((sum_list_le_mul_max _ _ perCap hEachA).trans (Nat.mul_le_mul_right perCap hLenA)) 1
          dsimp only [es, perCap] at hRatW hAtomW
          omega))
      hWideRulesLenR hNarRulesLenR hWideCellsR hNarCellsR hPeelLimR
      -- reportLen (`(latch (missed report)).length ≤ 1`)
      (((c 1).widen hb0).mono (Eventually.of_forall fun _ w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        unfold LaterBandTargetLatchCm.latch
        split_ifs <;> simp))
      -- outEntries, atomCap, ratEntries
      (hMaxEntR.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => (hRetainedPeeled N w r hr).1))
      (hMaxEntR.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => by
          have h1 : (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries).length ≤
              (PrivateMixedLedgersCm.result r).entries.length := by
            unfold ExpandedSignedSplitCm.atomPart; exact List.length_filterMap_le _ _
          exact h1.trans (hRetainedPeeled N w r hr).1))
      (hMaxEntR.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => by
          have h1 : (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries).length ≤
              (PrivateMixedLedgersCm.result r).entries.length := by
            unfold ExpandedSignedSplitCm.rationalPart; exact List.length_filterMap_le _ _
          exact h1.trans (hRetainedPeeled N w r hr).1))
      -- ordCap, atomExpCap, ratKeyCap, ratExpCap
      (hAtomWR.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => hRowMaxLe _ _ _ fun a ha => by
          have hSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
              ∀ p ∈ ExpandedSignedSplitCm.atomPart es, ∃ e0 ∈ es, e0.1 = .inr p.1 := by
            intro es; induction es with
            | nil => intro _ h; cases h
            | cons x tl ih =>
              rcases x with ⟨(rk | at0), z0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                obtain ⟨e0, he0, hk0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact ⟨(.inr at0, z0), List.mem_cons_self, rfl⟩
                · obtain ⟨e0, he0, hk0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hk0⟩
          obtain ⟨e0, he0, hk0⟩ := hSub _ a ha
          have hAW := ((hRetainedPeeled N w r hr).2.1 e0 he0).2.2 a.1 hk0
          exact (atomTree_sub_sizes a.1 (atomWC N w) hAW).2.1))
      (hMaxExpR.size.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => hRowMaxLe _ _ _ fun a ha => by
          have hSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
              ∀ p ∈ ExpandedSignedSplitCm.atomPart es, ∃ e0 ∈ es, e0.2 = p.2 := by
            intro es; induction es with
            | nil => intro _ h; cases h
            | cons x tl ih =>
              rcases x with ⟨(rk | at0), z0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                obtain ⟨e0, he0, hc0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hc0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons] at hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact ⟨(.inr at0, z0), List.mem_cons_self, rfl⟩
                · obtain ⟨e0, he0, hc0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hc0⟩
          obtain ⟨e0, he0, hc0⟩ := hSub _ a ha
          exact Nat.size_le_size (hc0 ▸ ((hRetainedPeeled N w r hr).2.1 e0 he0).1)))
      hRatKeyCapR
      (hMaxExpR.size.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr => hRowMaxLe _ _ _ fun e he => by
          have hSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
              ∀ p ∈ ExpandedSignedSplitCm.rationalPart es, ∃ e0 ∈ es, e0.2 = p.2 := by
            intro es; induction es with
            | nil => intro _ h; cases h
            | cons x tl ih =>
              rcases x with ⟨(rk | at0), z0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact ⟨(.inl rk, z0), List.mem_cons_self, rfl⟩
                · obtain ⟨e0, he0, hc0⟩ := ih p htl; exact ⟨e0, List.mem_cons_of_mem _ he0, hc0⟩
              · intro p hp; simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons] at hp
                obtain ⟨e0, he0, hc0⟩ := ih p hp; exact ⟨e0, List.mem_cons_of_mem _ he0, hc0⟩
          obtain ⟨e0, he0, hc0⟩ := hSub _ e he
          exact Nat.size_le_size (hc0 ▸ ((hRetainedPeeled N w r hr).2.1 e0 he0).1)))
      -- baseSz, wideBaseSz, wideBase.size
      (hRowsLenR.size.mono (Eventually.of_forall fun _ w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hProbesBase, _, _, _, _, _, _, _, _, _, _, _, _⟩
        rw [hProbesBase, w.hRowCntEq]))
      (hOriginSz.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hProbesWideBase, _, _, _, _, _, _, _, _, _, _, _⟩
        rw [hProbesWideBase]
        exact Nat.size_le_size (Nat.le_add_right _ _)))
      (hOriginSz.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hProbesWideBase, _, _, _, _, _, _, _, _, _, _, _⟩
        rw [hProbesWideBase]
        exact Nat.size_le_size (Nat.le_add_right _ _)))
      hArcLenR
      -- arcW
      ((hNarFrmR.add (c 12)).mono (Eventually.of_forall fun N w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds, exactLedgersBounds]
        rcases w with ⟨w, rfl⟩
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hProbesArc, _, _, _, _, _, _, _, _, _, _⟩
        rw [hProbesArc, w.hNarCounts.2.2.2.2.1, w.hNarCounts.2.2.2.2.2.1]
        refine hRowMaxLe _ _ _ fun y hy => ?_
        have hMap : NarrowOddCertificateSurveyCm.rows w.pastItems ++ NarrowOddCertificateSurveyCm.rows w.frontItems =
            (w.pastItems ++ w.frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
          unfold NarrowOddCertificateSurveyCm.rows; exact (List.map_append ..).symm
        rw [hMap] at hy; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
        exact (public_frame_width_le_of_item it).trans
          (Nat.add_le_add_right (w.hNarCounts.2.2.2.2.2.2.1 it hit).2 12)))
      hMixTreeWR hMixCostR hMixStepsR hMaxFlagR
      -- expFrameW
      (hExpFrmCapR.mono (Eventually.of_forall fun N w =>
        hRowMaxLe _ _ _ fun r hr =>
          ((hCommonRes N w).2.2.2.2.1 r.expanded (by unfold Ledger.records; exact List.mem_map_of_mem hr)).2.2.2))
      -- firstCertsLen, laterCertsLen
      ((hNarCertsLenR.right (hNarCertWCapR.add (c 2))).mono (Eventually.of_forall fun N w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        unfold PrivateCompletionDictionaryCm.frames
        have hEach : ∀ c0 ∈ w.dT.firstMulti.map Multi.certificate,
            width (PrivateCompletionDictionaryCm.record c0) ≤ narCertWCapC N w := fun c0 hc0 => by
          refine hNarCertRecW N w c0 ?_
          rw [List.map_append]; exact List.mem_append_left _ hc0
        have hLen : (w.dT.firstMulti.map Multi.certificate).length ≤
            ((w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate).length := by
          simp only [List.length_map, List.length_append]; omega
        exact (batch_length PrivateCompletionDictionaryCm.record _ (m := narCertWCapC N w) hEach).trans
          (Nat.mul_le_mul hLen (by omega))))
      ((hNarCertsLenR.right (hNarCertWCapR.add (c 2))).mono (Eventually.of_forall fun N w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        unfold PrivateCompletionDictionaryCm.frames
        have hEach : ∀ c0 ∈ w.dT.laterMulti.map Multi.certificate,
            width (PrivateCompletionDictionaryCm.record c0) ≤ narCertWCapC N w := fun c0 hc0 => by
          refine hNarCertRecW N w c0 ?_
          rw [List.map_append]; exact List.mem_append_right _ hc0
        have hLen : (w.dT.laterMulti.map Multi.certificate).length ≤
            ((w.dT.firstMulti ++ w.dT.laterMulti).map Multi.certificate).length := by
          simp only [List.length_map, List.length_append]; omega
        exact (batch_length PrivateCompletionDictionaryCm.record _ (m := narCertWCapC N w) hEach).trans
          (Nat.mul_le_mul hLen (by omega))))
      (hEraseCostR.widen hba) hErMaxR hInMaxR hQQuotaR
      -- sparseCount (`ledgerT.count ≤ ledgerT.records.length`)
      (hRecLenR.mono (Eventually.of_forall fun _ w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        exact (Ledger.countFits w.ledgerT).trans (by unfold ExpandedLedgerSurveyCm.rows; rw [List.length_map])))
      -- sparseRowsLen, sparseEdges, sparseCols, sparseW, surveyPrice, dimMountPrice
      (hRecLenR.mono (Eventually.of_forall fun _ w => by
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        unfold ExpandedLedgerSurveyCm.rows; rw [List.length_map]))
      hEdgesR hColsSpR hSurvRes.1 (hSurvRes.2.widen hba) (hDimR.widen hba)
      -- kSize, columns, fWidth
      ((hmR.add ((c 2).widen hη)).size) hCols0R hBodyW
      -- ratCaps (budget.size, width, rowLength)
      hRatCapsR.1 hRatCapsR.2.1 hRatCapsR.2.2
      -- signed.length, ratViewTotal, ratViewLen
      (hSignedLenR.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [l_N]; exact le_rfl))
      ((hRatArch.2.widen hba).mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [l_N]; exact le_rfl))
      (hRatArch.1.mono (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; dsimp only [l_N]; exact le_rfl))
      -- scratchLen
      (((c 12).left bits).add (c 40) |>.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, hScrLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
        exact hScrLe))
      -- scalarLimit (`concreteWindowsLimit`)
      ((((c 5).left bits).add hMR).add (c 60) |>.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩
        dsimp only [D_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]
        rcases w.hLedgerSpecs with ⟨_, _, _, _, _, _, _, _, _, hWinLim, _, _, _, _, _, _, _, _, _, hOrigBounds, _, _, _, _, _, _⟩
        rw [hWinLim]
        unfold Wave3GConcreteGoldenExecInstCm.concreteWindowsLimit
        have hNW : width (num (w.u * w.v).size) ≤ 4 * (w.u * w.v).size + 1 :=
          (BitTape.Genus.width_num (w.u * w.v).size).trans
            (by have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (w.u * w.v).size)); omega)
        have hF : w.ledgerT.original.foldr (fun (r : ReachedRow (w.u * w.v)) (acc : ℕ) =>
            max (width (r.output 0 w.lo w.hi))
              (max (RetainedScalarViewCm.emitted ⟨w.u * w.v, Nat.zero_lt_of_lt w.big, 0, w.lo, w.hi, r⟩).length acc)) 0 ≤
            w.M + 4 * (w.u * w.v).size + 40 := by
          have go : ∀ rs : List (ReachedRow (w.u * w.v)),
              (∀ r ∈ rs, width (r.output 0 w.lo w.hi) ≤ w.M ∧
                (RetainedScalarViewCm.emitted ⟨w.u * w.v, w.pos, 0, w.lo, w.hi, r⟩).length ≤ w.M + 4 * (w.u * w.v).size + 40) →
              rs.foldr (fun (r : ReachedRow (w.u * w.v)) (acc : ℕ) =>
                max (width (r.output 0 w.lo w.hi))
                  (max (RetainedScalarViewCm.emitted ⟨w.u * w.v, Nat.zero_lt_of_lt w.big, 0, w.lo, w.hi, r⟩).length acc)) 0 ≤
              w.M + 4 * (w.u * w.v).size + 40 := by
            intro rs hrs; induction rs with
            | nil => exact Nat.zero_le _
            | cons a tl ih =>
              have h1 := hrs a List.mem_cons_self
              have h2 := ih fun y hy => hrs y (List.mem_cons_of_mem _ hy)
              exact max_le (by omega) (max_le h1.2 h2)
          exact go _ hOrigBounds
        omega))
      -- recipeCtxM, recipeItemM, slotCount, resetReadMax, fieldIdSzMax
      (hRecSlots.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hRecSlots.2.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hRecSlots.2.2.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hRecSlots.2.2.2.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hRecSlots.2.2.2.2.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      -- fieldExecSum, crtBillCap, crtStreamLen
      (hFieldCrt.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, l_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hFieldCrt.2.1.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, l_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
      (hFieldCrt.2.2.mono (Eventually.of_forall fun N w => by
        rcases w with ⟨w, rfl⟩; dsimp only [D_N, F_N, body_N, ready_N, l_N, exactDriverWorkBoundsSplit, exactDriverWorkBounds]; exact le_rfl))
  refine hDrvN.mono (Eventually.of_forall fun N w => ?_)
  rcases w with ⟨w, rfl⟩; dsimp only [D_N, l_N, mC]; exact le_rfl

/-- Theorem 3e: Master end-to-end Stages 1–4 fibre bill fits `publicBudget kClock N`! -/
theorem stage1234_fibre_bill_fits_publicBudget_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (hSubdiv : RoomSubdivided room)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (genEq : gen kClock = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient kClock)
    (wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock))
    (hFirst : Rate (15 / 8) wFirst) (hGrouped : Rate (15 / 8) wGrouped)
    (hPrelude : Rate (15 / 8) wPrelude) (hFeed : Rate 0 wFeed)
    (wideWordCap : ℕ → ℕ)
    (hWideWordCapR : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N)) :
    let X := FibreBillWitness rh grh room column privateRates z margin kClock wFirst wGrouped wPrelude wFeed wideWordCap
    let ptOf : ∀ {N} (w : X N), Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (w.u * w.v) :=
      fun w => ⟨w.u, w.v, w.hu, w.hv, rfl, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
        w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
    ∀ᶠ N : ℕ in atTop, ∀ w : X N,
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
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N)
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
        publicBudget kClock N := by
  intro X ptOf
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
    change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by linarith
  have h158 : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hPull : ∀ {r : ℝ} {f : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock)},
      Rate r f → Rate (X := X) r (fun _ w => f (w.u * w.v) (ptOf w)) := fun hf =>
    (hf.pull fun _ w => ⟨w.u, w.v, w.hu, w.hv, w.huv, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
      w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩).mono
      (Eventually.of_forall fun N w => by rcases w with ⟨w, rfl⟩; exact le_rfl)
  obtain ⟨hMR, hRcpR, hMainR, hRecR, hPrepR, hMinR, hLoR, hHiR, hKeyWR, hRowsLenR⟩ :=
    fibreBill_stage2_rates rh grh room column privateRates z margin kClock
      zp zSmall mp mr mSmall colEq privateSlack marginBase descEq
      wFirst wGrouped wPrelude wFeed hFirst hGrouped hPrelude hFeed wideWordCap
  obtain ⟨hWideR, hScan1R, hMirR, hInstR, hNarR, hScan2R, hmGrpR, hRowsGrpLenR, hUCapR,
      hWideItemsLenR, hMainWideLenR, hWideRawCapR⟩ :=
    fibreBill_stage3_rates rh grh room hSubdiv column privateRates z margin kClock
      zp zSmall mp mr mSmall colEq privateSlack marginBase descEq auxColEq
      wFirst wGrouped wPrelude wFeed wideWordCap hWideWordCapR hMR hMinR hLoR hHiR hRowsLenR
  obtain ⟨hMixR, hCopyR, hItemsCapR, hBodyW, hMergedBookW, hNarArchR, hNarFrmR⟩ :=
    fibreBill_stage4_preDriver_rates rh grh room column privateRates z margin kClock
      zp zSmall mp mr mSmall colEq privateSlack marginBase descEq auxColEq
      wFirst wGrouped wPrelude wFeed wideWordCap hWideWordCapR
      hMR hMinR hLoR hHiR hKeyWR hRowsLenR hmGrpR hRowsGrpLenR hUCapR hWideItemsLenR hWideRawCapR
  have hDrvR := fibreBill_stage4_driver_rate rh grh room hSubdiv column privateRates z margin kClock
    zp zSmall mp mr mSmall colEq privateSlack marginBase descEq auxColEq
    wFirst wGrouped wPrelude wFeed wideWordCap hWideWordCapR
    hMR hMinR hRowsLenR hmGrpR hWideItemsLenR hMainWideLenR hItemsCapR hBodyW hMergedBookW hNarArchR hNarFrmR
  exact stage4TotalStagesWorkCap_fits_publicBudget_full room column privateRates z margin kClock
    zp zSmall mp mr genEq colEq privateSlack marginBase hclock hBprivPos h158
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hMR hRcpR (hPull hFirst) (hPull hGrouped) (hPull hPrelude)
    hMainR hRecR hPrepR hWideR hScan1R hMirR hInstR hNarR hScan2R hMixR hCopyR hDrvR

end Wave3GConcreteGoldenMasterCloseFinalNeonCm
