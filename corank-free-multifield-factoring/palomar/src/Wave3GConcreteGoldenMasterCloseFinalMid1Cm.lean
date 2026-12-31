/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalBaseCm
public import ExpandedSignedFieldClockCm
public import Wave3GCRTFieldTotalClock
public import CorrectedArchiveFrameCm
import all CorrectedArchiveFrameCm
public import CofinalWidePortsMountCm
import all CofinalWidePortsMountCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import InstalledSetupCopyCm
import all InstalledSetupCopyCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalHistoryJobsMountCm
import all CofinalHistoryJobsMountCm
public import CofinalNativePrivateLandingCm
import all Wave3GConcreteGoldenDriverWorkCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all Wave3GConcreteGoldenMasterCloseStage4WorkCm

public section

/-! Final end-to-end conditional Coppersmith closure (Sections 6--7):
proves `stage34_concrete_inst_full`, `subdivided_ideal_floor_data`, and
`completeFactorisation_coppersmith_conditional` on top of
`Wave3GConcreteGoldenMasterCloseFinalBaseCm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalMid1Cm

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
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm

open private has_algebraic from CorrectedArchiveFrameCm
open private here there copied from CofinalWidePortsMountCm
open private publicOrPrivate from CofinalWinningDriverCm
open private feeList all from InstalledSetupCopyCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open private history from CofinalHistoryJobsMountCm
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 6a. Stage-4 `Binding` & `Quota` Eventual Helpers -/

theorem liftAlgebraic_length_of_all
    (xs : List (SparseParityRuns.Entry CorrectedArchiveFrameCm.OldColumn))
    (hAll : ∀ e ∈ xs, ∃ c, Wave3GCRTParityLabels.algebraic e.1 = some c) :
    (Wave3GCRTParityLabels.liftAlgebraic xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons e tl ih =>
    obtain ⟨c, hc⟩ := hAll e List.mem_cons_self
    have hStep : Wave3GCRTParityLabels.liftAlgebraic (e :: tl) =
        (c, e.2) :: Wave3GCRTParityLabels.liftAlgebraic tl := by
      simp [Wave3GCRTParityLabels.liftAlgebraic, hc]
    rw [hStep, List.length_cons, List.length_cons,
      ih (fun f hf => hAll f (List.mem_cons_of_mem _ hf))]

theorem request_archive_and_count_eq
    {r₁ r₂ : CorrectedArchiveFrameCm.Request}
    (hEq : CorrectedArchiveFrameCm.request r₁ = CorrectedArchiveFrameCm.request r₂) :
    r₁.archive = r₂.archive ∧
    r₁.count = r₂.count ∧
    CofinalNarrowIdealCoverCm.fullAtom r₁ = CofinalNarrowIdealCoverCm.fullAtom r₂ := by
  have hArch : r₁.archive = r₂.archive :=
    congrArg Wave3GCRTParityRow.Request.archive hEq
  have hLift : Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original r₁) =
      Wave3GCRTParityLabels.liftAlgebraic (CorrectedArchiveFrameCm.original r₂) :=
    congrArg Wave3GCRTParityRow.Request.other hEq
  have hLen₁ := liftAlgebraic_length_of_all (CorrectedArchiveFrameCm.original r₁)
    (has_algebraic r₁)
  have hLen₂ := liftAlgebraic_length_of_all (CorrectedArchiveFrameCm.original r₂)
    (has_algebraic r₂)
  have hOrigLen : (CorrectedArchiveFrameCm.original r₁).length =
      (CorrectedArchiveFrameCm.original r₂).length := by
    rw [← hLen₁, hLift, hLen₂]
  have hOrigExpand : ∀ r : CorrectedArchiveFrameCm.Request,
      (CorrectedArchiveFrameCm.original r).length =
      (BandArchiveIdealParityCm.ideals r.archive).length + r.count := by
    intro r
    have h1 : CorrectedArchiveFrameCm.original r =
        BandArchiveIdealParityCm.ideals r.archive ++ BandArchiveCharacterParityCm.characters r := rfl
    have h2 : (BandArchiveCharacterParityCm.characters r).length = r.count := by
      unfold BandArchiveCharacterParityCm.characters
      simp
    rw [h1, List.length_append, h2]
  rw [hOrigExpand r₁, hOrigExpand r₂, hArch] at hOrigLen
  have hCnt : r₁.count = r₂.count := Nat.add_left_cancel hOrigLen
  have hAtom : CofinalNarrowIdealCoverCm.fullAtom r₁ = CofinalNarrowIdealCoverCm.fullAtom r₂ := by
    unfold CofinalNarrowIdealCoverCm.fullAtom
    rw [hArch]
  exact ⟨hArch, hCnt, hAtom⟩

theorem narrow_item_of_archived_local
    {pastItems frontItems : List NarrowOddCertificateSurveyCm.Item}
    {archive : List CorrectedPrivateSurveyCm.Public}
    (hArchiveRows : archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    {slot : ℕ} {req0 : Wave3GCRTParityRow.Request} {bound : ℕ}
    {fit : ∀ e ∈ Wave3GCRTParityRow.entries req0,
      (Wave3GCRTParityLabels.code e.1).size ≤ bound}
    (hAt : archive[slot]? = some (.archive req0 bound fit)) :
    ∃ it ∈ pastItems ++ frontItems, req0 = CorrectedArchiveFrameCm.request it.job := by
  have hMap : archive = (pastItems ++ frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
    rw [hArchiveRows]
    unfold NarrowOddCertificateSurveyCm.rows
    exact List.map_append.symm
  rw [hMap, List.getElem?_map] at hAt
  cases hGet : (pastItems ++ frontItems)[slot]? with
  | none =>
    rw [hGet] at hAt
    cases hAt
  | some it =>
    rw [hGet] at hAt
    have hMem : it ∈ pastItems ++ frontItems := List.mem_of_getElem? hGet
    have hRowEq : NarrowOddCertificateSurveyCm.Item.row it = .archive req0 bound fit :=
      Option.some.inj hAt
    unfold NarrowOddCertificateSurveyCm.Item.row at hRowEq
    cases hRowEq
    exact ⟨it, hMem, rfl⟩

private theorem point_in_box_wide {N W : ℕ} {c : RelaxedDispatchCm.Mount N}
    (sized : c.field.Bound W)
    (geometry : RelaxedTerminalParityCm.Geometry c)
    {R : BitAuxiliaryNumberSchedule.Frame} {rows : List BitAuxiliaryNumberSchedule.Frame}
    {m : AuxiliaryExecutedFrame.Mode} (active : c.field.Active R) (prime : m.prime.Prime)
    (i : ℕ) (good : BitTape.Trial.got (c.job R m rows) i = true) :
    (BitTape.Trial.Auxiliary.task (c.job R m rows) (BitTape.Trial.Auxiliary.inside m) i).v ∈
      FifthChildRationalPopulation.rawBox m.prime c.field.S.height R.width
        c.field.Q c.field.r (LateAuxiliaryFloorRank.residue c.field.Q c.field.r m) := by
  let req := c.job R m rows
  have has := ((Bool.and_eq_true _ _).mp good).1
  cases reached : (BitYPublic.Floor.Rank.decoded (req.job i).p).1 with
  | none =>
    change (BitYPublic.Floor.Rank.decoded (req.job i).p).1.isSome = true at has
    simp [reached] at has
  | some v =>
    let slope := LateAuxiliaryFloorRank.residue c.field.Q c.field.r m
    have decodedEq := req.decode_eq i
    change (BitYPublic.Floor.Rank.decoded (req.job i).p).1 =
      PhysicalStripRank.decode m.prime c.field.S.height R.width c.field.Q c.field.r slope.val i at decodedEq
    have value : (req.job i).v = v := by
      unfold BitYSource.Rank.Job.v BitYPublic.Floor.Rank.chosen
      rw [reached]; rfl
    rw [reached] at decodedEq
    unfold PhysicalStripRank.decode at decodedEq
    split at decodedEq
    · rename_i populated
      have fits := PhysicalStripRank.stripFits (sized.big R active)
      rw [PhysicalStripRank.fullCount slope prime.pos geometry.fieldPrime geometry.offset fits] at populated
      change (req.job i).v ∈ _
      rw [value, Option.some.inj decodedEq]
      exact PhysicalStripRank.pointMem slope prime.pos geometry.fieldPrime geometry.offset fits populated
    · cases decodedEq

private theorem forall2_mem_right {α β : Type} {R : α → β → Prop} {P : β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hImp : ∀ a b, R a b → P b) :
    ∀ b ∈ ys, P b := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons a b _ _ hAB _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hTl
    · exact hImp a y hAB
    · exact ih y hTl

private theorem descent_box {N W : ℕ} {c : RelaxedDispatchCm.Mount N}
    (sized : c.field.Bound W)
    (geometry : RelaxedTerminalParityCm.Geometry c)
    (hWidthLe : ∀ R, c.field.Active R → R.width ≤ LateUniformProbeFamily.width N)
    (depth : ℕ) :
    ∀ (rows : List BitAuxiliaryNumberSchedule.Frame),
      rows.length ≤ depth → (∀ R ∈ rows, c.field.Active R) →
      ∀ m : AuxiliaryExecutedFrame.Mode, m.prime.Prime →
      ∀ (coins tail : List Bool) (result : Word),
      c.descend m rows coins = some (.row result, tail) →
      ∀ a ∈ result, NativeReturnedBox.Box (LateUniformProbeFamily.width N) a.point := by
  induction depth with
  | zero =>
    intro rows small _ _ _ _ _ _ hit
    have empty : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    rw [RelaxedDispatchCm.Mount.descend] at hit
    cases hit
  | succ depth ih =>
    intro rows small active m parent coins tail result hit
    cases rows with
    | nil =>
      rw [RelaxedDispatchCm.Mount.descend] at hit
      cases hit
    | cons R rows =>
      obtain ⟨i, rat, alg, children, gotRank, _, _, _, shape, trace⟩ :=
        RelaxedAnchorWitnessCm.frame_trace hit
      let v := (BitTape.Trial.Auxiliary.task (c.job R m rows) (BitTape.Trial.Auxiliary.inside m) i).v
      have hActR := active R List.mem_cons_self
      have actual := point_in_box_wide sized geometry hActR parent i gotRank
      have hBoxV0 := NativeReturnedBox.raw_box actual
      have hBoxV : NativeReturnedBox.Box (LateUniformProbeFamily.width N) v :=
        ⟨hBoxV0.1.trans (hWidthLe R hActR), hBoxV0.2.trans (hWidthLe R hActR)⟩
      change RelaxedAnchorWitnessCm.ChildRows
        (fun q => c.children rows q (FifthSourceIncidence.pointSlope q v))
        (MainInternalChildLoop.ordered c.field.S.base c.field.bad alg) children at trace
      have hKids : ∀ child ∈ children, ∀ a ∈ child,
          NativeReturnedBox.Box (LateUniformProbeFamily.width N) a.point := by
        refine forall2_mem_right trace ?_
        intro q child reached
        obtain ⟨childTape, unread, returned⟩ := reached
        change c.children rows q (FifthSourceIncidence.pointSlope q v) childTape =
          some (.row child, unread) at returned
        by_cases live : ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.child q = true
        · have childPrime :=
            ((ReachedAuxiliarySource.interval_iff c.field.rh c.field.grh _ _ _).mp live).1
          unfold RelaxedDispatchCm.Mount.children at returned
          rw [ite_eq_left live] at returned
          have suffix := BitTape.Public.suffix q rows
          have room := suffix.length_le.trans (show rows.length ≤ depth by simpa using small)
          have later : ∀ R' ∈ BitTape.Public.lookup q rows, c.field.Active R' :=
            fun R' mem => active R' (List.mem_cons_of_mem _ (suffix.subset mem))
          exact ih _ room later (.internal q (FifthSourceIncidence.pointSlope q v))
            childPrime _ _ child returned
        · unfold RelaxedDispatchCm.Mount.children at returned
          rw [ite_eq_right live] at returned
          cases returned
      change result = AuxiliaryExecutedFrame.restoreHead m (⟨m.prime, v, rat, alg⟩ :: children.flatten) at shape
      rw [shape]
      intro a ha
      cases m with
      | source q =>
        rcases List.mem_cons.mp ha with rfl | hInFlat
        · exact hBoxV
        · obtain ⟨child, hChild, haChild⟩ := List.mem_flatten.mp hInFlat
          exact hKids child hChild a haChild
      | internal q slope =>
        rcases List.mem_cons.mp ha with rfl | hInFlat
        · exact hBoxV
        · obtain ⟨child, hChild, haChild⟩ := List.mem_flatten.mp hInFlat
          exact hKids child hChild a haChild

theorem wide_box_of_top_hit {N W : ℕ} {c : RelaxedDispatchCm.Mount N}
    (ready : WideDirectCoefficientCm.Ready c W)
    (geom : RelaxedTerminalParityCm.Geometry c)
    (hWidthLe : ∀ R, c.field.Active R → R.width ≤ LateUniformProbeFamily.width N)
    {p : ℕ} {bits tail : List Bool} {w : Word}
    (hTop : c.top p bits = some (.row w, tail)) :
    ∀ a ∈ w, NativeReturnedBox.Box (LateUniformProbeFamily.width N) a.point := by
  unfold RelaxedDispatchCm.Mount.top at hTop
  by_cases live : ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p = true
  · rw [ite_eq_left live] at hTop
    have rootPrime := ((ReachedAuxiliarySource.interval_iff c.field.rh c.field.grh _ _ _).mp live).1
    exact descent_box ready.sized geom hWidthLe _ (c.field.S.first :: c.field.S.tail)
      le_rfl (fun _ mem => mem) (.source p) rootPrime _ _ w hTop
  · simp [live, SmallFactorStreamedTrials.ret] at hTop

@[expose] def DenomInLive (live : Finset ℕ) : SignedPeelingSubstitutionCm.Key StampedAtom → Prop
  | .inl (.denominator i) => i ∈ live
  | _ => True

theorem peel_denomInLive (live : Finset ℕ)
    (rs : List (OrderedPhysicalPeelCm.Rule StampedAtom))
    (es : List (SignedPeelingSubstitutionCm.Entry StampedAtom))
    (hOrig : ∀ e ∈ es, DenomInLive live e.1)
    (hRules : ∀ r ∈ rs, ∀ e ∈ r.2, DenomInLive live e.1) :
    ∀ e ∈ SignedPeelingSubstitutionCm.peel rs es, DenomInLive live e.1 := by
  induction rs generalizing es with
  | nil => exact hOrig
  | cons r tl ih =>
    rcases r with ⟨key, repl⟩
    rw [SignedPeelingSubstitutionCm.peel]
    exact ih _
      (SignedPeelingSubstitutionCm.retain key repl es
        (hRules _ List.mem_cons_self) (fun e mem _ => hOrig e mem))
      (fun rule mem => hRules rule (List.mem_cons_of_mem _ mem))

/-! #### Entry-level properties on `InitialMainSignedRowCm`, `WideReachedQueueArchiveCm`, `ReachedNarrowMultiRuleFramesCm` -/

private theorem terms_mem_classify (field idx mult : ℕ) (a : MainInternalRequestLoop.Atom)
    {e : InitialMainSignedRowCm.SignedEntry}
    (he : e ∈ InitialMainSignedRowCm.terms field idx mult a) :
    (∀ sa, e.1 = .inr sa → sa.field = field ∧ sa.atom = a) ∧
    (∀ p, e.1 = .inl (.prime p) → ∃ m, (p, m) ∈ a.rational) ∧
    (∀ i, e.1 = .inl (.denominator i) → i = field) := by
  unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors at he
  refine ⟨?_, ?_, ?_⟩
  · intro sa hsa
    rcases e with ⟨k, n⟩; dsimp only at hsa; subst hsa
    rcases List.mem_cons.mp he with h1 | h2
    · cases h1
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3
      · rcases List.mem_append.mp h4 with hMap | hSing
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMap; cases hEq
        · cases List.mem_singleton.mp hSing
          exact ⟨rfl, rfl⟩
  · intro p hp
    rcases e with ⟨k, n⟩; dsimp only at hp; subst hp
    rcases List.mem_cons.mp he with h1 | h2
    · cases h1
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3
      · rcases List.mem_append.mp h4 with hMap | hSing
        · obtain ⟨⟨q, m⟩, hMem, hEq⟩ := List.mem_map.mp hMap
          have hq : q = p := FifthSignedSourceWord.RationalKey.prime.inj (Sum.inl.inj (Prod.mk.inj hEq).1)
          subst hq
          exact ⟨m, hMem⟩
        · cases List.mem_singleton.mp hSing
  · intro i hi
    rcases e with ⟨k, n⟩; dsimp only at hi; subst hi
    rcases List.mem_cons.mp he with h1 | h2
    · cases h1
    · rcases List.mem_cons.mp h2 with h3 | h4
      · exact FifthSignedSourceWord.RationalKey.denominator.inj (Sum.inl.inj (Prod.mk.inj h3).1)
      · rcases List.mem_append.mp h4 with hMap | hSing
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMap; cases hEq
        · cases List.mem_singleton.mp hSing

theorem main_entries_props (idx : ℕ) (data : PrivateWordProduct.Records)
    {dMain dWide : ℕ} (FMain : FieldIncidences.Form dMain) (FWide : FieldIncidences.Form dWide)
    (live : Finset ℕ) (h0Live : 0 ∈ live)
    (hAtom : ∀ line ∈ data, ∀ a ∈ line.2,
      MainReturnedNormFactors.ValidNorm FMain a ∧
      ∀ pe ∈ a.rational, pe.1.Prime) :
    CofinalOddPeeledColumnWeightCm.Below (InitialMainSignedRowCm.entries 0 idx data) ∧
    (∀ e ∈ InitialMainSignedRowCm.entries 0 idx data, CofinalReachedIdealCoverCm.Verified 0 FMain e.1) ∧
    (∀ e ∈ InitialMainSignedRowCm.entries 0 idx data, CofinalReachedIdealCoverCm.Verified 1 FWide e.1) ∧
    (∀ e ∈ InitialMainSignedRowCm.entries 0 idx data, CofinalLiveRationalFrontierCm.PrimeKey e.1) ∧
    (∀ e ∈ InitialMainSignedRowCm.entries 0 idx data, DenomInLive live e.1) := by
  have hMem : ∀ e ∈ InitialMainSignedRowCm.entries 0 idx data,
      (∀ sa, e.1 = .inr sa → sa.field = 0 ∧ ∃ line ∈ data, sa.atom ∈ line.2) ∧
      (∀ p, e.1 = .inl (.prime p) → p.Prime) ∧
      (∀ i, e.1 = .inl (.denominator i) → i = 0) := by
    intro e he
    unfold InitialMainSignedRowCm.entries InitialMainSignedRowCm.words at he
    obtain ⟨line, hLine, hInWords⟩ := List.mem_flatMap.mp he
    obtain ⟨a, ha, hInTerms⟩ := List.mem_flatMap.mp hInWords
    obtain ⟨hSa, hPr, hDen⟩ := terms_mem_classify 0 idx line.1.2 a hInTerms
    refine ⟨fun sa hsa => ⟨(hSa sa hsa).1, line, hLine, (hSa sa hsa).2 ▸ ha⟩,
      fun p hp => by obtain ⟨m, hm⟩ := hPr p hp; exact (hAtom line hLine a ha).2 (p, m) hm,
      hDen⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sa n hIn; rw [(hMem (Sum.inr sa, n) hIn).1 sa rfl |>.1]; decide
  · intro e he
    rcases hk : e.1 with _ | sa
    · trivial
    · intro _; obtain ⟨_, line, hLine, hA⟩ := (hMem e he).1 sa hk
      exact (hAtom line hLine sa.atom hA).1
  · intro e he
    rcases hk : e.1 with _ | sa
    · trivial
    · intro hF1; have hF0 := (hMem e he).1 sa hk |>.1; omega
  · intro e he
    rcases hk : e.1 with (_ | p | _) | _
    · trivial
    · change p.Prime; exact (hMem e he).2.1 p hk
    · trivial
    · trivial
  · intro e he
    rcases hk : e.1 with (_ | _ | i) | _
    · trivial
    · trivial
    · change i ∈ live; rw [(hMem e he).2.2 i hk]; exact h0Live
    · trivial

theorem wide_rules_entries_props {N : ℕ}
    (wideItems : List (WideReachedQueueArchiveCm.Item N))
    {dMain dWide : ℕ} (FMain : FieldIncidences.Form dMain) (FWide : FieldIncidences.Form dWide)
    (live : Finset ℕ) (h1Live : 1 ∈ live)
    (hOcc1 : ∀ it ∈ wideItems, ∀ w, it.reply = .row w → it.occurrence = 1)
    (hPrimeItems : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
      ∀ a ∈ w, MainReturnedNormFactors.ValidNorm FWide a ∧ ∀ pe ∈ a.rational, pe.1.Prime) :
    ∀ x ∈ WideReachedQueueArchiveCm.rules wideItems,
      CofinalOddPeeledColumnWeightCm.Below x.2 ∧
      (∀ e ∈ x.2, CofinalReachedIdealCoverCm.Verified 0 FMain e.1) ∧
      (∀ e ∈ x.2, CofinalReachedIdealCoverCm.Verified 1 FWide e.1) ∧
      (∀ e ∈ x.2, CofinalLiveRationalFrontierCm.PrimeKey e.1) ∧
      (∀ e ∈ x.2, DenomInLive live e.1) := by
  intro x hx
  unfold WideReachedQueueArchiveCm.rules at hx
  obtain ⟨it, hit, hOpt⟩ := List.mem_filterMap.mp hx
  cases hRep : it.reply with
  | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hOpt
  | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hOpt
  | row w =>
    simp only [WideReachedQueueArchiveCm.Item.rule, hRep, Option.some.injEq] at hOpt
    subst hOpt
    have hOcc := hOcc1 it hit w hRep
    have hAtW := hPrimeItems it hit w hRep
    have hMem : ∀ e ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2,
        (∀ sa, e.1 = .inr sa → sa.field = 1 ∧ sa.atom ∈ w) ∧
        (∀ p, e.1 = .inl (.prime p) → p.Prime) ∧
        (∀ i, e.1 = .inl (.denominator i) → i = 1) := by
      intro e he
      change e ∈ WideAuxSignedCm.terms it.occurrence it.ordinal w at he
      rw [hOcc] at he
      cases w with
      | nil => simp [WideAuxSignedCm.terms] at he
      | cons a0 rest =>
        simp only [WideAuxSignedCm.terms] at he
        rcases List.mem_append.mp he with hHead | hRest
        · unfold WideAuxSignedCm.headTerms InitialMainSignedRowCm.factors at hHead
          refine ⟨?_, ?_, ?_⟩
          · intro sa hsa
            rcases e with ⟨k, n⟩; dsimp only at hsa; subst hsa
            rcases List.mem_cons.mp hHead with h1 | h2
            · cases h1
            · rcases List.mem_cons.mp h2 with h3 | h4
              · cases h3
              · rcases List.mem_append.mp h4 with hMap | hSing
                · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMap; cases hEq
                · cases List.mem_singleton.mp hSing
                  exact ⟨rfl, List.mem_cons_self⟩
          · intro p hp
            rcases e with ⟨k, n⟩; dsimp only at hp; subst hp
            rcases List.mem_cons.mp hHead with h1 | h2
            · cases h1
            · rcases List.mem_cons.mp h2 with h3 | h4
              · cases h3
              · rcases List.mem_append.mp h4 with hMap | hSing
                · obtain ⟨⟨q, m⟩, hMemTl, hEq⟩ := List.mem_map.mp hMap
                  have hq : q = p := FifthSignedSourceWord.RationalKey.prime.inj (Sum.inl.inj (Prod.mk.inj hEq).1)
                  subst hq
                  exact (hAtW a0 List.mem_cons_self).2 (q, m) (List.mem_of_mem_tail hMemTl)
                · cases List.mem_singleton.mp hSing
          · intro i hi
            rcases e with ⟨k, n⟩; dsimp only at hi; subst hi
            rcases List.mem_cons.mp hHead with h1 | h2
            · cases h1
            · rcases List.mem_cons.mp h2 with h3 | h4
              · exact FifthSignedSourceWord.RationalKey.denominator.inj (Sum.inl.inj (Prod.mk.inj h3).1)
              · rcases List.mem_append.mp h4 with hMap | hSing
                · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMap; cases hEq
                · cases List.mem_singleton.mp hSing
        · unfold InitialMainSignedRowCm.words at hRest
          obtain ⟨a, haRest, hTerms⟩ := List.mem_flatMap.mp hRest
          obtain ⟨hSa, hPr, hDen⟩ := terms_mem_classify 1 it.ordinal 1 a hTerms
          exact ⟨fun sa hsa => ⟨(hSa sa hsa).1, List.mem_cons_of_mem _ ((hSa sa hsa).2 ▸ haRest)⟩,
            fun p hp => by
              obtain ⟨m, hm⟩ := hPr p hp
              exact (hAtW a (List.mem_cons_of_mem _ haRest)).2 (p, m) hm,
            hDen⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sa n hIn; rw [(hMem (Sum.inr sa, n) hIn).1 sa rfl |>.1]; decide
    · intro e he
      rcases hk : e.1 with _ | sa
      · trivial
      · intro hF0; have hF1 := (hMem e he).1 sa hk |>.1; omega
    · intro e he
      rcases hk : e.1 with _ | sa
      · trivial
      · intro _; exact (hAtW sa.atom ((hMem e he).1 sa hk).2).1
    · intro e he
      rcases hk : e.1 with (_ | p | _) | _
      · trivial
      · change p.Prime; exact (hMem e he).2.1 p hk
      · trivial
      · trivial
    · intro e he
      rcases hk : e.1 with (_ | _ | i) | _
      · trivial
      · trivial
      · change i ∈ live; rw [(hMem e he).2.2 i hk]; exact h1Live
      · trivial

theorem narrow_rules_entries_props
    {ms : List Multi} (ord0 : ℕ)
    {dMain dWide : ℕ} (FMain : FieldIncidences.Form dMain) (FWide : FieldIncidences.Form dWide)
    (live : Finset ℕ)
    (hArchProps : ∀ a ∈ ms.flatMap Multi.archives,
      2 ≤ a.field ∧ a.field ∈ live ∧ ∀ pe ∈ a.rational.factors, pe.1.Prime) :
    ∀ x ∈ ReachedNarrowMultiRuleFramesCm.rules ord0 ms,
      (∀ e ∈ x.2, CofinalReachedIdealCoverCm.Verified 0 FMain e.1) ∧
      (∀ e ∈ x.2, CofinalReachedIdealCoverCm.Verified 1 FWide e.1) ∧
      (∀ e ∈ x.2, CofinalLiveRationalFrontierCm.PrimeKey e.1) ∧
      (∀ e ∈ x.2, DenomInLive live e.1) := by
  have hRuleMem : ∀ (idx : ℕ) (rs : List Multi) {x : OrderedPhysicalPeelCm.Rule StampedAtom},
      x ∈ ReachedNarrowMultiRuleFramesCm.rules idx rs →
      ∃ mRule ∈ rs, ∃ pos : ℕ, x = mRule.rule pos := by
    intro idx rs
    induction rs generalizing idx with
    | nil => intro _ hx; cases hx
    | cons r tl ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hTl
      · exact ⟨r, List.mem_cons_self, idx, rfl⟩
      · obtain ⟨mRule, hm, pos, hEq⟩ := ih (idx + r.archives.length) hTl
        exact ⟨mRule, List.mem_cons_of_mem _ hm, pos, hEq⟩
  have hWordsMem : ∀ (pos : ℕ) (as : List BandArchiveRationalParityCm.Archive)
      {e : InitialMainSignedRowCm.SignedEntry},
      e ∈ NarrowOddRuleWordsCm.words pos as →
      ∃ a ∈ as, ∃ j : ℕ, e ∈ InitialMainSignedRowCm.terms a.field j 1 (Wave3GCRTArchiveCorrection.atom a) := by
    intro pos as
    induction as generalizing pos with
    | nil => intro _ he; cases he
    | cons a tl ih =>
      intro e he
      rcases List.mem_append.mp he with hHd | hTl
      · exact ⟨a, List.mem_cons_self, pos, hHd⟩
      · obtain ⟨a', ha', j, hj⟩ := ih (pos + 1) hTl
        exact ⟨a', List.mem_cons_of_mem _ ha', j, hj⟩
  intro x hx
  obtain ⟨mRule, hmRule, pos, rfl⟩ := hRuleMem ord0 ms hx
  have hMem : ∀ e ∈ (mRule.rule pos).2,
      (∀ sa, e.1 = .inr sa → 2 ≤ sa.field) ∧
      (∀ p, e.1 = .inl (.prime p) → p.Prime) ∧
      (∀ i, e.1 = .inl (.denominator i) → i ∈ live) := by
    intro e he
    obtain ⟨a, haIn, j, hInTerms⟩ := hWordsMem pos mRule.archives he
    have haFlat : a ∈ ms.flatMap Multi.archives :=
      List.mem_flatMap.mpr ⟨mRule, hmRule, haIn⟩
    obtain ⟨hGe2, hLive, hPrimes⟩ := hArchProps a haFlat
    obtain ⟨hSa, hPr, hDen⟩ := terms_mem_classify a.field j 1 (Wave3GCRTArchiveCorrection.atom a) hInTerms
    refine ⟨fun sa hsa => (hSa sa hsa).1 ▸ hGe2,
      fun p hp => by
        obtain ⟨m, hm⟩ := hPr p hp
        exact hPrimes (p, m) hm,
      fun i hi => (hDen i hi) ▸ hLive⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; rcases hk : e.1 with _ | sa
    · trivial
    · intro hF0; have := (hMem e he).1 sa hk; omega
  · intro e he; rcases hk : e.1 with _ | sa
    · trivial
    · intro hF1; have := (hMem e he).1 sa hk; omega
  · intro e he; rcases hk : e.1 with (_ | p | _) | _
    · trivial
    · change p.Prime; exact (hMem e he).2.1 p hk
    · trivial
    · trivial
  · intro e he; rcases hk : e.1 with (_ | _ | i) | _
    · trivial
    · trivial
    · change i ∈ live; exact (hMem e he).2.2 i hk
    · trivial

private theorem validNorm_of_heq_local {d1 d2 : ℕ}
    {F1 : FieldIncidences.Form d1} {F2 : FieldIncidences.Form d2}
    {a : MainInternalRequestLoop.Atom}
    (hd : d1 = d2) (hF : HEq F1 F2) (h : MainReturnedNormFactors.ValidNorm F1 a) :
    MainReturnedNormFactors.ValidNorm F2 a := by
  subst hd
  cases eq_of_heq hF
  exact h

/-- Complete Stage-4 `Binding` constructor on `buildStage4ConcreteLedger` and `concreteFieldsWithMainBad`! -/
def stage4_binding_of_concrete
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v W_wide : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ) (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (mainBad : ℤ) (hMainBadNz : mainBad ≠ 0) (hMainLead : (setupOut.main.PMain none).A ∣ mainBad)
    (wideBad : ℤ) (hWideBadNz : wideBad ≠ 0) (hWideLead : (setupOut.wide.PWide none).A ∣ wideBad)
    (Y A : ℕ)
    {wideMount : RelaxedDispatchCm.Mount (u * v)}
    (wideReady : WideDirectCoefficientCm.Ready wideMount W_wide)
    (wideGeom : RelaxedTerminalParityCm.Geometry wideMount)
    (wideMountLead : wideMount.field.F (Fin.last wideMount.field.d) ∣ wideMount.field.bad)
    (hWideBase : wideMount.field.S.base ≤ Y)
    (hWideBadEq : wideBad = wideMount.field.bad)
    (ps : List ℕ) (bBook : WideReachedQueueBookCm.Book wideMount ps)
    (hWideItemsEq : wideItems = WideReachedQueueArchiveCm.items 1
      (WideAuxJobInputCm.origin rowCount (u * v)) ps
      (WideReachedQueueBookCm.outcome wideMount ps bBook))
    (hMaskEq : mask = SuccessfulDescendantMaskCm.mask
      (original.map fun r => (r.index, r.answer))
      (WideCompletionGateCm.qualified report
        (WideReachedQueueArchiveCm.certificates wideItems)
        (ms.map Multi.certificate))
      Y (FifthOwnRationalPopulation.rationalCutoff (u * v)))
    (hOrdered : PairedBandRuleSemanticsCm.OrderedCoverage Y
      (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
        ReachedNarrowMultiRuleFramesCm.rules rowCount ms))
    (hStock : ∀ row0 ∈ original,
      CofinalMainStockReceiptCm.StockRecord (FifthOwnRationalPopulation.rationalCutoff (u * v)) row0.answer)
    (hMainAbove : ∀ row0 ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ data, row0.answer = .row data →
        ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ mainBad →
          ∀ rec ∈ data, MainWordIdealParity.word rec.2 p s = 0)
    (hRaw : ∀ m ∈ ms, CofinalOddIndexedColumnRunCm.Raw A m) :
    let Fw := concreteFieldsWithMainBad setupOut hMatch
      mainBad hMainBadNz hMainLead wideBad hWideBadNz hWideLead
    CofinalActualOddRankSurplusCm.Binding
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure wideItems
        ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original mask hLatch
        hShape hActualMask hPeelFits mainCert wideCert narrowCert) Fw Y A := by
  intro Fw
  let ref := buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure
    wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original mask
    hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
  refine binding_of_buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
    erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original
    mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert Fw Y A hRaw ?_
  intro r hr
  have hInSel : r.source ∈ DescendantExpandedSparseCm.selected original mask := by
    have hMap : r.source ∈ ref.retained.map ReachedMixedLedgerCm.Ready.source :=
      List.mem_map_of_mem hr
    rwa [ref.selected] at hMap
  have hRec := mainCert.receiptOf r.source hInSel
  have hSpEq : r.source.sparse 0 = some (InitialMainSignedRowCm.signedRow 0 r.source.index hRec.records) := by
    simp [ReachedRow.sparse, hRec.saved]
  have hSignedEq : r.signed = InitialMainSignedRowCm.signedRow 0 r.source.index hRec.records :=
    Option.some.inj (r.valid.symm.trans hSpEq)
  have hEntriesEq : r.signed.entries = InitialMainSignedRowCm.entries 0 r.source.index hRec.records := by
    rw [hSignedEq]; rfl
  have h0Live : 0 ∈ Fw.live := Finset.mem_insert_self 0 _
  have h1Live : 1 ∈ Fw.live := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hMainEnt := main_entries_props r.source.index hRec.records Fw.main.F Fw.wide.F Fw.live h0Live
    (fun line hLine a ha =>
      let hC := mainCert.atomCert r.source hInSel hRec.records hRec.saved line hLine a ha
      ⟨hC.1, fun pe hpe => (hC.2.2 pe hpe).1⟩)
  have hWideEnt := wide_rules_entries_props wideItems Fw.main.F Fw.wide.F Fw.live h1Live
    wideCert.occurrenceOne
    (fun it hit w hw a ha =>
      let hC := wideCert.atomCert it hit w hw a ha
      ⟨hC.2.1, fun pe hpe => (hC.2.2.2 pe hpe).1⟩)
  have hArchProps : ∀ a ∈ ms.flatMap Multi.archives,
      2 ≤ a.field ∧ a.field ∈ Fw.live ∧ ∀ pe ∈ a.rational.factors, pe.1.Prime := by
    intro a ha
    have ha' := ha
    rw [← narrowCert.archivesEq] at ha'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha'
    have hItC := narrowCert.itemCert it hit
    have hInNarF : it.job.archive.field ∈ Fw.narrowFields :=
      Finset.mem_Ico.mpr ⟨hItC.1, hItC.2.1⟩
    have hInLive : it.job.archive.field ∈ Fw.live :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hInNarF)
    obtain ⟨mRule, hmRule, haInM⟩ := List.mem_flatMap.mp ha
    obtain ⟨jSrc, cutSrc, _, _, _, _, _, _, hAccSrc, hBulkAll⟩ := narrowCert.ruleCert mRule hmRule
    have hPrimes : ∀ pe ∈ it.job.archive.rational.factors, pe.1.Prime := by
      rcases List.mem_cons.mp haInM with hEqS | hInB
      · change it.job.archive = mRule.source at hEqS
        rw [hEqS]; exact fun pe hpe => (hAccSrc.2.1 pe hpe).1
      · obtain ⟨_, _, _, _, _, hAccB⟩ := hBulkAll it.job.archive hInB
        exact fun pe hpe => (hAccB.2.1 pe hpe).1
    exact ⟨hItC.1, hInLive, hPrimes⟩
  have hNarEnt := narrow_rules_entries_props rowCount Fw.main.F Fw.wide.F Fw.live hArchProps
  have hEligSub : ∀ x ∈ WideCompletionGateCm.eligible ref.report ref.resident.wide,
      x ∈ WideReachedQueueArchiveCm.rules wideItems := by
    intro x hx
    change x ∈ WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) at hx
    unfold WideCompletionGateCm.eligible at hx
    split at hx
    · cases hx
    · exact hx
  refine rowEvidence_of_mixed_trimmed ref rfl Fw Y A wideReady wideGeom wideMountLead hWideBase
    hWideBadEq ps bBook (WideAuxJobInputCm.origin rowCount (u * v))
    (by change WideReachedQueueArchiveCm.rules wideItems = _; rw [hWideItemsEq])
    ms rfl
    (fun row0 hv => hStock row0 hv)
    (by
      change erasure WideQualifiedMaskCm.maskPort = _
      rw [hActualMask, ← hWideItemsEq]
      exact congrArg bits hMaskEq)
    hOrdered hr hRec.records hRec.saved
    (fun p s hp hY hNotBad rec hRecIn => hMainAbove r.source hInSel hRec.records hRec.saved p s hp hY hNotBad rec hRecIn)
    ⟨by rw [hEntriesEq]; exact hMainEnt.2.1,
     fun x hx => by
       rcases List.mem_append.mp hx with hW | hN
       · exact (hWideEnt x (hEligSub x hW)).2.1
       · exact (hNarEnt x hN).1⟩
    ⟨by rw [hEntriesEq]; exact hMainEnt.2.2.1,
     fun x hx => by
       rcases List.mem_append.mp hx with hW | hN
       · exact (hWideEnt x (hEligSub x hW)).2.2.1
       · exact (hNarEnt x hN).2.1⟩
    (by rw [hEntriesEq]; exact hMainEnt.1)
    (fun x hx => (hWideEnt x (hEligSub x hx)).1)
    (by rw [hEntriesEq]; exact hMainEnt.2.2.2.1)
    (fun x hx => by
      rcases List.mem_append.mp hx with hW | hN
      · exact (hWideEnt x (hEligSub x hW)).2.2.2.1
      · exact (hNarEnt x hN).2.2.1)
    (fun i z hInPeel => by
      have hAll := peel_denomInLive Fw.live
        (WideCompletionGateCm.eligible ref.report ref.resident.wide ++ ref.resident.narrow)
        r.signed.entries
        (by rw [hEntriesEq]; exact hMainEnt.2.2.2.2)
        (fun x hx => by
          rcases List.mem_append.mp hx with hW | hN
          · exact (hWideEnt x (hEligSub x hW)).2.2.2.2
          · exact (hNarEnt x hN).2.2.2)
        (Sum.inl (.denominator i), z) hInPeel
      exact hAll)
    (fun a m _ hLt2 => by
      have h01 : a.1.field = 0 ∨ a.1.field = 1 := by omega
      rcases h01 with hF0 | hF1
      · obtain ⟨hc, _⟩ := mounted_direct_probes_eq setupOut ref rfl none a m hF0
        rw [hF0]
        exact hc.le
      · obtain ⟨hc, _⟩ := mounted_direct_probes_eq setupOut ref rfl (some 0) a m hF1
        rw [hF1]
        exact hc.le)
    (fun a m req _ hReqEq => by
      obtain ⟨it, hit, hItReq⟩ := narrow_item_of_archived_local rfl m.archived
      obtain ⟨hArchEq, hCntEq, hAtomEq⟩ := request_archive_and_count_eq (hItReq.symm.trans hReqEq)
      have hItC := narrowCert.itemCert it hit
      have hInNarF : req.archive.field ∈ Fw.narrowFields := by
        rw [← hArchEq]; exact Finset.mem_Ico.mpr ⟨hItC.1, hItC.2.1⟩
      let mGrp := setupOut.groupedPool.aTailGrp.length
      let sl := Wave3GConcreteGoldenStage4InstCm.narrowFieldSlotOfOrdinal mGrp req.archive.field
      let jSlotOf : FieldSlot mGrp → FieldSlot (mGrp + 2)
        | none => some ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 mGrp)⟩
        | some r => some ⟨r.val + 2, Nat.add_lt_add_right r.isLt 2⟩
      let jSlot : FieldSlot (mGrp + 2) := jSlotOf sl
      have hSlotID : slotID jSlot = req.archive.field :=
        (show slotID jSlot = slotID sl + 2 by
          dsimp only [jSlot, jSlotOf]
          rcases sl with _ | ⟨rv, hrv⟩ <;> simp [slotID]).trans
          (Wave3GConcreteGoldenStage4InstCm.slotID_narrowFieldSlotOfOrdinal
            (hArchEq ▸ hItC.1) (hArchEq ▸ hItC.2.1))
      have hPropFormHEq : HEq ((concreteFamilyOfOpened setupOut).proposal jSlot).form
          (setupOut.groupedProbe.PGrp sl).form := by
        dsimp only [jSlot, jSlotOf]
        rcases sl with _ | ⟨rv, hrv⟩ <;> exact HEq.rfl
      have hDegEq : (concreteFamilyOfOpened setupOut).level jSlot + 2 = nGrp (u * v) + 2 := by
        dsimp only [jSlot, jSlotOf]
        rcases sl with _ | ⟨rv, hrv⟩ <;> rfl
      have hItFieldSlot : it.job.archive.field = slotID jSlot :=
        (congrArg BandArchiveRationalParityCm.Archive.field hArchEq).trans hSlotID.symm
      have hValNorm0 := hItC.2.2.2.2 jSlot hItFieldSlot
      have hValNorm1 : MainReturnedNormFactors.ValidNorm (setupOut.groupedProbe.PGrp sl).form
          (CofinalNarrowIdealCoverCm.fullAtom req) :=
        validNorm_of_heq_local hDegEq hPropFormHEq (hAtomEq ▸ hValNorm0)
      have hSavedSlot : CompactProbeSlotGuardCm.slot (slotID jSlot)
          (CorrectedArchiveBookMountCm.savedBook it.job) =
          CompactProbeSlotGuardCm.slot (slotID jSlot) (concreteMergedBook setupOut) := by
        rw [hItC.2.2.1]
        have hGe2Slot : 2 ≤ slotID jSlot := hSlotID.symm ▸ (hArchEq ▸ hItC.1)
        unfold NarrowOddHistoryCallbackCm.shiftedBook
        exact shiftedBook_slot_eq_concreteMergedBook setupOut _ _ hGe2Slot
      obtain ⟨hCntIt, _⟩ := narrow_request_probes_eq_of_slot_eq setupOut jSlot it.job hItFieldSlot hSavedSlot
      have hProbesSlot : ∀ (s0 : FieldSlot mGrp)
          (hP : PhysicalFieldSetup.content (setupOut.groupedProbe.PGrp s0).form = 1),
          (concreteFamilyOfOpened setupOut).probeCount (jSlotOf s0) =
          (Wave3GConcreteCRTDepositRootCm.geometryOfProposal (setupOut.groupedProbe.PGrp s0)
            hP (setupOut.groupedProbe.PGrp s0).A
            (setupOut.groupedProbe.PGrp s0).leading_ne_zero dvd_rfl).probes := by
        rintro (_ | ⟨rv, hrv⟩) _ <;> rfl
      have hProbesEq : (concreteFamilyOfOpened setupOut).probeCount jSlot =
          (Fw.narrowField req.archive.field).probes :=
        hProbesSlot sl _
      refine ⟨hInNarF, hValNorm1, ?_⟩
      rw [← hCntEq]
      change NativeProbeIdealField.count (it.job.fields it.job.field) ≤ _
      rw [hCntIt, hProbesEq])

/-- Bundled witness at `N` for `stage4_quota_with_mainBad_eventual`! -/
structure QuotaWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (N : ℕ) where
  u : ℕ
  v : ℕ
  hu : Fact (2 < u)
  hv : Fact (2 < v)
  huv : u * v = N
  pos : 0 < u * v
  before : ℕ
  fresh : ℕ
  x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)
  hA : History
  afterA : List Bool
  setupOut : @SetupOpened rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    before fresh x hA afterA
  hMatch : @SetupProposalsMatched rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    before fresh x hA afterA setupOut
  mainBad : ℤ
  mainBadNz : mainBad ≠ 0
  mainLead : (setupOut.main.PMain none).A ∣ mainBad
  mainBadSz : mainBad.natAbs.size ≤ N.size ^ 3 + 1
  wideBad : ℤ
  wideBadNz : wideBad ≠ 0
  wideLead : (setupOut.wide.PWide none).A ∣ wideBad
  wideBadSz : wideBad.natAbs.size ≤ N.size ^ 3 + 1
  ledger : Ledger N
  hBind :
    let Fw := @concreteFieldsWithMainBad rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
      before fresh x hA afterA setupOut hMatch mainBad mainBadNz mainLead wideBad wideBadNz wideLead
    Nonempty (CofinalActualOddRankSurplusCm.Binding ledger Fw
      (LatePrivateCutoffs.units (B column) N)
      (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N))
  hRet : 32 * LatePrivateCutoffs.units (B privateRates) N ≤ ledger.count

theorem stage4_quota_on_witness_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      ∀ w : QuotaWitness rh grh room column privateRates N,
        CofinalFormedSparseQuotaCm.Quota w.ledger.records w.ledger.count :=
  stage4_quota_with_mainBad_eventual rh grh room column privateRates z k zp colEq auxEq
    privateSlack marginBase hclock
    (X := QuotaWitness rh grh room column privateRates)
    (fun _ w => w.u) (fun _ w => w.v) (fun _ w => w.hu) (fun _ w => w.hv)
    (fun _ w => w.huv) (fun _ w => w.pos)
    (fun _ w => w.before) (fun _ w => w.fresh)
    (fun _ w => w.x) (fun _ w => w.hA) (fun _ w => w.afterA)
    (fun _ w => w.setupOut) (fun _ w => w.hMatch)
    (fun _ w => w.mainBad) (fun _ w => w.mainBadNz) (fun _ w => w.mainLead)
    (Eventually.of_forall fun _ w => w.mainBadSz)
    (fun _ w => w.wideBad) (fun _ w => w.wideBadNz) (fun _ w => w.wideLead)
    (Eventually.of_forall fun _ w => w.wideBadSz)
    (fun _ w => w.ledger)
    (Eventually.of_forall fun _ w => w.hBind)
    (Eventually.of_forall fun _ w => w.hRet)

/-! ### Section 6b. Explicit `CofinalWidePortsMountCm` Work & `reportLen`-Linear Rate Wrappers -/

@[expose] def widePortsWork (m : Store Tape Cell) (N lo hi count : ℕ) (key : T) : ℕ :=
  let vg := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)
  let vr := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)
  let vs := m CofinalWidePortsMountCm.savedAt
  let entry := CappedPrivateDescendantWalkCm.context N lo hi key count
  let out := WideDirectStampCm.stamps count N
  (((3 * vg.length + 4) + 1 + (3 * vr.length + 4)) + 1 + (3 * vs.length + 4)) + 1 +
    CofinalWidePortsMountCm.stampFee entry out count N

theorem widePorts_reached_bounded (m : Store Tape Cell) (N lo hi count : ℕ) (key : T)
    (cursor : m CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key count))
    (geoFree : m (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = [])
    (rowFree : m (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = [])
    (planFree : m CofinalWidePortsMountCm.planAt = [])
    (stampFree : m CofinalWidePortsMountCm.stampAt = []) :
    CofinalWidePortsMountCm.block.Exec m (CofinalWidePortsMountCm.installed m N count)
      (widePortsWork m N lo hi count key) := by
  let g := CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt
  let row := CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt
  let vg := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)
  let vr := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)
  let a := CofinalWidePortsMountCm.write m g vg
  let b := CofinalWidePortsMountCm.write a row vr
  let c := CofinalWidePortsMountCm.write b CofinalWidePortsMountCm.planAt (m CofinalWidePortsMountCm.savedAt)
  have sourceNotContext (p : CofinalDriverLayoutCm.Main) (q : CofinalWidePortsMountCm.Context) :
      (Sum.inr (.inl p) : Tape) ≠ CofinalWidePortsMountCm.contextAt q := by
    intro h; cases h
  have rowNotGeometry : row ≠ g := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, CofinalWidePortsMountCm.planAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      WideDirectContextWireCm.stampAt, WideEnumeratedContextWireCm.planAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have planNotGeometry : CofinalWidePortsMountCm.planAt ≠ g := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, CofinalWidePortsMountCm.planAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      WideDirectContextWireCm.stampAt, WideEnumeratedContextWireCm.planAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have planNotRow : CofinalWidePortsMountCm.planAt ≠ row := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, CofinalWidePortsMountCm.planAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      WideDirectContextWireCm.stampAt, WideEnumeratedContextWireCm.planAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotGeometry : CofinalWidePortsMountCm.stampAt ≠ g := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, CofinalWidePortsMountCm.planAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      WideDirectContextWireCm.stampAt, WideEnumeratedContextWireCm.planAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotRow : CofinalWidePortsMountCm.stampAt ≠ row := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, CofinalWidePortsMountCm.planAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      WideDirectContextWireCm.stampAt, WideEnumeratedContextWireCm.planAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have stampNotPlan : CofinalWidePortsMountCm.stampAt ≠ CofinalWidePortsMountCm.planAt := by
    intro h; cases h
  have gRun := copied (m := m) (p := CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)
    (q := g) (sourceNotContext _ _) rfl geoFree
  have rRun := copied (m := a) (p := CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)
    (q := row) (sourceNotContext _ _) (there m g _ vg (sourceNotContext _ _))
    ((there m g row vg rowNotGeometry).trans rowFree)
  have saved : b CofinalWidePortsMountCm.savedAt = m CofinalWidePortsMountCm.savedAt :=
    (there a row CofinalWidePortsMountCm.savedAt vr (sourceNotContext _ _)).trans
      (there m g CofinalWidePortsMountCm.savedAt vg (sourceNotContext _ _))
  have blankPlan : b CofinalWidePortsMountCm.planAt = [] :=
    (there a row CofinalWidePortsMountCm.planAt vr planNotRow).trans
      ((there m g CofinalWidePortsMountCm.planAt vg planNotGeometry).trans planFree)
  have pRun := copied (m := b) (p := CofinalWidePortsMountCm.savedAt)
    (q := CofinalWidePortsMountCm.planAt) (sourceNotContext _ _) saved blankPlan
  have sameCursor : c CofinalWidePortsMountCm.mainCursor = m CofinalWidePortsMountCm.mainCursor :=
    (there b CofinalWidePortsMountCm.planAt CofinalWidePortsMountCm.mainCursor _ (sourceNotContext _ _)).trans
      ((there a row CofinalWidePortsMountCm.mainCursor vr (sourceNotContext _ _)).trans
        (there m g CofinalWidePortsMountCm.mainCursor vg (sourceNotContext _ _)))
  have blankStamp : c CofinalWidePortsMountCm.stampAt = [] :=
    (there b CofinalWidePortsMountCm.planAt CofinalWidePortsMountCm.stampAt _ stampNotPlan).trans
      ((there a row CofinalWidePortsMountCm.stampAt vr stampNotRow).trans
        ((there m g CofinalWidePortsMountCm.stampAt vg stampNotGeometry).trans stampFree))
  have sRun := CofinalWidePortsMountCm.stamped c N lo hi count key (sameCursor.trans cursor) blankStamp
  exact ((gRun.seq rRun).seq pRun).seq sRun

theorem widePortsWork_rate0 {X : ℕ → Type}
    (m : ∀ N, X N → Store Tape Cell)
    (lo hi count : Cost X) (key : ∀ N, X N → T)
    (hVg : Rate 0 (fun N x => (m N x (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)).length))
    (hVr : Rate 0 (fun N x => (m N x (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)).length))
    (hVs : Rate 0 (fun N x => (m N x CofinalWidePortsMountCm.savedAt).length))
    (hLo : Rate 0 (fun N x => (lo N x).size))
    (hHi : Rate 0 (fun N x => (hi N x).size))
    (hCnt : Rate 0 (fun N x => (count N x).size))
    (hKey : Rate 0 (fun N x => width (key N x))) :
    Rate 0 (fun N x => widePortsWork (m N x) N (lo N x) (hi N x) (count N x) (key N x)) :=
  Wave3GConcreteGoldenStage2InstCm.wide_ports_mount_work_rate m lo hi count key
    hVg hVr hVs hLo hHi hCnt hKey

/-- Explicit closed-form `wPrepCap` for `fibre_stage2_mPrep_exec_bounded` across all fibre histories `hT`. -/
@[expose] def fibreWPrepCap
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
    (lo hi M minRows : ℕ)
    (rowsT : List (Row st1.qSplit.N))
    (numberedA : List (Record st1.qSplit.N))
    (hT : History) : ℕ :=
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
  let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows)
  let newSigned0T := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked0T).reverse
  let newReceipt0T := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked0T).reverse
  let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
  let sSetup := preludeSetupBank outPreludeT
  let seedFirst := initialSeedFirst newReceipt0T
  let historyFirstT := HistoryDemandEmitCm.surveyState
    (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs
      [] [] [] [] [] false) [] []
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim0T false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
  let mWide := CofinalWidePortsMountCm.installed mHist st1.qSplit.N rowsT.length
  let xSurv : CofinalWinningSurveyHeadersCm.Input := ⟨st1.qSplit, lo, hi⟩
  let feeA := InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T) + 1 +
    InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T)
  let initialBands := tape (CofinalAuxInputCm.output st1.pStock).left
  let encodedJobs := tape (ExactAuxJobListCm.output st1.pStock.numeric st1.pStock.bands)
  let feeB := ((3 * initialBands.length + 4) + 1 + ExactAuxPlanMountCm.fee st1.pStock + 1 +
    (encodedJobs.length + 2)) + 1 + CorrectedRuntimeBandQueueCm.readFee st1.firstJob
  let feeC := widePortsWork mHist st1.qSplit.N lo hi rowsT.length st1.aKey.key
  let wTrim := CofinalOversampleMainTrimCm.work mRec0T lo hi M minRows numberedA completed0T
  let wPrep := CofinalPublicReceiptCostCm.preparedSurveyWork feeA feeB feeC
    (mWide CofinalPrepareReceiptsCm.signedSource).length
    (mWide CofinalPrepareReceiptsCm.stockSource).length
    (mWide CofinalPrepareReceiptsCm.quotaSource).length
    (CofinalPublicReceiptCostCm.surveyWork xSurv)
  wTrim + 1 + wPrep

/-- Upgraded `fibre_stage2_mPrep_and_work` returning the EXPLICIT closed-form bound
`wPrepT ≤ fibreWPrepCap st1 lo hi M minRows rowsT numberedA hT`! -/
theorem fibre_stage2_mPrep_exec_bounded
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
    (hqId : st1.qSplit = splitQuery column privateRates margin (u * v) pos)
    (lo hi M minRows W archW : ℕ)
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (hMinEq : minRows = Wave3GPrivateTenRows32.target (u * v)
      (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos)))
    (rowsA rowsT : List (Row st1.qSplit.N))
    (completedA : List (ReachedRow st1.qSplit.N))
    (numberedA : List (Record st1.qSplit.N))
    (receipts : List T)
    (hRowsA : completedA.map ReachedRow.row = rowsA)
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
    (∀ (completedT : List (ReachedRow st1.qSplit.N)) (numberedT : List (Record st1.qSplit.N)),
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
      (∃ wPrepT, wPrepT ≤ fibreWPrepCap st1 lo hi M minRows rowsT numberedA hT ∧
        (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
          mRecT mPrepT [] wPrepT ∧
        Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)) := by
  intro outPreludeA' outMainA mSA mRecA completed0T outPreludeT outPreludeT' outMain0T mS0T mRec0T
    mPrepT picked0T newReceipt0T historyFirstT
  obtain ⟨hRecFitsAll, _, _, _, hPerComp⟩ := fibre_stage2_mPrep_and_work st1 hqId lo hi M minRows W archW
    hLoEq hHiEq hMinEq rowsA rowsT completedA numberedA receipts hRowsA hRecsA hPrintedA hNumIdxA
    hLenEq hMEq hFrameW hRowArchT hNumAns hT
  -- Prove explicit bounded execution on `mRec0T` with work `= fibreWPrepCap`!
  have hNumLen : numberedA.length = rowsT.length := by
    have h1 := congrArg List.length hNumIdxA
    rw [List.length_map, List.length_range'] at h1; omega
  have hNumIdxT : numberedA.map Prod.fst = List.range' 0 rowsT.length := by
    rw [hLenEq]; exact hNumIdxA
  obtain ⟨hRows0, hIdx0, hRecs0⟩ :=
    canonicalCompleted0_spec lo hi rowsT numberedA receipts hNumLen.symm hNumIdxT hPrintedA
  obtain ⟨_, _, _, _, _, hPlanT, hBandsT, _, hMinT, hCompNonDT⟩ := st1.hExecH hT
  obtain ⟨hEmptyH, hEmptyW, hMinS, hCompS⟩ := compactIn_of_outPrelude_clearD
    (source privateRates k pos) outPreludeT st1.qSplit.N lo hi rowsT.length st1.aKey.key
    (batch (ReachedRow.output 0 lo hi) completed0T).reverse minRows u v
    (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
    (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) []
    (by rw [hMinEq]; exact hMinT) hCompNonDT
  have hMainPortNC : ∀ {q0 : CofinalWinningDriverCm.Main},
      (¬ ∃ i : Compact.Stack, CofinalWinningDriverCm.mainCompact i = q0) →
      CofinalWinningDriverCm.mainPort q0 = .inr (.inl q0) := by
    intro q0 h
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    exact dite_eq_right h
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    hMainPortNC (by rintro ⟨i, h⟩; cases h)
  have hMainSavedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
      CofinalWidePortsMountCm.savedAt :=
    hMainPortNC (by rintro ⟨i, h⟩; cases h)
  have hMainBoundsPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
      CofinalWinningSurveyMountCm.firstBoundsAt :=
    hMainPortNC (by rintro ⟨i, h⟩; cases h)
  have hSavedS0 : mS0T (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completed0T).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
      (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨_, hHistRec0, hSignedRec0, hCompRec0⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mS0T lo hi M completed0T
      hSavedS0 hEmptyH hEmptyW (hRecFitsAll completed0T hRows0 hIdx0 hRecs0)
  have hHistRecNum0 : mRec0T CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedA).reverse := by
    dsimp only [mRec0T]; rw [hHistRec0]; congr 1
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
    have h2 : CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt lo hi) completed0T).reverse
        (.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum))))) =
        mS0T CofinalMainSuccessTallyCm.minimumAt := by
      rw [CofinalMainReceiptMountCm.installed, ite_eq_right (by rintro (h | h) <;> cases h)]; rfl
    exact h1.trans (h2.trans hMinS)
  have hRecSaved : mRec0T CofinalWidePortsMountCm.savedAt =
      tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    have h1 : mRec0T CofinalWidePortsMountCm.savedAt = mS0T CofinalWidePortsMountCm.savedAt := by
      change overlay receipt mS0T _ (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
      rw [overlay_at receipt mS0T _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]; rfl
    have h2 : mS0T CofinalWidePortsMountCm.savedAt = outMain0T CofinalMainSignedContextCm.planPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
        (i := CofinalMainSignedContextCm.planPort) (congrArg some hMainSavedPort)
    have hPlanEq' : outMain0T CofinalMainSignedContextCm.planPort =
        tape (ProbePlanNumbersCm.saved st1.qSplit) :=
      (CofinalMainResidentFeedCm.clearSourceD_other outPreludeT (by nofun)).trans hPlanT
    exact h1.trans (h2.trans hPlanEq')
  let newSigned0T := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked0T).reverse
  let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
  have hTrimSigned0 : mTrim0T CofinalOversampleMainTrimCm.driverSignedAt = newSigned0T := by
    simp [mTrim0T, CofinalOversampleMainTrimCm.installed]
  have hTrimHist0 : mTrim0T CofinalOversampleMainTrimCm.driverHistoryAt = newReceipt0T := by
    have hne : CofinalOversampleMainTrimCm.driverHistoryAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by nofun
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
  have hWidePortsExec := widePorts_reached_bounded mHist st1.qSplit.N lo hi rowsT.length st1.aKey.key
    hCurHist hGeoF hRowF hPlanF hStampF
  have hPresToWide : ∀ p,
      (p = CofinalWidePortsMountCm.savedAt ∨ p = CofinalWinningSurveyMountCm.firstBoundsAt) →
      mWide p = mTrim0T p := by
    intro p hp
    have hnotW : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        p ≠ CofinalWidePortsMountCm.planAt ∧
        p ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hp with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nofun
    have h1 : mWide p = mHist p := by
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right hnotW.2.2.2, ite_eq_right hnotW.2.2.1,
        ite_eq_right hnotW.2.1, ite_eq_right hnotW.1]
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
      rcases hp with rfl | rfl <;> intro i h <;> cases h
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
      rcases hp with rfl | rfl <;> intro b i <;> cases b <;> nofun
    have h2 : mHist p = CofinalHistoryJobsMountCm.loadedWith mRes rQueue p :=
      overlay_off _ _ _ (injection_off _ _ hnotH)
    have h3 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue p = mRes p :=
      overlay_off _ _ _ (injection_off _ _ hnotR)
    have h4 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim0T false)
      true (hnotT true)
    have h5 := CofinalHistoryResidentMountCm.aside mTrim0T false (hnotT false)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hWideSaved : mWide CofinalWidePortsMountCm.savedAt =
      tape (ProbePlanNumbersCm.saved st1.qSplit) := by
    rw [hPresToWide _ (Or.inl rfl)]
    have h1 : mTrim0T CofinalWidePortsMountCm.savedAt = mRec0T CofinalWidePortsMountCm.savedAt := by
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact h1.trans hRecSaved
  have hWideBounds : mWide CofinalWinningSurveyMountCm.firstBoundsAt =
      tape (BandLowerDependenciesCm.bounds lo hi) := by
    rw [hPresToWide _ (Or.inr rfl)]
    have h1a : mTrim0T CofinalWinningSurveyMountCm.firstBoundsAt =
        mRec0T CofinalWinningSurveyMountCm.firstBoundsAt := by
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    have h1b : mRec0T CofinalWinningSurveyMountCm.firstBoundsAt =
        mS0T CofinalWinningSurveyMountCm.firstBoundsAt := by
      change overlay receipt mS0T _ (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
      rw [overlay_at receipt mS0T _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]; rfl
    have h2 : mS0T CofinalWinningSurveyMountCm.firstBoundsAt =
        outMain0T CofinalMainSignedContextCm.boundsPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0T
        (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hMainBoundsPort)
    exact (h1a.trans h1b).trans h2
  have hTime30 : 30 ≤ M := by
    rw [hMEq]; exact stage2_frameCap_ge_30 st1.qSplit.N W archW rowsT.length lo hi
  have hTrimAndPrep := Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
    mRec0T lo hi M minRows numberedA completed0T hMinRec0 hHistRecNum0 hSignedRec0
    (hRecs0.trans hPrintedA) hTime30 hFrameW xSurv hResExec hJobsExec hWidePortsExec
    hSgnF hStkF hQtaF hWideSaved hWideBounds hNoWide hNoMask
    hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  refine ⟨hRecFitsAll, fun completedT numberedT hRowsT hRecsT hPrintedT => ?_⟩
  obtain ⟨hGeoEq, hRowEq, hSavEq, _, _, _, hPostT⟩ :=
    hPerComp completedT numberedT hRowsT hRecsT hPrintedT
  obtain ⟨hNumEq, _, hOutMapEq, hRecMapEq⟩ :=
    completed_eq_zeroWork_canonical lo hi rowsT numberedA receipts hPrintedA hRowsT hRecsT hPrintedT
  have hBatchEq : ∀ {α : Type} (g : α → T) (xs ys : List α),
      xs.map g = ys.map g → batch g xs = batch g ys := by
    intro α g xs ys h
    have hbf : ∀ zs : List α, batch g zs = (zs.map g).flatMap Packing.segment := fun zs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf xs, hbf ys, h]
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
    rw [hBatchEq _ _ _ hOutMapEq, hBatchEq _ _ _ hRecMapEq]
  refine ⟨hGeoEq, hRowEq, hSavEq, fibreWPrepCap st1 lo hi M minRows rowsT numberedA hT,
    le_rfl, ?_, hPostT⟩
  change (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
    mRecT mPrepT [] (fibreWPrepCap st1 lo hi M minRows rowsT numberedA hT)
  rw [hRecTEq]
  exact hTrimAndPrep

/-- `wideErasureCostCap` still has `Rate b` when `reportLen` has `Rate b`! -/
theorem wideErasureCostCap_rate_repB {X : ℕ → Type} {b : ℝ}
    {mainLen mainFrameW wideLen narLen certW reportLen M wRad keysLen : Cost X}
    (hb : 0 ≤ b)
    (hMainL : Rate b mainLen) (hMainW : Rate 0 mainFrameW)
    (hWideL : Rate b wideLen) (hNarL : Rate b narLen) (hCertW : Rate 0 certW)
    (hRepL : Rate b reportLen) (hM : Rate 0 M) (hWRad : Rate 0 wRad)
    (hKeysL : Rate b keysLen) :
    Rate b (fun N x => wideErasureCostCap (mainLen N x) (mainFrameW N x) (wideLen N x) (narLen N x)
      (certW N x) (reportLen N x) (M N x) (wRad N x) (keysLen N x)) := by
  have h0 := wideErasureCostCap_rate hb hMainL hMainW hWideL hNarL hCertW
    (Rate.c (X := X) 0) hM hWRad hKeysL
  exact (h0.add ((Rate.c 10).left hRepL)).mono (Eventually.of_forall fun _ _ => by
    unfold wideErasureCostCap
    dsimp only
    omega)

/-- `driverWorkCap` still has `Rate a` when `reportLen` has `Rate b`! -/
theorem driverWorkCap_rate_repB {X : ℕ → Type} (k : Cost X) (l : ∀ N, X N → Ledger N)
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
    (hRepLen : Rate b (fun N x => (D N x).ledgers.reportLen))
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
    (hReset : Rate 0 (fun N x => (D N x).resetReadMax))
    (hFidSz : Rate 0 (fun N x => (D N x).fieldIdSzMax))
    (hFieldSum : Rate a (fun N x => (D N x).fieldExecSum))
    (hCrtBill : Rate a (fun N x => (D N x).crtBillCap))
    (hCrtStr : Rate a (fun N x => (D N x).crtStreamLen)) :
    Rate a (fun N x => Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (k N x) (l N x) (D N x)) := by
  let D0 : ∀ N, X N → Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds :=
    fun N x => { D N x with ledgers := { (D N x).ledgers with reportLen := 0 } }
  have hBase := driverWorkCap_rate_wideBaseSz k l D0 a b η hb hη h2b hb3η h4η
    hOrig hRet hRawW hCtxW hJobW hOutW hOidW hSkelW hWideLen hNarLen hWideCells hNarCells
    hPeelLim (Rate.c 0) hOutEnt hAtomCap hRatEnt hOrdCap hAtomExp hRatKey hRatExp
    hBaseSz hWideBaseSz hWideBaseActualSz hArcLen hArcW hMixTreeW hMixCost hMixSteps
    hMaxFlag hExpFrameW hFirstCerts hLaterCerts hErase hErMax hInMax hQuota hSpCnt hSpRows
    hEdges hCols hSparseW hSurv hDim hKSz hColsR hfW hRatBud hRatW hRatRowL hSignedLen
    hRatViewTot hRatViewLen hScratch hScLim hRecCtx hRecItem hSlots hReset hFidSz
    hFieldSum hCrtBill hCrtStr
  let K : ℕ := 1 + 9 * Wave3GConcreteGoldenDriverWorkCm.LiveEchoSlotsHelper.count +
    3 * Wave3GConcreteGoldenDriverWorkCm.BootSlotsHelper.count
  have hProd : Rate (2 * b) (fun N x => (D N x).ledgers.retCount * (5 * (D N x).ledgers.reportLen)) := by
    have h1 := hRet.mul ((Rate.c 5).left hRepLen)
    simpa [two_mul] using h1
  have hDelta : Rate a (fun N x => K * ((D N x).ledgers.retCount * (5 * (D N x).ledgers.reportLen))) :=
    ((Rate.c K).left hProd).widen h2b
  refine (hBase.add hDelta).mono (Eventually.of_forall fun N x => ?_)
  dsimp only [D0, K]
  unfold Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
  unfold PrivateMixedLedgersCm.ledgersWorkCap PrivateMixedLedgersCm.capPeelAllFee
    PrivateMixedLedgersCm.capPeelRowFee
  dsimp only [Wave3GConcreteGoldenDriverWorkCm.sparseSolveCap,
    PrivateMixedLedgersCm.capSelectFee, PrivateMixedLedgersCm.capMountFee,
    PrivateMixedLedgersCm.capPostPeelWork, PrivateMixedLedgersCm.capQ,
    PrivateMixedLedgersCm.capW, PrivateMixedLedgersCm.capOrdersW,
    PrivateMixedLedgersCm.capSmallCtxW, PrivateMixedLedgersCm.capM1,
    PrivateMixedLedgersCm.capM2, PrivateMixedLedgersCm.capM3,
    PrivateMixedLedgersCm.capM4, PrivateMixedLedgersCm.capM5,
    PrivateMixedLedgersCm.capRowVisits]
  linarith

/-- Generalized `stage4TotalStagesWorkCap_fits_publicBudget_eventual` allowing pre-trim Stage-2
quantities (`receiptsLen`, `wRecCap`, `wPrepCap`) to have `Rate ((B privateRates : ℝ) + (z : ℝ) / 2)`! -/
theorem stage4TotalStagesWorkCap_fits_publicBudget_full
    {target : ℝ} {g : ℕ} (room : Room target g)
    {X : ℕ → Type}
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen kClock = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient kClock)
    (_hBprivPos : 0 < (B privateRates : ℝ))
    (h158 : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2)
    (M receiptsLen wFirst wGrouped wPrelude wMainCap wRecCap wPrepCap
      wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
      srcFirstMixBound copyCap drvCap : Cost X)
    (hM : Rate 0 M)
    (hRcp : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) receiptsLen)
    (hFirst : Rate (15 / 8) wFirst)
    (hGrouped : Rate (15 / 8) wGrouped)
    (hPrelude : Rate (15 / 8) wPrelude)
    (hMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wMainCap)
    (hRec : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) wRecCap)
    (hPrep : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wPrepCap)
    (hWide : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wWideVal)
    (hScan1 : Rate (B privateRates) wScan1Val)
    (hMir : Rate (B privateRates) wMirVal)
    (hInst : Rate (B privateRates) wInstVal)
    (hNar : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wNarVal)
    (hScan2 : Rate (B privateRates) wScan2Val)
    (hMix : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) srcFirstMixBound)
    (hCopy : Rate (B privateRates) copyCap)
    (hDrv : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) drvCap) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N)
        (stage4TotalStagesWorkCap (M N x) (receiptsLen N x)
          (wFirst N x) (wGrouped N x) (wPrelude N x)
          (wMainCap N x) (wRecCap N x) (wPrepCap N x)
          (wWideVal N x) (wScan1Val N x) (wMirVal N x) (wInstVal N x) (wNarVal N x) (wScan2Val N x)
          (srcFirstMixBound N x) (copyCap N x + 1 + drvCap N x)) ≤
        publicBudget kClock N := by
  let a : ℝ := 2 * (B privateRates : ℝ) + (z : ℝ) / 2
  let bPre : ℝ := (B privateRates : ℝ) + (z : ℝ) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hbPre0 : 0 ≤ bPre := by dsimp only [bPre]; linarith
  have hbPreA : bPre ≤ a := by dsimp only [bPre, a]; linarith
  have hba : (B privateRates : ℝ) ≤ a := by dsimp only [a]; linarith
  let c := Rate.c (X := X)
  have hScanFee : Rate bPre (fun N x => stage2ScanFeeCap (M N x) (receiptsLen N x)) := by
    unfold stage2ScanFeeCap
    have hW := Walk.price_rate MainFactorPickCm.program hM hRcp
    exact (hW.add ((c 4).left (hRcp.right (hM.add (c 1))))).add ((c 20).widen hbPre0) |>.mono
      (Eventually.of_forall fun _ _ => by dsimp only; omega)
  have hTotal : Rate a (fun N x =>
      stage4TotalStagesWorkCap (M N x) (receiptsLen N x)
        (wFirst N x) (wGrouped N x) (wPrelude N x)
        (wMainCap N x) (wRecCap N x) (wPrepCap N x)
        (wWideVal N x) (wScan1Val N x) (wMirVal N x) (wInstVal N x) (wNarVal N x) (wScan2Val N x)
        (srcFirstMixBound N x) (copyCap N x + 1 + drvCap N x)) := by
    have hS1 : Rate a (fun N x => wFirst N x + wGrouped N x + wPrelude N x) :=
      ((hFirst.widen h158).add (hGrouped.widen h158)).add (hPrelude.widen h158)
    have hS2 : Rate a (fun N x => wMainCap N x + wRecCap N x + stage2ScanFeeCap (M N x) (receiptsLen N x) + wPrepCap N x) :=
      ((hMain.add (hRec.widen hbPreA)).add (hScanFee.widen hbPreA)).add hPrep
    have hS3 : Rate a (fun N x => wWideVal N x + wScan1Val N x + wMirVal N x + wInstVal N x + wNarVal N x + wScan2Val N x) :=
      ((((hWide.add (hScan1.widen hba)).add (hMir.widen hba)).add (hInst.widen hba)).add hNar).add (hScan2.widen hba)
    have hS4 : Rate a (fun N x => srcFirstMixBound N x + (copyCap N x + 1 + drvCap N x)) :=
      hMix.add (((hCopy.widen hba).add ((c 1).widen ha)).add hDrv)
    exact (((hS1.add hS2).add hS3).add hS4).add ((c 60).widen ha) |>.mono
      (Eventually.of_forall fun _ _ => by
        unfold stage4TotalStagesWorkCap
        dsimp only
        have hNil : (TreeIO.tape T.nil).length ≤ 4 := by decide
        omega)
  exact landingBill_total_fits_publicBudget_eventual room column privateRates z margin kClock
    zp zSmall mp mr genEq colEq privateSlack marginBase hclock _ hTotal

end Wave3GConcreteGoldenMasterCloseFinalMid1Cm
