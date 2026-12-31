/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonCm
public import PrivateMixedLedgersCm
import all RelaxedAnchorWitnessCm
import all PhysicalSignedPeelingCm
import all MainFloorReturnedParityCm
import all MainTerminalSurveyFormatCm
import all ExpandedSignedParityCm
import all OrderedPhysicalPeelCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all ExpandedPublicFrameCm
import all NarrowOddHistoryCallbackCm

@[expose] public section

/-! Helper lemmas constructing `hProposalTape`, `hPeelBands`, `hPostPeelFlags`,
`erasureMaxCap`/`inputMaxCap`, `FibreBillWitness`, and `ConcreteFibreReplayDataFixedSplit`
for `Wave3GConcreteGoldenMasterCloseFinalNeonTopCm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm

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
   rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe groupOutcomes)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData stage1_clearD_and_archives_eventual)
open Wave3GConcreteGoldenStage1LiteralCm
  (literalMainBase literalMainData literalMainKey literalOutcomeTree st1_literal_rows_and_key)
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
  (concreteWideRawOf canonicalDecodeRec canonicalTrimmedMainOf concreteNarrowMultiCert_of_twoPass)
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
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm

open RetimedMainCallbackCm (Plan routes)
open MainHybridParityCm (Geometry)
open RetimedMainFloorOrdinaryCm (completed completed_eq restored reader_eq)
open MainHybridReaderCm (descend branch withChild)
open BitTape.Trial.Auxiliary (task)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open MainInternalChildLoop (orderedEntry)
open CorrectedPrivateSurveyCm (Public)

open PrivateMixedLedgersCm (work)
open private bounded_row from RelaxedAnchorWitnessCm
open private config from PhysicalSignedPeelingCm
open private noChildren from MainFloorReturnedParityCm
open private frameFast from MainTerminalSurveyFormatCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 1. `hProposalTape` from `SetupOpened` + `SetupProposalsMatched` -/

theorem vector_run_len_and_bounds {σ j d : ℕ} {w t : List Bool} {xs : List (Option ℤ)}
    (h : RoughDyadicCoefficientCursor.run σ j d w = some (xs, t)) :
    xs.length = d ∧ ∀ z ∈ xs, (z.getD 0).natAbs.size ≤ (FiniteGaussianCost.radius σ j).size := by
  induction d generalizing w xs with
  | zero =>
    simp only [RoughDyadicCoefficientCursor.run, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun z hz => by cases hz⟩
  | succ d ih =>
    rw [RoughDyadicCoefficientCursor.run] at h
    cases hsc : RoughDyadicCoefficientCursor.scalarCursor σ j (j ^ 24) w with
    | none => simp [hsc] at h
    | some pair =>
      rcases pair with ⟨z0, tail⟩
      rw [hsc] at h
      dsimp only [Option.bind] at h
      cases htl : RoughDyadicCoefficientCursor.run σ j d tail with
      | none => simp [htl] at h
      | some pair2 =>
        rcases pair2 with ⟨zs, last⟩
        rw [htl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlen, hzs⟩ := ih htl
        have hlegal : (z0.getD 0).natAbs ≤ FiniteGaussianCost.radius σ j :=
          (BitYGaussian.scalar_out hsc).2
        have hsz : (z0.getD 0).natAbs.size ≤ (FiniteGaussianCost.radius σ j).size :=
          Nat.size_le_size hlegal
        refine ⟨by simp [hlen], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hsz
        · exact hzs z hz'

theorem vectorReader_len_and_bounds {σ j d : ℕ} {w t : List Bool} {xs : List (Option ℤ)}
    (h : (RoughDyadicCoefficientCursor.vectorReader σ j d).read w = some (xs, t)) :
    xs.length = d ∧ ∀ z ∈ xs, (z.getD 0).natAbs.size ≤ (FiniteGaussianCost.radius σ j).size := by
  rw [RoughDyadicCoefficientCursor.read_eq] at h
  exact vector_run_len_and_bounds h

theorem rowTree_width_le {N n Q r tB : ℕ} {xs : List (Option ℤ)} {F : FieldIncidences.Form (n + 2)}
    (hQ : Q ≤ N) (hr : r ≤ N)
    (hxsLen : xs.length ≤ n + 2)
    (hxsEl : ∀ z ∈ xs, (z.getD 0).natAbs.size ≤ tB)
    (hF : ∀ i, (F i).natAbs.size ≤ N.size) :
    width (WideLiteralSetupArchiveCm.rowTree Q r xs F) ≤
      12 * N.size + (n + 3) * (4 * tB + 4 * N.size + 16) + 40 + width BitYSetup.Field.fetch := by
  have hTree : width (BitYSetup.Field.Guard.tree xs) ≤ xs.length * (4 * tB + 8) + 1 := by
    clear hQ hr hxsLen hF
    induction xs with
    | nil => simp [BitYSetup.Field.Guard.tree, BitYProbeCount.packList]
    | cons z zs ih =>
      have hz : (z.getD 0).natAbs.size ≤ tB := hxsEl z List.mem_cons_self
      have ih' := ih (fun w hw => hxsEl w (List.mem_cons_of_mem z hw))
      have hmaybe : width (BitYProbeCount.maybe integer z) ≤ 4 * tB + 7 := by
        cases z with
        | none => simp [BitYProbeCount.maybe]
        | some a =>
          have wi := BitTape.Private.Class.width_int a
          change a.natAbs.size ≤ tB at hz
          simp only [BitYProbeCount.maybe, TreeIO.pair_width, TreeIO.nil_width]
          omega
      change width (.pair (BitYProbeCount.maybe integer z) (BitYSetup.Field.Guard.tree zs)) ≤
        (zs.length + 1) * (4 * tB + 8) + 1
      rw [TreeIO.pair_width, Nat.add_mul, one_mul]
      omega
  have hPack : ∀ (vs : List T) (B : ℕ), (∀ v ∈ vs, width v ≤ B) →
      width (BitYProbeCount.packList vs) ≤ vs.length * (B + 1) + 1 := by
    intro vs B hvs
    induction vs with
    | nil => simp [BitYProbeCount.packList]
    | cons v vs' ih =>
      have hv := hvs v List.mem_cons_self
      have ih' := ih (fun u hu => hvs u (List.mem_cons_of_mem v hu))
      change width (.pair v (BitYProbeCount.packList vs')) ≤ (vs'.length + 1) * (B + 1) + 1
      rw [TreeIO.pair_width, Nat.add_mul, one_mul]
      omega
  have hFn : width (BitYSetup.Field.fn F) ≤
      width BitYSetup.Field.fetch + (n + 3) * (4 * N.size + 6) + 2 := by
    have hp := hPack (List.ofFn fun i => integer (F i)) (4 * N.size + 5) (by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (BitTape.Private.Class.width_int (F i)).trans (by have := hF i; omega))
    rw [List.length_ofFn] at hp
    change width (.pair BitYSetup.Field.fetch
      (BitYProbeCount.packList (List.ofFn fun i => integer (F i)))) ≤ _
    rw [TreeIO.pair_width]
    have hp' : width (BitYProbeCount.packList (List.ofFn fun i => integer (F i))) ≤
        (n + 3) * (4 * N.size + 6) + 1 := by
      have : (n + 2 + 1) * (4 * N.size + 5 + 1) = (n + 3) * (4 * N.size + 6) := by ring
      omega
    omega
  have hNumQ : width (num Q) ≤ 4 * N.size + 4 :=
    (BitTape.Genus.width_num Q).trans (by have := Nat.size_le_size hQ; omega)
  have hNumR : width (num r) ≤ 4 * N.size + 4 :=
    (BitTape.Genus.width_num r).trans (by have := Nat.size_le_size hr; omega)
  have hTag : width (T.tag 1) ≤ 6 := by decide
  unfold WideLiteralSetupArchiveCm.rowTree
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  have hMul : (n + 2) * (4 * tB + 8) + (n + 3) * (4 * N.size + 6) ≤
      (n + 3) * (4 * tB + 4 * N.size + 16) := by
    nlinarith
  have hXsTree : width (BitYSetup.Field.Guard.tree xs) ≤ (n + 2) * (4 * tB + 8) + 1 :=
    hTree.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (4 * tB + 8) hxsLen) 1)
  have hTree3 : (n + 2) * (4 * tB + 8) ≤ (n + 3) * (4 * tB + 8) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem pool_mem_reached_pub {α : Type} {slot : Reader α} {m : ℕ}
    {bits tail : List Bool} {xs : List α}
    (hread : (FreshAuxPaidPoolCm.pool slot m).read bits = some (xs, tail)) :
    xs.length = m ∧ ∀ x ∈ xs, ∃ b1 b2, slot.read b1 = some (x, b2) := by
  induction m generalizing bits xs with
  | zero =>
    simp only [FreshAuxPaidPoolCm.pool, Reader.read, Option.some.injEq, Prod.mk.injEq] at hread
    rcases hread with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ h => by cases h⟩
  | succ m ih =>
    unfold FreshAuxPaidPoolCm.pool at hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
    obtain ⟨a, mid, ha, hrest⟩ := hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest
    obtain ⟨rest, last, hm, hdone⟩ := hrest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    rcases hdone with ⟨rfl, rfl⟩
    obtain ⟨hlen, hmem⟩ := ih hm
    refine ⟨by simp [hlen], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨bits, mid, ha⟩
    · exact hmem x hx'

theorem physical_run_row_unpack {N n Q r : ℕ} [NeZero N] {xs : List (Option ℤ)}
    {leaf : Accepted n}
    (hres : SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs = .row leaf) :
    leaf.Q = Q ∧ leaf.r = r ∧ leaf.coefficients = xs ∧
      leaf.field = MainParentChildIncidences.tapeForm Q r (BitYSetup.Field.baseForm N n Q r) xs := by
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hres
  dsimp only at hres
  cases hrun : PhysicalFieldSetup.run (N := N) Q r (BitYSetup.Field.baseForm N n Q r) xs with
  | failed => simp [hrun] at hres
  | factor _ _ => simp [hrun] at hres
  | row F =>
    rw [hrun] at hres
    have hinj := Outcome.row.inj hres
    subst hinj
    exact ⟨rfl, rfl, rfl, (PhysicalFieldSetup.returned _ _ _ _ _ hrun).coefficients⟩

theorem mem_groupedAcceptedFields_src {N n : ℕ} [NeZero N]
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    {leaf : Accepted n}
    (hleaf : leaf ∈ Wave3GConcreteOpeningWiringCm.groupedAcceptedFields N n gs) :
    ∃ Q r ws xs, some ((Q, r), ws) ∈ gs ∧ xs ∈ ws ∧
      SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs = .row leaf := by
  unfold Wave3GConcreteOpeningWiringCm.groupedAcceptedFields AcceptedFieldArchiveCm.accepted at hleaf
  obtain ⟨o, hoMem, hoEq⟩ := List.mem_filterMap.mp hleaf
  rw [List.mem_reverse] at hoMem
  obtain ⟨g, hgMem, hoG⟩ := List.mem_flatMap.mp hoMem
  cases g with
  | none =>
    simp [groupOutcomes] at hoG
  | some pair =>
    rcases pair with ⟨⟨Q, r⟩, ws⟩
    simp only [groupOutcomes, List.mem_map] at hoG
    obtain ⟨xs, hxsMem, rfl⟩ := hoG
    cases hres : SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs with
    | failed => simp [hres] at hoEq
    | factor _ _ => simp [hres] at hoEq
    | row acc =>
      simp only [hres, Option.some.injEq] at hoEq
      subst hoEq
      exact ⟨Q, r, ws, xs, hgMem, hxsMem, hres⟩

theorem grouped_pool_xs_bounds {N : ℕ} [NeZero N] {column : Parameters}
    {afterMainProbe afterGrp : List Bool}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hPool : (rGroupedPool column N).read afterMainProbe = some (gs, afterGrp))
    (hMGrpLe : MGrp N ≤ N) :
    ∀ g ∈ gs, ∀ Q r ws, g = some ((Q, r), ws) →
      Q ≤ N ∧ r ≤ N ∧ ∀ xs ∈ ws, xs.length = nGrp N + 2 ∧
        ∀ z ∈ xs, (z.getD 0).natAbs.size ≤ (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size := by
  unfold rGroupedPool at hPool
  obtain ⟨_, hgsMem⟩ := pool_mem_reached_pub hPool
  rintro g hg Q r ws rfl
  obtain ⟨b1, b2, hgRead⟩ := hgsMem _ hg
  obtain ⟨mid, haddr, hwsRead⟩ := GroupedAuxReachedLawCm.raw_row hgRead
  have hQ : Q ≤ N ∧ r ≤ N :=
    WideSetupArchiveWidthRateCm.accepted_addresses hMGrpLe haddr
  refine ⟨hQ.1, hQ.2, fun xs hxs => ?_⟩
  obtain ⟨_, hwsMem⟩ := pool_mem_reached_pub hwsRead
  obtain ⟨b3, b4, hxsRead⟩ := hwsMem xs hxs
  exact vectorReader_len_and_bounds hxsRead

theorem literalOutcomeTree_factor_width_le {N d : ℕ} (hd : d ≤ N) :
    width (BitYSetup.Field.Guard.factor d) ≤ 4 * N.size + 20 := by
  have hdSz : width (num d) ≤ 4 * N.size + 4 :=
    (BitTape.Genus.width_num d).trans (by have := Nat.size_le_size hd; omega)
  have htag : width (T.tag 2) ≤ 8 := by decide
  unfold BitYSetup.Field.Guard.factor
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  omega

theorem proposal_low_mass_le {N n nMax : ℕ} (P : Proposal N n)
    (hnMax : n ≤ nMax) (hnN : n + 2 ≤ N.size) (hN : 1 ≤ N)
    (hForm : ∀ i : Fin (n + 2 + 1), (P.form i).natAbs ≤ N) :
    2 ≤ (LiteralPhysicalFieldData.low P).length ∧
    (LiteralPhysicalFieldData.low P).length ≤ nMax + 2 ∧
    (BitArchiveProductCost.mass (LiteralPhysicalFieldData.low P)).size ≤ (nMax + 3) * N.size + 20 ∧
    P.A.natAbs.size ≤ N.size := by
  have hLenEq : (LiteralPhysicalFieldData.low P).length = n + 2 := by
    simp [LiteralPhysicalFieldData.low]
  have h2 : 2 ≤ (LiteralPhysicalFieldData.low P).length := hLenEq ▸ by omega
  have hLe : (LiteralPhysicalFieldData.low P).length ≤ nMax + 2 := hLenEq ▸ by omega
  have hA : P.A.natAbs ≤ N := hForm (Fin.last (n + 2))
  have hASz : P.A.natAbs.size ≤ N.size := Nat.size_le_size hA
  have hMassLe : BitArchiveProductCost.mass (LiteralPhysicalFieldData.low P) ≤
      (n + 2) * N * N ^ (n + 1) := by
    have go : ∀ (k : ℕ) (f : Fin k → ℤ),
        (∀ i, (f i).natAbs ≤ N * N ^ (n + 1)) →
        BitArchiveProductCost.mass (List.ofFn f) ≤ k * (N * N ^ (n + 1)) := by
      intro k f hf
      induction k with
      | zero => simp [BitArchiveProductCost.mass]
      | succ k ih =>
        rw [List.ofFn_succ]
        change (f 0).natAbs + BitArchiveProductCost.mass (List.ofFn fun j => f j.succ) ≤ _
        have h0 := hf 0
        have ih' := ih (fun j => f j.succ) (fun j => hf j.succ)
        rw [Nat.succ_mul]
        omega
    have hf : ∀ i : Fin (n + 2),
        (P.form i.castSucc * P.A ^ (n + 1 - i.val)).natAbs ≤ N * N ^ (n + 1) := by
      intro i
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have h1 := hForm i.castSucc
      have h2' : P.A.natAbs ^ (n + 1 - i.val) ≤ N ^ (n + 1) := by
        calc P.A.natAbs ^ (n + 1 - i.val)
            ≤ N ^ (n + 1 - i.val) := Nat.pow_le_pow_left hA _
          _ ≤ N ^ (n + 1) := Nat.pow_le_pow_right hN (Nat.sub_le _ _)
      exact Nat.mul_le_mul h1 h2'
    calc BitArchiveProductCost.mass (LiteralPhysicalFieldData.low P)
        = BitArchiveProductCost.mass (List.ofFn fun i : Fin (n + 2) =>
            P.form i.castSucc * P.A ^ (n + 1 - i.val)) := rfl
      _ ≤ (n + 2) * (N * N ^ (n + 1)) := go (n + 2) _ hf
      _ = (n + 2) * N * N ^ (n + 1) := by ring
  have hMassSz : (BitArchiveProductCost.mass (LiteralPhysicalFieldData.low P)).size ≤
      (nMax + 3) * N.size + 20 := by
    have h1 := Nat.size_le_size hMassLe
    have h2' := BitYArithmetic.size_mul ((n + 2) * N) (N ^ (n + 1))
    have h3 := BitYArithmetic.size_mul (n + 2) N
    have h4 := BitYArithmetic.size_pow N (n + 1)
    have hns : (n + 2).size ≤ n + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hnLe : (n + 1) * N.size ≤ (nMax + 1) * N.size := Nat.mul_le_mul_right _ (by omega)
    have hExpand : (nMax + 1) * N.size + 2 * N.size = (nMax + 3) * N.size := by ring
    omega
  exact ⟨h2, hLe, hMassSz, hASz⟩

private theorem residue_width_le (p : ℕ) (hp : 0 < p) (r : ZMod p) :
    width (BitXCode.residue p r) ≤ 4 * p.size + 5 := by
  cases p with
  | zero => exact absurd hp (Nat.lt_irrefl 0)
  | succ p' =>
    have hRle : r.val ≤ p' + 1 := (ZMod.val_lt r).le
    have hSz : r.val.size ≤ (p' + 1).size := Nat.size_le_size hRle
    change width (num r.val) ≤ 4 * (p' + 1).size + 5
    have hW := BitTape.Genus.width_num r.val
    omega

private theorem cache_cons_foldr_width_le (B : ℕ) (xs : List T) (hxs : ∀ t ∈ xs, width t ≤ B) :
    width (xs.foldr BitTape.Probe.Cache.cons T.nil) ≤
      xs.length * (width BitTape.Probe.Cache.dispatch + B + 6) + 1 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hxs hd List.mem_cons_self
    have htl := ih (fun t ht => hxs t (List.mem_cons_of_mem hd ht))
    change width (BitTape.Probe.Cache.dispatch.pair (hd.pair (tl.foldr BitTape.Probe.Cache.cons T.nil))) ≤ _
    rw [TreeIO.pair_width, TreeIO.pair_width]
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

theorem vec_cache_width_le {N n : ℕ} {P : Proposal N n} {w : ℕ}
    (ys : Fin (NativeProbeIdealField.count P) → NativeProbeIdealField.Population P w)
    (hCnt : NativeProbeIdealField.count P ≤ N.size ^ 8)
    (hPSz : ∀ j, (ys j).val.p.size ≤ (20 * N.size ^ 6) ^ 8 + 1) :
    width (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (ys j)) ≤
      N.size ^ 8 * (width BitTape.Probe.Cache.dispatch + (8 * ((20 * N.size ^ 6) ^ 8 + 1) + 30) + 6) + 1 := by
  let B := 8 * ((20 * N.size ^ 6) ^ 8 + 1) + 30
  have hItem : ∀ j, width (BitTape.Probe.Cache.item (ys j)) ≤ B := by
    intro j
    have hp : (ys j).val.p.size ≤ (20 * N.size ^ 6) ^ 8 + 1 := hPSz j
    have hPnum : width (num (ys j).val.p) ≤ 4 * ((20 * N.size ^ 6) ^ 8 + 1) + 1 :=
      (BitTape.Genus.width_num _).trans (by omega)
    have hResW : width (BitXCode.residue (ys j).val.p (ys j).val.r) ≤
        4 * ((20 * N.size ^ 6) ^ 8 + 1) + 5 :=
      (residue_width_le _ (ys j).val.prime.pos _).trans (by omega)
    unfold BitTape.Probe.Cache.item
    simp only [TreeIO.pair_width, TreeIO.nil_width, B]
    omega
  have hAll := cache_cons_foldr_width_le B (List.ofFn fun j => BitTape.Probe.Cache.item (ys j)) (by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact hItem j)
  rw [List.length_ofFn] at hAll
  exact hAll.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCnt) 1)

theorem encoded_slot0_width_le {N n : ℕ}
    (P : FieldSlot 0 → Proposal N n) (b : LateUniformProbeFamily.Tuple P)
    (hCnt : NativeProbeIdealField.count (P none) ≤ N.size ^ 8)
    (hPSz : ∀ j, (b none j).val.p.size ≤ (20 * N.size ^ 6) ^ 8 + 1) :
    width (Wave3GCompactProbeMount.encoded P (some b)) ≤ encBookSlotW N := by
  have hVecNone := vec_cache_width_le (b none) hCnt hPSz
  have hVecSome : width (BitTape.Probe.Cache.vec fun i : Fin 0 =>
      BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (b (some i) j)) = 1 := by
    simp [BitTape.Probe.Cache.vec, List.ofFn_zero]
  unfold Wave3GCompactProbeMount.encoded Wave3GCompactProbeBook.packed BitTape.Probe.Cache.bank
  simp only [TreeIO.pair_width, TreeIO.nil_width, hVecSome]
  unfold encBookSlotW
  omega

theorem encoded_grp_width_le {N n m : ℕ}
    (P : FieldSlot m → Proposal N n) (b : LateUniformProbeFamily.Tuple P)
    (hCnt : ∀ i, NativeProbeIdealField.count (P i) ≤ N.size ^ 8)
    (hPSz : ∀ i j, (b i j).val.p.size ≤ (20 * N.size ^ 6) ^ 8 + 1) :
    width (Wave3GCompactProbeMount.encoded P (some b)) ≤ (m + 1) * encBookSlotW N := by
  let slotW := N.size ^ 8 * (width BitTape.Probe.Cache.dispatch + (8 * ((20 * N.size ^ 6) ^ 8 + 1) + 30) + 6) + 1
  have hSlot : ∀ i, width (BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (b i j)) ≤ slotW :=
    fun i => vec_cache_width_le (b i) (hCnt i) (hPSz i)
  have hSome := cache_cons_foldr_width_le slotW (List.ofFn fun i : Fin m =>
      BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (b (some i) j)) (by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hSlot (some i))
  rw [List.length_ofFn] at hSome
  have hNone := hSlot none
  change width (BitTape.Probe.Cache.vec fun i : Fin m =>
      BitTape.Probe.Cache.vec fun j => BitTape.Probe.Cache.item (b (some i) j)) ≤
    m * (width BitTape.Probe.Cache.dispatch + slotW + 6) + 1 at hSome
  have h1 : width (Wave3GCompactProbeMount.encoded P (some b)) ≤
      width BitTape.Probe.Cache.choose + slotW +
        m * (width BitTape.Probe.Cache.dispatch + slotW + 6) + 20 := by
    unfold Wave3GCompactProbeMount.encoded Wave3GCompactProbeBook.packed BitTape.Probe.Cache.bank
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    omega
  have h2 : width BitTape.Probe.Cache.choose + slotW +
        m * (width BitTape.Probe.Cache.dispatch + slotW + 6) + 20 ≤
      (m + 1) * encBookSlotW N := by
    unfold encBookSlotW
    dsimp only [slotW]
    nlinarith
  exact h1.trans h2

theorem hProposalTape_of_opened
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {column : Parameters} {Bpriv ζpriv : ℚ} {k u v before fresh : ℕ}
    [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (_odd : Odd (u * v))
    (hSc : SetupScales rh grh column k (u * v))
    (hMMainLe : MMain (u * v) ≤ u * v)
    (hMWideLe : MWide (B column) (u * v) ≤ u * v)
    (hMGrpLe : MGrp (u * v) ≤ u * v)
    (_hnMain1 : 1 ≤ nMain (u * v))
    (_hnWide1 : 1 ≤ nWide (B column) (u * v))
    (_hnGrp1 : 1 ≤ nGrp (u * v))
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    {rowsMain rowsWide rowsGrp : List T}
    (hRowsMain : rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q
      setupOut.main.leafMain.r setupOut.main.leafMain.coefficients setupOut.main.leafMain.field])
    (hRowsWide : rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q
      setupOut.wide.leafWide.r setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field])
    (hRowsGrp : rowsGrp = ((setupOut.groupedPool.gs.flatMap
      (groupOutcomes (u * v) (nGrp (u * v)))).reverse).map literalOutcomeTree) :
    let nMax := max (nMain (u * v)) (max (nWide (B column) (u * v)) (nGrp (u * v)))
    let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v).size).size
      (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (u * v)) (u * v).size).size + 10
    let formBits := (2 * (u * v).size + 2 * (nMax + 2) + (u * v).size + 2) ^
      Classical.choose BitYDigit.widths.width + 2 * (u * v).size + 4
    let rowWCap := 32 * (u * v).size + (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) + 200 +
      width BitYSetup.Field.fetch
    (setupOut.main.PMain none).tape.length ≤ nMax + 2 ∧
    (setupOut.wide.PWide none).tape.length ≤ nMax + 2 ∧
    (∀ i, (setupOut.groupedProbe.PGrp i).tape.length ≤ nMax + 2) ∧
    (∀ z ∈ (setupOut.main.PMain none).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ z ∈ (setupOut.wide.PWide none).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ i, ∀ z ∈ (setupOut.groupedProbe.PGrp i).tape, (z.getD 0).natAbs.size ≤ tBits) ∧
    (∀ j, ((setupOut.main.PMain none).base j).natAbs.size ≤ formBits) ∧
    (∀ j, ((setupOut.wide.PWide none).base j).natAbs.size ≤ formBits) ∧
    (∀ i j, ((setupOut.groupedProbe.PGrp i).base j).natAbs.size ≤ formBits) ∧
    (∀ y ∈ rowsMain, width y ≤ rowWCap) ∧
    (∀ y ∈ rowsWide, width y ≤ rowWCap) ∧
    (∀ y ∈ rowsGrp, width y ≤ rowWCap) ∧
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
      (setupOut.groupedPool.aTailGrp.length + 1) * encBookSlotW (u * v) := by
  intro nMax tBits formBits rowWCap
  have hnM : nMain (u * v) ≤ nMax := le_max_left _ _
  have hnW : nWide (B column) (u * v) ≤ nMax := (le_max_left _ _).trans (le_max_right _ _)
  have hnG : nGrp (u * v) ≤ nMax := (le_max_right _ _).trans (le_max_right _ _)
  -- Main vectorReader bounds
  have hMainVec : setupOut.main.leafMain.coefficients.length = nMain (u * v) + 2 ∧
      ∀ z ∈ setupOut.main.leafMain.coefficients, (z.getD 0).natAbs.size ≤ tBits := by
    have hSlot := setupOut.main.hMainSlot
    unfold RetimedMainNoiseSlotCm.reader at hSlot
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hSlot
    obtain ⟨xsM, tailM, hVecM, hDoneM⟩ := hSlot
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDoneM
    have hUnp := physical_run_row_unpack hDoneM.1
    rw [hUnp.2.2.1]
    obtain ⟨hlen, hzs⟩ := vectorReader_len_and_bounds hVecM
    exact ⟨hlen, fun z hz => (hzs z hz).trans (by dsimp only [tBits]; omega)⟩
  -- Wide vectorReader bounds
  have hWideVec : setupOut.wide.leafWide.coefficients.length = nWide (B column) (u * v) + 2 ∧
      ∀ z ∈ setupOut.wide.leafWide.coefficients, (z.getD 0).natAbs.size ≤ tBits := by
    obtain ⟨hlen, hzs⟩ := vectorReader_len_and_bounds setupOut.wide.hWideVec
    rw [setupOut.wide.hleafWideCoeffs]
    exact ⟨hlen, fun z hz => (hzs z hz).trans (by
      unfold SharedRootDrawCm.noise; dsimp only [tBits]; omega)⟩
  -- GroupedPool bounds
  have hGrpPool := grouped_pool_xs_bounds setupOut.groupedPool.hGroupedPool hMGrpLe
  have hGrpVec : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      (setupOut.groupedProbe.PGrp i).tape.length = nGrp (u * v) + 2 ∧
      ∀ z ∈ (setupOut.groupedProbe.PGrp i).tape, (z.getD 0).natAbs.size ≤ tBits := by
    intro i
    let recAt := SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
    have hRecMem : recAt ∈ Wave3GConcreteOpeningWiringCm.groupedAcceptedFields (u * v) (nGrp (u * v))
        setupOut.groupedPool.gs := by
      rw [setupOut.groupedPool.hGroupedFields]
      cases i with
      | none => exact List.mem_cons_self
      | some j => exact List.mem_cons_of_mem _ (List.getElem_mem _)
    obtain ⟨Q, r, ws, xs, hgMem, hxsMem, hres⟩ := mem_groupedAcceptedFields_src hRecMem
    have hUnp := physical_run_row_unpack hres
    obtain ⟨_, _, hxsP⟩ := hGrpPool _ hgMem Q r ws rfl
    obtain ⟨hlen, hzs⟩ := hxsP xs hxsMem
    rw [(hMatch.grp i).1.tape, hUnp.2.2.1]
    exact ⟨hlen, fun z hz => (hzs z hz).trans (by dsimp only [tBits]; omega)⟩
  -- baseForm bound helper
  have hFormBound : ∀ (n Q r : ℕ), n ≤ nMax → Q ≤ u * v → r ≤ u * v →
      ∀ j : Fin (n + 2 + 1), (BitYSetup.Field.baseForm (u * v) n Q r j).natAbs.size ≤ formBits := by
    intro n Q r hn hQ hR j
    have hB := BitYSetup.Field.base_bound (u * v) n Q r j
    have hQsz : Q.size ≤ (u * v).size := Nat.size_le_size hQ
    have hRsz : r.size ≤ (u * v).size := Nat.size_le_size hR
    have hNsz : ((u * v : ℕ) : ℤ).natAbs.size = (u * v).size := rfl
    have hSpan : BitYDigit.span Q r (n + 2) ((u * v : ℕ) : ℤ) ≤
        2 * (u * v).size + 2 * (nMax + 2) + (u * v).size + 2 := by
      unfold BitYDigit.span
      rw [hNsz]
      omega
    have hBitsLe : BitYDigit.bits Q r (n + 2) ((u * v : ℕ) : ℤ) ≤
        (2 * (u * v).size + 2 * (nMax + 2) + (u * v).size + 2) ^
          Classical.choose BitYDigit.widths.width :=
      Nat.pow_le_pow_left hSpan _
    have hFB : BitYSetup.Field.formBits (u * v) n Q r ≤ formBits := by
      unfold BitYSetup.Field.formBits
      dsimp only [formBits]
      omega
    exact hB.trans hFB
  have hQMainLe : setupOut.main.QMain ≤ u * v :=
    ((Finset.mem_Ioc.mp (Finset.mem_filter.mp setupOut.main.hQMain).1).2).trans hMMainLe
  have hrMainLe : setupOut.main.rMain ≤ u * v :=
    le_trans (Finset.mem_Ioc.mp setupOut.main.hrMain).2 (by omega)
  have hQWideLe : setupOut.wide.QWide ≤ u * v :=
    ((Finset.mem_Ioc.mp (Finset.mem_filter.mp setupOut.wide.hQWide).1).2).trans hMWideLe
  have hrWideLe : setupOut.wide.rWide ≤ u * v :=
    le_trans (Finset.mem_Ioc.mp setupOut.wide.hrWide).2 (by omega)
  -- Row widths
  have hRowM : width (WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q
      setupOut.main.leafMain.r setupOut.main.leafMain.coefficients setupOut.main.leafMain.field) ≤ rowWCap := by
    have hF : ∀ i, (setupOut.main.leafMain.field i).natAbs.size ≤ (u * v).size := fun i =>
      Nat.size_le_size (setupOut.main.hPMainForm none ▸ setupOut.main.hPMainCoeff none i)
    have hR := rowTree_width_le (setupOut.main.hleafMainQ ▸ hQMainLe) (setupOut.main.hleafMainR ▸ hrMainLe)
      hMainVec.1.le hMainVec.2 hF
    refine hR.trans ?_
    dsimp only [rowWCap]
    have hMul : (nMain (u * v) + 3) * (4 * tBits + 4 * (u * v).size + 16) ≤
        (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hRowW : width (WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q
      setupOut.wide.leafWide.r setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field) ≤ rowWCap := by
    have hF : ∀ i, (setupOut.wide.leafWide.field i).natAbs.size ≤ (u * v).size := fun i =>
      Nat.size_le_size (setupOut.wide.hPWideForm none ▸ setupOut.wide.hPWideCoeff none i)
    have hR := rowTree_width_le (setupOut.wide.hleafWideQ ▸ hQWideLe) (setupOut.wide.hleafWideR ▸ hrWideLe)
      hWideVec.1.le hWideVec.2 hF
    refine hR.trans ?_
    dsimp only [rowWCap]
    have hMul : (nWide (B column) (u * v) + 3) * (4 * tBits + 4 * (u * v).size + 16) ≤
        (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hRowG : ∀ y ∈ rowsGrp, width y ≤ rowWCap := by
    intro y hy
    rw [hRowsGrp] at hy
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp hy
    rw [List.mem_reverse] at hoMem
    obtain ⟨g, hgMem, hoG⟩ := List.mem_flatMap.mp hoMem
    cases g with
    | none =>
      simp [groupOutcomes] at hoG
    | some pair =>
      rcases pair with ⟨⟨Q, r⟩, ws⟩
      simp only [groupOutcomes, List.mem_map] at hoG
      obtain ⟨xs, hxsMem, rfl⟩ := hoG
      obtain ⟨hQL, hrL, hxsP⟩ := hGrpPool _ hgMem Q r ws rfl
      obtain ⟨hxsLen, hxsEl⟩ := hxsP xs hxsMem
      cases hres : SharedRootDrawCm.result (N := u * v) (BitYSetup.Field.baseForm (u * v) (nGrp (u * v))) Q r xs with
      | failed =>
        have hf0 : width (literalOutcomeTree (.failed : Outcome (u * v) (Accepted (nGrp (u * v))))) ≤ 20 := by
          change width (T.pair (T.tag 0) T.nil) ≤ 20
          have : width (T.tag 0) ≤ 6 := by decide
          simp only [TreeIO.pair_width, TreeIO.nil_width]
          omega
        dsimp only [rowWCap]; omega
      | factor d hd =>
        have hf := literalOutcomeTree_factor_width_le hd.2.1.le
        change width (BitYSetup.Field.Guard.factor d) ≤ rowWCap
        dsimp only [rowWCap]; omega
      | row acc =>
        have hAccMem : acc ∈ Wave3GConcreteOpeningWiringCm.groupedAcceptedFields (u * v) (nGrp (u * v))
            setupOut.groupedPool.gs := by
          unfold Wave3GConcreteOpeningWiringCm.groupedAcceptedFields AcceptedFieldArchiveCm.accepted
          refine List.mem_filterMap.mpr ⟨.row acc, List.mem_reverse.mpr ?_, rfl⟩
          exact List.mem_flatMap.mpr ⟨some ((Q, r), ws), hgMem,
            by simp only [groupOutcomes, List.mem_map]; exact ⟨xs, hxsMem, hres⟩⟩
        rw [setupOut.groupedPool.hGroupedFields] at hAccMem
        obtain ⟨i, hiEq⟩ : ∃ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
            SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i = acc := by
          rcases List.mem_cons.mp hAccMem with rfl | htl
          · exact ⟨none, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htl
            exact ⟨some ⟨j, hj⟩, rfl⟩
        have hFormEq : acc.field = (setupOut.groupedProbe.PGrp i).form := by
          rw [← hiEq]
          exact setupOut.groupedProbe.hPGrpForm i
        have hF : ∀ t, (acc.field t).natAbs.size ≤ (u * v).size := fun t =>
          Nat.size_le_size (hFormEq ▸ setupOut.groupedProbe.hPGrpCoeff i t)
        have hUnp := physical_run_row_unpack hres
        have hR := rowTree_width_le (tB := tBits) (hUnp.1 ▸ hQL) (hUnp.2.1 ▸ hrL)
          (hUnp.2.2.1 ▸ hxsLen.le)
          (fun z hz => (hxsEl z (hUnp.2.2.1 ▸ hz)).trans (by dsimp only [tBits]; omega)) hF
        refine hR.trans ?_
        dsimp only [rowWCap]
        have hMul : (nGrp (u * v) + 3) * (4 * tBits + 4 * (u * v).size + 16) ≤
            (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
  -- Probe bounds on PMain, PWide, PGrp
  have hMainPB := proposal_probe_bounds (setupOut.main.PMain none) hSc.h64 hSc.hdeg2Main
    (fun t => setupOut.main.hPMainCoeff none t)
  have hWidePB := proposal_probe_bounds (setupOut.wide.PWide none) hSc.h64 hSc.hdeg2Wide
    (fun t => setupOut.wide.hPWideCoeff none t)
  have hGrpPB : ∀ i,
      NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ (u * v).size ^ 8 ∧
      NativeProbeParameters.precision (setupOut.groupedProbe.PGrp i) (LateUniformProbeFamily.width (u * v)) ≤
        20 * (u * v).size ^ 6 ∧
      ∀ q : NativeProbeIdealField.Population (setupOut.groupedProbe.PGrp i) (LateUniformProbeFamily.width (u * v)),
        q.val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1 :=
    fun i => proposal_probe_bounds (setupOut.groupedProbe.PGrp i) hSc.h64 hSc.hdeg2Grp
      (fun t => setupOut.groupedProbe.hPGrpCoeff i t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMatch.main.tape, hMainVec.1]; omega
  · rw [hMatch.wide.tape, hWideVec.1]; omega
  · intro i; rw [(hGrpVec i).1]; omega
  · rw [hMatch.main.tape]; exact hMainVec.2
  · rw [hMatch.wide.tape]; exact hWideVec.2
  · intro i; exact (hGrpVec i).2
  · intro j; rw [setupOut.main.hPMainBase none]; exact hFormBound _ _ _ hnM hQMainLe hrMainLe j
  · intro j; rw [setupOut.wide.hPWideBase none]; exact hFormBound _ _ _ hnW hQWideLe hrWideLe j
  · intro i j
    rw [(hMatch.grp i).2]
    have hQi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (setupOut.groupedProbe.hQGrp i)).1).2.trans hMGrpLe
    have hri := le_trans (Finset.mem_Ioc.mp (setupOut.groupedProbe.hrGrp i)).2 (by omega : 3 * MGrp (u * v) / 4 ≤ u * v)
    exact hFormBound _ _ _ hnG hQi hri j
  · intro y hy; rw [hRowsMain] at hy; simp only [List.mem_singleton] at hy; rwa [hy]
  · intro y hy; rw [hRowsWide] at hy; simp only [List.mem_singleton] at hy; rwa [hy]
  · exact hRowG
  · intro j
    have hN1 : 1 ≤ u * v := hSc.hpos
    have hM2 : nMain (u * v) + 2 ≤ (u * v).size := by have := hSc.hdeg2Main; omega
    have hW2 : nWide (B column) (u * v) + 2 ≤ (u * v).size := by have := hSc.hdeg2Wide; omega
    have hG2 : nGrp (u * v) + 2 ≤ (u * v).size := by have := hSc.hdeg2Grp; omega
    rcases j with _ | ⟨val, hval⟩
    · exact proposal_low_mass_le (setupOut.main.PMain none) hnM hM2 hN1 (setupOut.main.hPMainCoeff none)
    · rcases val with _ | _ | i
      · exact proposal_low_mass_le (setupOut.wide.PWide none) hnW hW2 hN1 (setupOut.wide.hPWideCoeff none)
      · exact proposal_low_mass_le (setupOut.groupedProbe.PGrp none) hnG hG2 hN1 (setupOut.groupedProbe.hPGrpCoeff none)
      · exact proposal_low_mass_le (setupOut.groupedProbe.PGrp (some ⟨i, by omega⟩)) hnG hG2 hN1
          (setupOut.groupedProbe.hPGrpCoeff (some ⟨i, by omega⟩))
  · exact encoded_slot0_width_le setupOut.main.PMain setupOut.main.bookMain hMainPB.1
      (fun j => hMainPB.2.2 (setupOut.main.bookMain none j))
  · exact encoded_slot0_width_le setupOut.wide.PWide setupOut.wide.bookWide hWidePB.1
      (fun j => hWidePB.2.2 (setupOut.wide.bookWide none j))
  · exact encoded_grp_width_le setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
      (fun i => (hGrpPB i).1) (fun i j => (hGrpPB i).2.2 (setupOut.groupedProbe.bookGrp i j))

/-! ### Section 2. Foundational Injectivity, Length, Exponent, `hPeelBands`, and `hPostPeelFlags` -/

theorem bitTape_runs_length {I PC : Type} {r : BitTape.Rule I Cell PC}
    {q1 q2 : PC} {m1 m2 : Store I Cell} {n : ℕ}
    (h : BitTape.Runs r q1 m1 q2 m2 n) (i : I) :
    (m2 i).length ≤ (m1 i).length + n := by
  induction h with
  | refl => exact Nat.le_add_right _ _
  | @single q1 m1 q3 m3 hStep =>
    have hEq := congrFun (congrArg Prod.snd hStep) i
    dsimp only [BitTape.step, BitTape.update] at hEq
    rw [← hEq]
    cases (r q1 (BitTape.peek m1)).2 i with
    | stay => exact Nat.le_add_right _ _
    | pop => simp only [BitTape.Cmd.act, List.length_tail]; omega
    | push c => simp only [BitTape.Cmd.act, List.length_cons]; exact le_rfl
  | trans _ _ ih1 ih2 => omega
  | mono _ _ ih => omega

theorem bitTape_exec_length {I : Type} {P : BitTape.Block I} {m s : Store I Cell} {n : ℕ}
    (h : P.Exec m s n) (i : I) :
    (s i).length ≤ (m i).length + n := by
  have hi := bitTape_runs_length h (.inl i)
  simpa only [BitTape.Block.fill] using hi

private theorem t_bits_inj : ∀ a b : List Bool, T.bits a = T.bits b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [T.bits] at h
  | _ :: _, [], h => by simp [T.bits] at h
  | a :: as, b :: bs, h => by
    change T.pair (T.bit a) (T.bits as) = T.pair (T.bit b) (T.bits bs) at h
    have hP := T.pair.inj h
    have hBit : a = b := by cases a <;> cases b <;> cases hP.1 <;> rfl
    rw [hBit, t_bits_inj as bs hP.2]

theorem bitXCode_num_inj {a b : ℕ} (h : num a = num b) : a = b := by
  have h1 : BitXHeap.encode a.size a = BitXHeap.encode b.size b :=
    t_bits_inj _ _ h
  have hVal := congrArg BitXHeap.value h1
  rwa [BitXHeap.value_encode (Nat.lt_size_self a),
    BitXHeap.value_encode (Nat.lt_size_self b)] at hVal

private theorem width_t_bits_ge (xs : List Bool) : xs.length ≤ width (T.bits xs) := by
  induction xs with
  | nil => simp [T.bits]
  | cons a tl ih =>
    change tl.length + 1 ≤ width (T.pair (T.bit a) (T.bits tl))
    rw [TreeIO.pair_width]
    omega

private theorem width_num_ge_size (n : ℕ) : n.size ≤ width (num n) := by
  have h := width_t_bits_ge (BitXHeap.encode n.size n)
  simpa only [num, BitXHeap.encode_length] using h

theorem bank_eq_slots_eq
    {m₁ m₂ : ℕ} {f₁ : FieldSlot m₁ → T} {f₂ : FieldSlot m₂ → T}
    (h : BitTape.Probe.Cache.bank f₁ = BitTape.Probe.Cache.bank f₂) :
    m₁ = m₂ := by
  unfold BitTape.Probe.Cache.bank at h
  have hInner := (T.pair.inj h).2
  have hSomeEq := (T.pair.inj hInner).2
  have go : ∀ (xs ys : List T),
      xs.foldr BitTape.Probe.Cache.cons T.nil = ys.foldr BitTape.Probe.Cache.cons T.nil →
      xs.length = ys.length := by
    intro xs
    induction xs with
    | nil =>
      intro ys hxy
      cases ys with
      | nil => rfl
      | cons _ _ =>
        unfold BitTape.Probe.Cache.cons at hxy
        simp [List.foldr_cons, List.foldr_nil] at hxy
    | cons _ _ ih =>
      intro ys hxy
      cases ys with
      | nil =>
        unfold BitTape.Probe.Cache.cons at hxy
        simp [List.foldr_cons, List.foldr_nil] at hxy
      | cons _ _ =>
        simp only [List.foldr_cons] at hxy
        unfold BitTape.Probe.Cache.cons at hxy
        have hTail := (T.pair.inj (T.pair.inj hxy).2).2
        simp only [List.length_cons, ih _ hTail]
  have hLen := go _ _ hSomeEq
  simpa only [List.length_ofFn] using hLen

private theorem cache_cons_inj {x1 x2 t1 t2 : T}
    (h : BitTape.Probe.Cache.cons x1 t1 = BitTape.Probe.Cache.cons x2 t2) :
    x1 = x2 ∧ t1 = t2 := by
  unfold BitTape.Probe.Cache.cons at h
  have h1 := (T.pair.inj h).2
  exact T.pair.inj h1

private theorem list_foldr_cache_cons_inj : ∀ (xs ys : List T),
    xs.foldr BitTape.Probe.Cache.cons T.nil = ys.foldr BitTape.Probe.Cache.cons T.nil →
    xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by
    unfold BitTape.Probe.Cache.cons at h
    simp [List.foldr_cons, List.foldr_nil] at h
  | x :: _, [], h => by
    unfold BitTape.Probe.Cache.cons at h
    simp [List.foldr_cons, List.foldr_nil] at h
  | x :: xs, y :: ys, h => by
    simp only [List.foldr_cons] at h
    obtain ⟨hxy, hrest⟩ := cache_cons_inj h
    rw [hxy, list_foldr_cache_cons_inj xs ys hrest]

theorem packed_probeBook_slot_primes_eq
    {N₁ N₂ m₁ m₂ : ℕ}
    {n₁ : FieldSlot m₁ → ℕ} {P₁ : (i : FieldSlot m₁) → Proposal N₁ (n₁ i)}
    (b₁ : LateUniformProbeFamily.Tuple P₁)
    {n₂ : FieldSlot m₂ → ℕ} {P₂ : (i : FieldSlot m₂) → Proposal N₂ (n₂ i)}
    (b₂ : LateUniformProbeFamily.Tuple P₂)
    (hEq : Wave3GCompactProbeBook.packed P₁ b₁ = Wave3GCompactProbeBook.packed P₂ b₂) :
    m₁ = m₂ ∧
    ∀ (i₁ : FieldSlot m₁) (i₂ : FieldSlot m₂),
      slotID i₁ = slotID i₂ →
      List.ofFn (fun j => (b₁ i₁ j).val.p) = List.ofFn (fun j => (b₂ i₂ j).val.p) := by
  unfold Wave3GCompactProbeBook.packed BitTape.Probe.Cache.bank BitTape.Probe.Cache.vec at hEq
  have hInner := (T.pair.inj hEq).2
  have hNoneEq :
      (List.ofFn fun j => BitTape.Probe.Cache.item (b₁ none j)).foldr BitTape.Probe.Cache.cons T.nil =
      (List.ofFn fun j => BitTape.Probe.Cache.item (b₂ none j)).foldr BitTape.Probe.Cache.cons T.nil :=
    (T.pair.inj hInner).1
  have hSomeEq :
      (List.ofFn fun i : Fin m₁ =>
        (List.ofFn fun j => BitTape.Probe.Cache.item (b₁ (some i) j)).foldr BitTape.Probe.Cache.cons T.nil).foldr
          BitTape.Probe.Cache.cons T.nil =
      (List.ofFn fun i : Fin m₂ =>
        (List.ofFn fun j => BitTape.Probe.Cache.item (b₂ (some i) j)).foldr BitTape.Probe.Cache.cons T.nil).foldr
          BitTape.Probe.Cache.cons T.nil :=
    (T.pair.inj hInner).2
  have hSomeList := list_foldr_cache_cons_inj _ _ hSomeEq
  have hmEq : m₁ = m₂ := by
    have := congrArg List.length hSomeList
    simpa only [List.length_ofFn] using this
  subst hmEq
  refine ⟨rfl, fun i₁ i₂ hSlot => ?_⟩
  have hiEq : i₁ = i₂ := by
    rcases i₁ with _ | ⟨v₁, hv₁⟩ <;> rcases i₂ with _ | ⟨v₂, hv₂⟩
    · rfl
    · simp [slotID] at hSlot
    · simp [slotID] at hSlot
    · simp only [slotID, Nat.add_right_cancel_iff] at hSlot
      subst hSlot; rfl
  subst hiEq
  have hVecItems :
      List.ofFn (fun j => BitTape.Probe.Cache.item (b₁ i₁ j)) =
      List.ofFn (fun j => BitTape.Probe.Cache.item (b₂ i₁ j)) := by
    cases i₁ with
    | none => exact list_foldr_cache_cons_inj _ _ hNoneEq
    | some k =>
      have hGet := List.getElem_of_eq hSomeList (i := k.val) (by simp [k.isLt])
      simp only [List.getElem_ofFn] at hGet
      exact list_foldr_cache_cons_inj _ _ hGet
  have hItemPrimeEq : ∀ {N_a N_b n_a n_b w_a w_b : ℕ}
      {P_a : Proposal N_a n_a} {P_b : Proposal N_b n_b}
      {y_a : NativeProbeIdealField.Population P_a w_a}
      {y_b : NativeProbeIdealField.Population P_b w_b},
      BitTape.Probe.Cache.item y_a = BitTape.Probe.Cache.item y_b → y_a.val.p = y_b.val.p := by
    intro _ _ _ _ _ _ _ _ y_a y_b hy
    unfold BitTape.Probe.Cache.item at hy
    exact bitXCode_num_inj (T.pair.inj hy).1
  have hLenC : NativeProbeIdealField.count (P₁ i₁) = NativeProbeIdealField.count (P₂ i₁) := by
    have := congrArg List.length hVecItems
    simpa only [List.length_ofFn] using this
  apply List.ext_getElem (by simp [hLenC])
  intro j hj1 hj2
  simp only [List.getElem_ofFn]
  have hG := List.getElem_of_eq hVecItems (i := j) (by simp at hj1 ⊢; exact hj1)
  simp only [List.getElem_ofFn] at hG
  exact hItemPrimeEq hG

theorem accepts_exp_le {y val : ℕ} {fs : SmallPart.Factors} {B : ℕ}
    (hAcc : FifthPrintedGateWiring.accepts y val fs) (hVal : val ≤ B) :
    ∀ pe ∈ fs, pe.2 ≤ B.size := by
  intro pe hpe
  have hPr := (hAcc.2.1 pe hpe).1
  have hTwoLe : 2 ^ pe.2 ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_left hPr.two_le pe.2
  have hValPos : ∀ gs : SmallPart.Factors, (∀ q ∈ gs, q.1.Prime) → 1 ≤ SmallPart.value gs := by
    intro gs hgs
    induction gs with
    | nil => simp [SmallPart.value]
    | cons hd tl ih =>
      simp only [SmallPart.value]
      have h1 := Nat.pow_pos (hgs hd List.mem_cons_self).pos (n := hd.2)
      have h2 := ih (fun q hq => hgs q (List.mem_cons_of_mem _ hq))
      exact Nat.mul_pos h1 h2
  have hPowLe : pe.1 ^ pe.2 ≤ SmallPart.value fs := by
    have hAllP : ∀ q ∈ fs, q.1.Prime := fun q hq => (hAcc.2.1 q hq).1
    clear hVal hAcc
    induction fs with
    | nil => cases hpe
    | cons hd tl ih =>
      rcases List.mem_cons.mp hpe with rfl | htl
      · exact Nat.le_mul_of_pos_right _ (hValPos tl (fun q hq => hAllP q (List.mem_cons_of_mem _ hq)))
      · exact (ih htl (fun q hq => hAllP q (List.mem_cons_of_mem _ hq))).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (hAllP hd List.mem_cons_self).pos))
  have hLt : 2 ^ pe.2 < 2 ^ B.size :=
    lt_of_le_of_lt (hTwoLe.trans (hPowLe.trans (hAcc.2.2.symm ▸ hVal))) (Nat.lt_size_self B)
  have hLe : pe.2 < B.size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hLt
  exact hLe.le

theorem validRational_exp_le {N B Q r : ℕ} (_hQ : Q ≤ N) (hr : r ≤ N) (_hN : 1 ≤ N)
    {a : MainInternalRequestLoop.Atom}
    (hBox : NativeReturnedBox.Box (LateUniformProbeFamily.width N) a.point)
    (hAcc : FifthPrintedGateWiring.accepts B (r * a.point.2 - Q * a.point.1) a.rational) :
    ∀ pe ∈ a.rational, pe.2 ≤ 3 * N.size := by
  have hVal : r * a.point.2 - Q * a.point.1 ≤ N * 2 ^ (2 * N.size) := by
    have h1 : r * a.point.2 ≤ N * 2 ^ (2 * N.size) :=
      Nat.mul_le_mul hr hBox.2
    exact (Nat.sub_le _ _).trans h1
  have hSz : (N * 2 ^ (2 * N.size)).size ≤ 3 * N.size := by
    have hSub : N < 2 ^ N.size := Nat.lt_size_self N
    have hMul : N * 2 ^ (2 * N.size) < 2 ^ (3 * N.size) := by
      rw [show 3 * N.size = N.size + 2 * N.size by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hSub (Nat.pow_pos (by decide))
    exact Nat.size_le.mpr hMul
  intro pe hpe
  exact (accepts_exp_le hAcc hVal pe hpe).trans hSz

private theorem validRational_of_frame_trace {N : ℕ} {req : BitYSource.Rank.Request N}
    {marked : Bool} {word : Word}
    (htr : MainReachedFrameTraceCm.Trace req marked word)
    (hChild : ∀ p (s : ZMod p) (bits left : List Bool) (L : Word), p.Prime →
      req.params.base < p → req.params.child p s bits = some (.row L, left) →
      ∀ a ∈ L, ∃ y val, FifthPrintedGateWiring.accepts y val a.rational ∧
        val ≤ req.s.r * a.point.2 - req.s.Q * a.point.1) :
    ∀ a ∈ word,
      ∃ y val, FifthPrintedGateWiring.accepts y val a.rational ∧
        val ≤ req.s.r * a.point.2 - req.s.Q * a.point.1 := by
  obtain ⟨_, v, rat, alg, children, _, _, hRatOk, hAlgOk, hShape, hSub⟩ := htr
  intro a ha
  rw [hShape] at ha
  rcases List.mem_cons.mp ha with rfl | hOld
  · refine ⟨req.params.y, (req.task marked v).a, hRatOk, ?_⟩
    cases marked <;> simp [BitYSource.Rank.Request.task, Nat.div_le_self]
  · refine AuxiliaryReturnedTrace.everyJoined _ hSub
      (fun a => ∃ y val, FifthPrintedGateWiring.accepts y val a.rational ∧
        val ≤ req.s.r * a.point.2 - req.s.Q * a.point.1)
      (fun p seen w hRec atom hAt => ?_) a hOld
    obtain ⟨bits, left, hHit⟩ := hRec
    obtain ⟨hAbv, _, e, hMem⟩ := orderedEntry seen
    exact hChild p (FifthSourceIncidence.pointSlope p v) bits left w
      (hAlgOk.2.1 (p, e) hMem).1 hAbv hHit atom hAt

theorem mainHybrid_source_accepts {N k : ℕ} (c : Plan N)
    (a : BitTape.Private.Entry.Setting k N) (geometry : Geometry a)
    {q : ℕ} {coins tail : List Bool} {W : Word}
    (hit : MainHybridReaderCm.source c a q coins = some (.row W, tail)) :
    ∀ z ∈ W, ∃ y val, FifthPrintedGateWiring.accepts y val z.rational ∧
      val ≤ a.s.r * z.point.2 - a.s.Q * z.point.1 := by
  have hFloor : ∀ {h j q : ℕ} {s : ZMod q} {coins tail : List Bool} {W : Word},
      q.Prime →
      a.s.Q ∈ FifthIncoming.fieldPrimes (RetimedMainFloorOrdinaryCm.request c a s h j).s.M →
      a.s.r ∈ FifthIncoming.offsets (RetimedMainFloorOrdinaryCm.request c a s h j).s.M →
      16 ≤ (RetimedMainFloorOrdinaryCm.request c a s h j).s.M *
        (RetimedMainFloorOrdinaryCm.request c a s h j).s.V →
      (completed c a s h j).read coins = some (.row W, tail) →
      ∀ z ∈ W, ∃ y val, FifthPrintedGateWiring.accepts y val z.rational ∧
        val ≤ a.s.r * z.point.2 - a.s.Q * z.point.1 := by
    intro h j q s coins tail W hp hq hr hbox hread z hz
    rw [completed_eq, restored, read_map, reader_eq c a s h j hp.pos hq hr hbox] at hread
    have htr := bounded_row (fun h' e' => trial_trace h' e') _ _ _ hread
    obtain ⟨i, rat, alg, children, _, _, hRatOk, _, hShape, hSub⟩ := htr
    obtain ⟨_, hEmpty⟩ := noChildren (fun _ => rfl) hSub
    subst children
    change W = [⟨q, (task _ true i).v, rat, (q, 1) :: alg⟩] at hShape
    subst W
    rw [List.mem_singleton] at hz
    subst hz
    refine ⟨_, _, hRatOk, ?_⟩
    have hIn : BitTape.Trial.Auxiliary.inside (.internal q s) = true := rfl
    unfold BitTape.Trial.Auxiliary.task BitTape.Trial.Auxiliary.left BitTape.Trial.Auxiliary.divide
    simp only [hIn, ↓reduceIte, Nat.one_dvd, Nat.div_one]
    exact le_rfl
  have hInt : ∀ h j q (s : ZMod q), q.Prime → ∀ coins tail W,
      descend c a h j q s coins = some (.row W, tail) →
      ∀ z ∈ W, ∃ y val, FifthPrintedGateWiring.accepts y val z.rational ∧
        val ≤ a.s.r * z.point.2 - a.s.Q * z.point.1 := by
    intro h; induction h with
    | zero =>
      intro j q s _ coins tail W hit'
      rw [descend] at hit'
      cases hit'
    | succ h ih =>
      intro j q s hqp coins tail W hit'
      rw [MainHybridReaderCm.descend_step] at hit'
      by_cases hRng : q ≤ 2 ^ (c.level (j + 1)).bits
      · rw [ite_eq_left hRng] at hit'
        by_cases hCar : q ≤ 2 ^ (c.level (j + 1)).frame.cut
        · rw [ite_eq_left hCar] at hit'
          exact ih _ q s hqp coins tail W hit'
        · rw [ite_eq_right hCar] at hit'
          by_cases hTerm : (c.cut (j + 1)).next = c.schedule.terminal
          · rw [ite_eq_left hTerm] at hit'
            have hBox : 16 ≤ (RetimedMainFloorOrdinaryCm.request c a s h (j + 1)).s.M *
                (RetimedMainFloorOrdinaryCm.request c a s h (j + 1)).s.V :=
              geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
            exact hFloor hqp geometry.Q geometry.r hBox hit'
          · rw [ite_eq_right hTerm] at hit'
            let r := withChild (c.later a q s h (j + 1)) (branch c a true h (j + 1))
            have htr := MainReachedFrameTraceCm.frame r true _ _ _ hit'
            exact validRational_of_frame_trace htr (fun p t bits suffix word prime above reach => by
              change branch c a true h (j + 1) p t bits = some (.row word, suffix) at reach
              change 2 ^ c.schedule.terminal < p at above
              rw [branch, ite_eq_right (not_le_of_gt above)] at reach
              split at reach
              · exact ih (j + 1) p t prime bits suffix word reach
              · cases reach)
      · rw [ite_eq_right hRng] at hit'
        cases hit'
  let r := withChild (c.first a q)
    (branch c a false N.size.size (routes (c.tag q)))
  have htr := MainReachedFrameTraceCm.frame r false _ _ _ hit
  exact validRational_of_frame_trace htr (fun p t bits suffix word prime above reach => by
    change branch c a false N.size.size (routes (c.tag q)) p t bits =
      some (.row word, suffix) at reach
    change 2 ^ c.schedule.terminal < p at above
    rw [branch, ite_eq_right (not_le_of_gt above)] at reach
    split at reach
    · exact hInt _ _ p t prime bits suffix word reach
    · cases reach)

theorem narrowRules_append (i : ℕ) (a b : List Multi) :
    ReachedNarrowMultiRuleFramesCm.rules i (a ++ b) =
      ReachedNarrowMultiRuleFramesCm.rules i a ++
      ReachedNarrowMultiRuleFramesCm.rules (i + ReachedNarrowMultiRuleFramesCm.count a) b := by
  induction a generalizing i with
  | nil => simp [ReachedNarrowMultiRuleFramesCm.rules, ReachedNarrowMultiRuleFramesCm.count]
  | cons hd tl ih =>
    simp only [List.cons_append, ReachedNarrowMultiRuleFramesCm.rules, ReachedNarrowMultiRuleFramesCm.count,
      List.map_cons, List.sum_cons, List.cons_append, ih, Nat.add_assoc]

theorem later_peelBands_exists {N base high : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell} {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ} {firstKeys : List Cell}
    {jobs : List Job} {past front : List Public} {keys provenance : List Cell} {bad : Bool}
    {pastEnd frontEnd : List Public} {endKeys endProgress : List Cell} {endBad : Bool}
    {w : Stream} {coins : List Bool} {work : ℕ} {ms : List Multi}
    (hLat : CofinalOddTwoPassRationalReceiptCm.Later main base seed c s is firstKeys
      high jobs past front keys provenance bad pastEnd frontEnd endKeys endProgress endBad
      w coins work ms)
    (startIdx : ℕ) :
    ∃ bands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)),
      bands.length = jobs.length ∧
      ReachedNarrowMultiRuleFramesCm.rules startIdx ms = bands.flatMap Prod.snd ∧
      ∀ b ∈ bands, ∃ j ∈ jobs, b.1 = j.lower ∧
        ∃ ms_j : List Multi, (∀ m ∈ ms_j, m ∈ ms) ∧
          (∀ m ∈ ms_j, ∀ a ∈ m.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ b.1) ∧
          ∃ idx_j, b.2 = ReachedNarrowMultiRuleFramesCm.rules idx_j ms_j := by
  induction hLat generalizing startIdx with
  | done => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | @step j js past front new pastEnd frontEnd keys provenance size demands endKeys endProgress
      bad endBad report coins tail work later w first rest desc native scan fair following ih =>
    obtain ⟨bandsRest, hLen, hFlat, hProps⟩ := ih (startIdx + ReachedNarrowMultiRuleFramesCm.count first)
    refine ⟨(j.lower, ReachedNarrowMultiRuleFramesCm.rules startIdx first) :: bandsRest,
      by simp [hLen], by rw [narrowRules_append, List.flatMap_cons, hFlat], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | htl
    · exact ⟨j, List.mem_cons_self, rfl, first, fun m hm => List.mem_append_left _ hm,
        native.lower, startIdx, rfl⟩
    · obtain ⟨j0, hj0, hb1, ms0, hms0, hlow0, idx0, hb2⟩ := hProps b htl
      exact ⟨j0, List.mem_cons_of_mem _ hj0, hb1, ms0,
        fun m hm => List.mem_append_right _ (hms0 m hm), hlow0, idx0, hb2⟩

private theorem list_flatMap_length_le {α β : Type} (f : α → List β) (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    omega

private theorem listTree_len_and_width {α : Type} (f : α → T) (xs : List α) :
    xs.length ≤ width (BitYPrivate.listTree f xs) ∧
    ∀ x ∈ xs, width (f x) ≤ width (BitYPrivate.listTree f xs) := by
  induction xs with
  | nil => simp [BitYPrivate.listTree]
  | cons a tl ih =>
    have hEq : BitYPrivate.listTree f (a :: tl) = T.pair (f a) (BitYPrivate.listTree f tl) := rfl
    rw [hEq, TreeIO.pair_width]
    refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · exact (ih.2 x htl).trans (by omega)

private theorem factorsTree_len_and_width (fs : SmallPart.Factors) :
    fs.length ≤ width (BitYPrivate.factorsTree fs) ∧
    ∀ pe ∈ fs, width (T.pair (num pe.1) (num pe.2)) ≤ width (BitYPrivate.factorsTree fs) := by
  induction fs with
  | nil => simp [BitYPrivate.factorsTree]
  | cons hd tl ih =>
    have hEq : BitYPrivate.factorsTree (hd :: tl) =
        T.pair (T.pair (num hd.1) (num hd.2)) (BitYPrivate.factorsTree tl) := rfl
    rw [hEq, TreeIO.pair_width]
    refine ⟨by simp only [List.length_cons]; omega, fun pe hpe => ?_⟩
    rcases List.mem_cons.mp hpe with rfl | htl
    · omega
    · exact (ih.2 pe htl).trans (by omega)

private theorem nat_pair_size_le_l (a b : ℕ) : (Nat.pair a b).size ≤ 2 * max a.size b.size + 4 := by
  have h1 := Nat.pair_lt_max_add_one_sq a b
  have hm : max a b + 1 ≤ 2 ^ (max a.size b.size + 1) := by
    have ha : a < 2 ^ a.size := Nat.lt_size_self a
    have hb : b < 2 ^ b.size := Nat.lt_size_self b
    have h2a : 2 ^ a.size ≤ 2 ^ (max a.size b.size) := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2b : 2 ^ b.size ≤ 2 ^ (max a.size b.size) := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    have h2m : 2 ^ (max a.size b.size) + 2 ^ (max a.size b.size) = 2 ^ (max a.size b.size + 1) := by ring
    omega
  have hSq : (max a b + 1) ^ 2 ≤ 2 ^ (2 * max a.size b.size + 2) := by
    calc (max a b + 1) ^ 2
        ≤ (2 ^ (max a.size b.size + 1)) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = 2 ^ (2 * max a.size b.size + 2) := by ring
  exact (Nat.size_le.mpr (lt_of_lt_of_le h1 hSq)).trans (by omega)

private theorem rationalKey_code_size_le {cut m : ℕ} (k : FifthSignedSourceWord.RationalKey)
    (hk : ∀ p, k = .prime p → p ≤ cut)
    (hd : ∀ j, k = .denominator j → j ≤ m) :
    (LiteralPublicRational.code k).size ≤ 2 * max cut.size m.size + 4 := by
  have hmCut : cut.size ≤ max cut.size m.size := le_max_left _ _
  have hmM : m.size ≤ max cut.size m.size := le_max_right _ _
  cases k with
  | sign =>
    have : (LiteralPublicRational.code .sign).size ≤ 4 := by decide
    omega
  | prime p =>
    by_cases hp0 : p = 0
    · subst hp0
      have : (LiteralPublicRational.code (.prime 0)).size ≤ 4 := by decide
      omega
    · have hp := hk p rfl
      have hp1 : (1 : ℕ).size ≤ p.size := Nat.size_le_size (Nat.pos_of_ne_zero hp0)
      have hpsz := Nat.size_le_size hp
      have hEq : LiteralPublicRational.code (.prime p) = Nat.pair 1 p := rfl
      rw [hEq]
      have hMax : max (1 : ℕ).size p.size ≤ max cut.size m.size := max_le (by omega) (by omega)
      exact (nat_pair_size_le_l 1 p).trans (by omega)
  | denominator j =>
    cases j with
    | zero =>
      have : (LiteralPublicRational.code (.denominator 0)).size ≤ 4 := by decide
      omega
    | succ j =>
      cases j with
      | zero =>
        have hLt1 : (LiteralPublicRational.code (.denominator 1)).size ≤ 4 := by decide
        change (LiteralPublicRational.code (.denominator 1)).size ≤ 2 * max cut.size m.size + 4
        omega
      | succ j =>
        have hj := hd (j + 2) rfl
        have h2j : (2 : ℕ).size ≤ (j + 2).size := Nat.size_le_size (by omega)
        have hjsz := Nat.size_le_size hj
        have hEq : LiteralPublicRational.code (.denominator (j + 2)) = Nat.pair 2 (j + 2) := rfl
        rw [hEq]
        have hMax : max (2 : ℕ).size (j + 2).size ≤ max cut.size m.size := max_le (by omega) (by omega)
        exact (nat_pair_size_le_l 2 (j + 2)).trans (by omega)

private theorem wordTree_width_le_l (enc : StampedAtom → T) (E : ℕ) (es : List (SignedPeelingSubstitutionCm.Entry StampedAtom))
    (hes : ∀ e ∈ es, width (PhysicalSignedPeelingCm.entryTree enc e) ≤ E) :
    width (PhysicalSignedPeelingCm.wordTree enc es) ≤ es.length * (E + 1) + 1 := by
  unfold PhysicalSignedPeelingCm.wordTree
  induction es with
  | nil => simp [BitYPrivate.listTree]
  | cons e tl ih =>
    have hEq : BitYPrivate.listTree (PhysicalSignedPeelingCm.entryTree enc) (e :: tl) =
        T.pair (PhysicalSignedPeelingCm.entryTree enc e)
          (BitYPrivate.listTree (PhysicalSignedPeelingCm.entryTree enc) tl) := rfl
    rw [hEq, TreeIO.pair_width]
    have h1 := hes e List.mem_cons_self
    have h2 := ih (fun u hu => hes u (List.mem_cons_of_mem _ hu))
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem entryTree_width_le_l (enc : StampedAtom → T) (K A S : ℕ)
    (e : SignedPeelingSubstitutionCm.Entry StampedAtom)
    (hK : ∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ K)
    (hKT : ∀ p, e.1 = .inl (.prime p) → p.size ≤ K)
    (hKD : ∀ j, e.1 = .inl (.denominator j) → j.size ≤ K)
    (hA : ∀ a, e.1 = .inr a → width (enc a) ≤ A)
    (hS : e.2.natAbs.size ≤ S) :
    width (PhysicalSignedPeelingCm.entryTree enc e) ≤ max (16 * K + 40) (A + 5) + 4 * S + 12 := by
  unfold PhysicalSignedPeelingCm.entryTree
  rw [TreeIO.pair_width]
  have hInt : width (integer e.2) ≤ 4 * S + 10 := by
    have hW := BitTape.Private.Class.width_int e.2
    omega
  have hLab : width (PhysicalSignedPeelingCm.label enc e.1) ≤ max (16 * K + 40) (A + 5) := by
    cases hE : e.1 with
    | inl k =>
      have hCode := hK k hE
      have hNumC := BitTape.Genus.width_num (LiteralPublicRational.code k)
      have hb : width (T.bit false) ≤ 3 := by decide
      have hKTW : width (BitYReconstruct.keyTree k) ≤ 8 * K + 20 := by
        cases k with
        | sign =>
          have : width (BitYReconstruct.keyTree .sign) ≤ 20 := by decide
          omega
        | prime p =>
          have hp := hKT p (by simp [hE])
          unfold BitYReconstruct.keyTree; rw [TreeIO.pair_width]
          have h1 := BitTape.Genus.width_num p
          have ht : width (T.tag 1) ≤ 12 := by decide
          omega
        | denominator j =>
          have hj := hKD j (by simp [hE])
          unfold BitYReconstruct.keyTree; rw [TreeIO.pair_width]
          have h1 := BitTape.Genus.width_num j
          have ht : width (T.tag 2) ≤ 12 := by decide
          omega
      unfold PhysicalSignedPeelingCm.label
      simp only [TreeIO.pair_width]
      omega
    | inr a =>
      unfold PhysicalSignedPeelingCm.label
      rw [TreeIO.pair_width]
      have hb : width (T.bit true) ≤ 3 := by decide
      have ha := hA a hE
      omega
  omega

private theorem factorsTree_eq (fs : SmallPart.Factors) :
    BitTape.Private.Log.factorsTree fs = BitYPrivate.factorsTree fs := by
  induction fs with
  | nil => rfl
  | cons _ _ ih =>
    change T.pair (BitTape.Private.Log.pointTree _) (BitTape.Private.Log.factorsTree _) =
      T.pair (BitYPrivate.factorTree _) (BitYPrivate.factorsTree _)
    rw [ih]
    rfl

private theorem archive_tree_sub_bounds (a : BandArchiveRationalParityCm.Archive) {narArchCap : ℕ}
    (hTree : width a.tree ≤ narArchCap) :
    width (BitTape.Private.Log.atomTree (Wave3GCRTArchiveCorrection.atom a)) ≤ narArchCap + 4 ∧
    a.rational.factors.length ≤ narArchCap ∧
    a.algebraic.factors.length ≤ narArchCap := by
  unfold BandArchiveRationalParityCm.Archive.tree BandCandidateArchiveCm.row
    BandArchiveRationalParityCm.Archive.metadata at hTree
  simp only [TreeIO.pair_width] at hTree
  have hEncEq : BitYPublic.Floor.Rank.encode a.point = BitTape.Private.Log.pointTree a.point := rfl
  have hRatLen := (factorsTree_len_and_width a.rational.factors).1
  have hAlgLen := (factorsTree_len_and_width a.algebraic.factors).1
  have hAtomW : width (BitTape.Private.Log.atomTree (Wave3GCRTArchiveCorrection.atom a)) =
      width (num a.parent) + (width (BitYPublic.Floor.Rank.encode a.point) +
      (width (BitYPrivate.factorsTree a.rational.factors) +
       (width (BitYPrivate.factorsTree a.algebraic.factors) + width T.nil + 1) + 1) + 1) + 1 := by
    unfold BitTape.Private.Log.atomTree Wave3GCRTArchiveCorrection.atom
    rw [hEncEq, ← factorsTree_eq, ← factorsTree_eq]
    simp only [TreeIO.pair_width]
  have hNilW : width T.nil = 1 := rfl
  omega

private theorem main_records_entries_len_le (M _rowCount ord : ℕ)
    (records : PrivateWordProduct.Records)
    (hW : width (BitTape.Private.Log.recordsTree records) ≤ M)
    (hM4 : 4 ≤ M) :
    (InitialMainSignedRowCm.entries 0 ord records).length ≤ (M + 1) * (M + 4) := by
  have goWords : ∀ (w : Word) (e : ℕ),
      (InitialMainSignedRowCm.words 0 ord e w).length ≤ 3 * width (BitTape.Private.Log.wordTree w) := by
    intro w
    induction w with
    | nil => intro e; simp [InitialMainSignedRowCm.words]
    | cons a tl ih =>
      intro e
      unfold InitialMainSignedRowCm.words
      simp only [List.flatMap_cons, List.length_append]
      have hT : (InitialMainSignedRowCm.terms 0 ord e a).length = a.rational.length + 3 := by
        unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors
        simp only [List.length_cons, List.length_append, List.length_nil, List.length_map]
      have hWTree : width (BitTape.Private.Log.wordTree (a :: tl)) =
          width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree tl) + 1 := by
        change width (T.pair (BitTape.Private.Log.atomTree a) (BitTape.Private.Log.wordTree tl)) = _
        rw [TreeIO.pair_width]
      have hRatL : a.rational.length ≤ width (BitTape.Private.Log.atomTree a) := by
        unfold BitTape.Private.Log.atomTree
        simp only [TreeIO.pair_width, factorsTree_eq]
        have hF := (factorsTree_len_and_width a.rational).1
        omega
      have hAtomPos : 3 ≤ width (BitTape.Private.Log.atomTree a) := by
        unfold BitTape.Private.Log.atomTree BitTape.Private.Log.pointTree BitYPrivate.pairTree
        simp only [TreeIO.pair_width]
        omega
      have h1 := ih e
      change (InitialMainSignedRowCm.terms 0 ord e a).length +
        (InitialMainSignedRowCm.words 0 ord e tl).length ≤ _
      rw [hWTree]
      omega
  have goRecs : ∀ (rs : PrivateWordProduct.Records),
      (InitialMainSignedRowCm.entries 0 ord rs).length ≤ 3 * width (BitTape.Private.Log.recordsTree rs) := by
    intro rs
    induction rs with
    | nil => simp [InitialMainSignedRowCm.entries]
    | cons r tl ih =>
      unfold InitialMainSignedRowCm.entries
      simp only [List.flatMap_cons, List.length_append]
      have hRecW : width (BitTape.Private.Log.recordsTree (r :: tl)) =
          width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree tl) + 1 := by
        change width (T.pair (BitTape.Private.Log.recordTree r) (BitTape.Private.Log.recordsTree tl)) = _
        rw [TreeIO.pair_width]
      have hRW : width (BitTape.Private.Log.wordTree r.2) ≤ width (BitTape.Private.Log.recordTree r) := by
        unfold BitTape.Private.Log.recordTree BitYPrivate.pairTree
        rw [TreeIO.pair_width]
        omega
      have h1 := goWords r.2 r.1.2
      change (InitialMainSignedRowCm.words 0 ord r.1.2 r.2).length +
        (InitialMainSignedRowCm.entries 0 ord tl).length ≤ _
      rw [hRecW]
      omega
  have h1 := (goRecs records).trans (Nat.mul_le_mul_left 3 hW)
  nlinarith

private theorem count_eq_flatMap_length (ms : List Multi) :
    ReachedNarrowMultiRuleFramesCm.count ms = (ms.flatMap Multi.archives).length := by
  induction ms with
  | nil => simp [ReachedNarrowMultiRuleFramesCm.count]
  | cons m tl ih =>
    simp only [ReachedNarrowMultiRuleFramesCm.count, List.map_cons, List.sum_cons,
      List.flatMap_cons, List.length_append]
    dsimp only [ReachedNarrowMultiRuleFramesCm.count] at ih
    omega

private theorem wide_word_exp_and_code_le
    {u v : ℕ} (rowCount wideLen wideWordCap atomW codeSz maxExp : ℕ)
    (it : WideReachedQueueArchiveCm.Item (u * v))
    (w : Word)
    (hOcc : it.occurrence = 1)
    (hOrd : it.ordinal ≤ WideAuxJobInputCm.origin rowCount (u * v) + wideLen)
    (hCut : it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))
    (hWordW : width (BitTape.Private.Log.wordTree w) ≤ wideWordCap)
    (hPePrimes : ∀ a ∈ w, ∀ pe ∈ a.rational,
      pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ maxExp)
    (hCutSz : 2 * max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size 2 + 4 ≤ codeSz)
    (hAtomW : wideWordCap + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideLen).size + 20 ≤ atomW)
    (hMaxExp1 : 1 ≤ maxExp) :
    let r := WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w
    (∀ e ∈ r.2, e.2.natAbs ≤ maxExp ∧
      (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
      (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW)) ∧
    (LiteralPublicRational.code r.1).size ≤ codeSz := by
  intro r
  have hOrdSz : it.ordinal.size ≤ (WideAuxJobInputCm.origin rowCount (u * v) + wideLen).size :=
    Nat.size_le_size hOrd
  have hAtom : ∀ a : MainInternalRequestLoop.Atom, width (BitTape.Private.Log.atomTree a) ≤ wideWordCap →
      width (atomTree ⟨it.occurrence, it.ordinal, a⟩) ≤ atomW := fun a hAW => by
    unfold atomTree
    simp only [TreeIO.pair_width]
    have hO := BitTape.Genus.width_num it.ordinal
    have hF : width (num it.occurrence) ≤ 6 := by rw [hOcc]; decide
    omega
  have hEachA : ∀ a ∈ w, width (BitTape.Private.Log.atomTree a) ≤ wideWordCap := by
    have go : ∀ (xs : Word), width (BitTape.Private.Log.wordTree xs) ≤ wideWordCap →
        ∀ a ∈ xs, width (BitTape.Private.Log.atomTree a) ≤ wideWordCap := by
      intro xs
      induction xs with
      | nil => intro _ a ha; cases ha
      | cons hd tl ih =>
        intro hW a ha
        have hWT : width (BitTape.Private.Log.wordTree (hd :: tl)) =
            width (BitTape.Private.Log.atomTree hd) + width (BitTape.Private.Log.wordTree tl) + 1 := by
          change width (T.pair (BitTape.Private.Log.atomTree hd) (BitTape.Private.Log.wordTree tl)) = _
          rw [TreeIO.pair_width]
        rw [hWT] at hW
        rcases List.mem_cons.mp ha with rfl | htl
        · omega
        · exact ih (by omega) a htl
    exact go w hWordW
  have h2sz : (2 : ℕ).size = 2 := by decide
  have hMax2 : (2 : ℕ).size ≤ max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size 2 :=
    h2sz ▸ le_max_right _ _
  have hMaxCut : (FifthOwnRationalPopulation.rationalCutoff (u * v)).size ≤
      max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size 2 := le_max_left _ _
  have hMaxM : max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size (2 : ℕ).size ≤
      max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size 2 := max_le hMaxCut hMax2
  have hTermsProp : ∀ (a : MainInternalRequestLoop.Atom) (fs : SmallPart.Factors),
      a ∈ w → (∀ pe ∈ fs, pe ∈ a.rational) →
      ∀ e ∈ InitialMainSignedRowCm.factors 1 fs ++ [(.inr ⟨it.occurrence, it.ordinal, a⟩, (1 : ℤ))],
        e.2.natAbs ≤ maxExp ∧
        (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW) := fun a fs ha hfs e he => by
    rcases List.mem_append.mp he with hF | hS
    · unfold InitialMainSignedRowCm.factors at hF
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hF
      obtain ⟨_, hCutP, hExpP⟩ := hPePrimes a ha pe (hfs pe hpe)
      refine ⟨by simpa using hExpP, ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
      injection hk with hkEq; subst hkEq
      exact (rationalKey_code_size_le (m := 2) (.prime pe.1)
        (fun _ h => by injection h with hp; exact hp ▸ hCutP) (fun _ h => by cases h)).trans (by omega)
    · rw [List.mem_singleton.mp hS]
      refine ⟨by simpa using hMaxExp1, ⟨fun _ h => by simp at h, fun sa hsa => ?_⟩⟩
      injection hsa with hEq; subst hEq
      exact hAtom a (hEachA a ha)
  have hOne : ∀ e ∈ ([(.inl .sign, (1 : ℤ)), (.inl (.denominator it.occurrence), (1 : ℤ))] :
        List ((FifthSignedSourceWord.RationalKey ⊕ StampedAtom) × ℤ)),
      e.2.natAbs ≤ maxExp ∧
      (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
      (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW) := fun e he => by
    rcases List.mem_cons.mp he with rfl | h1
    · refine ⟨by simpa using hMaxExp1, ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
      injection hk with hkEq; subst hkEq
      exact (show (LiteralPublicRational.code .sign).size ≤ 4 by decide).trans (by omega)
    · rw [List.mem_singleton.mp h1]
      refine ⟨by simpa using hMaxExp1, ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
      injection hk with hkEq; subst hkEq
      rw [hOcc]
      exact (show (LiteralPublicRational.code (.denominator 1)).size ≤ 8 by decide).trans (by omega)
  refine ⟨fun e he => ?_, ?_⟩
  · dsimp only [r] at he
    unfold WideAuxSignedCm.rule at he
    cases hw : w with
    | nil => rw [hw] at he; simp [WideAuxSignedCm.terms] at he
    | cons a rest =>
      rw [hw] at he
      unfold WideAuxSignedCm.terms at he
      rcases List.mem_append.mp he with hHd | hTl
      · unfold WideAuxSignedCm.headTerms at hHd
        rcases List.mem_cons.mp hHd with rfl | h1
        · exact hOne (.inl .sign, 1) List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hOne (.inl (.denominator it.occurrence), 1) (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact hTermsProp a a.rational.tail (hw ▸ List.mem_cons_self)
              (fun pe hpe => List.mem_of_mem_tail hpe) e h2
      · unfold InitialMainSignedRowCm.words at hTl
        obtain ⟨b, hb, heb⟩ := List.mem_flatMap.mp hTl
        unfold InitialMainSignedRowCm.terms at heb
        rcases List.mem_cons.mp heb with rfl | h1
        · exact hOne (.inl .sign, 1) List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hOne (.inl (.denominator it.occurrence), 1) (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact hTermsProp b b.rational (hw ▸ List.mem_cons_of_mem _ hb) (fun _ h => h) e h2
  · dsimp only [r]
    unfold WideAuxSignedCm.rule
    exact (rationalKey_code_size_le (m := 2) (.prime it.prime)
      (fun _ h => by injection h with hp; exact hp ▸ hCut) (fun _ h => by cases h)).trans (by omega)

theorem narrow_words_props {N mGrp narArchCap rowCount wideLen M wideWordCap : ℕ}
    (xs : List BandArchiveRationalParityCm.Archive)
    (hXsTree : ∀ a ∈ xs, width a.tree ≤ narArchCap)
    (hXsField : ∀ a ∈ xs, a.field ≤ mGrp + 2)
    (hXsPrimes : ∀ a ∈ xs, ∀ pe ∈ a.rational.factors,
      pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (hXsExp : ∀ a ∈ xs, ∀ pe ∈ a.rational.factors, pe.2 ≤ 3 * N.size)
    (idx : ℕ) (hIdx : idx + xs.length ≤ WideAuxJobInputCm.origin rowCount N + wideLen) :
    let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff N).size (mGrp + 3).size) + 40
    let atomW := 4 * max M (max wideWordCap narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount N + wideLen).size +
      8 * (mGrp + 3).size + 100
    let es := NarrowOddRuleWordsCm.words idx xs
    es.length ≤ xs.length * (narArchCap + 4) ∧
    ∀ e ∈ es,
      e.2.natAbs ≤ 3 * N.size + 1 ∧
      (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz ∧
        (∀ p, k = .prime p → p.size ≤ codeSz) ∧
        (∀ j, k = .denominator j → j.size ≤ codeSz)) ∧
      (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW) := by
  intro codeSz atomW
  induction xs generalizing idx with
  | nil => simp [NarrowOddRuleWordsCm.words]
  | cons a tl ih =>
    have haTree := archive_tree_sub_bounds a (hXsTree a List.mem_cons_self)
    have haF : a.field ≤ mGrp + 2 := hXsField a List.mem_cons_self
    have haFSz : a.field.size ≤ (mGrp + 3).size := Nat.size_le_size (by omega)
    have hOrdSz : idx.size ≤ (WideAuxJobInputCm.origin rowCount N + wideLen).size :=
      Nat.size_le_size (by simp only [List.length_cons] at hIdx; omega)
    have hIh := ih
      (fun b hb => hXsTree b (List.mem_cons_of_mem _ hb))
      (fun b hb => hXsField b (List.mem_cons_of_mem _ hb))
      (fun b hb => hXsPrimes b (List.mem_cons_of_mem _ hb))
      (fun b hb => hXsExp b (List.mem_cons_of_mem _ hb))
      (idx + 1) (by simp only [List.length_cons] at hIdx; omega)
    have hTermsL : (InitialMainSignedRowCm.terms a.field idx 1 (Wave3GCRTArchiveCorrection.atom a)).length ≤
        narArchCap + 4 := by
      unfold InitialMainSignedRowCm.terms InitialMainSignedRowCm.factors Wave3GCRTArchiveCorrection.atom
      simp only [List.length_cons, List.length_append, List.length_nil, List.length_map]
      have hRL := haTree.2.1
      omega
    have hLen : (NarrowOddRuleWordsCm.words idx (a :: tl)).length ≤
        (a :: tl).length * (narArchCap + 4) := by
      change (InitialMainSignedRowCm.terms a.field idx 1 (Wave3GCRTArchiveCorrection.atom a) ++
        NarrowOddRuleWordsCm.words (idx + 1) tl).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    refine ⟨hLen, fun e he => ?_⟩
    change e ∈ InitialMainSignedRowCm.terms a.field idx 1 (Wave3GCRTArchiveCorrection.atom a) ++
      NarrowOddRuleWordsCm.words (idx + 1) tl at he
    rcases List.mem_append.mp he with hHd | hTl
    · unfold InitialMainSignedRowCm.terms at hHd
      rcases List.mem_cons.mp hHd with rfl | h1
      · refine ⟨by simp, ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
        injection hk with hkEq; subst hkEq
        refine ⟨(show (LiteralPublicRational.code .sign).size ≤ 4 by decide).trans (by omega),
          ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · refine ⟨by simp, ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
          injection hk with hkEq; subst hkEq
          refine ⟨(rationalKey_code_size_le (cut := FifthOwnRationalPopulation.rationalCutoff N)
            (m := mGrp + 3) (.denominator a.field)
            (fun _ h => by cases h) (fun _ h => by injection h with hd; rw [← hd]; omega)).trans
              (by dsimp only [codeSz]; omega),
            ⟨fun _ h => by simp at h, fun j hj => by injection hj with hd; rw [← hd]; omega⟩⟩
        · rcases List.mem_append.mp h2 with hF | hS
          · unfold InitialMainSignedRowCm.factors Wave3GCRTArchiveCorrection.atom at hF
            obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hF
            obtain ⟨_, hCutP⟩ := hXsPrimes a List.mem_cons_self pe hpe
            have hExp := hXsExp a List.mem_cons_self pe hpe
            refine ⟨by simpa using (by omega : pe.2 ≤ 3 * N.size + 1), ⟨fun k hk => ?_, fun _ h => by simp at h⟩⟩
            injection hk with hkEq; subst hkEq
            have hPSz : pe.1.size ≤ codeSz := (Nat.size_le_size hCutP).trans (by dsimp only [codeSz]; omega)
            refine ⟨(rationalKey_code_size_le (m := mGrp + 3) (.prime pe.1)
              (fun _ h => by injection h with hp; exact hp ▸ hCutP) (fun _ h => by cases h)).trans
                (by dsimp only [codeSz]; omega),
              ⟨fun p hp => by injection hp with hpEq; exact hpEq ▸ hPSz,
              fun _ h => by simp at h⟩⟩
          · rw [List.mem_singleton.mp hS]
            refine ⟨by simp, ⟨fun _ h => by simp at h, fun sa hsa => ?_⟩⟩
            injection hsa with hEq; subst hEq
            unfold atomTree
            simp only [TreeIO.pair_width]
            have hF := BitTape.Genus.width_num a.field
            have hO := BitTape.Genus.width_num idx
            have hAW := haTree.1
            dsimp only [atomW]
            omega
    · exact hIh.2 e hTl

theorem hPeelBands_of_concrete
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (M rowCount mGrp narArchCap wideWordCap : ℕ)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (dT : TwoPassOddNarrowData (u * v))
    (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hN1 : 1 ≤ (u * v).size) (hM4 : 4 ≤ M)
    (hMExp : 3 * (u * v).size ^ 2 ≤ M)
    (hIdxM : 8 * rowCount.size + 20 ≤ M)
    (hWideLenCap : 2 * (u * v).size ≤ wideWordCap)
    (hJobsLen : (dT.j :: dT.js).length = column.descending.length)
    (hNarCountOrigin : rowCount + ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) ≤
      WideAuxJobInputCm.origin rowCount (u * v))
    (hWideProps : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
      wideTop (u * v) < it.prime ∧
      it.occurrence = 1 ∧
      it.ordinal ≤ WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length ∧
      it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      width (BitTape.Private.Log.wordTree w) ≤ wideWordCap ∧
      (∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
        q ≤ wideTop (u * v)) ∧
      ∀ a ∈ w, ∀ pe ∈ a.rational,
        pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size)
    (hNarTotal : ∀ m ∈ dT.firstMulti ++ dT.laterMulti,
      m.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      m.archives.length ≤ narArchCap ∧
      width m.source.tree ≤ narArchCap ∧
      (∀ a ∈ m.archives, width a.tree ≤ narArchCap ∧ a.field ≤ mGrp + 2 ∧
        ∀ pe ∈ a.rational.factors, pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
          pe.2 ≤ 3 * (u * v).size))
    (hNarBandsFirst : ∀ m ∈ dT.firstMulti,
      dT.j.lower < m.source.parent ∧ ∀ a ∈ m.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ dT.j.lower)
    (hNarBandsLater : ∃ bandsLater : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)),
      bandsLater.length = dT.js.length ∧
      ReachedNarrowMultiRuleFramesCm.rules (rowCount + ReachedNarrowMultiRuleFramesCm.count dT.firstMulti) dT.laterMulti =
        bandsLater.flatMap Prod.snd ∧
      ∀ b ∈ bandsLater, ∃ idx0 ms0,
        (∀ m ∈ ms0, m ∈ dT.laterMulti) ∧
        idx0 + ReachedNarrowMultiRuleFramesCm.count ms0 ≤ ReachedNarrowMultiRuleFramesCm.count dT.laterMulti ∧
        b.2 = ReachedNarrowMultiRuleFramesCm.rules (rowCount + ReachedNarrowMultiRuleFramesCm.count dT.firstMulti + idx0) ms0 ∧
        (∀ m ∈ ms0, b.1 < m.source.parent ∧ ∀ a ∈ m.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ b.1))
    (hOrigRow : ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      raw.index < rowCount ∧
      ∀ row, raw.sparse 0 = some row →
        ∃ recs, raw.answer = .row recs ∧
          row = InitialMainSignedRowCm.signedRow 0 raw.index recs ∧
          width (BitTape.Private.Log.recordsTree recs) ≤ M ∧
          (∀ line ∈ recs, line.1.2 ≤ (u * v).size ∧
            ∀ a ∈ line.2, ∀ pe ∈ a.rational,
              pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size)) :
    let allRules := WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
      ReachedNarrowMultiRuleFramesCm.rules rowCount (dT.firstMulti ++ dT.laterMulti)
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
        width (OrderedPhysicalPeelCm.ruleTree atomTree r) ≤ ruleMaxW ∧
        r.2.length ≤ maxRuleLen ∧
        (∀ w ∈ r.2, w.2.natAbs ≤ maxRuleExp) ∧
        (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) ∧
        (LiteralPublicRational.code r.1).size ≤ codeSz ∧
        (∀ w ∈ r.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW))) ∧
      (∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
        ∀ row, raw.sparse 0 = some row →
          width row.identity ≤ M ∧
          row.entries.length ≤ (M + 1) * (M + 4) ∧
          (∀ e ∈ row.entries, e.2.natAbs ≤ (u * v).size + M + 4 ∧
            (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
            (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW))) := by
  intro allRules codeSz atomW ruleMaxW maxRuleLen maxRuleExp
  obtain ⟨bandsLater, hBLen, hBFlat, hBProps⟩ := hNarBandsLater
  have hCountSplit : ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) =
      ReachedNarrowMultiRuleFramesCm.count dT.firstMulti + ReachedNarrowMultiRuleFramesCm.count dT.laterMulti := by
    simp [ReachedNarrowMultiRuleFramesCm.count, List.map_append, List.sum_append]
  refine ⟨(wideTop (u * v), WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems)) ::
      (dT.j.lower, ReachedNarrowMultiRuleFramesCm.rules rowCount dT.firstMulti) :: bandsLater,
    ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, hBLen] at hJobsLen ⊢; omega
  · simp only [allRules, List.flatMap_cons, narrowRules_append, hBFlat]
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
          hWC.2,
          fun e he => (hWC.1 e he).2⟩
    · have hRulesLoop : ∀ (ms0 : List Multi) (idx0 bLower : ℕ),
          (∀ m ∈ ms0, m ∈ dT.firstMulti ++ dT.laterMulti) →
          (∀ m ∈ ms0, bLower < m.source.parent ∧ ∀ a ∈ m.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ bLower) →
          idx0 + ReachedNarrowMultiRuleFramesCm.count ms0 ≤
            WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length →
          ∀ r0 ∈ ReachedNarrowMultiRuleFramesCm.rules idx0 ms0,
            (∃ p, r0.1 = .prime p ∧ bLower < p) ∧
            width (OrderedPhysicalPeelCm.ruleTree atomTree r0) ≤ ruleMaxW ∧
            r0.2.length ≤ maxRuleLen ∧
            (∀ w ∈ r0.2, w.2.natAbs ≤ maxRuleExp) ∧
            (∀ w ∈ r0.2, ∀ q, w.1 = .inl (.prime q) → q ≤ bLower) ∧
            (LiteralPublicRational.code r0.1).size ≤ codeSz ∧
            (∀ w ∈ r0.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
              (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW)) := by
        intro ms0 idx0 bLower hSub hLow hIdxB r0 hr0
        induction ms0 generalizing idx0 with
        | nil => simp [ReachedNarrowMultiRuleFramesCm.rules] at hr0
        | cons m tl ih =>
          have hmAll : m ∈ dT.firstMulti ++ dT.laterMulti := hSub m List.mem_cons_self
          obtain ⟨hParCut, hArchL, _, hArchEach⟩ := hNarTotal m hmAll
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
              m.archives
              (fun a ha => (hArchEach a ha).1)
              (fun a ha => (hArchEach a ha).2.1)
              (fun a ha pe hpe => ⟨(hArchEach a ha).2.2 pe hpe |>.1, (hArchEach a ha).2.2 pe hpe |>.2.1⟩)
              (fun a ha pe hpe => (hArchEach a ha).2.2 pe hpe |>.2.2)
              idx0 hIdxM2
            have hRuleLen : (m.rule idx0).2.length ≤ (narArchCap + 1) * (narArchCap + 4) := by
              change (NarrowOddRuleWordsCm.words idx0 m.archives).length ≤ _
              exact hNW.1.trans (Nat.mul_le_mul_right _ hArchL |>.trans (Nat.mul_le_mul_right _ (by omega)))
            have hKeyW : (LiteralPublicRational.code (m.rule idx0).1).size ≤ codeSz :=
              (rationalKey_code_size_le (m := mGrp + 3) (.prime m.source.parent)
                (fun _ h => by injection h with hp; exact hp ▸ hParCut) (fun _ h => by cases h)).trans
                (by dsimp only [codeSz]; omega)
            let E_nar := max (16 * codeSz + 40) (atomW + 5) + 4 * ((u * v).size + 2) + 12
            have hWT : width (PhysicalSignedPeelingCm.wordTree atomTree (m.rule idx0).2) ≤
                (narArchCap + 1) * (narArchCap + 4) * (E_nar + 1) + 1 := by
              refine (wordTree_width_le_l atomTree E_nar (m.rule idx0).2 fun e he => ?_).trans
                (Nat.add_le_add_right (Nat.mul_le_mul_right (E_nar + 1) hRuleLen) 1)
              obtain ⟨hExpE, hKE, hAE⟩ := hNW.2 e he
              have hS : e.2.natAbs.size ≤ (u * v).size + 2 := by
                have h1 := Nat.size_le_size hExpE
                have h3N : (3 * (u * v).size + 1).size ≤ (u * v).size + 2 := by
                  have h3Lt : ∀ k : ℕ, 3 * k + 1 < 2 ^ (k + 2) := fun k => by
                    induction k with
                    | zero => decide
                    | succ k ih =>
                      have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                      have hPow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
                        rw [Nat.add_right_comm, Nat.pow_succ]; ring
                      omega
                  exact Nat.size_le.mpr (h3Lt _)
                omega
              exact entryTree_width_le_l atomTree codeSz atomW ((u * v).size + 2) e
                (fun k hk => (hKE k hk).1) (fun p hp => (hKE (.prime p) hp).2.1 p rfl)
                (fun j hj => (hKE (.denominator j) hj).2.2 j rfl) hAE hS
            have hRuleW : width (OrderedPhysicalPeelCm.ruleTree atomTree (m.rule idx0)) ≤ ruleMaxW := by
              unfold OrderedPhysicalPeelCm.ruleTree config
              rw [TreeIO.pair_width]
              have hKN : width (num (LiteralPublicRational.code (m.rule idx0).1)) ≤ 4 * codeSz + 1 :=
                (BitTape.Genus.width_num _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hKeyW) 1)
              have hNSzLe : (u * v).size ≤ (u * v).size ^ 2 := by
                simpa only [Nat.pow_two] using Nat.le_mul_self (u * v).size
              have hNSzM : (u * v).size ≤ M :=
                hNSzLe.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hMExp)
              have h4NSzAtom : 4 * (u * v).size + 100 ≤ atomW := by
                have h1 : 4 * (u * v).size ≤ 4 * max M (max wideWordCap narArchCap) :=
                  Nat.mul_le_mul_left 4 (hNSzM.trans (le_max_left _ _))
                dsimp only [atomW]
                exact Nat.add_le_add_right
                  (h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) 100
              have hArithM1 : ∀ (K0 A0 N0 nsz : ℕ), 4 * nsz + 100 ≤ A0 →
                  max (16 * K0 + 40) (A0 + 5) + 4 * (nsz + 2) + 12 + 1 ≤
                    16 * K0 + 2 * A0 + 4 * N0 + 100 := by
                intro K0 A0 N0 nsz hA0
                have hMx := max_le (Nat.le_add_right (16 * K0 + 40) (A0 + 5))
                  (Nat.le_add_left (A0 + 5) (16 * K0 + 40))
                omega
              have hM1 : E_nar + 1 ≤ 16 * codeSz + 2 * atomW + 4 * narArchCap + 100 :=
                hArithM1 codeSz atomW narArchCap (u * v).size h4NSzAtom
              have hWT2 : width (PhysicalSignedPeelingCm.wordTree atomTree (m.rule idx0).2) ≤
                  (narArchCap + 1) * (narArchCap + 4) * (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) + 1 :=
                hWT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hM1) 1)
              have hArithRule : ∀ (P0 Q0 K0 w1 w2 : ℕ),
                  w1 ≤ 4 * K0 + 1 → w2 ≤ P0 * Q0 + 1 →
                  w1 + w2 + 1 ≤ (P0 + 1) * Q0 + 16 * K0 + 200 := by
                intro P0 Q0 K0 w1 w2 hw1 hw2
                rw [Nat.add_mul, Nat.one_mul]
                omega
              exact (hArithRule ((narArchCap + 1) * (narArchCap + 4))
                (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) codeSz _ _ hKN hWT2).trans
                (le_max_right _ _)
            refine ⟨⟨m.source.parent, rfl, hParLo⟩, hRuleW, hRuleLen.trans (le_max_right _ _),
              fun w hw => (hNW.2 w hw).1.trans (by dsimp only [maxRuleExp]; omega),
              fun w hw q hq => ?_, hKeyW, fun w hw => ⟨fun k hk => ((hNW.2 w hw).2.1 k hk).1, (hNW.2 w hw).2.2⟩⟩
            obtain ⟨a0, ha0, e0, he0⟩ := NarrowOddRuleWordsCm.rational_origin m.archives idx0 q w.2 (by
              have hW : (Sum.inl (.prime q), w.2) = w := by rw [← hq, Prod.mk.eta]
              rw [hW]; exact hw)
            exact hFstLow a0 ha0 (q, e0) he0
          | inr htl =>
            exact ih (idx0 + m.archives.length)
              (fun m' hm' => hSub m' (List.mem_cons_of_mem _ hm'))
              (fun m' hm' => hLow m' (List.mem_cons_of_mem _ hm'))
              (by rw [hCountStep] at hIdxB; omega) htl
      rcases List.mem_cons.mp hb2 with rfl | hbL
      · exact hRulesLoop dT.firstMulti rowCount dT.j.lower
          (fun _ hm => List.mem_append_left _ hm)
          (fun m hm => ⟨(hNarBandsFirst m hm).1, (hNarBandsFirst m hm).2⟩)
          (by rw [hCountSplit] at hNarCountOrigin; omega) r hr
      · obtain ⟨idx0, ms0, hms0, hIdx0, hb2Eq, hLow0⟩ := hBProps b hbL
        rw [hb2Eq] at hr
        exact hRulesLoop ms0 (rowCount + ReachedNarrowMultiRuleFramesCm.count dT.firstMulti + idx0) b.1
          (fun _ hm => List.mem_append_right _ (hms0 _ hm)) hLow0
          (by rw [hCountSplit] at hNarCountOrigin; omega) r hr
  · intro raw hrSel row hSp
    obtain ⟨hIdxLt, hRawP⟩ := hOrigRow raw hrSel
    obtain ⟨recs, hAns, hRowEq, hRecW, hRecP⟩ := hRawP row hSp
    have hIdW : width row.identity ≤ M := by
      rw [hRowEq]
      unfold PhysicalSignedPeelingCm.Row.identity InitialMainSignedRowCm.signedRow
      dsimp only
      rw [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num raw.index
      have h2 := Nat.size_le_size hIdxLt.le
      omega
    have hEntL : row.entries.length ≤ (M + 1) * (M + 4) := by
      rw [hRowEq]
      exact main_records_entries_len_le M rowCount raw.index recs hRecW hM4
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
            have h1 := Nat.mul_le_mul hLineE hExpP
            nlinarith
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
          have hAW : width (BitTape.Private.Log.atomTree a) ≤ M := by
            have hR1 := (listTree_len_and_width BitTape.Private.Log.recordTree recs).2 line hLine
            have hW1 : width (BitTape.Private.Log.wordTree line.2) ≤ width (BitTape.Private.Log.recordTree line) := by
              unfold BitTape.Private.Log.recordTree BitYPrivate.pairTree; rw [TreeIO.pair_width]; omega
            have hAtomInWord : ∀ (xs : Word), a ∈ xs →
                width (BitTape.Private.Log.atomTree a) ≤ width (BitTape.Private.Log.wordTree xs) := by
              intro xs hxs
              induction xs with
              | nil => cases hxs
              | cons hd tl ih =>
                have hWT : width (BitTape.Private.Log.wordTree (hd :: tl)) =
                    width (BitTape.Private.Log.atomTree hd) + width (BitTape.Private.Log.wordTree tl) + 1 := by
                  change width (T.pair (BitTape.Private.Log.atomTree hd) (BitTape.Private.Log.wordTree tl)) = _
                  rw [TreeIO.pair_width]
                rw [hWT]
                rcases List.mem_cons.mp hxs with rfl | htl
                · omega
                · exact (ih htl).trans (by omega)
            have hA1 := hAtomInWord line.2 ha
            change width (BitYPrivate.listTree BitTape.Private.Log.recordTree recs) ≤ M at hRecW
            omega
          unfold atomTree
          simp only [TreeIO.pair_width]
          have h0 : width (num 0) ≤ 6 := by decide
          have hI : width (num raw.index) ≤ 4 * rowCount.size + 1 :=
            (BitTape.Genus.width_num _).trans (by have := Nat.size_le_size hIdxLt.le; omega)
          have hOrdLe : 4 * rowCount.size ≤ 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size := by
            refine Nat.mul_le_mul_left 4 (Nat.size_le_size ?_)
            exact Nat.le_trans (Nat.le_add_right rowCount _) (Nat.le_add_right _ wideItems.length)
          dsimp only [atomW]
          omega

private theorem bitFlagScan_walk_factors_le (fs : SmallPart.Factors) :
    (BitFlagScan.walk BitFlagScan.pair fs).bits ≤ 2 * width (BitTape.Private.Log.factorsTree fs) + 2 := by
  induction fs with
  | nil =>
    change (BitFlagScan.read 0).bits ≤ 2 * width T.nil + 2
    simp [BitFlagScan.read]
  | cons hd tl ih =>
    have hEq1 : (BitFlagScan.walk BitFlagScan.pair (hd :: tl)).bits =
        (hd.1.size + 1) + (hd.2.size + 1) + 1 + (BitFlagScan.walk BitFlagScan.pair tl).bits + 1 := rfl
    have hEq2 : width (BitTape.Private.Log.factorsTree (hd :: tl)) =
        width (num hd.1) + width (num hd.2) + 1 + width (BitTape.Private.Log.factorsTree tl) + 1 := by
      change width (T.pair (T.pair (num hd.1) (num hd.2)) (BitTape.Private.Log.factorsTree tl)) = _
      simp only [TreeIO.pair_width]
    have h1 := width_num_ge_size hd.1
    have h2 := width_num_ge_size hd.2
    omega

private theorem bitFlagScan_walk_atom_le (a : MainInternalRequestLoop.Atom) :
    (BitFlagScan.walk BitFlagScan.atom [a]).bits ≤ 16 * width (BitTape.Private.Log.atomTree a) + 60 := by
  have h1 : (BitFlagScan.walk BitFlagScan.atom [a]).bits =
      ((a.point.1.size + 1) + (a.point.2.size + 1) + 1) +
        ((BitFlagScan.walk BitFlagScan.pair a.algebraic).bits +
         (BitFlagScan.walk BitFlagScan.pair a.rational).bits + 1) + 1 + (0 : ℕ).size + 1 + 1 := rfl
  have h0sz : (0 : ℕ).size = 0 := by decide
  have h2 : width (BitTape.Private.Log.atomTree a) =
      width (num a.parent) + (width (num a.point.1) + width (num a.point.2) + 1 +
        (width (BitTape.Private.Log.factorsTree a.rational) +
          (width (BitTape.Private.Log.factorsTree a.algebraic) + width T.nil + 1) + 1) + 1) + 1 := by
    change width (T.pair (num a.parent) (T.pair (T.pair (num a.point.1) (num a.point.2))
      (T.pair (BitTape.Private.Log.factorsTree a.rational)
        (T.pair (BitTape.Private.Log.factorsTree a.algebraic) T.nil)))) = _
    simp only [TreeIO.pair_width]
  have hNil : width T.nil = 1 := rfl
  have hp1 := width_num_ge_size a.point.1
  have hp2 := width_num_ge_size a.point.2
  have ha := bitFlagScan_walk_factors_le a.algebraic
  have hr := bitFlagScan_walk_factors_le a.rational
  omega

private theorem alg_factor_width_le_atom (a : MainInternalRequestLoop.Atom) {p e : ℕ}
    (hpe : (p, e) ∈ a.algebraic) :
    p.size ≤ width (BitTape.Private.Log.atomTree a) := by
  have h1 : width (BitTape.Private.Log.factorsTree a.algebraic) ≤ width (BitTape.Private.Log.atomTree a) := by
    unfold BitTape.Private.Log.atomTree
    simp only [TreeIO.pair_width]
    omega
  have h2 : width (BitTape.Private.Log.pointTree (p, e)) ≤ width (BitTape.Private.Log.factorsTree a.algebraic) := by
    rw [factorsTree_eq]
    change width (T.pair (num p) (num e)) ≤ width (BitYPrivate.factorsTree a.algebraic)
    exact (factorsTree_len_and_width a.algebraic).2 (p, e) hpe
  have h3 : p.size ≤ width (BitTape.Private.Log.pointTree (p, e)) := by
    change p.size ≤ width (T.pair (num p) (num e))
    rw [TreeIO.pair_width]
    exact (width_num_ge_size p).trans (by omega)
  exact h3.trans (h2.trans h1)

private theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have := Nat.lt_size_self n
  have := Nat.one_le_two_pow (n := n.size)
  rw [Nat.pow_succ]
  omega

private theorem rational_code_size_le_colCode {cut mgrp atomW nsz codeSz : ℕ}
    (k : FifthSignedSourceWord.RationalKey)
    (hk : (LiteralPublicRational.code k).size ≤ codeSz)
    (hCode : 2 * codeSz + 20 ≤ 32 * max cut.size (max (mgrp + 3).size (max nsz atomW)) + 100) :
    (Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational k)).size ≤
      32 * max cut.size (max (mgrp + 3).size (max nsz atomW)) + 100 := by
  have hPairRight : ∀ x y : ℕ, y ≤ Nat.pair x y := fun x y => by
    unfold Nat.pair
    split <;> nlinarith
  have hm1 := le_max_left cut.size (max (mgrp + 3).size (max nsz atomW))
  cases k with
  | sign =>
    have : (Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational .sign)).size ≤ 16 := by decide
    omega
  | prime p =>
    have hpLe : p ≤ LiteralPublicRational.code (.prime p) := hPairRight 1 p
    have hpSz : p.size ≤ codeSz := (Nat.size_le_size hpLe).trans hk
    have hCodeEq : Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational (.prime p)) =
        Nat.pair 0 p + 1 := rfl
    rw [hCodeEq]
    have hSucc := size_succ_le (Nat.pair 0 p)
    have h0sz : (0 : ℕ).size = 0 := by decide
    have hP0 := nat_pair_size_le_l 0 p
    have hMax : max (0 : ℕ).size p.size ≤ codeSz := max_le (by omega) hpSz
    omega
  | denominator j =>
    cases j with
    | zero =>
      have : (Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational (.denominator 0))).size ≤ 16 := by decide
      omega
    | succ j =>
      cases j with
      | zero =>
        have hLt1 : (Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational (.denominator 1))).size ≤ 16 := by
          decide
        change (Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational (.denominator 1))).size ≤
          32 * max cut.size (max (mgrp + 3).size (max nsz atomW)) + 100
        omega
      | succ j =>
        have hjLe : j + 2 ≤ LiteralPublicRational.code (.denominator (j + 2)) := hPairRight 2 (j + 2)
        have hjSz : (j + 2).size ≤ codeSz := (Nat.size_le_size hjLe).trans hk
        have h2j : (2 : ℕ).size ≤ (j + 2).size := Nat.size_le_size (by omega)
        have hCodeEq : Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational (.denominator (j + 2))) =
            Nat.pair 4 (j + 2) + 1 := rfl
        rw [hCodeEq]
        have h4sz : (4 : ℕ).size = 3 := by decide
        have hP4 := nat_pair_size_le_l 4 (j + 2)
        have hAdd1 := size_succ_le (Nat.pair 4 (j + 2))
        have hMax : max (4 : ℕ).size (j + 2).size ≤ codeSz + 3 := max_le (by omega) (by omega)
        omega

private theorem pair_ideal_code_le {cut mgrp nsz atomW field lab : ℕ}
    (hf : field.size ≤ (mgrp + 3).size) (hl : lab.size ≤ 2 * atomW + 4) :
    (Wave3GCRTParityLabels.code (.ideal field lab)).size ≤
      32 * max cut.size (max (mgrp + 3).size (max nsz atomW)) + 100 := by
  let M0 := max cut.size (max (mgrp + 3).size (max nsz atomW))
  have hmGrp : (mgrp + 3).size ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have hmAt : atomW ≤ M0 := (le_max_right nsz atomW).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hInner := nat_pair_size_le_l field lab
  have hOuter := nat_pair_size_le_l 1 (Nat.pair field lab)
  have h1sz : (1 : ℕ).size = 1 := by decide
  have hAdd1 := size_succ_le (Nat.pair 1 (Nat.pair field lab))
  have hM1 : max field.size lab.size ≤ 2 * M0 + 4 := max_le (hf.trans (by omega)) (hl.trans (by omega))
  have hM2 : max (1 : ℕ).size (Nat.pair field lab).size ≤ 4 * M0 + 12 := max_le (by omega) (hInner.trans (by omega))
  have hEq : Wave3GCRTParityLabels.code (.ideal field lab) = Nat.pair 1 (Nat.pair field lab) + 1 := rfl
  rw [hEq]
  exact hAdd1.trans (Nat.add_le_add_right (hOuter.trans (by omega)) 1)

private theorem pair_char_code_le {cut mgrp nsz atomW field q : ℕ}
    (hf : field.size ≤ (mgrp + 3).size) (hq : q.size ≤ 8 * nsz + 8) :
    (Wave3GCRTParityLabels.code (.character field q)).size ≤
      32 * max cut.size (max (mgrp + 3).size (max nsz atomW)) + 100 := by
  let M0 := max cut.size (max (mgrp + 3).size (max nsz atomW))
  have hmGrp : (mgrp + 3).size ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have hmNsz : nsz ≤ M0 := (le_max_left nsz atomW).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hInner := nat_pair_size_le_l field q
  have hOuter := nat_pair_size_le_l 2 (Nat.pair field q)
  have h2sz : (2 : ℕ).size = 2 := by decide
  have hAdd1 := size_succ_le (Nat.pair 2 (Nat.pair field q))
  have hM1 : max field.size q.size ≤ 8 * M0 + 8 := max_le (hf.trans (by omega)) (hq.trans (by omega))
  have hM2 : max (2 : ℕ).size (Nat.pair field q).size ≤ 16 * M0 + 20 := max_le (by omega) (hInner.trans (by omega))
  have hEq : Wave3GCRTParityLabels.code (.character field q) = Nat.pair 2 (Nat.pair field q) + 1 := rfl
  rw [hEq]
  exact hAdd1.trans (Nat.add_le_add_right (hOuter.trans (by omega)) 1)

private theorem residue_le (p : ℕ) (hp : 0 < p) (x : ZMod p) :
    RetainedColumnCodes.residue p x ≤ p := by
  cases p with
  | zero => omega
  | succ k => exact (ZMod.val_lt x).le

theorem hPostPeelFlags_of_concrete
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    {outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))} {rowsMain : List T}
    {outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))} {rowsWide : List T}
    {outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))} {rowsGrp : List T}
    (big : 1 < u * v) (M rowCount cols0 countCall peelLimit : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
        outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) cols0)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi : ℕ) (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource = latch (missed report))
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
    (wideWordCap narArchCap : ℕ)
    (hPeelOut : ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, raw.sparse 0 = some row →
        let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
          (setupOut.groupedPool.aTailGrp.length + 3).size) + 40
        let atomW := 4 * max M (max wideWordCap narArchCap) +
          8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
          8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
        let maxRuleLen := max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))
        let maxRuleExp := max (u * v).size (max wideWordCap narArchCap) + (u * v).size + 4
        let peeled := SignedPeelingSubstitutionCm.peel
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row.entries
        peeled.length ≤ maxRuleLen ^ (1 + column.descending.length) * ((M + 1) * (M + 4)) ∧
        ∀ e ∈ peeled, e.2.natAbs ≤ maxRuleExp ^ (1 + column.descending.length) * ((u * v).size + M + 4) ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW ∧ ∀ pe ∈ sa.atom.algebraic, pe.1.Prime))
    (hMainPB : NativeProbeIdealField.count (setupOut.main.PMain none) ≤ (u * v).size ^ 8 ∧
      ∀ q : Fin (NativeProbeIdealField.count (setupOut.main.PMain none)),
        (setupOut.main.bookMain none q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1)
    (hWidePB : NativeProbeIdealField.count (setupOut.wide.PWide none) ≤ (u * v).size ^ 8 ∧
      ∀ q : Fin (NativeProbeIdealField.count (setupOut.wide.PWide none)),
        (setupOut.wide.bookWide none q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1)
    (hGrpPB : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ (u * v).size ^ 8 ∧
      ∀ q : Fin (NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i)),
        (setupOut.groupedProbe.bookGrp i q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1)
    (hNarItemArch : ∀ it ∈ pastItems ++ frontItems, width it.job.archive.tree ≤ narArchCap) :
    let body := concreteBodyOfOpened setupOut (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
      outsMain rowsMain outsWide rowsWide outsGrp rowsGrp
    let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0 hCountCall erasure
      wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original mask
      hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
    let atomW := 4 * max M (max wideWordCap narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
      8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
    let maxColCodeSz := 32 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
      (max (setupOut.groupedPool.aTailGrp.length + 3).size (max (u * v).size atomW))) + 100
    let maxExpFinal := (max (u * v).size (max wideWordCap narArchCap) + (u * v).size + 4) ^
      (1 + column.descending.length) * ((u * v).size + M + 4)
    let probeCntCap := (u * v).size ^ 8
    let probePrimeSzCap := (20 * (u * v).size ^ 6) ^ 8 + 1
    let maxFlagCap := atomW + probeCntCap + 20
    let mixedStepsCap := BitYProbeCount.access (setupOut.groupedPool.aTailGrp.length + 3) +
      15 * (setupOut.groupedPool.aTailGrp.length + 3).size +
      ((setupOut.groupedPool.aTailGrp.length + 3).size + (16 * atomW + 60) + probeCntCap +
        probeCntCap * probePrimeSzCap + 3) ^ MainTerminalCharacterCm.selectedOutExp +
      ((16 * atomW + 60) + (setupOut.groupedPool.aTailGrp.length + 3).size + probeCntCap + 3) ^
        Wave3GConcreteGoldenMasterCloseWorkCm.mainFrameFastExp +
      525 * maxExpFinal.size + 220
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
        (max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))) ^
          (1 + column.descending.length) * ((M + 1) * (M + 4)) * (maxFlagCap + 1) ∧
      ∀ e ∈ r.expanded.terms, e.1.size ≤ maxColCodeSz) ∧
    (∀ r ∈ ref.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ m : MainExpandedFlagsCm.Mounted ref.resident.probes.mixed a,
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap) ∧
    (∀ r ∈ ref.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ n : MixedExpandedFlagsCm.Narrow ref.resident.probes a, n.flags.length ≤ maxFlagCap) := by
  intro body ref atomW maxColCodeSz maxExpFinal probeCntCap probePrimeSzCap maxFlagCap mixedStepsCap
  let F := concreteFamilyOfOpened setupOut
  have hFamCnt : ∀ j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2),
      F.probeCount j ≤ probeCntCap ∧
      ∀ q : Fin (F.probeCount j), (F.probes j q).p.size ≤ probePrimeSzCap := by
    intro j
    rcases j with _ | idx
    · exact ⟨hMainPB.1, fun q => hMainPB.2 q⟩
    · refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun r => ?_) j1) idx
      · exact ⟨hWidePB.1, fun q => hWidePB.2 q⟩
      · exact ⟨(hGrpPB none).1, fun q => (hGrpPB none).2 q⟩
      · exact ⟨(hGrpPB (some r)).1, fun q => (hGrpPB (some r)).2 q⟩
  have hRetPeel : ∀ r ∈ ref.retained,
      (PrivateMixedLedgersCm.result r).entries =
        SignedPeelingSubstitutionCm.peel
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) r.signed.entries ∧
      r.source ∈ DescendantExpandedSparseCm.selected original mask := fun r hr => by
    have hrSel : r.source ∈ DescendantExpandedSparseCm.selected original mask := by
      change r.source ∈ DescendantExpandedSparseCm.selected ref.original ref.mask
      rw [← ref.selected]
      exact List.mem_map_of_mem hr
    exact ⟨rfl, hrSel⟩
  have hAtomBounds : ∀ r ∈ ref.retained,
      ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        a.2.natAbs ≤ maxExpFinal ∧ width (atomTree a.1) ≤ atomW ∧
        ∀ pe ∈ a.1.atom.algebraic, pe.1.Prime := by
    intro r hr a ha
    obtain ⟨hResEq, hrSel⟩ := hRetPeel r hr
    rw [hResEq] at ha
    obtain ⟨ent, hEnt, hSome⟩ := List.mem_filterMap.mp ha
    rcases ent with ⟨rk | sa, z⟩
    · cases hSome
    · have hEq : (sa, z) = a := Option.some.inj hSome
      subst hEq
      have hOut := (hPeelOut r.source hrSel r.signed r.valid).2 (Sum.inr sa, z) hEnt
      exact ⟨hOut.1, (hOut.2.2 sa rfl).1, (hOut.2.2 sa rfl).2⟩
  have hMounted : ∀ r ∈ ref.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ m : MainExpandedFlagsCm.Mounted ref.resident.probes.mixed a,
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap ∧
        ∀ e ∈ MainExpandedAtomParityCm.flags m.input, (Wave3GCRTParityLabels.code e.1).size ≤ maxColCodeSz := by
    intro r hr a ha m
    obtain ⟨hExpLe, hAtomW, hAlgPrimes⟩ := hAtomBounds r hr a ha
    have hMixedBook : ref.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left := rfl
    have hBankEq : BitTape.Probe.Cache.bank
        (fun i => BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (m.source.probes i q))) =
        (concreteMergedBook setupOut).left.left :=
      m.book.symm.trans hMixedBook
    have hBookOrd : (concreteMergedBook setupOut).left.left =
        BitTape.Probe.Cache.bank
          (MixedProbeBooksCm.order
            (MixedResidentFamilyCm.slotTape setupOut.main.PMain setupOut.main.bookMain none)
            (MixedResidentFamilyCm.slotTape setupOut.wide.PWide setupOut.wide.bookWide none)
            (MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
              setupOut.groupedProbe.bookGrp none)
            (fun i => MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
              setupOut.groupedProbe.bookGrp (some i))) :=
      MixedResidentFamilyCm.live_order
        setupOut.main.PMain setupOut.wide.PWide setupOut.groupedProbe.PGrp
        setupOut.main.bookMain setupOut.wide.bookWide setupOut.groupedProbe.bookGrp
    have hSlotsEq : m.source.slots = setupOut.groupedPool.aTailGrp.length + 2 :=
      bank_eq_slots_eq (hBankEq.trans hBookOrd)
    let j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2) :=
      match m.source.field with
      | none => none
      | some ⟨v, hv⟩ => some ⟨v, hSlotsEq ▸ hv⟩
    have hjEq : slotID j = slotID m.source.field := by
      cases hFld : m.source.field with
      | none => simp [j, hFld, slotID]
      | some idx => simp [j, hFld, slotID]
    have haField : a.1.field = slotID j := m.field.trans hjEq.symm
    obtain ⟨hc, hPrSame⟩ := mounted_direct_probes_eq setupOut ref hMixedBook j a m haField
    have hFldLe : a.1.field ≤ setupOut.groupedPool.aTailGrp.length + 2 := by
      rw [haField]
      cases j with
      | none => simp [slotID]
      | some v => simp [slotID]; omega
    have hCntLe : m.source.count ≤ probeCntCap := by
      change NativeProbeIdealField.count (m.source.fields m.source.field) ≤ _
      rw [hc]
      exact (hFamCnt j).1
    have hPrSz : ∀ q : Fin m.source.count,
        (MainTerminalCharacterCm.prime (MainExpandedAtomParityCm.reader m.input) q).size ≤ probePrimeSzCap := by
      intro q
      change (m.source.probes m.source.field q).val.p.size ≤ probePrimeSzCap
      obtain ⟨hp, _⟩ := hPrSame (q.cast hc)
      have hp' : (m.source.probes m.source.field q).val.p = ((concreteFamilyOfOpened setupOut).probes j (q.cast hc)).p :=
        (congrArg (fun x => (m.source.probes m.source.field x).val.p)
          (Fin.ext rfl : q = Fin.cast hc.symm (Fin.cast hc q))).trans hp
      rw [hp']
      exact (hFamCnt j).2 (q.cast hc)
    have hAtomLogW : width (BitTape.Private.Log.atomTree a.1.atom) ≤ atomW := by
      unfold atomTree at hAtomW
      simp only [TreeIO.pair_width] at hAtomW
      omega
    have hAlgLen : a.1.atom.algebraic.length ≤ atomW :=
      (factorsTree_len_and_width a.1.atom.algebraic).1.trans (by
        rw [← factorsTree_eq]
        unfold BitTape.Private.Log.atomTree at hAtomLogW
        simp only [TreeIO.pair_width] at hAtomLogW
        omega)
    have hSteps : MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap := by
      refine (mainTerminalSteps_le_explicit m.input
        (setupOut.groupedPool.aTailGrp.length + 3)
        (setupOut.groupedPool.aTailGrp.length + 3).size
        (16 * atomW + 60) probeCntCap probePrimeSzCap maxExpFinal.size
        (show m.source.slots ≤ setupOut.groupedPool.aTailGrp.length + 3 by rw [hSlotsEq]; omega)
        (Nat.size_le_size (show a.1.field ≤ setupOut.groupedPool.aTailGrp.length + 3 by omega))
        ((bitFlagScan_walk_atom_le a.1.atom).trans (by omega))
        hCntLe hPrSz (Nat.size_le_size hExpLe)).trans le_rfl
    have hFlagsLen : (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap := by
      unfold MainExpandedAtomParityCm.flags
      split
      · simp
      · unfold MainExpandedAtomParityCm.other MainTerminalSurveyFormatCm.request
        dsimp only [Wave3GCRTTerminalParity.Request.other]
        rw [List.length_append]
        unfold MainExpandedAtomParityCm.reader MainTerminalCharacterCm.formatted
          MainTerminalSurveyFormatCm.ideals MainTerminalSurveyFormatCm.fromAtom
          MainTerminalCharacterCm.characters
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
          List.length_ofFn]
        change a.1.atom.algebraic.length + m.source.count ≤ maxFlagCap
        dsimp only [maxFlagCap]
        omega
    refine ⟨hSteps, hFlagsLen, fun e he => ?_⟩
    unfold MainExpandedAtomParityCm.flags at he
    split at he
    · cases he
    · unfold MainExpandedAtomParityCm.other MainTerminalSurveyFormatCm.request at he
      rcases List.mem_append.mp he with hId | hCh
      · dsimp only [MainTerminalSurveyFormatCm.ideals, MainTerminalSurveyFormatCm.fromAtom,
          MainTerminalCharacterCm.formatted, MainExpandedAtomParityCm.reader] at hId
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hId
        obtain ⟨pe, hpe, hPEq⟩ := List.mem_map.mp hId
        rw [← hPEq]
        have hOcc : a.1.field ≤ setupOut.groupedPool.aTailGrp.length + 2 := hFldLe
        have hOccSz : a.1.field.size ≤ (setupOut.groupedPool.aTailGrp.length + 3).size :=
          Nat.size_le_size (by omega)
        have hPSz : pe.1.size ≤ atomW := (alg_factor_width_le_atom a.1.atom hpe).trans hAtomLogW
        have hResLe : RetainedColumnCodes.residue pe.1
            (FifthSourceIncidence.pointSlope pe.1 a.1.atom.point) ≤ pe.1 :=
          residue_le pe.1 (hAlgPrimes pe hpe).pos _
        have hLabSz : (RetainedColumnCodes.label
            ⟨pe.1, FifthSourceIncidence.pointSlope pe.1 a.1.atom.point⟩).size ≤ 2 * atomW + 4 := by
          unfold RetainedColumnCodes.label
          dsimp only
          have hR := Nat.size_le_size hResLe
          have hMax : max pe.1.size
              (RetainedColumnCodes.residue pe.1
                (FifthSourceIncidence.pointSlope pe.1 a.1.atom.point)).size ≤ atomW :=
            max_le hPSz (hR.trans hPSz)
          exact (nat_pair_size_le_l _ _).trans (by omega)
        have hOccEq : (MainExpandedAtomParityCm.key m.input).occurrence = a.1.field := rfl
        rw [hOccEq]
        exact pair_ideal_code_le hOccSz (hLabSz.trans (by omega))
      · dsimp only [MainTerminalCharacterCm.formatted, MainTerminalCharacterCm.characters,
          MainExpandedAtomParityCm.reader] at hCh
        obtain ⟨q, hqEq⟩ := List.mem_ofFn.mp hCh
        rw [← hqEq]
        have hOccEq : (MainExpandedAtomParityCm.key m.input).occurrence = a.1.field := rfl
        rw [hOccEq]
        have hOccSz : a.1.field.size ≤ (setupOut.groupedPool.aTailGrp.length + 3).size :=
          Nat.size_le_size (by omega)
        have hQLt : q.val < (u * v).size ^ 8 := (Fin.isLt q).trans_le hCntLe
        have hPowSz : ((u * v).size ^ 8).size ≤ 8 * (u * v).size + 8 := by
          apply Nat.size_le.mpr
          have hBase : (u * v).size < 2 ^ (u * v).size := by
            generalize (u * v).size = k
            induction k with
            | zero => decide
            | succ k ih => rw [Nat.pow_succ]; omega
          have h1 : (u * v).size ^ 8 < (2 ^ (u * v).size) ^ 8 := Nat.pow_lt_pow_left hBase (by decide)
          rw [← Nat.pow_mul] at h1
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hQSz : q.val.size ≤ 8 * (u * v).size + 8 := (Nat.size_le_size hQLt.le).trans hPowSz
        exact pair_char_code_le hOccSz hQSz
  have hNarrow : ∀ r ∈ ref.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ n : MixedExpandedFlagsCm.Narrow ref.resident.probes a,
        n.flags.length ≤ maxFlagCap ∧
        ∀ e ∈ n.flags, (Wave3GCRTParityLabels.code e.1).size ≤ maxColCodeSz := by
    intro r _ a _ n
    have hArchList : ref.resident.probes.archive =
        (pastItems ++ frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
      change NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems = _
      unfold NarrowOddCertificateSurveyCm.rows
      rw [List.map_append]
    have hGet := n.archived
    rw [hArchList, List.getElem?_map, Option.map_eq_some_iff] at hGet
    obtain ⟨it, hGetIt, hRowEq⟩ := hGet
    have hItMem : it ∈ pastItems ++ frontItems := List.mem_of_getElem? hGetIt
    have hReqEq : n.request = CorrectedArchiveFrameCm.request it.job :=
      Option.some.inj (congrArg
        (fun | CorrectedPrivateSurveyCm.Public.archive r _ _ => some r | .terminal _ _ _ => none)
        hRowEq).symm
    have hItCert := narrowCert.itemCert it hItMem
    obtain ⟨h2Le, hLtGrp, hSaved, _, hValidNorm⟩ := hItCert
    have hFieldLe : it.job.archive.field ≤ setupOut.groupedPool.aTailGrp.length + 2 := by omega
    let j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2) :=
      some ⟨it.job.archive.field - 1, by omega⟩
    have hjEq : it.job.archive.field = slotID j := by
      simp [j, slotID]; omega
    have hSlotEq : CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
        CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut) := by
      rw [hSaved]
      unfold NarrowOddHistoryCallbackCm.shiftedBook
      exact shiftedBook_slot_eq_concreteMergedBook setupOut _ _ (hjEq ▸ h2Le)
    obtain ⟨hc, _⟩ := narrow_request_probes_eq_of_slot_eq setupOut j it.job hjEq hSlotEq
    have hCntLe : it.job.count ≤ probeCntCap := by
      change NativeProbeIdealField.count (it.job.fields it.job.field) ≤ _
      rw [hc]
      exact (hFamCnt j).1
    have hArchTree : width it.job.archive.tree ≤ narArchCap := hNarItemArch it hItMem
    have hSubB := archive_tree_sub_bounds it.job.archive hArchTree
    have hAlgL : it.job.archive.algebraic.factors.length ≤ narArchCap := hSubB.2.2
    have hLiftLen : ∀ {α β : Type} (f : α → Option β) (xs : List α), (xs.filterMap f).length ≤ xs.length := by
      intro α β f xs
      induction xs with
      | nil => simp
      | cons x tl ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases f x <;> simp <;> omega
    have hLen : n.flags.length ≤ maxFlagCap := by
      unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags
      split
      · simp
      · rw [hReqEq]
        unfold CorrectedArchiveFrameCm.request CorrectedArchiveFrameCm.original
          BandArchiveIdealParityCm.prepared BandArchiveCharacterParityCm.prepared
        dsimp only [Wave3GCRTParityRow.Request.other, BandArchiveIdealParityCm.Request.archive,
          BandArchiveIdealParityCm.Request.characters]
        unfold Wave3GCRTParityLabels.liftAlgebraic
        refine (hLiftLen
          (fun e => (Wave3GCRTParityLabels.algebraic e.1).map (fun c => (c, e.2)))
          (BandArchiveIdealParityCm.ideals it.job.archive ++ BandArchiveCharacterParityCm.characters it.job)).trans ?_
        rw [List.length_append]
        have hIdL : (BandArchiveIdealParityCm.ideals it.job.archive).length ≤ narArchCap + 1 := by
          unfold BandArchiveIdealParityCm.ideals BandArchiveIdealParityCm.factors
          rw [List.length_map]
          cases it.job.archive.bulk <;> simp <;> omega
        have hChL : (BandArchiveCharacterParityCm.characters it.job).length = it.job.count := by
          unfold BandArchiveCharacterParityCm.characters
          exact List.length_ofFn
        have hNarAtom : narArchCap + 100 ≤ atomW := by
          have h1 : narArchCap ≤ max M (max wideWordCap narArchCap) :=
            (le_max_right wideWordCap narArchCap).trans (le_max_right M _)
          dsimp only [atomW]
          omega
        dsimp only [maxFlagCap]
        omega
    refine ⟨hLen, fun e he => ?_⟩
    unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags at he
    split at he
    · cases he
    · rw [hReqEq] at he
      unfold CorrectedArchiveFrameCm.request CorrectedArchiveFrameCm.original
        BandArchiveIdealParityCm.prepared BandArchiveCharacterParityCm.prepared at he
      dsimp only [Wave3GCRTParityRow.Request.other, BandArchiveIdealParityCm.Request.archive,
          BandArchiveIdealParityCm.Request.characters] at he
      unfold Wave3GCRTParityLabels.liftAlgebraic at he
      obtain ⟨e0, he0, hSomeE⟩ := List.mem_filterMap.mp he
      rcases List.mem_append.mp he0 with hId | hCh
      · unfold BandArchiveIdealParityCm.ideals at hId
        obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hId
        dsimp only [Wave3GCRTParityLabels.algebraic, Option.map] at hSomeE
        injection hSomeE with hEqE
        rw [← hEqE]
        have hPSz : pe.1.size ≤ narArchCap + 4 := by
          unfold BandArchiveIdealParityCm.factors at hpe
          have hAtomArch := hSubB.1
          split at hpe
          · rcases List.mem_cons.mp hpe with hPar | hAlgM
            · have hpEq : pe.1 = it.job.archive.parent := (congrArg Prod.fst hPar).trans rfl
              rw [hpEq]
              unfold BandArchiveRationalParityCm.Archive.tree BandCandidateArchiveCm.row
                BandArchiveRationalParityCm.Archive.metadata at hArchTree
              simp only [TreeIO.pair_width] at hArchTree
              have := width_num_ge_size it.job.archive.parent
              omega
            · exact (alg_factor_width_le_atom _ hAlgM).trans hAtomArch
          · exact (alg_factor_width_le_atom _ hpe).trans hAtomArch
        have hPePr : pe.1.Prime := by
          obtain ⟨_, _, Y, hAcc⟩ := hValidNorm j hjEq
          exact (hAcc.2.1 pe hpe).1
        have hResLe : RetainedColumnCodes.residue pe.1
            (FifthSourceIncidence.pointSlope pe.1 it.job.archive.point) ≤ pe.1 :=
          residue_le pe.1 hPePr.pos _
        have hLabSz : (RetainedColumnCodes.label
            ⟨pe.1, FifthSourceIncidence.pointSlope pe.1 it.job.archive.point⟩).size ≤ 2 * (narArchCap + 4) + 4 := by
          unfold RetainedColumnCodes.label
          dsimp only
          have hMax : max pe.1.size
              (RetainedColumnCodes.residue pe.1
                (FifthSourceIncidence.pointSlope pe.1 it.job.archive.point)).size ≤ narArchCap + 4 :=
            max_le hPSz ((Nat.size_le_size hResLe).trans hPSz)
          exact (nat_pair_size_le_l _ _).trans (by omega)
        have hOccSz : it.job.archive.field.size ≤ (setupOut.groupedPool.aTailGrp.length + 3).size :=
          Nat.size_le_size (by omega)
        have hLabBound : (RetainedColumnCodes.label
            ⟨pe.1, FifthSourceIncidence.pointSlope pe.1 it.job.archive.point⟩).size ≤ 2 * atomW + 4 := by
          have : narArchCap ≤ atomW := by
            dsimp only [atomW]
            have := le_max_right wideWordCap narArchCap
            have := le_max_right M (max wideWordCap narArchCap)
            omega
          exact hLabSz.trans (by omega)
        exact pair_ideal_code_le hOccSz hLabBound
      · unfold BandArchiveCharacterParityCm.characters at hCh
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hCh
        dsimp only [Wave3GCRTParityLabels.algebraic, Option.map] at hSomeE
        injection hSomeE with hEqE
        rw [← hEqE]
        have hOccSz : it.job.archive.field.size ≤ (setupOut.groupedPool.aTailGrp.length + 3).size :=
          Nat.size_le_size (by omega)
        have hQLt : q.val < (u * v).size ^ 8 := (Fin.isLt q).trans_le hCntLe
        have hPowSz : ((u * v).size ^ 8).size ≤ 8 * (u * v).size + 8 := by
          apply Nat.size_le.mpr
          have hBase : (u * v).size < 2 ^ (u * v).size := by
            generalize (u * v).size = k
            induction k with
            | zero => decide
            | succ k ih => rw [Nat.pow_succ]; omega
          have h1 : (u * v).size ^ 8 < (2 ^ (u * v).size) ^ 8 := Nat.pow_lt_pow_left hBase (by decide)
          rw [← Nat.pow_mul] at h1
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hQSz : q.val.size ≤ 8 * (u * v).size + 8 := (Nat.size_le_size hQLt.le).trans hPowSz
        exact pair_char_code_le hOccSz hQSz
  refine ⟨by omega, le_rfl, ?_, fun r hr a ha m => ⟨(hMounted r hr a ha m).1, (hMounted r hr a ha m).2.1⟩,
    fun r hr a ha n => (hNarrow r hr a ha n).1⟩
  intro rRec hrRec
  change rRec ∈ ref.retained.map ReachedMixedLedgerCm.Ready.expanded at hrRec
  obtain ⟨rRet, hrRet, rfl⟩ := List.mem_map.mp hrRec
  unfold ReachedMixedLedgerCm.Ready.expanded ExpandedSignedParityCm.expanded
  dsimp only [ExpandedRelationParityCm.Row.terms]
  rw [List.length_append]
  obtain ⟨hResEq, hrSel⟩ := hRetPeel rRet hrRet
  have hPeelP := hPeelOut rRet.source hrSel rRet.signed rRet.valid
  set peeled := SignedPeelingSubstitutionCm.peel
    (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
      ReachedNarrowMultiRuleFramesCm.rules rowCount ms) rRet.signed.entries
  have hTrace : ∀ (as : List ExpandedSignedSplitCm.SignedAtom) (es : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)) (sp : ℕ),
      MixedExpandedFlagsCm.Trace ref.resident.probes as es sp →
      (∀ a ∈ as, a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result rRet).entries) →
      es.length ≤ as.length * maxFlagCap ∧
      ∀ e ∈ es, (Wave3GCRTParityLabels.code e.1).size ≤ maxColCodeSz := by
    intro as es sp htr
    induction htr with
    | done => intro _; simp
    | @main a rest out sp _ _ m tail ih =>
      intro hMemA
      have haMem := hMemA a List.mem_cons_self
      have hRest := ih (fun x hx => hMemA x (List.mem_cons_of_mem _ hx))
      have hM := hMounted rRet hrRet a haMem m
      simp only [List.length_append, List.length_cons, Nat.succ_mul]
      refine ⟨by omega, fun e he => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact hM.2.2 e h1
      · exact hRest.2 e h2
    | @wide a rest out sp _ _ _ m tail ih =>
      intro hMemA
      have haMem := hMemA a List.mem_cons_self
      have hRest := ih (fun x hx => hMemA x (List.mem_cons_of_mem _ hx))
      have hM := hMounted rRet hrRet a haMem m
      simp only [List.length_append, List.length_cons, Nat.succ_mul]
      refine ⟨by omega, fun e he => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact hM.2.2 e h1
      · exact hRest.2 e h2
    | @narrow a rest out sp n tail ih =>
      intro hMemA
      have haMem := hMemA a List.mem_cons_self
      have hRest := ih (fun x hx => hMemA x (List.mem_cons_of_mem _ hx))
      have hN := hNarrow rRet hrRet a haMem n
      simp only [List.length_append, List.length_cons, Nat.succ_mul]
      refine ⟨by omega, fun e he => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · exact hN.2 e h1
      · exact hRest.2 e h2
  have hTrR := hTrace _ _ _ rRet.reached (fun _ h => h)
  have hRatLen : (ExpandedSignedParityCm.rationalTerms (ExpandedSignedSplitCm.rationalPart peeled)).length ≤ peeled.length := by
    unfold ExpandedSignedParityCm.rationalTerms ExpandedSignedSplitCm.rationalPart
    rw [List.length_map]
    clear hTrR hTrace hPeelP hMounted hNarrow hAtomBounds hRetPeel
    induction peeled with
    | nil => simp
    | cons x tl ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases x.1 <;> simp <;> omega
  have hAtomLen : (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result rRet).entries).length ≤ peeled.length := by
    rw [hResEq]
    unfold ExpandedSignedSplitCm.atomPart
    clear hTrR hTrace hPeelP hMounted hNarrow hAtomBounds hRetPeel
    induction peeled with
    | nil => simp
    | cons x tl ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases x.1 <;> simp <;> omega
  have hMainTermsLen : (MainExpandedFlagsCm.terms rRet.terms).length ≤ peeled.length * maxFlagCap := by
    unfold MainExpandedFlagsCm.terms
    rw [List.length_map]
    exact hTrR.1.trans (Nat.mul_le_mul_right _ hAtomLen)
  refine ⟨?_, fun e he => ?_⟩
  · have hPL : peeled.length ≤
        (max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))) ^
          (1 + column.descending.length) * ((M + 1) * (M + 4)) := hPeelP.1
    have hSum : (ExpandedSignedParityCm.rationalTerms (ExpandedSignedSplitCm.rationalPart peeled)).length +
        (MainExpandedFlagsCm.terms rRet.terms).length ≤ peeled.length * (maxFlagCap + 1) := by
      have : peeled.length + peeled.length * maxFlagCap = peeled.length * (maxFlagCap + 1) := by ring
      omega
    exact hSum.trans (Nat.mul_le_mul_right _ hPL)
  · rcases List.mem_append.mp he with hRat | hTm
    · unfold ExpandedSignedParityCm.rationalTerms ExpandedSignedSplitCm.rationalPart at hRat
      obtain ⟨ent, hEntM, rfl⟩ := List.mem_map.mp hRat
      obtain ⟨rawE, hRawE, hSomeR⟩ := List.mem_filterMap.mp hEntM
      rcases rawE with ⟨k | sa, z⟩
      · have hEqE : (k, z) = ent := Option.some.inj hSomeR
        subst hEqE
        have hkSz := (hPeelP.2 (.inl k, z) hRawE).2.1 k rfl
        have hCodeCmp : 2 * (8 * max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
            (setupOut.groupedPool.aTailGrp.length + 3).size + 40) + 20 ≤ maxColCodeSz := by
          have hm1 := le_max_left (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
            (max (setupOut.groupedPool.aTailGrp.length + 3).size (max (u * v).size atomW))
          have hm2 : (setupOut.groupedPool.aTailGrp.length + 3).size ≤
              max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
                (max (setupOut.groupedPool.aTailGrp.length + 3).size (max (u * v).size atomW)) :=
            (le_max_left _ _).trans (le_max_right _ _)
          dsimp only [maxColCodeSz]
          omega
        exact rational_code_size_le_colCode k hkSz hCodeCmp
      · cases hSomeR
    · unfold MainExpandedFlagsCm.terms at hTm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hTm
      exact hTrR.2 t ht

end Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
