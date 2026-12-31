/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenStage1LiteralCm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenStage24EventualCm
public import Wave3GConcreteGoldenWideExecBridgeCm
public import Wave3GConcreteGoldenOddNarrowBandExecCm
public import Wave3GConcreteGoldenOddNarrowLossCm
public import Wave3GConcreteGoldenAdaptiveNarrowCm
public import Wave3GConcreteGoldenNarrowPlanBridgeCm
public import Wave3GConcreteGoldenFibreMemberCm
public import Wave3GConcreteGoldenStage4ViewBridgeCm
public import Wave3GConcreteGoldenFibreCloseBridgeCm
public import Wave3GConcreteGoldenStage34InstCloseCm
public import ReachedNarrowCRTMainReceiptObservationCm
public import Batteries.Tactic.OpenPrivate
public import CofinalNativePrivateLandingCm
public import CofinalHistoryJobsMountCm
import all CofinalHistoryJobsMountCm
public import CofinalMainSignedSchedulerCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import CofinalDriverLayoutCm
import all CofinalDriverLayoutCm
public import NarrowGroupedStripIndexedCm
import all NarrowGroupedStripIndexedCm
public import RelaxedTerminalReaderCm
import all RelaxedTerminalReaderCm
public import CompactCheckedEpilogueCm
import all CompactCheckedEpilogueCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalWinningRecoveryBootCm
import all CofinalCRTResidentContextsCm
import all CofinalHistoryResidentMountCm
import all ExactAuxJobCodecCm
import all SuccessfulDescendantMaskCm
import all AddressPoolCm
import all AuxiliaryFromPlanCm
import all NarrowFieldPacketRequestsCm
import all NarrowBandShellsCm
import all PrivateMixedErasureDriverCm
import all CofinalOddNarrowRunCm
import all CofinalGroupedAndWideCm

public section

/-! Master concrete Stage 1 -> Stage 2 -> Stage 3 -> Stage 4 closure module
(`Wave3GConcreteGoldenMasterCloseCm`):
1. Pure congruence & invariance lemmas (`frame_inj`, `canonicalDecodeRec_frame`,
   `wideReachedQueueReader_congr`, `wideCerts_covered_ord_irrel`,
   `successfulDescendantMask_wideCerts_ord_irrel`, `screens_complete_visits_and_rows`,
   `stockAuxPlan_contiguous_bands`).
2. Explicit Stage-2 `mPrepExplicit` constructor + exact Stage-1/2/3/4 port-preservation and
   blank-port proofs across `mPrep → mWide → mMir → mInst → mNar → postScan2MirroredStore → mMix`.
3. Stage-3 Wide & Stage-4 Erasure concrete wiring (`mMix_maskStore_eq_startRadix`,
   `mMix_requestsStore_eq_initialRequests`, `mMix_erasure_and_keptBand` via
   `CofinalReachedStockCapacityCm.measured_caps` + `buildWideErasureConcrete` +
   `hMaskWalkCtxAt` + `hMaskSurveyAt`).
4. Stage-3 Odd-Narrow adaptive multi-band bridge + `AdaptivePhysReadersConfig` +
   per-fibre `ConcreteFibreReplayData` -> `buildMemberOfAndAnchorEq` -> `Stage34ExecInstBundle`.
5. Final master theorems:
   - `stage34_concrete_inst_full : Stage34ConcreteInstFullPackage rh grh`
   - `subdivided_ideal_floor_data : SubdividedGoldenIdealFloorData rh grh`
   - `completeFactorisation_coppersmith_conditional :
       RiemannHypothesis → PaperTheorem.PrimitiveDirichletGRH → ChallengeShapeAudit.CoppersmithGoal`. -/
noncomputable section
namespace Wave3GConcreteGoldenMasterCloseCm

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
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open ReachedBandPrivateDriverCm (Bands bandFailure erasureBand)
open ReachedNarrowCRTPublicCm (Common)
open CofinalWinningDriverCm (Tape finishPort receipt)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups setupCoinsCap
   SetupScales SetupOpened pfxAfterSetup tailAfterSetup
   rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData stage1_clearD_and_archives_eventual)
open Wave3GConcreteGoldenStages23Cm
  (SetupOut WidePoolOut goldenCascadeBad)
open Wave3GConcreteGoldenStage2InstCm
  (concreteMainJobOf Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2_hybrid_ready_paid stage2_total_work_rate_oversampled_full
   stage2FrameCap stage2_frameCap_ge_30 stage2_recFits_of_served
   stage2_pickFits_and_frameWidth_of_served
   preludeSetupBank initialSeedFirst prepReady_of_outPrelude
   stage2_concrete_exec_from_prelude_clearD)
open Wave3GConcreteGoldenStage24EventualCm
  (stage2_mainOrigin_geometry_eventual concreteMainOriginCert_of_stage12
   stage2_earlyBillFits_eventual binding_of_buildStage4ConcreteLedger
   stage4_concreteLedger_quota_eventual)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   PostStage2Stage3Inputs afterNarrowRules afterNarrowRecipes)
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
  (ShiftedWindowPlan ShiftedBandPlanBundle ShiftedAdaptiveExec
   install_shifted_plans buildShiftedAdaptiveExec_of_bundles buildTwoPass_of_shiftedAdaptiveRead)
open Wave3GConcreteGoldenStage3ExecPackCm
  (Stage34RawReaders PhysicalStage34Readers concreteStage34RawReaders concreteTailN concreteTailS
   Stage12ToStage3Bridge build_postStage2Stage3Inputs stage3_exec_from_stage12
   stage3_aux_to_count_and_no_miss)
open Wave3GConcreteGoldenPhysReadersCm
  (concreteWideRawOf canonicalDecodeRec canonicalTrimmedMainOf
   rWideProbe_concreteWideRawOf_read_of_setupOpened hWideMidStepDepth_of_phys
   hMainRead_of_phys hWideRead_of_phys hNarRead_of_phys hWideMidStep_read_of_phys
   buildStage4ConcreteLedger_irrel_ready concreteNarrowMultiCert_of_twoPass)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload concreteBodyOfOpened concreteCaps)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   wideItemsCert_of_book buildStage4ConcreteLedger Stage34ExecInstBundle)
open Wave3GConcreteGoldenFibreMemberCm
  (narrowScan2Store concretePresents_of_stage2)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore stage3_postNarrow_preserves_inr_inl stage3_postNarrow_preserves_compact
   stage3_postNarrow_preserves_stage1_ports returned_other mirrored_other
   scanScratchOfMix nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix
   nStoreOfMix_certs_of_oddNarrow)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (reduced_a_lt_mul stage1_seed_properties installedWrittenPorts
   ConcreteFibreReplayData buildMemberOfAndAnchorEq)
open Wave3GConcreteGoldenStage34InstCloseCm
  (RoomSubdivided rawBadGroupedCleanShell concreteWideInput concreteWideEligible
   overrideRawReadersMainBounds concrete_stage4_room_ready_eventual_at_bFull
   Stage34ConcreteInstFullPackage SubdividedGoldenIdealFloorData
   subdivided_ideal_floor_data_of_stage34_inst_full coppersmithGoal_of_stage34_inst_full)
open CofinalNativePrivateLandingCm (searchStart)
open CofinalNativePrivateLandingCm (mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open private history runtime from CofinalHistoryJobsMountCm
open CofinalMainSignedSchedulerCm (link)
open private publicOrPrivate from CofinalWinningDriverCm
open private shared from CofinalDriverLayoutCm
open private index_map member_address from NarrowGroupedStripIndexedCm
open private pointReader childrenReader from RelaxedTerminalReaderCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Pure Congruence & Invariance Helpers -/

/-- `CappedPrivateDescendantDemandCm.frame lo hi` is injective on `Record N`. -/
theorem frame_inj {N : ℕ} (lo hi : ℕ) : Function.Injective (frame (N := N) lo hi) := by
  rintro ⟨i₁, o₁⟩ ⟨i₂, o₂⟩ h
  have h1 : num i₁ = num i₂ := congrArg (fun t => t.left.left) h
  have h2 : BitTape.Private.FactorScan.tree o₁ = BitTape.Private.FactorScan.tree o₂ :=
    congrArg (fun t => t.left.right) h
  exact Prod.ext (BitYLocal.num_inj h1) (ReachedNarrowCRTMainReceiptObservationCm.outcome_inj h2)

/-- `canonicalDecodeRec lo hi` is an exact left inverse to `frame lo hi`. -/
theorem canonicalDecodeRec_frame {N : ℕ} (lo hi : ℕ) (r : Record N) :
    canonicalDecodeRec lo hi (frame lo hi r) = r := by
  haveI : Nonempty (Record N) := ⟨r⟩
  unfold canonicalDecodeRec
  exact Function.leftInverse_invFun (frame_inj lo hi) r

private theorem descend_cons_eq {N : ℕ} (c : RelaxedDispatchCm.Mount N) (m : AuxiliaryExecutedFrame.Mode)
    (R : BitAuxiliaryNumberSchedule.Frame) (rest : List BitAuxiliaryNumberSchedule.Frame) :
    RelaxedTerminalReaderCm.descendReader c m (R :: rest) =
      RelaxedTerminalReaderCm.frameReader (c.job R m rest) m c.field.rh c.field.grh
        (fun q s => if ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.child q then
          RelaxedTerminalReaderCm.descendReader c (.internal q s) (BitTape.Public.lookup q rest)
        else .done .failed) c.field.raw c.field.alg (BitTape.Public.Field.cand N) := by
  rw [RelaxedTerminalReaderCm.descendReader]

private theorem descend_nil_eq {N : ℕ} (c : RelaxedDispatchCm.Mount N) (m : AuxiliaryExecutedFrame.Mode) :
    RelaxedTerminalReaderCm.descendReader c m [] = .done .failed := by
  rw [RelaxedTerminalReaderCm.descendReader]

private theorem once_congr_abs {N : ℕ} (r₁ r₂ : BitYSource.Rank.Request N) (m : AuxiliaryExecutedFrame.Mode)
    (hs : r₁.s = r₂.s)
    (hGot : ∀ i, BitTape.Trial.got r₁ i = BitTape.Trial.got r₂ i)
    (hTask : ∀ i,
      let t₁ := BitTape.Trial.Auxiliary.task r₁ (BitTape.Trial.Auxiliary.inside m) i
      let t₂ := BitTape.Trial.Auxiliary.task r₂ (BitTape.Trial.Auxiliary.inside m) i
      t₁.p = t₂.p ∧ t₁.y = t₂.y ∧ t₁.Y = t₂.Y ∧ t₁.a = t₂.a ∧ t₁.b = t₂.b ∧
      t₁.v = t₂.v ∧ t₁.room = t₂.room ∧ t₁.base = t₂.base ∧ t₁.bad = t₂.bad)
    (rh₁ rh₂ : RiemannHypothesis) (grh₁ grh₂ : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) :
    RelaxedTerminalReaderCm.onceReader r₁ m rh₁ grh₁ child =
      RelaxedTerminalReaderCm.onceReader r₂ m rh₂ grh₂ child := by
  unfold RelaxedTerminalReaderCm.onceReader
  have hRank : RelaxedTerminalReaderCm.rankReader r₁ = RelaxedTerminalReaderCm.rankReader r₂ := by
    unfold RelaxedTerminalReaderCm.rankReader
    rw [hs]
  rw [hRank]
  congr 1
  funext i
  rw [hGot i]
  split_ifs
  · obtain ⟨hp, hy, hY, ha, hb, hv, hrm, hbs, hbd⟩ := hTask i
    unfold RelaxedTerminalReaderCm.pointReader RelaxedTerminalReaderCm.childrenReader
    rw [hp, hy, hY, ha, hb, hv, hrm, hbs, hbd]
  · rfl

private theorem frame_congr_abs {N : ℕ} (r₁ r₂ : BitYSource.Rank.Request N) (m : AuxiliaryExecutedFrame.Mode)
    (rh₁ rh₂ : RiemannHypothesis) (grh₁ grh₂ : CharacterAbel.GRH)
    (child₁ child₂ : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (raw₁ raw₂ alg₁ alg₂ cand : ℕ)
    (hChild : child₁ = child₂)
    (hOnce : RelaxedTerminalReaderCm.onceReader r₁ m rh₁ grh₁ child₂ =
      RelaxedTerminalReaderCm.onceReader r₂ m rh₂ grh₂ child₂)
    (hRaw : raw₁ = raw₂) (hAlg : alg₁ = alg₂) :
    RelaxedTerminalReaderCm.frameReader r₁ m rh₁ grh₁ child₁ raw₁ alg₁ cand =
      RelaxedTerminalReaderCm.frameReader r₂ m rh₂ grh₂ child₂ raw₂ alg₂ cand := by
  subst hChild
  unfold RelaxedTerminalReaderCm.frameReader
  rw [hOnce, hRaw, hAlg]

private theorem request_got_congr {N : ℕ} (r₁ r₂ : BitYSource.Rank.Request N)
    (hs : r₁.s = r₂.s) (i : ℕ) :
    BitTape.Trial.got r₁ i = BitTape.Trial.got r₂ i := by
  have hPt : r₁.point i = r₂.point i := by
    unfold BitYSource.Rank.Request.point; rw [hs]
  have hV : (r₁.job i).v = (r₂.job i).v := by
    unfold BitYSource.Rank.Job.v BitYSource.Rank.Request.job; dsimp only; rw [hPt]
  unfold BitTape.Trial.got
  change ((BitYPublic.Floor.Rank.decoded (r₁.point i)).1.isSome && BitPrivatePointInput.rawTest (r₁.job i).v) =
    ((BitYPublic.Floor.Rank.decoded (r₂.point i)).1.isSome && BitPrivatePointInput.rawTest (r₂.job i).v)
  rw [hPt, hV]

private theorem request_task_congr {N : ℕ} (r₁ r₂ : BitYSource.Rank.Request N)
    (m : AuxiliaryExecutedFrame.Mode)
    (hs : r₁.s = r₂.s)
    (hp : r₁.params.p = r₂.params.p) (hy : r₁.params.y = r₂.params.y) (hY : r₁.params.Y = r₂.params.Y)
    (hRoom : r₁.params.room = r₂.params.room)
    (hBase : r₁.params.base = r₂.params.base) (hBad : r₁.params.bad = r₂.params.bad)
    (hNorm : ∀ v, BitPrivateInternalInput.norm r₁.F v = BitPrivateInternalInput.norm r₂.F v)
    (i : ℕ) :
    let t₁ := BitTape.Trial.Auxiliary.task r₁ (BitTape.Trial.Auxiliary.inside m) i
    let t₂ := BitTape.Trial.Auxiliary.task r₂ (BitTape.Trial.Auxiliary.inside m) i
    t₁.p = t₂.p ∧ t₁.y = t₂.y ∧ t₁.Y = t₂.Y ∧ t₁.a = t₂.a ∧ t₁.b = t₂.b ∧
    t₁.v = t₂.v ∧ t₁.room = t₂.room ∧ t₁.base = t₂.base ∧ t₁.bad = t₂.bad := by
  have hPt : r₁.point i = r₂.point i := by
    unfold BitYSource.Rank.Request.point; rw [hs]
  have hV : (r₁.job i).v = (r₂.job i).v := by
    unfold BitYSource.Rank.Job.v BitYSource.Rank.Request.job; dsimp only; rw [hPt]
  dsimp only [BitTape.Trial.Auxiliary.task]
  refine ⟨hp, hy, hY, ?_, ?_, hV, hRoom, hBase, hBad⟩
  · unfold BitTape.Trial.Auxiliary.left
    change BitTape.Trial.Auxiliary.divide
        ((r₁.point i).r * (r₁.job i).v.2 - (r₁.point i).Q * (r₁.job i).v.1)
        (if BitTape.Trial.Auxiliary.inside m then 1 else (r₁.point i).q) =
      BitTape.Trial.Auxiliary.divide
        ((r₂.point i).r * (r₂.job i).v.2 - (r₂.point i).Q * (r₂.job i).v.1)
        (if BitTape.Trial.Auxiliary.inside m then 1 else (r₂.point i).q)
    rw [hPt, hV]
  · unfold BitTape.Trial.Auxiliary.right
    change BitTape.Trial.Auxiliary.divide
        (BitPrivateInternalInput.norm r₁.F (r₁.job i).v)
        (if BitTape.Trial.Auxiliary.inside m then (r₁.point i).q else 1) =
      BitTape.Trial.Auxiliary.divide
        (BitPrivateInternalInput.norm r₂.F (r₂.job i).v)
        (if BitTape.Trial.Auxiliary.inside m then (r₂.point i).q else 1)
    rw [hPt, hV, hNorm]

/-- Two `RelaxedDispatchCm.Mount N` structures agreeing on `(rational, S, Q, r, d, F, bad, rh, grh)`
induce the exact same `RelaxedTerminalReaderCm.descendReader` (hence the same `rootReader` and
`WideReachedQueueBookCm.reader`). -/
private theorem descendReader_congr_aux {N : ℕ}
    (c₁ c₂ : RelaxedDispatchCm.Mount N)
    (hRat : c₁.rational = c₂.rational)
    (hS : c₁.source.S = c₂.source.S)
    (hQ : c₁.source.Q = c₂.source.Q)
    (hR : c₁.source.r = c₂.source.r)
    (hD : c₁.source.d = c₂.source.d)
    (hF : HEq c₁.source.F c₂.source.F)
    (hBad : c₁.source.bad = c₂.source.bad)
    (k : ℕ) :
    ∀ (m : AuxiliaryExecutedFrame.Mode) (rows : List BitAuxiliaryNumberSchedule.Frame),
      rows.length ≤ k →
      RelaxedTerminalReaderCm.descendReader c₁ m rows =
        RelaxedTerminalReaderCm.descendReader c₂ m rows := by
  have hNormEq : ∀ v, BitPrivateInternalInput.norm c₁.source.F v =
      BitPrivateInternalInput.norm c₂.source.F v := by
    have hNorm : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (F₁ : FieldIncidences.Form d₁)
        (F₂ : FieldIncidences.Form d₂), HEq F₁ F₂ → ∀ v,
        BitPrivateInternalInput.norm F₁ v = BitPrivateInternalInput.norm F₂ v := by
      intro d₁ d₂ hd F₁ F₂ hf v
      subst hd; cases eq_of_heq hf; rfl
    exact hNorm _ _ hD c₁.source.F c₂.source.F hF
  have hRawEq : c₁.field.raw = c₂.field.raw := by
    change FifthPrintedStoppedSource.rawFromInverse c₁.source.S.inverse N =
      FifthPrintedStoppedSource.rawFromInverse c₂.source.S.inverse N
    rw [hS]
  have hAlgEq : c₁.field.alg = c₂.field.alg := by
    change RoutedSourceTransaction.algebraicCap N c₁.source.S.inverse =
      RoutedSourceTransaction.algebraicCap N c₂.source.S.inverse
    rw [hS]
  induction k with
  | zero =>
    intro m rows hlen
    cases rows with
    | nil => rw [descend_nil_eq, descend_nil_eq]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro m rows hlen
    cases rows with
    | nil => rw [descend_nil_eq, descend_nil_eq]
    | cons R rest =>
      rw [descend_cons_eq, descend_cons_eq]
      have hChildEq :
          (fun (q : ℕ) (s : ZMod q) =>
            if ReachedAuxiliarySource.inPrimeInterval c₁.field.S.base c₁.field.S.first.child q then
              RelaxedTerminalReaderCm.descendReader c₁ (.internal q s) (BitTape.Public.lookup q rest)
            else .done .failed) =
          (fun (q : ℕ) (s : ZMod q) =>
            if ReachedAuxiliarySource.inPrimeInterval c₂.field.S.base c₂.field.S.first.child q then
              RelaxedTerminalReaderCm.descendReader c₂ (.internal q s) (BitTape.Public.lookup q rest)
            else .done .failed) := by
        funext q s
        change (if ReachedAuxiliarySource.inPrimeInterval c₁.source.S.base c₁.source.S.first.child q then _ else _) =
          (if ReachedAuxiliarySource.inPrimeInterval c₂.source.S.base c₂.source.S.first.child q then _ else _)
        rw [hS]
        split_ifs
        · exact ih (.internal q s) (BitTape.Public.lookup q rest)
            ((BitTape.Public.suffix q rest).length_le.trans (by simp at hlen; omega))
        · rfl
      have hStrip : (c₁.job R m rest).s = (c₂.job R m rest).s := by
        change BitTape.Public.Field.strip c₁.field R m = BitTape.Public.Field.strip c₂.field R m
        unfold BitTape.Public.Field.strip
        change BitPrivateBudgetedRank.Strip.mk m.prime c₁.source.S.height R.width c₁.source.Q c₁.source.r
          (LateAuxiliaryFloorRank.residue c₁.source.Q c₁.source.r m).val =
          BitPrivateBudgetedRank.Strip.mk m.prime c₂.source.S.height R.width c₂.source.Q c₂.source.r
          (LateAuxiliaryFloorRank.residue c₂.source.Q c₂.source.r m).val
        rw [hS, hQ, hR]
      have hBase : (c₁.job R m rest).params.base = (c₂.job R m rest).params.base := by
        change c₁.source.S.base = c₂.source.S.base; rw [hS]
      exact frame_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hChildEq
        (once_congr_abs _ _ _ hStrip
          (request_got_congr _ _ hStrip)
          (request_task_congr _ _ _ hStrip rfl hRat rfl rfl hBase hBad hNormEq)
          _ _ _ _ _)
        hRawEq hAlgEq

/-- Congruence of `WideReachedQueueBookCm.reader` across mounts with identical `(rational, S, Q, r, d, F, bad)`. -/
theorem wideReachedQueueReader_congr {N : ℕ}
    (c₁ c₂ : RelaxedDispatchCm.Mount N)
    (hRat : c₁.rational = c₂.rational)
    (hS : c₁.source.S = c₂.source.S)
    (hQ : c₁.source.Q = c₂.source.Q)
    (hR : c₁.source.r = c₂.source.r)
    (hD : c₁.source.d = c₂.source.d)
    (hF : HEq c₁.source.F c₂.source.F)
    (hBad : c₁.source.bad = c₂.source.bad)
    (ps : List ℕ) :
    WideReachedQueueBookCm.reader c₁ ps = WideReachedQueueBookCm.reader c₂ ps := by
  have hRoot : ∀ p : ℕ,
      RelaxedTerminalReaderCm.rootReader c₁ p = RelaxedTerminalReaderCm.rootReader c₂ p := by
    intro p
    unfold RelaxedTerminalReaderCm.rootReader
    change (if ReachedAuxiliarySource.inPrimeInterval c₁.source.S.base c₁.source.S.first.parent p then
      RelaxedTerminalReaderCm.descendReader c₁ (.source p) (c₁.source.S.first :: c₁.source.S.tail)
      else .done .failed) =
      (if ReachedAuxiliarySource.inPrimeInterval c₂.source.S.base c₂.source.S.first.parent p then
      RelaxedTerminalReaderCm.descendReader c₂ (.source p) (c₂.source.S.first :: c₂.source.S.tail)
      else .done .failed)
    rw [hS]
    split_ifs
    · exact descendReader_congr_aux c₁ c₂ hRat hS hQ hR hD hF hBad _ (.source p) _ le_rfl
    · rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [WideReachedQueueBookCm.reader, hRoot p, ih]

/-- Exact reader equality between Stage 3's mounted Wide resident (`WideDirectContextBlockCm.mounted`)
and Stage 3's analytic Wide mount (`wideMountConcrete`) on any `SetupOpened`! -/
theorem wideMounted_reader_eq_concrete
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {margin : ℚ} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (pos : 0 < u * v) (hDegWide : nWide (B column) (u * v) + 2 ≤ (u * v).size)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ) (wideRaw : T)
    (hWideRaw : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
      (.row setupOut.wide.leafWide) wideRaw)
    (ps : List ℕ) :
    WideReachedQueueBookCm.reader
      (WideDirectContextBlockCm.mounted (wideRates column margin)
        (concreteWideInput pos hDegWide setupOut rowCount wideRaw hWideRaw)) ps ≍
    WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v)
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide) ps := by
  have hQ : setupOut.wide.leafWide.Q = setupOut.wide.QWide := setupOut.wide.hleafWideQ
  have hR : setupOut.wide.leafWide.r = setupOut.wide.rWide := setupOut.wide.hleafWideR
  have hXs : setupOut.wide.leafWide.coefficients = setupOut.wide.xsWide := setupOut.wide.hleafWideCoeffs
  have hForm : setupOut.wide.leafWide.field =
      Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide := by
    obtain ⟨xs', _, hRes⟩ := SharedRootDrawCm.slot_reached setupOut.wide.hWideSlotRun
    have hFin : BitNumericalFieldSetup.finish (N := u * v)
        (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v)))
        (.row (setupOut.wide.QWide, setupOut.wide.rWide)) xs' = .row setupOut.wide.leafWide := by
      rw [BitNumericalFieldSetup.finish_eq]; exact hRes.symm
    unfold BitNumericalFieldSetup.finish at hFin
    cases hRun : BitNumericalFieldSetup.run (N := u * v) setupOut.wide.QWide setupOut.wide.rWide
        (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
          setupOut.wide.QWide setupOut.wide.rWide) xs' with
    | failed => simp [hRun] at hFin
    | factor _ _ => simp [hRun] at hFin
    | row F =>
      simp only [hRun, Outcome.row.injEq] at hFin
      have hXs' : xs' = setupOut.wide.xsWide := by
        have : setupOut.wide.leafWide.coefficients = xs' := by rw [← hFin]
        exact this.symm.trans hXs
      have hFeq : F = Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
          setupOut.wide.QWide setupOut.wide.rWide xs' := by
        unfold BitNumericalFieldSetup.run at hRun
        cases hg1 : BitNumericalRationalSetup.guard (setupOut.wide.QWide : ZMod (u * v)) with
        | error e =>
          rw [hg1] at hRun
          cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
        | ok u1 =>
          rw [hg1] at hRun
          dsimp only at hRun
          by_cases hNone : none ∈ xs'
          · simp only [ite_eq_left hNone] at hRun
            cases hRun
          · simp only [ite_eq_right hNone] at hRun
            by_cases hC1 : PhysicalFieldSetup.content (MainParentChildIncidences.tapeForm
                setupOut.wide.QWide setupOut.wide.rWide
                (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
                  setupOut.wide.QWide setupOut.wide.rWide) xs') = 1
            · simp only [ite_eq_left hC1] at hRun
              cases hg2 : BitNumericalRationalSetup.guard (N := u * v) _ with
              | error e =>
                rw [hg2] at hRun
                cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
              | ok u2 =>
                rw [hg2] at hRun
                dsimp only at hRun
                cases hg3 : BitNumericalRationalSetup.guard (N := u * v) _ with
                | error e =>
                  rw [hg3] at hRun
                  cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
                | ok u3 =>
                  rw [hg3] at hRun
                  exact (Outcome.row.inj hRun).symm
            · simp only [ite_eq_right hC1] at hRun
              split_ifs at hRun
      rw [← hFin, hFeq, hXs']
  apply heq_of_eq
  apply wideReachedQueueReader_congr
  · rfl
  · rfl
  · exact hQ
  · exact hR
  · rfl
  · exact heq_of_eq hForm
  · change (BitIntegerProbeCursor.numbers (u * v) (nWide (B column) (u * v))
        setupOut.wide.leafWide.field (LateUniformProbeFamily.width (u * v))).bad =
      (BitIntegerProbeCursor.numbers (u * v) (nWide (B column) (u * v))
        (Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
          setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide)
        (LateUniformProbeFamily.width (u * v))).bad
    rw [hForm]

/-- `PrivateCompletionMaskCm.covered` only inspects certificate primes (`c.1`), so `wideCerts`
coverage is completely independent of `(occurrence, ordinal)`. -/
theorem wideCerts_covered_ord_irrel {N : ℕ} (ps : List ℕ) (occ₁ ord₁ occ₂ ord₂ : ℕ)
    (outs : List (Outcome N Word)) (p : ℕ) :
    PrivateCompletionMaskCm.covered (CofinalWideFirstErasureCm.wideCerts ps occ₁ ord₁ outs) p =
      PrivateCompletionMaskCm.covered (CofinalWideFirstErasureCm.wideCerts ps occ₂ ord₂ outs) p := by
  unfold CofinalWideFirstErasureCm.wideCerts PrivateCompletionMaskCm.covered
  induction ps generalizing ord₁ ord₂ outs with
  | nil => rfl
  | cons q qs ih =>
    cases outs with
    | nil => rfl
    | cons o os =>
      simp only [WideReachedQueueArchiveCm.items, WideReachedQueueArchiveCm.certificates,
        List.filterMap_cons, WideReachedQueueArchiveCm.Item.cert]
      cases o with
      | failed => exact ih (ord₁ + 1) (ord₂ + 1) os
      | factor _ _ => exact ih (ord₁ + 1) (ord₂ + 1) os
      | row w =>
        simp only [PrivateCompletionMaskCm.find]
        by_cases hp : p = q
        · simp [hp]
        · simp only [hp, ite_false]
          exact ih (ord₁ + 1) (ord₂ + 1) os

/-- Therefore `SuccessfulDescendantMaskCm.mask` (and its `true`-count) on `WideCompletionGateCm.qualified`
is completely independent of `(occurrence, ordinal)` of `wideCerts` (allowing universal `phys.rowCount := 0`)! -/
theorem successfulDescendantMask_wideCerts_ord_irrel {N : ℕ}
    (main : List (Record N)) (ps : List ℕ) (occ₁ ord₁ occ₂ ord₂ : ℕ)
    (outs : List (Outcome N Word)) (narrow : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (lo hi : ℕ) :
    SuccessfulDescendantMaskCm.mask main
      (WideCompletionGateCm.qualified report
        (CofinalWideFirstErasureCm.wideCerts ps occ₁ ord₁ outs) narrow) lo hi =
    SuccessfulDescendantMaskCm.mask main
      (WideCompletionGateCm.qualified report
        (CofinalWideFirstErasureCm.wideCerts ps occ₂ ord₂ outs) narrow) lo hi := by
  have hCovEq : ∀ p : ℕ,
      PrivateCompletionMaskCm.covered
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts ps occ₁ ord₁ outs) narrow) p =
      PrivateCompletionMaskCm.covered
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts ps occ₂ ord₂ outs) narrow) p := by
    intro p
    unfold WideCompletionGateCm.qualified WideCompletionGateCm.eligible
    split_ifs
    · rfl
    · have hApp : ∀ (a b : List PrivateCompletionMaskCm.Certificate),
          PrivateCompletionMaskCm.covered (a ++ b) p =
            (PrivateCompletionMaskCm.covered a p || PrivateCompletionMaskCm.covered b p) := by
        intro a b
        induction a with
        | nil => simp [PrivateCompletionMaskCm.covered, PrivateCompletionMaskCm.find]
        | cons c cs ih =>
          by_cases hp : p = c.1
          · simp [PrivateCompletionMaskCm.covered, PrivateCompletionMaskCm.find, hp]
          · simp only [PrivateCompletionMaskCm.covered, PrivateCompletionMaskCm.find, List.cons_append,
              ite_eq_right hp] at ih ⊢
            exact ih
      rw [hApp, hApp, wideCerts_covered_ord_irrel ps occ₁ ord₁ occ₂ ord₂ outs p]
  unfold SuccessfulDescendantMaskCm.mask DescendantMaskCountCm.decisions
  congr 1
  apply List.map_congr_left
  intro ks _
  congr 1
  funext p
  exact hCovEq p

/-- Every completed `CofinalIdealPrivatePrefixCm.screens` read produces a chronological list of
`ScheduledPrivateTraceCm.Visit seed` together with `CappedPrivateDescendantSlotCm.Row (u * v)` rows
matching `h.rows`, `fromVisits`, and the exact `endpoint.a < u * v` bound! -/
theorem screens_complete_visits_and_rows
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (seed : KalaiClassLaw.Reduced (u * v)) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced (u * v))
      (hist0 : History) (bits after : List Bool) (hEnd : History),
      (screens rh cg seed draws hist0).read bits = some (.complete hEnd, after) →
      ∃ (visits : List (ScheduledPrivateTraceCm.Visit seed))
        (rows : List (Row (u * v))),
        visits.map ScheduledPrivateTraceCm.Visit.draw = List.ofFn draws ∧
        hist0.after visits = hEnd ∧
        rows.map (fun r => FullPrivateParityCm.augmented r.retained) =
          NumericFullPrivateTraceCm.rows visits ∧
        rows.map Row.retained = ScheduledPrivateTraceCm.kept visits ∧
        ∀ r ∈ rows, r.original.endpoint.a ≤ u * v := by
  intro n
  induction n with
  | zero =>
    intro draws hist0 bits after hEnd hRead
    simp only [screens, Reader.read, Option.some.injEq, Prod.mk.injEq,
      CofinalIdealPrivatePrefixCm.Result.complete.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    exact ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | succ n ih =>
    intro draws hist0 bits after hEnd hRead
    simp only [screens] at hRead
    cases hEp : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d =>
      rw [hEp] at hRead
      simp [Reader.read] at hRead
    | accepted row0 =>
      rw [hEp] at hRead
      dsimp only at hRead
      by_cases hPos0 : 0 < row0.endpoint.a
      · rw [dite_eq_left hPos0, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
        obtain ⟨reply0, mid, hScr0, hRest⟩ := hRead
        obtain ⟨vTail, rTail, hvDraws, hvHist, hrAug, hrRet, hrFit⟩ :=
          ih (fun i => draws i.succ) (hist0.record row0 reply0) mid after hEnd hRest
        have hRow0Le : row0.endpoint.a ≤ u * v := by
          have hDiscEq : KalaiClassLaw.disc (u * v) = PrivateChronological.orderDisc u v := by
            unfold KalaiClassLaw.disc PrivateChronological.orderDisc; push_cast; ring
          let seedO : KalaiAcceptedIdeal.Accepted (PrivateChronological.orderDisc u v) := hDiscEq ▸ seed
          let drawO : KalaiAcceptedIdeal.Accepted (PrivateChronological.orderDisc u v) := hDiscEq ▸ draws 0
          obtain ⟨Y, hY, _, _, _, _, _⟩ :=
            PrivateCanonicalProduct.exactEndpoint (PrivateChronological.orderNegative (u := u) (v := v)) seedO drawO
          have hStep : PrivateChronological.stepCore (u * v) (PrivateChronological.orderDisc u v)
              (.ofAccepted seedO) (.ofAccepted drawO) = .accepted row0 := by
            have h1 : PrivateChronological.stepCore (u * v) (KalaiClassLaw.disc (u * v))
                (.ofAccepted seed) (.ofAccepted (draws 0)) = .accepted row0 := hEp
            have hOf : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (x : KalaiAcceptedIdeal.Accepted d₁),
                PrivateCanonicalProduct.PairCode.ofAccepted (h ▸ x) =
                  PrivateCanonicalProduct.PairCode.ofAccepted x := by
              intro d₁ d₂ h x; subst h; rfl
            dsimp only [seedO, drawO]
            rw [hOf hDiscEq seed, hOf hDiscEq (draws 0), ← hDiscEq]
            exact h1
          unfold PrivateChronological.stepCore at hStep
          cases hG1 : PrivateChronological.guard (u * v) drawO.a with
          | some d =>
            change (match PrivateChronological.guard (u * v) drawO.a with
              | some d => _ | none => _) = _ at hStep
            rw [hG1] at hStep; cases hStep
          | none =>
            change (match PrivateChronological.guard (u * v) drawO.a with
              | some d => _ | none => _) = _ at hStep
            rw [hG1] at hStep; dsimp only at hStep
            rw [hY] at hStep
            cases hG2 : PrivateChronological.guard (u * v) Y.a with
            | some d =>
              change (match PrivateChronological.guard (u * v) Y.a with
                | some d => _ | none => _) = _ at hStep
              rw [hG2] at hStep; cases hStep
            | none =>
              change (match PrivateChronological.guard (u * v) Y.a with
                | some d => _ | none => _) = _ at hStep
              rw [hG2] at hStep
              have hEqRow := PrivateChronological.Slot.accepted.inj hStep
              have hEndEq : row0.endpoint = .ofAccepted Y := congrArg PrivateChronological.Row.endpoint hEqRow.symm
              rw [hEndEq]
              have hCastA : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (x : KalaiAcceptedIdeal.Accepted d₁),
                  (h ▸ x).a = x.a := by
                intro d₁ d₂ h x; subst h; rfl
              let hYRed : KalaiAcceptedIdeal.Accepted (KalaiClassLaw.disc (u * v)) := hDiscEq.symm ▸ Y
              have hYA : (PrivateCanonicalProduct.PairCode.ofAccepted Y).a = hYRed.a :=
                (hCastA hDiscEq.symm Y).symm
              rw [hYA]
              exact (reduced_a_lt_mul (hYRed : KalaiClassLaw.Reduced (u * v))).le
        have hFoldFit : ∀ (es : List (SparseParityRuns.Entry MultiFieldAlignmentCm.Column)) (e),
            e ∈ es → e.1.code.size ≤ es.foldr (fun e acc => max e.1.code.size acc) 0 := by
          intro es e he
          induction es with
          | nil => cases he
          | cons hd tl iht =>
            rcases List.mem_cons.mp he with rfl | htl
            · exact le_max_left _ _
            · exact (iht htl).trans (le_max_right _ _)
        cases reply0 with
        | none =>
          let v0 : ScheduledPrivateTraceCm.Visit seed :=
            ⟨0, 0, MainPrivateScreenScan.zeroCounts, draws 0, row0, hEp, hPos0, hRow0Le,
              none, 0, fun _ h => nomatch h⟩
          have hDrawsCons : (v0 :: vTail).map ScheduledPrivateTraceCm.Visit.draw = List.ofFn draws := by
            rw [List.map_cons, hvDraws, List.ofFn_succ]
          refine ⟨v0 :: vTail, rTail, hDrawsCons, hvHist, ?_, ?_, hrFit⟩
          · rw [hrAug]
            rfl
          · rw [hrRet]
            rfl
        | some st =>
          let pWidth : ℕ :=
            (TenScreenPrivateParityCm.entries st.factors).foldr (fun e acc => max e.1.code.size acc) 0
          let v0 : ScheduledPrivateTraceCm.Visit seed :=
            ⟨0, 0, MainPrivateScreenScan.zeroCounts, draws 0, row0, hEp, hPos0, hRow0Le,
              some st, pWidth, fun _ hEq e he => by
                cases Option.some.inj hEq
                exact hFoldFit _ e he⟩
          have hDrawsCons : (v0 :: vTail).map ScheduledPrivateTraceCm.Visit.draw = List.ofFn draws := by
            rw [List.map_cons, hvDraws, List.ofFn_succ]
          have hScan0 : ConfigurablePrivateScreensCm.scan rh cg (u * v)
              (List.ofFn (TenScreenNumericCm.window (u * v)))
              (MainPrivateScreenReports.initial row0.endpoint.a hPos0) bits = some (some st, mid) := by
            rw [← ConfigurablePrivateScreenReaderCm.scan_eq]
            exact hScr0
          let newRow : Row (u * v) := Row.fromScreen rh cg row0 hScan0
          refine ⟨v0 :: vTail, newRow :: rTail, hDrawsCons, hvHist, ?_, ?_, ?_⟩
          · rw [List.map_cons, hrAug]
            rfl
          · rw [List.map_cons, hrRet]
            rfl
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | htl
            · exact hRow0Le
            · exact hrFit r htl
      · rw [dite_eq_right hPos0] at hRead
        simp [Reader.read] at hRead

/-- Reversed peeling chain from `room.valid` & `room.encoded` yields `ContiguousBandJobs`
from `wideTop (u * v)` down to `alphabet kappa_u room.narrow (u * v)`! -/
private theorem contiguousBandJobs_of_chain
    {B A : ℚ} {margin : ℝ} {baseCoeff : ScaleBandJobCm.Coefficient}
    (q : Stage3NumericMountCm.Query) :
    ∀ {loR hiR : ℝ} (chain : List RationalPeelingPlanCm.Step)
      (specs : List ScaleBandJobCm.Spec),
      CoppersmithUnaryPeeling.PeelingChainValidAt B Coppersmith.kappa_u Coppersmith.eta_copp
        margin (chain.map RationalPeelingPlanCm.Step.real) loR hiR →
      List.Forall₂ (CofinalCommonBaseCm.carriesWithBase B A baseCoeff) chain.reverse specs →
      ContiguousBandJobs
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u loR q.N)
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u hiR q.N)
        (specs.map (ExactAuxJobCodecCm.job q)) := by
  intro loR hiR chain
  induction chain generalizing loR hiR with
  | nil =>
    intro specs hValid hEnc
    cases hEnc with
    | nil =>
      have hEq : loR = hiR := hValid
      subst hEq
      exact .nil
  | cons st rest ih =>
    intro specs hValid hEnc
    obtain ⟨hLoEq, hStepValid, hRestValid⟩ := hValid
    rw [List.reverse_cons] at hEnc
    have hSplit : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {a : α} {ys : List β},
        List.Forall₂ R (xs ++ [a]) ys →
        ∃ ys1 y, ys = ys1 ++ [y] ∧ List.Forall₂ R xs ys1 ∧ R a y := by
      intro α β R xs a
      induction xs with
      | nil =>
        intro ys h
        cases h with
        | cons h1 h2 =>
          cases h2
          exact ⟨[], _, rfl, .nil, h1⟩
      | cons x xs' ihx =>
        intro ys h
        cases h with
        | cons h1 h2 =>
          obtain ⟨ys1, y, rfl, hFor, ha⟩ := ihx h2
          exact ⟨_ :: ys1, y, rfl, .cons h1 hFor, ha⟩
    obtain ⟨specsHead, spLast, rfl, hForHead, hCarr⟩ := hSplit hEnc
    obtain ⟨oldSpec, hOld, rfl⟩ := hCarr
    have hRestCont := ih specsHead hRestValid hForHead
    have hMono :
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (st.lower : ℝ) q.N ≤
          AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (st.upper : ℝ) q.N := by
      have hLt : (st.lower : ℝ) ≤ (st.upper : ℝ) := hStepValid.2.1.le
      have hkPos : (0 : ℝ) < Coppersmith.kappa_u := by linarith [Coppersmith.kappa_u_bounds.1]
      unfold AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits
      exact Nat.pow_le_pow_right (by decide)
        (Nat.ceil_mono (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLt (Nat.cast_nonneg _)) hkPos.le))
    have hJobLo : (ExactAuxJobCodecCm.job q (CofinalCommonBaseCm.widened baseCoeff oldSpec)).lower =
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u loR q.N := by
      change ExactAuxJobCodecCm.alphabet q oldSpec.targetLower = _
      rw [ExactAuxJobCodecCm.alphabet_exact]
      have hv : ((oldSpec.targetLower.numerator : ℝ) / oldSpec.targetLower.denominator) = (st.lower : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hOld.1
        simpa only [RationalBandSpecsCm.value, Rat.cast_div, Rat.cast_natCast] using this
      have hLoR : (st.lower : ℝ) = loR := hLoEq
      rw [hv, hLoR]
    have hJobHi : (ExactAuxJobCodecCm.job q (CofinalCommonBaseCm.widened baseCoeff oldSpec)).upper =
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (st.upper : ℝ) q.N := by
      change ExactAuxJobCodecCm.alphabet q oldSpec.targetUpper = _
      rw [ExactAuxJobCodecCm.alphabet_exact]
      have hv : ((oldSpec.targetUpper.numerator : ℝ) / oldSpec.targetUpper.denominator) = (st.upper : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hOld.2.1
        simpa only [RationalBandSpecsCm.value, Rat.cast_div, Rat.cast_natCast] using this
      rw [hv]
    have hLastDesc :
        (ExactAuxJobCodecCm.job q (CofinalCommonBaseCm.widened baseCoeff oldSpec)).lower ≤
        (ExactAuxJobCodecCm.job q (CofinalCommonBaseCm.widened baseCoeff oldSpec)).upper := by
      have hLoR : (st.lower : ℝ) = loR := hLoEq
      rw [hJobLo, hJobHi, ← hLoR]; exact hMono
    have hApp : ∀ {b1 b2 b3 : ℕ} {js₁ js₂ : List Job},
        ContiguousBandJobs b2 b3 js₁ →
        ContiguousBandJobs b1 b2 js₂ →
        ContiguousBandJobs b1 b3 (js₁ ++ js₂) := by
      intro b1 b2 b3 js₁ js₂ h1 h2
      induction h1 with
      | nil => exact h2
      | cons j js hd _ ih1 => exact .cons j (js ++ js₂) hd ih1
    rw [List.map_append, List.map_singleton]
    exact hApp hRestCont
      (hJobHi ▸ .cons (ExactAuxJobCodecCm.job q (CofinalCommonBaseCm.widened baseCoeff oldSpec)) []
        hLastDesc (hJobLo ▸ .nil))

/-- Exact `ContiguousBandJobs` + top/bottom endpoint theorem for `stockAuxPlan` descending jobs! -/
theorem stockAuxPlan_contiguous_bands
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (descEq : column.descending = room.parameters.descending)
    {firstJob : Job} {restJobs : List Job}
    (hJobs : ExactAuxJobListCm.jobs (stockAuxPlan column margin N pos).numeric
      (stockAuxPlan column margin N pos).bands = firstJob :: restJobs) :
    firstJob.upper = wideTop N ∧
    firstJob.lower ≤ firstJob.upper ∧
    ContiguousBandJobs
      (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N)
      firstJob.lower restJobs := by
  have hCont := contiguousBandJobs_of_chain (stockAuxPlan column margin N pos).numeric
    room.chain room.parameters.descending room.valid room.encoded
  have hMapEq : room.parameters.descending.map
      (ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric) = firstJob :: restJobs := by
    rw [← descEq]; exact hJobs
  rw [hMapEq] at hCont
  change ContiguousBandJobs
    (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N)
    (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N)
    (firstJob :: restJobs) at hCont
  generalize hTop : AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N = topVal at hCont
  cases hCont with
  | cons _ _ hDesc hRest =>
    refine ⟨hTop.symm, hDesc, hRest⟩

/-! ### Section 2. Explicit Stage-2 `mPrepExplicit` & Full Stage 1–4 Port Preservation -/

/-- Explicit post-Stage-2 `mPrep` store constructed directly from `mRec`, `outPrelude'`, and
`(completed, numbered)` via `CofinalOversampleMainTrimCm` + `CofinalHistoryResidentMountCm` +
`CofinalHistoryJobsMountCm` + `CofinalWidePortsMountCm` + `CofinalPrepareReceiptsCm`! -/
@[expose] def mPrepExplicit {N : ℕ}
    (mRec : Store Tape Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N)) :
    Store Tape Cell :=
  let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
  let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
  let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  let mTrim := CofinalOversampleMainTrimCm.installed mRec newSigned newReceipt
  let sSetup := preludeSetupBank outPrelude
  let seedFirst := initialSeedFirst newReceipt
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (firstJob :: restJobs) [] [] []
  let historyFirst := HistoryDemandEmitCm.surveyState
    (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] firstJob restJobs [] [] [] [] [] false) [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
  let mWide := CofinalWidePortsMountCm.installed mHist q.N rowCount
  CofinalPrepareReceiptsCm.prepared mWide ⟨q, lo, hi⟩

private theorem historyOut_off (m : Store Tape Cell) (h : Store CofinalHistoryJobsMountCm.History Cell)
    (p : Tape) (hOff : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p) :
    CofinalHistoryJobsMountCm.historyOut m h p = m p :=
  overlay_off history m h (injection_off CofinalHistoryJobsMountCm.historyAt _ hOff)

private theorem loadedWith_off (m : Store Tape Cell) (r : Store CofinalHistoryJobsMountCm.Runtime Cell)
    (p : Tape) (hOff : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p) :
    CofinalHistoryJobsMountCm.loadedWith m r p = m p :=
  overlay_off runtime m r (injection_off CofinalHistoryJobsMountCm.runtimeAt _ hOff)

/-- Any Stage-1 `.inr (.inl q)` port not among `{driverSignedAt, driverHistoryAt, driverWideAt}`
survives untouched from `mRec` onto `mPrepExplicit`! -/
theorem mPrepExplicit_preserves_inr_inl {N : ℕ}
    (mRec : Store Tape Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (p : CofinalWinningDriverCm.Main)
    (hNeS : (Sum.inr (.inl p) : Tape) ≠ CofinalOversampleMainTrimCm.driverSignedAt) :
    mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
      (.inr (.inl p)) = mRec (.inr (.inl p)) := by
  unfold mPrepExplicit
  rw [CofinalPrepareReceiptsCm.prepared_other _ ⟨q, lo, hi⟩
    (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    (by nofun) (by nofun) (by nofun) (by nofun)]
  unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
  rw [historyOut_off _ _ _ (fun _ h => by cases h),
      loadedWith_off _ _ _ (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ true (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ false (fun _ h => by cases h)]
  unfold CofinalOversampleMainTrimCm.installed
  rw [ite_eq_right hNeS, ite_eq_right (by rintro (h | h) <;> cases h)]

/-- Any untouched Stage-4 `recoveryAt (.inr r)` port (disjoint from the Stage-2 prepared ports)
evaluates to `[]` on `mPrepExplicit` whenever `mRec` is `overlay receipt (overlay main (searchStart _) _) _`! -/
theorem mPrepExplicit_blank_recovery_inr {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (r : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape)
    (h1 : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverSigned)
    (h2 : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.stockReceipt)
    (h3 : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverQuota)
    (h4 : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalWinningSurveyMountCm.maskAt)
    (h5 : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt) :
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
    mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
      (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) = [] := by
  intro mS mRec
  unfold mPrepExplicit
  rw [CofinalPrepareReceiptsCm.prepared_other _ ⟨q, lo, hi⟩
    h1 h2 h3 (by nofun) h4 (by nofun) (by nofun) (by nofun) h5]
  unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
  rw [historyOut_off _ _ _ (fun _ h => by cases h),
      loadedWith_off _ _ _ (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ true (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ false (fun _ h => by cases h)]
  unfold CofinalOversampleMainTrimCm.installed
  rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
  have hRecEq : mRec (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mS (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    dsimp only [mRec]
    unfold CofinalPrepareReceiptsCm.recoveryAt
    rw [overlay_at receipt mS _
      (i := .inr (.inr (.inl (NarrowWideFactorMountCm.tailAt (.inr r))))) rfl]
    unfold CofinalMainReceiptMountCm.installed
    rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  rw [hRecEq]
  dsimp only [mS]
  have hOffM : CofinalWinningDriverCm.main.fromSlot (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) = none := by
    cases hf : CofinalWinningDriverCm.main.fromSlot (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) with
    | none => rfl
    | some j =>
      have hb := CofinalWinningDriverCm.main.backward _ _ hf
      have hne : CofinalWinningDriverCm.mainPort j ≠ CofinalPrepareReceiptsCm.recoveryAt (.inr r) := by
        unfold CofinalWinningDriverCm.mainPort publicOrPrivate
        split_ifs <;> nofun
      exact (hne (Option.some.inj hb)).elim
  rw [overlay_off _ _ _ hOffM]
  rfl

/-- Helper: `CofinalOddNarrowRunCm.returned` + `afterNarrowRules` + `afterNarrowRecipes` + `mirrored`
all preserve any `CofinalPrepareReceiptsCm.recoveryAt (.inr r)` port disjoint from
`{wideAt, narrowAt, recipeSource}`! -/
theorem stage3_postNarrow_preserves_recovery_inr
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi)
    (r : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape)
    (hNeWide : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.wideAt)
    (hNeNar : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.narrowAt)
    (hNeRec : CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := CofinalOddNarrowRunCm.returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
  intro mWide mMir mInst mNar mSrc
  have h1 := mirrored_other mSrc (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) hNeWide
  have h2 : mSrc (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      afterNarrowRules mNar base firstM laterM (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
    exact ite_eq_right hNeRec
  have h3 : afterNarrowRules mNar base firstM laterM (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mNar (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    unfold afterNarrowRules CofinalWidePortsMountCm.write
    exact ite_eq_right hNeNar
  have h4 : mNar (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mInst (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    refine returned_other mInst doneNarrow _ ?_ ?_
    · intro i
      unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate
      split_ifs <;> nofun
    · intro i
      unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate
      split_ifs <;> nofun
  have h5 : mInst (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    unfold mInst CofinalWideUniformDemandAppendCm.write
    exact ite_eq_right (by nofun)
  have h6 : mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mWide (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    unfold mMir CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h7 : mWide (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold finishPort publicOrPrivate
    split_ifs
    · nofun
    · intro h
      have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
      cases i <;> cases h'
  rw [h1, h2, h3, h4, h5, h6, h7]

/-! ### Section 3. Stage-4 `mMix` Erasure Alignment & `postScan2MirroredStore` Port Discharges -/

open private same_finish from CompactCheckedEpilogueCm

private theorem bits_low_zero_eq_replicate (w : ℕ) :
    BitTape.bits (BitTape.low 0 w) = List.replicate w (.bit false) := by
  have go : ∀ d r, BitTape.bits (BitTape.digits 0 d r) = List.replicate r (.bit false) := by
    intro d r
    induction r generalizing d with
    | zero => rfl
    | succ r ih =>
      simp only [BitTape.digits, BitTape.bits, Nat.zero_testBit, List.map_cons, List.replicate_succ]
      exact congrArg (List.cons (Cell.bit false)) (ih (d + 1))
  exact go 0 w

/-- Determinism of zero-coin `Draw.Block.Exec`: two zero-coin executions of the same `Draw.Block`
from the same starting store must terminate at identical output stores. -/
theorem drawBlock_exec_zero_unique {I : Type} {B : Draw.Block I} {m s₁ s₂ : Store I Cell}
    {w₁ w₂ : ℕ} (h₁ : B.Exec m s₁ [] w₁) (h₂ : B.Exec m s₂ [] w₂) : s₁ = s₂ := by
  have hFill : Block.fill B.Aux s₁ = Block.fill B.Aux s₂ :=
    same_finish B.rule B.done B.stopped h₁ h₂
  funext i
  exact congrFun hFill (.inl i)

private theorem finishPort_inj : Function.Injective finishPort := by
  intro a b same
  have h := CofinalWinningDriverCm.finish.forward a (finishPort b) (congrArg some same)
  have j := CofinalWinningDriverCm.finish.forward b (finishPort b) rfl
  exact Option.some.inj (h.symm.trans j)

private theorem finishPort_inr_inl_nonCompact (p : NarrowWideFactorMountCm.Tape)
    (hNonC : ∀ i : Compact.Stack, p ≠ NarrowWideFactorMountCm.compactAt i) :
    finishPort (.inr (.inl p)) = .inr (.inr (.inr (.inl p))) := by
  unfold finishPort publicOrPrivate
  have hNot : ¬ ∃ i : Compact.Stack,
      CofinalNarrowWideStageCm.compactAt i = (.inr (.inl p) : CofinalNarrowWideStageCm.Tape) := by
    rintro ⟨i, hi⟩
    exact hNonC i (Sum.inl.inj (Sum.inr.inj hi)).symm
  rw [dite_eq_right hNot]

private theorem finishPort_inr_inr (p : WideEnumeratedContextWireCm.Port) :
    finishPort (.inr (.inr p)) = .inr (.inr (.inr (.inr p))) := by
  unfold finishPort publicOrPrivate
  have hNot : ¬ ∃ i : Compact.Stack,
      CofinalNarrowWideStageCm.compactAt i = (.inr (.inr p) : CofinalNarrowWideStageCm.Tape) := by
    rintro ⟨i, hi⟩; cases hi
  rw [dite_eq_right hNot]

private theorem view_tailAt_inl (m : Store Tape Cell) (r : Bands) :
    CofinalNativeResumeCm.view m (NarrowWideFactorMountCm.tailAt (.inl r)) =
      m (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) := by
  change m (finishPort (.inr (.inl (NarrowWideFactorMountCm.tailAt (.inl r))))) = _
  rw [finishPort_inr_inl_nonCompact _ (fun _ h => by cases h)]
  rfl

private theorem view_tailAt_inr_inl (m : Store Tape Cell) (r : WideQualifiedMaskCm.Port) :
    CofinalNativeResumeCm.view m (NarrowWideFactorMountCm.tailAt (.inr (.inl r))) =
      m (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl r))) := by
  change m (finishPort (.inr (.inl (NarrowWideFactorMountCm.tailAt (.inr (.inl r)))))) = _
  rw [finishPort_inr_inl_nonCompact _ (fun _ h => by cases h)]
  rfl

private theorem view_wideAt (m : Store Tape Cell) (w : NarrowWideFactorMountCm.Wide) :
    CofinalNativeResumeCm.view m (NarrowWideFactorMountCm.wideAt w) =
      m (.inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt w))))) := by
  change m (finishPort (.inr (.inl (NarrowWideFactorMountCm.wideAt w)))) = _
  rw [finishPort_inr_inl_nonCompact _ (fun _ h => by cases h)]

private theorem recoveryAt_inj : Function.Injective CofinalPrepareReceiptsCm.recoveryAt := by
  intro a b h
  unfold CofinalPrepareReceiptsCm.recoveryAt NarrowWideFactorMountCm.tailAt at h
  exact Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))))

private theorem recoveryAt_mask_not_mem_installed (p : WideQualifiedMaskCm.Mask)
    (h1 : p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl false)))))))
    (h2 : p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl true)))))))
    (h3 : p ≠ .inl (.inr (.inl (.inr (.inl .ctx)))))
    (h4 : p ≠ .inl (.inr (.inl (.inl (.inr (.inr .counter))))))
    (h5 : p ≠ .inl (.inr (.inl (.inl (.inl (.inl (.inr (.inl .ctx)))))))) :
    ∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ q := by
  intro q hq
  simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro hEq; have hR := recoveryAt_inj hEq
  all_goals first
    | exact h1 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hR)))
    | exact h2 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hR)))
    | exact h3 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hR)))
    | exact h4 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hR)))
    | exact h5 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hR)))
    | cases hR

private theorem recoveryAt_demand_not_mem_installed (p : WideQualifiedMaskCm.Demand) :
    ∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p)))) ≠ q := by
  intro q hq
  simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro hEq; have hR := recoveryAt_inj hEq; exact absurd hR (by nofun))

private theorem recoveryAt_inl_not_mem_installed (r : Bands) :
    ∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inl r) ≠ q := by
  intro q hq
  simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro hEq; have hR := recoveryAt_inj hEq; cases hR)

private theorem narrowPort_not_mem_installed (i : NarrowTwoPassCommitCm.Tape) :
    ∀ q ∈ installedWrittenPorts, CofinalOddNarrowRunCm.narrowPort i ≠ q := by
  intro q hq
  simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun

/-- Exact `maskStoreOfMix mMix = WideQualifiedMaskCm.startRadix band w [] []` alignment from
Stage-2's `hMaskWalkCtxAt`, `mPrepExplicit_blank_recovery_inr`, `stage3_postNarrow_preserves_recovery_inr`,
and Stage-4's 5 radix-boot ports (`queryWidth`, `queryZeros`, `tableWidth`, `regroupZeros`, `queryContext`). -/
theorem mMix_maskStore_eq_startRadix {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (base accCount w : ℕ)
    (mMix : Store Tape Cell)
    (hOther : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore d base accCount p)
    (hMaskWalkCtx : mPrep CofinalPrepareReceiptsCm.maskWalkCtxAt = tape T.nil)
    (hBlankMaskPrep : ∀ p : WideQualifiedMaskCm.Mask,
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      (∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ q) →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) = [])
    (hQW : mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num w))
    (hQZ : mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate w (.bit false))
    (hTW : mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num w))
    (hRZ : mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate w (.bit false))
    (hQC : mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true]) :
    maskStoreOfMix mMix =
      WideQualifiedMaskCm.startRadix
        (fun i => NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i))
        w [] [] := by
  have hPresMask : ∀ (p : WideQualifiedMaskCm.Mask),
      (∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ q) →
      mMix (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) =
        mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) := by
    intro p hp
    rw [hOther _ hp]
    unfold postScan2MirroredStore
    rw [hMInst]
    exact stage3_postNarrow_preserves_recovery_inr mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) base accCount
      d.firstMulti d.laterMulti (.inl (.inl p)) (by nofun) (by nofun) (by nofun)
  have hBlankAt : ∀ (p : WideQualifiedMaskCm.Mask),
      p ≠ .inr (.inl .ctx) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl false)))))) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl true)))))) →
      p ≠ .inl (.inr (.inl (.inr (.inl .ctx)))) →
      p ≠ .inl (.inr (.inl (.inl (.inr (.inr .counter))))) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inl (.inr (.inl .ctx))))))) →
      mMix (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) = [] := by
    intro p h0 h1 h2 h3 h4 h5
    have hq := recoveryAt_mask_not_mem_installed p h1 h2 h3 h4 h5
    have h0' : CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt :=
      fun hEq => h0 (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (recoveryAt_inj hEq))))
    exact (hPresMask p hq).trans (hBlankMaskPrep p h0' hq)
  have hGoalBlank : ∀ (p : WideQualifiedMaskCm.Mask),
      maskStoreOfMix mMix p = CofinalNativeResumeCm.view mMix (NarrowWideFactorMountCm.tailAt (.inr (.inl (.inl p)))) →
      WideQualifiedMaskCm.startRadix
        (fun i => NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i))
        w [] [] p = [] →
      p ≠ .inr (.inl .ctx) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl false)))))) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inr (.inl true)))))) →
      p ≠ .inl (.inr (.inl (.inr (.inl .ctx)))) →
      p ≠ .inl (.inr (.inl (.inl (.inr (.inr .counter))))) →
      p ≠ .inl (.inr (.inl (.inl (.inl (.inl (.inr (.inl .ctx))))))) →
      maskStoreOfMix mMix p =
        WideQualifiedMaskCm.startRadix
          (fun i => NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i))
          w [] [] p := by
    intro p hLhs hRhs h0 h1 h2 h3 h4 h5
    rw [hLhs, view_tailAt_inr_inl, hRhs]
    exact hBlankAt p h0 h1 h2 h3 h4 h5
  funext p
  rcases p with (live | (walkP | (gateP | (cntP | uP))))
  · rcases live with (bandP | (radP | uLive))
    · rfl
    · rcases radP with (compP | tabP)
      · rcases compP with (dqP | (lkpP | regP))
        · rcases dqP with (pcmP | (wbP | uDQ))
          · rcases pcmP with (capP | (wpP | uPCM))
            · exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
            · cases wpP with
              | ctx => exact (view_tailAt_inr_inl mMix _).trans hQC
              | _ => exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
            · cases uPCM
              exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
          · cases wbP with
            | false => exact (view_tailAt_inr_inl mMix _).trans hQW
            | true =>
              refine (view_tailAt_inr_inl mMix _).trans (hQZ.trans ?_)
              change List.replicate w (Cell.bit false) = BitTape.bits (List.replicate w false)
              simp [BitTape.bits]
          · cases uDQ
            exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
        · cases lkpP <;> exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
        · cases regP with
          | counter => exact (view_tailAt_inr_inl mMix _).trans (hRZ.trans (bits_low_zero_eq_replicate w).symm)
          | _ => exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      · rcases tabP with (twP | tabRest)
        · cases twP with
          | ctx => exact (view_tailAt_inr_inl mMix _).trans hTW
          | _ => exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
        · cases tabRest <;> exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · cases uLive
      exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · cases walkP with
    | ctx =>
      have h1 := hPresMask (.inr (.inl .ctx))
        (recoveryAt_mask_not_mem_installed _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun))
      exact (view_tailAt_inr_inl mMix _).trans (h1.trans hMaskWalkCtx)
    | _ => exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · cases gateP <;> exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · cases cntP <;> exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · cases uP
    exact hGoalBlank _ rfl rfl (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)

/-- Exact `requestsStoreOfMix mMix = WideErasureUseCm.initialRequests N commonLo (fun i => requestsStoreOfMix mMix (.inl i))`
alignment from Stage-2's `hMaskSurveyAt` and blank untouched `WideMainDemandCm.Port`s! -/
theorem mMix_requestsStore_eq_initialRequests {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (base accCount commonLo : ℕ)
    (mMix : Store Tape Cell)
    (hOther : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore d base accCount p)
    (hMaskSurvey : mPrep CofinalWinningSurveyMountCm.maskAt =
      tape (Survey.state (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (hBlankReqPrep : ∀ p : WideQualifiedMaskCm.Demand,
      (∀ i, p ≠ .inl i) →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p)))) ≠ CofinalWinningSurveyMountCm.maskAt →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) = []) :
    requestsStoreOfMix mMix =
      WideErasureUseCm.initialRequests N commonLo (fun i => requestsStoreOfMix mMix (.inl i)) := by
  have hPresReq : ∀ (p : WideQualifiedMaskCm.Demand),
      mMix (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) =
        mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) := by
    intro p
    rw [hOther _ (recoveryAt_demand_not_mem_installed p)]
    unfold postScan2MirroredStore
    rw [hMInst]
    exact stage3_postNarrow_preserves_recovery_inr mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) base accCount
      d.firstMulti d.laterMulti (.inl (.inr (.inl p))) (by nofun) (by nofun) (by nofun)
  have hReqView : ∀ (p : WideQualifiedMaskCm.Demand),
      requestsStoreOfMix mMix p = mMix (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) :=
    fun p => view_tailAt_inr_inl mMix (.inr (.inl p))
  funext p
  rcases p with (baseP | (dictP | uReq))
  · rfl
  · rcases dictP with (leftP | rightP)
    · cases leftP with
      | x =>
        rw [hReqView]
        exact (hPresReq (.inr (.inl (.inl .x)))).trans hMaskSurvey
      | out =>
        rw [hReqView]
        exact (hPresReq (.inr (.inl (.inl .out)))).trans
          (hBlankReqPrep (.inr (.inl (.inl .out))) (fun _ h => by cases h)
            (fun hEq => by have hR := Sum.inr.inj (recoveryAt_inj hEq); cases hR))
    · cases rightP with
      | x =>
        rw [hReqView]
        exact (hPresReq (.inr (.inl (.inr .x)))).trans
          (hBlankReqPrep (.inr (.inl (.inr .x))) (fun _ h => by cases h)
            (fun hEq => by have hR := Sum.inr.inj (recoveryAt_inj hEq); cases hR))
      | out =>
        rw [hReqView]
        exact (hPresReq (.inr (.inl (.inr .out)))).trans
          (hBlankReqPrep (.inr (.inl (.inr .out))) (fun _ h => by cases h)
            (fun hEq => by have hR := Sum.inr.inj (recoveryAt_inj hEq); cases hR))
  · cases uReq
    rw [hReqView]
    exact (hPresReq (.inr (.inr ()))).trans
      (hBlankReqPrep (.inr (.inr ())) (fun _ h => by cases h)
        (fun hEq => by have hR := Sum.inr.inj (recoveryAt_inj hEq); cases hR))

/-- Canonical `band` and `source` on `postScan2MirroredStore`:
both are independent of `installedWrittenPorts`, so `mMix` gives the EXACT SAME `band` and `source`
as `postScan2MirroredStore`! -/
theorem mMix_band_and_source_invar {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (base accCount : ℕ)
    (mMix : Store Tape Cell)
    (hOther : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore d base accCount p) :
    (fun i => NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i)) =
      (fun i => NarrowErasureRunCm.bandOf
        (nStoreOfMix (postScan2MirroredStore d base accCount))
        (oldBandOfMix (postScan2MirroredStore d base accCount)) (.inl i)) ∧
    (fun i => requestsStoreOfMix mMix (.inl i)) =
      (fun i => requestsStoreOfMix (postScan2MirroredStore d base accCount) (.inl i)) ∧
    wideStoreOfMix mMix WideReachedMainErasureCm.certPort =
      wideStoreOfMix (postScan2MirroredStore d base accCount) WideReachedMainErasureCm.certPort ∧
    nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss =
      nStoreOfMix (postScan2MirroredStore d base accCount) NarrowTwoPassCommitCm.firstMiss := by
  have hN : nStoreOfMix mMix = nStoreOfMix (postScan2MirroredStore d base accCount) := by
    funext i
    exact hOther _ (narrowPort_not_mem_installed i)
  have hOld : oldBandOfMix mMix = oldBandOfMix (postScan2MirroredStore d base accCount) := by
    funext i
    change CofinalNativeResumeCm.view mMix (NarrowWideFactorMountCm.tailAt (.inl i)) =
      CofinalNativeResumeCm.view (postScan2MirroredStore d base accCount) (NarrowWideFactorMountCm.tailAt (.inl i))
    rw [view_tailAt_inl, view_tailAt_inl]
    exact hOther _ (recoveryAt_inl_not_mem_installed i)
  refine ⟨by rw [hN, hOld], ?_, ?_, by rw [hN]⟩
  · funext i
    change CofinalNativeResumeCm.view mMix (NarrowWideFactorMountCm.tailAt (.inr (.inl (.inr (.inl (.inl i)))))) =
      CofinalNativeResumeCm.view (postScan2MirroredStore d base accCount)
        (NarrowWideFactorMountCm.tailAt (.inr (.inl (.inr (.inl (.inl i))))))
    rw [view_tailAt_inr_inl, view_tailAt_inr_inl]
    exact hOther _ (recoveryAt_demand_not_mem_installed (.inl i))
  · change CofinalNativeResumeCm.view mMix (NarrowWideFactorMountCm.wideAt WideReachedMainErasureCm.certPort) =
      CofinalNativeResumeCm.view (postScan2MirroredStore d base accCount)
        (NarrowWideFactorMountCm.wideAt WideReachedMainErasureCm.certPort)
    rw [view_wideAt, view_wideAt]
    exact hOther _ (by
      intro q hq
      simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nofun)

/-- Master Stage-4 blank-port discharge on `postScan2MirroredStore`:
discharges `hRecipeCtxFree`, `hRationalFree`, `hBootFree`, `hParityFree`, `hRulesFree`,
`hRecipeFreeNar`, `wideFree`, `hMirMaskBandZero`, `hMirGateBlank`, `hMirErasureScratch`,
`hMirDriverBlank`, and `hOldBandBlanks` in one shot from `mPrepExplicit_blank_recovery_inr`! -/
theorem postScan2MirroredStore_all_stage4_blanks {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (d : TwoPassOddNarrowData N)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write
          (mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write
            (mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
              CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger)) :
    let mNar := CofinalOddNarrowRunCm.returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    let mMir := postScan2MirroredStore d base accCount
    mMir CofinalPostNarrowRecipeSlotsCm.recipeContext = [] ∧
    mMir CofinalCRTResidentContextsCm.rationalHeader = [] ∧
    CofinalRecoveryBootExecCm.Blank mMir ∧
    mMir CofinalPostNarrowRulesCm.mixedAt = [] ∧
    mNar CofinalPostNarrowRulesCm.narrowAt = [] ∧
    afterNarrowRules mNar base d.firstMulti d.laterMulti CofinalPostNarrowRecipeSlotsCm.recipeSource = [] ∧
    afterNarrowRecipes mNar base d.firstMulti d.laterMulti accCount CofinalPostNarrowRulesCm.wideAt = [] ∧
    (∀ j, mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl (.inl (.inl j)))))) = []) ∧
    (∀ g : WideCompletionGateCm.Port,
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inl g)))))) = []) ∧
    mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inr ())))))) = [] ∧
    (∀ p : PrivateMixedDriverTailCm.Tape,
      (∀ i, p ≠ PrivateMixedDriverTailCm.compactAt i) →
      let tp := CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p))
      (∀ q ∈ installedWrittenPorts, tp ≠ q) →
      (∀ sp : InitialMainSignedLedgerCm.Port, tp ≠ Wave3GConcreteGoldenFibreCloseBridgeCm.signedTapePort sp) →
      tp ≠ CofinalPrepareReceiptsCm.solverQuota →
      tp ≠ CofinalPostNarrowRulesCm.wideAt →
      tp ≠ CofinalPostNarrowRulesCm.narrowAt →
      tp ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
      mMir tp = []) := by
  intro mNar mMir
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
  let mPrep := mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
  have hBlankMir : ∀ (r : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape),
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverSigned →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.stockReceipt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverQuota →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalWinningSurveyMountCm.maskAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.wideAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.narrowAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) = [] := by
    intro r h1 h2 h3 h4 h5 h6 h7 h8
    have hPres : mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
        mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
      dsimp only [mMir, postScan2MirroredStore]
      rw [hMInst]
      exact stage3_postNarrow_preserves_recovery_inr mPrep wideDone loInst hiInst rsInst
        (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) base accCount
        d.firstMulti d.laterMulti r h6 h7 h8
    exact hPres.trans (mPrepExplicit_blank_recovery_inr start outMain recTape outPrelude q
      lo hi minRows rowCount firstJob restJobs numbered completed r h1 h2 h3 h4 h5)
  have hPrepNar : ∀ (r : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape),
      mNar (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) =
        mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) := by
    intro r
    dsimp only [mNar]
    rw [hMInst]
    rw [returned_other _ _ _
      (fun i => by unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun i => by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold finishPort publicOrPrivate
    split_ifs
    · nofun
    · intro h; have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)); cases i <;> cases h'
  have hBlankMirFast : ∀ (r : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape),
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverSigned →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.stockReceipt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.solverQuota →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalWinningSurveyMountCm.maskAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.wideAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRulesCm.narrowAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr r) ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr r)) = [] := hBlankMir
  have hNeRecInr : ∀ {r₁ r₂ : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape},
      r₁ ≠ r₂ → CofinalPrepareReceiptsCm.recoveryAt (.inr r₁) ≠ CofinalPrepareReceiptsCm.recoveryAt (.inr r₂) :=
    fun h hEq => h (Sum.inr.inj (recoveryAt_inj hEq))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · exact
      { queryWidth := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        tableWidth := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        scalarWidth := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        queryZeros := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        regroupZeros := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        scalarAcc := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        scalarMod := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        productMod := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rationalMod := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rowsContext := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        peelContext := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        peelFlag := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        parityFlag := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rationalView := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rationalViewFlag := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rationalEval := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        rationalEvalFlag := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        queryContext := by apply hBlankMirFast <;> exact hNeRecInr (by nofun)
        sparseHeader := by apply hBlankMirFast <;> exact hNeRecInr (by nofun) }
  · apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · refine (hPrepNar _).trans ?_
    apply mPrepExplicit_blank_recovery_inr <;> exact hNeRecInr (by nofun)
  · unfold afterNarrowRules CofinalWidePortsMountCm.write
    have hNeRN : CofinalPostNarrowRecipeSlotsCm.recipeSource ≠ CofinalPostNarrowRulesCm.narrowAt :=
      hNeRecInr (by nofun)
    rw [ite_eq_right hNeRN]
    refine (hPrepNar _).trans ?_
    apply mPrepExplicit_blank_recovery_inr <;> exact hNeRecInr (by nofun)
  · unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    have hNeWR : CofinalPostNarrowRulesCm.wideAt ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource :=
      hNeRecInr (by nofun)
    have hNeWN : CofinalPostNarrowRulesCm.wideAt ≠ CofinalPostNarrowRulesCm.narrowAt :=
      hNeRecInr (by nofun)
    rw [ite_eq_right hNeWR, ite_eq_right hNeWN]
    refine (hPrepNar _).trans ?_
    apply mPrepExplicit_blank_recovery_inr <;> exact hNeRecInr (by nofun)
  · intro j
    apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · intro g
    apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · apply hBlankMirFast <;> exact hNeRecInr (by nofun)
  · intro p _ tp hNeInst hNeSgn hNeQta hNeWide hNeNar hNeRec
    have hNeSolSgn : CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p)) ≠
        CofinalPrepareReceiptsCm.solverSigned :=
      hNeSgn CappedPrivateDescendantBatchCm.descendantPort
    exact hBlankMir (.inr p) hNeSolSgn (hNeRecInr (by nofun)) hNeQta
      (hNeRecInr (by nofun)) (hNeRecInr (by nofun)) hNeWide hNeNar hNeRec

/-- End-to-end Stage-4 erasure + `keptBand` builder on `mMix`, packaging `buildWideErasureConcrete`
directly into `ConcreteFibreReplayData.{hKeptBand, hErased}`! -/
theorem mMix_erasure_and_keptBand {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (base accCount commonLo firstLo firstHi w M : ℕ)
    (mainRecs : List (Record N))
    (wideCertsList narrowCertsList : List PrivateCompletionMaskCm.Certificate)
    (firstReport : List Bool)
    (hMaskWalkCtx : mPrep CofinalPrepareReceiptsCm.maskWalkCtxAt = tape T.nil)
    (hMaskSurvey : mPrep CofinalWinningSurveyMountCm.maskAt =
      tape (Survey.state (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (hBlankMaskPrep : ∀ p : WideQualifiedMaskCm.Mask,
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      (∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ q) →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) = [])
    (hBlankReqPrep : ∀ p : WideQualifiedMaskCm.Demand,
      (∀ i, p ≠ .inl i) →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p)))) ≠ CofinalWinningSurveyMountCm.maskAt →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) = [])
    (hWideCertsPort : wideStoreOfMix (postScan2MirroredStore d base accCount) WideReachedMainErasureCm.certPort =
      (PrivateCompletionDictionaryCm.frames wideCertsList).reverse)
    (hFirstMissPort : nStoreOfMix (postScan2MirroredStore d base accCount) NarrowTwoPassCommitCm.firstMiss =
      latch (missed firstReport))
    (hNarrowCertsEq : (d.firstMulti.map Multi.certificate) ++ (d.laterMulti.map Multi.certificate) = narrowCertsList)
    (hReadMain : NarrowErasureRunCm.bandOf
        (nStoreOfMix (postScan2MirroredStore d base accCount))
        (oldBandOfMix (postScan2MirroredStore d base accCount))
        (.inl (.inl (.inl CappedPrivateFirstBandCm.ledger))) =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) mainRecs).reverse)
    (hSourceMain : requestsStoreOfMix (postScan2MirroredStore d base accCount)
        (.inl CappedPrivateDescendantBatchCm.descendantPort) =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) mainRecs).reverse)
    (hCtx : width (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) ≤ M)
    (hCount : mainRecs.length.size ≤ M)
    (hFitRaw : ∀ r ∈ mainRecs, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys commonLo (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ M ∧
      HistoryDemandSurveyCm.mainFee commonLo (FifthOwnRationalPopulation.rationalCutoff N) r ≤ M)
    (hTime : 30 ≤ M)
    (hRowWidth : Survey.largest (CappedPrivateDescendantDemandCm.requests commonLo
      (FifthOwnRationalPopulation.rationalCutoff N) mainRecs) ≤ w)
    (hNumWidth : w ≤ M)
    (hKeyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests commonLo
      (FifthOwnRationalPopulation.rationalCutoff N) mainRecs) 0, k < 2 ^ w)
    (hTicketFit : (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests commonLo
      (FifthOwnRationalPopulation.rationalCutoff N) mainRecs) 0).length ≤ 2 ^ w)
    (hCertFit : ∀ c ∈ WideCompletionGateCm.qualified firstReport wideCertsList narrowCertsList,
      PrivateRadixQueriesCm.primeKey c.1 < 2 ^ w ∧
      width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let band0 : Store LiveDescendantRadixMaskCm.Live Cell :=
      fun i => NarrowErasureRunCm.bandOf
        (nStoreOfMix (postScan2MirroredStore d base accCount))
        (oldBandOfMix (postScan2MirroredStore d base accCount)) (.inl i)
    let source0 : Store WideMainDemandCm.Base Cell :=
      fun i => requestsStoreOfMix (postScan2MirroredStore d base accCount) (.inl i)
    let mkTag : PrivateCompletionMaskCm.Certificate → PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True) :=
      fun c => ⟨c.1, c.2, trivial⟩
    let res := buildWideErasureConcrete (valid := fun _ _ => True) band0 source0 mainRecs
      (wideCertsList.map mkTag) (narrowCertsList.map mkTag) firstReport commonLo firstLo firstHi w M
      hReadMain hSourceMain hCtx hCount hFitRaw hTime hRowWidth hNumWidth hKeyFit hTicketFit
      (by
        intro c hc
        have hRecsEq : PrivateCompletionDictionaryCm.records
            (WideCompletionGateCm.qualified firstReport (wideCertsList.map mkTag) (narrowCertsList.map mkTag)) =
            WideCompletionGateCm.qualified firstReport wideCertsList narrowCertsList := by
          rw [WideErasureUseCm.records_qualified]
          have hMap : ∀ ls : List PrivateCompletionMaskCm.Certificate,
              PrivateCompletionDictionaryCm.records (ls.map mkTag) = ls := by
            intro ls
            induction ls with
            | nil => rfl
            | cons hd tl ih =>
              change (hd.1, hd.2) :: PrivateCompletionDictionaryCm.records (tl.map mkTag) = hd :: tl
              rw [ih]
          rw [hMap, hMap]
        rw [hRecsEq] at hc
        exact hCertFit c hc)
    (∀ (mMix : Store Tape Cell),
      (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
        mMix p = postScan2MirroredStore d base accCount p) →
      ∀ i, res.erasure (erasureBand i) =
        NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i)) ∧
    (∀ (mMix : Store Tape Cell),
      (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
        mMix p = postScan2MirroredStore d base accCount p) →
      mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num w) →
      mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate w (.bit false) →
      mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num w) →
      mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate w (.bit false) →
      mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true] →
      WideErasureUseCm.block.Exec
        (WideQualifiedMaskCm.bank (maskStoreOfMix mMix) (requestsStoreOfMix mMix)
          (WideCompletionGateCm.bank
            (wideStoreOfMix mMix WideReachedMainErasureCm.certPort)
            (PrivateCompletionDictionaryCm.frames
              ((d.firstMulti.map Multi.certificate) ++ (d.laterMulti.map Multi.certificate))).reverse
            (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss) [] []) [])
        res.erasure res.eraseCost) := by
  intro band0 source0 mkTag res
  have hMapRec : ∀ ls : List PrivateCompletionMaskCm.Certificate,
      PrivateCompletionDictionaryCm.records (ls.map mkTag) = ls := by
    intro ls
    induction ls with
    | nil => rfl
    | cons hd tl ih =>
      change (hd.1, hd.2) :: PrivateCompletionDictionaryCm.records (tl.map mkTag) = hd :: tl
      rw [ih]
  refine ⟨?_, ?_⟩
  · intro mMix hOther i
    have hInv := mMix_band_and_source_invar d base accCount mMix hOther
    rw [congrFun hInv.1 i]
    rfl
  · intro mMix hOther hQW hQZ hTW hRZ hQC
    have hInv := mMix_band_and_source_invar d base accCount mMix hOther
    have hMaskEq := mMix_maskStore_eq_startRadix d mPrep wideDone loInst hiInst rsInst hMInst
      base accCount w mMix hOther hMaskWalkCtx hBlankMaskPrep hQW hQZ hTW hRZ hQC
    have hReqEq := mMix_requestsStore_eq_initialRequests d mPrep wideDone loInst hiInst rsInst hMInst
      base accCount commonLo mMix hOther hMaskSurvey hBlankReqPrep
    rw [hMaskEq, hReqEq, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2,
      hWideCertsPort, hFirstMissPort, hNarrowCertsEq]
    simpa only [WideErasureUseCm.initialGate, hMapRec] using res.erased

/-! ### Section 4a. Universal Stage-1/2/3/4 Non-Blank Port Preservation on `mPrepExplicit` & `postScan2MirroredStore` -/

/-- Unattached base query `qWideBase` whose `WideEnumeratedContextPlanCm.attach` is definitionally
`splitQuery column privateRates margin N pos`! -/
@[expose] def qWideBase (column privateRates : Parameters) (_margin : ℚ) (N : ℕ) (pos : 0 < N) :
    ProbePlanNumbersCm.Query :=
  let base := CofinalCommonBaseCm.query column N pos
  PrivateThenSetupCm.withPrivate (privateQuery privateRates N pos) base.main.knobs
    base.main.a base.main.b base.main.denominator base.main.bounded base.tail

theorem attach_qWideBase_eq_splitQuery (column privateRates : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    WideEnumeratedContextPlanCm.attach (qWideBase column privateRates margin N pos)
      (wideRates column margin) =
      splitQuery column privateRates margin N pos := by rfl

theorem wideSaved_qWideBase_eq_splitQuery (column privateRates : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    WideEnumeratedContextWireCm.saved (qWideBase column privateRates margin N pos)
      (wideRates column margin) =
      tape (ProbePlanNumbersCm.saved (splitQuery column privateRates margin N pos)) := by rfl

/-- Universal Stage-1 → Stage-2 preservation: for any non-Compact `p : CofinalMainSignedMountCm.Cofinal`
other than `sourceDPort`, `mPrepExplicit` evaluates at `CofinalWinningDriverCm.mainPort (.inl (.inl p))`
to `outPrelude p`! -/
theorem mPrepExplicit_of_outPrelude {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query) (key : T)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (p : CofinalMainSignedMountCm.Cofinal)
    (hNonCompact : ¬ ∃ i : Compact.Stack,
      CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original i) = p)
    (hNeD : p ≠ CofinalMainResidentFeedCm.sourceDPort) :
    let outMain := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        N lo hi rowCount key (batch (ReachedRow.output 0 lo hi) completed).reverse)
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    let mRec := overlay receipt mS
      (CofinalMainReceiptMountCm.installed (fun q' => mS (.inr q'))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
    let mPrep := mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
    mPrep (.inr (.inl (.inl (.inl p)))) = outPrelude p ∧
    mPrep (CofinalWinningDriverCm.mainPort (.inl (.inl p))) = outPrelude p := by
  intro outMain mS mRec mPrep
  have hMPort : CofinalWinningDriverCm.mainPort (.inl (.inl p)) = .inr (.inl (.inl (.inl p))) := by
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    have hNotC : ¬ ∃ i : Compact.Stack,
        CofinalWinningDriverCm.mainCompact i = (.inl (.inl p) : CofinalMainSignedContextCm.Tape) := by
      rintro ⟨i, hi⟩
      exact hNonCompact ⟨i, Sum.inl.inj (Sum.inl.inj hi)⟩
    rw [dite_eq_right hNotC]
  have h1 := mPrepExplicit_preserves_inr_inl mRec outPrelude q lo hi minRows rowCount
    firstJob restJobs numbered completed (.inl (.inl p)) (by nofun)
  have h2 : mRec (.inr (.inl (.inl (.inl p)))) = mS (.inr (.inl (.inl (.inl p)))) := by
    dsimp only [mRec]
    rw [overlay_at receipt mS _ (i := .inl (.inl (.inl p))) rfl]
    unfold CofinalMainReceiptMountCm.installed
    rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  have h3 : mS (.inr (.inl (.inl (.inl p)))) = outMain (.inl (.inl p)) := by
    dsimp only [mS]
    exact overlay_at CofinalWinningDriverCm.main (searchStart start) outMain
      (i := .inl (.inl p)) (congrArg some hMPort)
  have h4 : outMain (.inl (.inl p)) = outPrelude p := by
    exact CofinalMainResidentFeedCm.clearSourceD_other outPrelude hNeD
  have hDirect : mPrep (.inr (.inl (.inl (.inl p)))) = outPrelude p :=
    h1.trans (h2.trans (h3.trans h4))
  exact ⟨hDirect, hMPort.symm ▸ hDirect⟩

/-- Universal Stage-2 → Stage-3 → post-`scan2` mirrored preservation for EVERY `.inr (.inl p)` port! -/
theorem postScan2MirroredStore_preserves_inr_inl {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (p : CofinalMainSignedContextCm.Tape) :
    let mNar := CofinalOddNarrowRunCm.returned d.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    mNar (.inr (.inl p)) = mPrep (.inr (.inl p)) ∧
    postScan2MirroredStore d base accCount (.inr (.inl p)) = mPrep (.inr (.inl p)) := by
  intro mNar
  have hNar : mNar (.inr (.inl p)) = mPrep (.inr (.inl p)) := by
    dsimp only [mNar]
    rw [hMInst]
    rw [returned_other _ _ _
      (fun i => by unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun i => by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold finishPort publicOrPrivate
    split_ifs <;> nofun
  refine ⟨hNar, ?_⟩
  unfold postScan2MirroredStore
  rw [mirrored_other _ _ (by nofun)]
  unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
  exact hNar

/-- Universal Stage-2 → post-`scan2` mirrored preservation for EVERY Compact `.inl i` port! -/
theorem postScan2MirroredStore_preserves_compact {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (i : Compact.Stack) :
    postScan2MirroredStore d base accCount (.inl i) = mPrep (.inl i) := by
  unfold postScan2MirroredStore
  rw [mirrored_other _ _ (by nofun)]
  unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), hMInst]
  rw [returned_other _ _ _
    (fun k' hEq => by
      rw [← CofinalWinningDriverCm.outputPort i] at hEq
      have hSame := finishPort_inj hEq; cases hSame)
    (fun k' hEq => by
      rw [← CofinalWinningDriverCm.outputPort i] at hEq
      have hSame := finishPort_inj hEq; cases hSame)]
  unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
  refine (mWideOfPrep_other mPrep wideDone _ (fun k' hEq => ?_)).symm
  rw [← CofinalWinningDriverCm.outputPort i] at hEq
  have hSame := finishPort_inj hEq
  cases k' <;> cases hSame

/-- All Stage-1 resident probe-book, header, archive, boot-seed, and original-modulus ports on
`mPrepExplicit` derived directly from `st1 : Stage1BridgeData`! -/
theorem mPrepExplicit_stage1_ports
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    {wFirst wGrouped wPrelude wFeed : ℕ}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (h : History)
    (lo hi minRows rowCount : ℕ)
    (numbered : List (Record st1.qSplit.N)) (completed : List (ReachedRow st1.qSplit.N)) :
    let outMain := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf h))
        st1.qSplit.N lo hi rowCount st1.aKey.key (batch (ReachedRow.output 0 lo hi) completed).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
    let mRec := overlay receipt mS
      (CofinalMainReceiptMountCm.installed (fun q' => mS (.inr q'))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
    let mPrep := mPrepExplicit mRec (st1.outPreludeOf h) st1.qSplit
      lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed
    mPrep CofinalPostNarrowProbeBooksCm.mainAt =
      tape (Wave3GCompactProbeMount.encoded setupOut.main.PMain (some setupOut.main.bookMain)) ∧
    mPrep CofinalPostNarrowProbeBooksCm.wideAt =
      tape (Wave3GCompactProbeMount.encoded setupOut.wide.PWide (some setupOut.wide.bookWide)) ∧
    mPrep CofinalPostNarrowProbeBooksCm.narrowAt =
      tape (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)) ∧
    mPrep CofinalWinningMeasuredBootCm.seedSource =
      tape (PrivateSharedBootCm.model
        (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (u * v) pos)))
        PrivatePlanInputCm.caps (classEquiv.symm x.1)) ∧
    (∃ sigmaM : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaM (u * v) (nMain (u * v))
        setupOut.main.QMain setupOut.main.rMain
        (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v))))) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => T.pair y .nil) ∧
    (∃ sigmaW : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaW (u * v) (nWide (B column) (u * v))
        st1.QW st1.rW
        (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))))) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => T.pair y .nil) ∧
    (∃ sigmaN : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaN (u * v) (nGrp (u * v))
        st1.QN st1.rN
        (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))) ∧
    mPrep (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => T.pair y .nil) := by
  intro outMain mS mRec mPrep
  have hMain : ∀ p,
      (¬ ∃ k', CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original k') = p) →
      p ≠ CofinalMainResidentFeedCm.sourceDPort →
      mPrep (.inr (.inl (.inl (.inl p)))) = st1.outPreludeOf h p ∧
      mPrep (CofinalWinningDriverCm.mainPort (.inl (.inl p))) = st1.outPreludeOf h p :=
    fun p hNC hND => mPrepExplicit_of_outPrelude (source privateRates k pos) (st1.outPreludeOf h)
      st1.qSplit st1.aKey.key lo hi minRows rowCount st1.firstJob st1.restJobs numbered completed p hNC hND
  have hMainCore : ∀ i : FreshSetupPhaseCm.Tape,
      mPrep (CofinalWinningDriverCm.mainPort (.inl (.inl (CofinalMainSignedMountCm.phasePort i)))) =
        st1.mainPhase i := by
    intro i
    have h1 := (hMain (CofinalMainSignedMountCm.phasePort i)
      (by rintro ⟨k', hk'⟩; cases hk') (by intro hd; cases hd)).2
    exact h1.trans (st1.hPhasePortH h i)
  have hWideCore : ∀ (i : FreshAuxProbeMountCm.Tape),
      (¬ ∃ k', CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original k') =
        CofinalGroupedAndWideCm.widePort (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) →
      CofinalGroupedAndWideCm.widePort (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) ≠
        CofinalMainResidentFeedCm.sourceDPort →
      mPrep (.inr (.inl (.inl (.inl
        (CofinalGroupedAndWideCm.widePort (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))))))) =
        st1.wideTape i :=
    fun i hNC hND => (hMain _ hNC hND).1.trans (st1.hWideTapePortH h i)
  have hGrpCore : ∀ (i : FreshSetupPhaseCm.Tape),
      (¬ ∃ k', CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original k') =
        .inl (GroupedAuxAfterMainCm.entryPort
          (CofinalGroupedAuxCm.openPort
            (GroupedAuxSetupFromGeometryCm.auxPort (GroupedAuxProbeMountCm.basePort i))))) →
      (.inl (GroupedAuxAfterMainCm.entryPort
          (CofinalGroupedAuxCm.openPort
            (GroupedAuxSetupFromGeometryCm.auxPort (GroupedAuxProbeMountCm.basePort i)))) :
        CofinalMainSignedMountCm.Cofinal) ≠ CofinalMainResidentFeedCm.sourceDPort →
      mPrep (CofinalWinningDriverCm.mainPort (.inl (.inl
        (.inl (GroupedAuxAfterMainCm.entryPort
          (CofinalGroupedAuxCm.openPort
            (GroupedAuxSetupFromGeometryCm.auxPort (GroupedAuxProbeMountCm.basePort i)))))))) =
        st1.grpTape (GroupedAuxProbeMountCm.basePort i) :=
    fun i hNC hND => (hMain _ hNC hND).2.trans (st1.hGrpTapePortH h (GroupedAuxProbeMountCm.basePort i))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hMainCore (.inl (.inl .x))).trans (st1.hMainScanTape .x)
  · exact (hWideCore (.inl (.inl (.inl .x))) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans (st1.hWideScanTape .x)
  · exact (hGrpCore (.inl (.inl .x)) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans (st1.hGrpScanTape .x)
  · have h1 := (hMain (CofinalMainSignedMountCm.capPort (.inl (.inl (.inl .boot))))
      (by rintro ⟨k', hk'⟩; cases hk') (by intro hd; cases hd)).1
    exact h1.trans (st1.hBootPortH h)
  · exact ⟨RetimedMainExactSetupCm.sigma (u * v) (B column),
      (hMainCore (.inl (.inr (some false)))).trans st1.hMainHdr⟩
  · exact (hMainCore (.inr none)).trans st1.hMainArch
  · exact ⟨AuxiliaryPrintedScales.noise (u * v),
      (hWideCore (.inl (.inl (.inr (some false)))) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans st1.hWideHdr⟩
  · exact (hWideCore (.inl (.inr none)) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans st1.hWideArchiveTape
  · exact ⟨AuxiliaryPrintedScales.noise (u * v),
      (hGrpCore (.inl (.inr (some false))) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans st1.hGrpHdr⟩
  · exact (hGrpCore (.inr none) (by rintro ⟨k', hk'⟩; cases hk') (by nofun)).trans st1.hGrpArchiveTape

/-- All post-`scan2` mirrored non-blank ports (`hMirSigned`, `hMirQuota`, `hMirWide`, `hMirNarrow`,
`hMirRecipe`, `hMirCompact`, `hStockHeader`, `hStockRows`, `hCursorNar`, `hCursorMir`, `hStampMir`,
`hGrpArchNar`, `hNarKeepMix`, `hOldBandBlanks`) discharged in one shot! -/
theorem postScan2MirroredStore_nonblank_ports {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger)) :
    let mNar := CofinalOddNarrowRunCm.returned d.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    let mMir := postScan2MirroredStore d base accCount
    mMir CofinalPrepareReceiptsCm.solverSigned = mPrep CofinalPrepareReceiptsCm.solverSigned ∧
    mMir CofinalPrepareReceiptsCm.solverQuota = mPrep CofinalPrepareReceiptsCm.solverQuota ∧
    mMir CofinalWinningSurveyMountCm.maskAt = mPrep CofinalWinningSurveyMountCm.maskAt ∧
    mMir CofinalPrepareReceiptsCm.stockReceipt = mPrep CofinalPrepareReceiptsCm.stockReceipt ∧
    mNar CofinalWidePortsMountCm.mainCursor = mPrep CofinalWidePortsMountCm.mainCursor ∧
    mMir CofinalWidePortsMountCm.mainCursor = mPrep CofinalWidePortsMountCm.mainCursor ∧
    mNar CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      mPrep CofinalPostNarrowRecipeSlotsCm.groupedArchive ∧
    mMir CofinalPostNarrowRulesCm.narrowAt =
      OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree
        (ReachedNarrowMultiRuleFramesCm.rules base (d.firstMulti ++ d.laterMulti)) ∧
    mMir CofinalPostNarrowRecipeSlotsCm.recipeSource =
      CofinalPostNarrowRecipeSlotsCm.recipeTokens accCount ∧
    mMir CofinalPostNarrowRulesCm.wideAt =
      wideDone (.inr WideReachedMainErasureCm.rulesPort) ∧
    mMir CofinalWidePortsMountCm.stampAt =
      wideDone (.inl (.inl WideDirectContextWireCm.stampAt)) ∧
    (∀ i : Compact.Stack, mMir (.inl i) = mPrep (.inl i)) ∧
    (∀ (mMix : Store Tape Cell),
      (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) → mMix p = mMir p) →
      ∀ i : NarrowErasureInputsCm.Narrow,
        mMix (CofinalOddNarrowRunCm.narrowPort i) = mNar (CofinalOddNarrowRunCm.narrowPort i)) := by
  intro mNar mMir
  have hRecPres := fun r h1 h2 h3 =>
    stage3_postNarrow_preserves_recovery_inr mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) base accCount
      d.firstMulti d.laterMulti r h1 h2 h3
  have hInrInl := postScan2MirroredStore_preserves_inr_inl d mPrep wideDone loInst hiInst rsInst
    base accCount hMInst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mMir, postScan2MirroredStore]; rw [hMInst]
    exact hRecPres _ (by nofun) (by nofun) (by nofun)
  · dsimp only [mMir, postScan2MirroredStore]; rw [hMInst]
    exact hRecPres _ (by nofun) (by nofun) (by nofun)
  · dsimp only [mMir, postScan2MirroredStore]; rw [hMInst]
    exact hRecPres _ (by nofun) (by nofun) (by nofun)
  · dsimp only [mMir, postScan2MirroredStore]; rw [hMInst]
    exact hRecPres _ (by nofun) (by nofun) (by nofun)
  · exact (hInrInl CofinalMainSignedContextCm.contextPort).1
  · exact (hInrInl CofinalMainSignedContextCm.contextPort).2
  · have hGrpPort : CofinalPostNarrowRecipeSlotsCm.groupedArchive =
        .inr (.inl (.inl (.inl (.inl (GroupedAuxAfterMainCm.entryPort
          (CofinalGroupedAuxCm.openPort (.inl CompactSourcePlanCm.archivePort))))))) := by
      unfold CofinalPostNarrowRecipeSlotsCm.groupedArchive CofinalHistoryResidentMountCm.source
        CofinalDriverLayoutCm.mainPort shared
      have hNotC : ¬ ∃ k' : Compact.Stack,
          CofinalDriverLayoutCm.mainCompact k' =
            CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
              (CofinalGroupedAuxCm.openPort (.inl CompactSourcePlanCm.archivePort)))) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNotC]
      rfl
    rw [hGrpPort]
    exact (hInrInl _).1
  · dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by nofun)]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_left rfl]
  · dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by nofun)]
    unfold afterNarrowRecipes CofinalWidePortsMountCm.write
    rw [ite_eq_left rfl]
  · dsimp only [mMir, postScan2MirroredStore]
    unfold CofinalNativeMixedReachedCm.mirrored CofinalWidePortsMountCm.write
    rw [ite_eq_left rfl]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), hMInst]
    rw [returned_other _ _ _
      (fun k' => by unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun k' => by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    have hWPort : CofinalPostNarrowRulesCm.wideSource =
        finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr WideReachedMainErasureCm.rulesPort))) :=
      (finishPort_inr_inl_nonCompact (NarrowWideFactorMountCm.wideAt WideReachedMainErasureCm.rulesPort)
        (fun _ h => by cases h)).symm
    rw [hWPort]
    exact (mWideOfPrep_end mPrep wideDone (.inr WideReachedMainErasureCm.rulesPort)).symm
  · dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by nofun)]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), hMInst]
    rw [returned_other _ _ _
      (fun k' => by unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun k' => by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    have hSPort : CofinalWidePortsMountCm.stampAt =
        finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inl (.inl WideDirectContextWireCm.stampAt)))) :=
      (finishPort_inr_inr (.inl WideDirectContextWireCm.stampAt)).symm
    rw [hSPort]
    exact (mWideOfPrep_end mPrep wideDone (.inl (.inl WideDirectContextWireCm.stampAt))).symm
  · exact postScan2MirroredStore_preserves_compact d mPrep wideDone loInst hiInst rsInst base accCount hMInst
  · intro mMix hOther i
    rw [hOther _ (narrowPort_not_mem_installed _)]
    dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by
      unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun),
        ite_eq_right (by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]

/-! ### Section 4b. `oldBand` / `maskReceipt` Alignment, `mMir` Odd-Narrow Start, & `scan1`/`scan2` Views -/

/-- Any `recoveryAt (.inl r)` port (`Bands`) is blank `[]` on `mPrepExplicit`! -/
theorem mPrepExplicit_blank_recovery_inl {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (r : Bands) :
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
    mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
      (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) = [] := by
  intro mS mRec
  unfold mPrepExplicit
  rw [CofinalPrepareReceiptsCm.prepared_other _ ⟨q, lo, hi⟩
    (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
  unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
  rw [historyOut_off _ _ _ (fun _ h => by cases h),
      loadedWith_off _ _ _ (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ true (fun _ h => by cases h),
      CofinalHistoryResidentMountCm.aside _ false (fun _ h => by cases h)]
  unfold CofinalOversampleMainTrimCm.installed
  rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
  have hRecEq : mRec (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) =
      mS (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) := by
    dsimp only [mRec]
    unfold CofinalPrepareReceiptsCm.recoveryAt
    rw [overlay_at receipt mS _
      (i := .inr (.inr (.inl (NarrowWideFactorMountCm.tailAt (.inl r))))) rfl]
    unfold CofinalMainReceiptMountCm.installed
    rw [ite_eq_right (by rintro (h | h) <;> cases h)]
  rw [hRecEq]
  dsimp only [mS]
  have hOffM : CofinalWinningDriverCm.main.fromSlot (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) = none := by
    cases hf : CofinalWinningDriverCm.main.fromSlot (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) with
    | none => rfl
    | some j =>
      have hb := CofinalWinningDriverCm.main.backward _ _ hf
      have hne : CofinalWinningDriverCm.mainPort j ≠ CofinalPrepareReceiptsCm.recoveryAt (.inl r) := by
        unfold CofinalWinningDriverCm.mainPort publicOrPrivate
        split_ifs <;> nofun
      exact (hne (Option.some.inj hb)).elim
  rw [overlay_off _ _ _ hOffM]
  rfl

/-- Exact `oldBandOfMix` evaluation on `postScan2MirroredStore` and any `mMix` agreeing off
`installedWrittenPorts`:
1. `NarrowErasureRunCm.bandOf ... CappedPrivateFirstBandCm.ledger = mPrep historyReceipt`
   (matching `WideErasureUseCm.reached`'s `readMain`!),
2. `oldBandOfMix mMix (.inl firstKeyPort) = []`, `(.inl laterKeyPort) = []`, `bandFailure = []`
   (discharging `ConcreteFibreReplayData.hOldBandBlanks`!),
3. `mWide CofinalPostNarrowRulesCm.maskReceipt = []` (`PostStage2Stage3Inputs.maskFree`!). -/
theorem postScan2MirroredStore_oldBand_ports {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (d : TwoPassOddNarrowData N)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write
          (mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write
            (mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
              CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger)) :
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
    let mPrep := mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := postScan2MirroredStore d base accCount
    mWide CofinalPostNarrowRulesCm.maskReceipt = [] ∧
    NarrowErasureRunCm.bandOf (nStoreOfMix mMir) (oldBandOfMix mMir)
      (.inl (.inl (.inl CappedPrivateFirstBandCm.ledger))) =
      mPrep CofinalPostNarrowRulesCm.historyReceipt ∧
    (∀ (mMix : Store Tape Cell),
      (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) → mMix p = mMir p) →
      oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [] ∧
      oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.laterKeyPort) = [] ∧
      oldBandOfMix mMix bandFailure = []) := by
  intro mS mRec mPrep mWide mMir
  have hWidePresInl : ∀ (r : Bands),
      mWide (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) =
        mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) := by
    intro r
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold finishPort publicOrPrivate
    split_ifs
    · nofun
    · intro h
      have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
      cases i <;> cases h'
  have hMirPresInl : ∀ (r : Bands),
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) =
        (CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
          (mWide CofinalPostNarrowRulesCm.historyReceipt))
          (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) := by
    intro r
    dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by nofun)]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), hMInst]
    rw [returned_other _ _ _
      (fun i => by unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun i => by unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write
    exact ite_eq_right (by nofun)
  have hHistPres : mWide CofinalPostNarrowRulesCm.historyReceipt =
      mPrep CofinalPostNarrowRulesCm.historyReceipt := by
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold finishPort publicOrPrivate
    split_ifs <;> nofun
  refine ⟨?_, ?_, ?_⟩
  · exact (hWidePresInl (.inl HistoryDemandLiveInputCm.mainLedger)).trans
      (mPrepExplicit_blank_recovery_inl start outMain recTape outPrelude q lo hi minRows rowCount
        firstJob restJobs numbered completed (.inl HistoryDemandLiveInputCm.mainLedger))
  · unfold NarrowErasureRunCm.bandOf
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun)]
    have hViewLed : oldBandOfMix mMir (.inl (.inl (.inl CappedPrivateFirstBandCm.ledger))) =
        mMir (CofinalPrepareReceiptsCm.recoveryAt (.inl (.inl HistoryDemandLiveInputCm.mainLedger))) :=
      view_tailAt_inl mMir (.inl HistoryDemandLiveInputCm.mainLedger)
    rw [hViewLed, hMirPresInl (.inl HistoryDemandLiveInputCm.mainLedger)]
    unfold CofinalWidePortsMountCm.write CofinalPostNarrowRulesCm.maskReceipt
    rw [ite_eq_left rfl, hHistPres]
  · intro mMix hOther
    have hEq : ∀ r : Bands,
        CofinalPrepareReceiptsCm.recoveryAt (.inl r) ≠ CofinalPostNarrowRulesCm.maskReceipt →
        oldBandOfMix mMix r = [] := by
      intro r hne
      have h1 : oldBandOfMix mMix r = mMir (CofinalPrepareReceiptsCm.recoveryAt (.inl r)) :=
        (view_tailAt_inl mMix r).trans (hOther _ (recoveryAt_inl_not_mem_installed r))
      rw [h1, hMirPresInl r]
      unfold CofinalWidePortsMountCm.write
      rw [ite_eq_right hne, hWidePresInl r]
      exact mPrepExplicit_blank_recovery_inl start outMain recTape outPrelude q lo hi minRows rowCount
        firstJob restJobs numbered completed r
    exact ⟨hEq _ (by nofun), hEq _ (by nofun), hEq _ (by nofun)⟩

/-- `mInst_startOn_and_outBlank` adapted cleanly to `mMir = CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone) maskReceipt ...`:
since `maskReceipt` is disjoint from `historyPort`, `narrowPort`, and `CofinalWideFirstHistoryCm.ledger`,
all 3 postconditions (`seedInst ledger`, `hStartOn`, `hOutBlankAll`) hold directly on `mInst`! -/
theorem mInst_startOn_and_outBlank_of_mMir
    {N : ℕ} (firstLo firstHi : ℕ)
    (main : List (Record N)) (wide : List (WideNarrowReceiptCm.Receipt N))
    (sSetup : Store FreshSetupEntryCm.Tape Cell)
    (firstJob : Job) (restJobs : List Job)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (hPrepHist : ∀ p, mPrep (CofinalOddNarrowRunCm.historyPort (.inl p)) =
      HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state
          (initialSeedFirst (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
          (fun _ => []) sSetup [] firstJob restJobs [] [] [] [] [] false) [] [] p)
    (hPrepLatchBlank : mPrep (CofinalOddNarrowRunCm.historyPort (.inr ())) = [])
    (hPrepNarrowBlank : ∀ i : NarrowHistoryResultTransferCm.Item,
      mPrep (CofinalOddNarrowRunCm.narrowPort (NarrowHistoryResultTransferCm.target i)) = []) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output firstLo firstHi wide).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let seedInst := initialSeedFirst
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi)
        (main ++ wide.map WideNarrowReceiptCm.Receipt.record)).reverse
    seedInst CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi)
        (main ++ wide.map WideNarrowReceiptCm.Receipt.record)).reverse ∧
    (∀ p, NarrowFirstResultHandoffCm.bank
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seedInst (fun _ => []) sSetup [] firstJob restJobs [] [] [] [] [] false) [] [])
      [] p = mInst (CofinalOddNarrowRunCm.historyPort p)) ∧
    (∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory mInst
          (NarrowFirstResultHandoffCm.bank last (LaterBandTargetLatchCm.latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) = []) := by
  intro mWide mMir mInst seedInst
  have hBase := Wave3GConcreteGoldenOddNarrowBandExecCm.mInst_startOn_and_outBlank
    firstLo firstHi main wide sSetup firstJob restJobs mPrep mWide
    hPrepHist hPrepLatchBlank hPrepNarrowBlank (mWideOfPrep_other mPrep wideDone)
  have hMirHist : ∀ p, mMir (CofinalOddNarrowRunCm.historyPort p) =
      mWide (CofinalOddNarrowRunCm.historyPort p) := by
    intro p
    unfold mMir CofinalWidePortsMountCm.write
    refine ite_eq_right ?_
    unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate
    split_ifs <;> nofun
  have hMirNar : ∀ i, mMir (CofinalOddNarrowRunCm.narrowPort i) =
      mWide (CofinalOddNarrowRunCm.narrowPort i) := by
    intro i
    unfold mMir CofinalWidePortsMountCm.write
    refine ite_eq_right ?_
    unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate
    split_ifs <;> nofun
  have hMirLed : mMir CofinalWideFirstHistoryCm.ledger = mWide CofinalWideFirstHistoryCm.ledger := by
    unfold mMir CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  refine ⟨hBase.1, ?_, ?_⟩
  · intro p
    refine (hBase.2.1 p).trans ?_
    dsimp only [mInst]
    unfold CofinalWideUniformDemandAppendCm.write
    rw [hMirLed]
    split_ifs
    · rfl
    · exact (hMirHist p).symm
  · intro last firstBad i
    have hEq := hBase.2.2 last firstBad i
    have hNeLed : CofinalOddNarrowRunCm.narrowPort (NarrowHistoryResultTransferCm.target i) ≠
        CofinalWideFirstHistoryCm.ledger := by
      unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate
      split_ifs <;> nofun
    have hRes : CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory mInst
          (NarrowFirstResultHandoffCm.bank last (LaterBandTargetLatchCm.latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) =
        CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory
          (CofinalWideUniformDemandAppendCm.write mWide CofinalWideFirstHistoryCm.ledger
            ((WideNarrowHistoryCm.output firstLo firstHi wide).reverse ++
              mWide CofinalWideFirstHistoryCm.ledger))
          (NarrowFirstResultHandoffCm.bank last (LaterBandTargetLatchCm.latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) := by
      unfold CofinalOddNarrowRunCm.resident CofinalOddNarrowRunCm.afterHistory CofinalOddNarrowRunCm.update
      have hOffH : CofinalOddNarrowRunCm.history.fromSlot
          (CofinalOddNarrowRunCm.narrowPort (NarrowHistoryResultTransferCm.target i)) = none :=
        injection_off _ _ (fun j hj => by
          have hSame := finishPort_inj hj
          cases hSame)
      rw [hOffH]
      dsimp only [mInst]
      unfold CofinalWideUniformDemandAppendCm.write
      rw [ite_eq_right hNeLed, ite_eq_right hNeLed]
      exact hMirNar (NarrowHistoryResultTransferCm.target i)
    exact hRes.trans hEq

/-- Build the `scan1` and `scan2` factor-scanner views (`b1/ws1/c1/hView1` on `mWide` and
`b2/ws2/c2/hView2` on `mNar`) directly from `mPrepExplicit`'s `hScanCtxAt` (`tape T.nil`),
`hCompactEq`, and `wideDone`! -/
theorem build_scan12_views {N : ℕ}
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (xs : List (WideReachedQueueArchiveCm.Item N))
    (hScanCtx : mPrep CofinalPrepareReceiptsCm.scanCtxAt = tape T.nil)
    (hScanBlank : ∀ p : Walk.Port, p ≠ .ctx →
      mPrep (CofinalWinningMixedDriverCm.factorAt (.inr p)) = [])
    (hWideReply : wideDone (.inr WideReachedMainErasureCm.replyPort) =
      (batch WideReachedQueueArchiveCm.Item.raw xs).reverse)
    (mNar : Store Tape Cell)
    (hNarScanPres : ∀ p : Walk.Port,
      mNar (CofinalWinningMixedDriverCm.factorAt (.inr p)) =
        mWideOfPrep mPrep wideDone (CofinalWinningMixedDriverCm.factorAt (.inr p)))
    (hNarReply : mNar (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort)))) =
      (batch WideReachedQueueArchiveCm.Item.raw xs).reverse) :
    let mWide := mWideOfPrep mPrep wideDone
    let b1 : Store NarrowWideFactorMountCm.Base Cell :=
      fun i => mWide (CofinalWinningMixedDriverCm.factorAt (.inl i))
    let ws1 : Store NarrowWideFactorMountCm.Wide Cell := fun i => b1 (.inr (.inl i))
    let c1 : Store Compact.Stack Cell := fun i => mWide (.inl i)
    let b2 : Store NarrowWideFactorMountCm.Base Cell :=
      fun i => mNar (CofinalWinningMixedDriverCm.factorAt (.inl i))
    let ws2 : Store NarrowWideFactorMountCm.Wide Cell := fun i => b2 (.inr (.inl i))
    let c2 : Store Compact.Stack Cell := fun i => mNar (.inl i)
    (∀ i, ws1 i = b1 (.inr (.inl i))) ∧
    (∀ i, c1 i = NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil []) (NarrowWideFactorMountCm.compactAt i)) ∧
    ws1 WideReachedMainErasureCm.replyPort = (batch WideReachedQueueArchiveCm.Item.raw xs).reverse ∧
    (∀ p, NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil []) p = mWide (CofinalWinningMixedDriverCm.factorAt p)) ∧
    (∀ i, ws2 i = b2 (.inr (.inl i))) ∧
    (∀ i, c2 i = NarrowWideFactorMountCm.bank b2 (Walk.place [] .nil []) (NarrowWideFactorMountCm.compactAt i)) ∧
    ws2 WideReachedMainErasureCm.replyPort = (batch WideReachedQueueArchiveCm.Item.raw xs).reverse ∧
    (∀ p, NarrowWideFactorMountCm.bank b2 (Walk.place [] .nil []) p = mNar (CofinalWinningMixedDriverCm.factorAt p)) := by
  intro mWide b1 ws1 c1 b2 ws2 c2
  have hWideWalk : ∀ p : Walk.Port,
      mWide (CofinalWinningMixedDriverCm.factorAt (.inr p)) =
        mPrep (CofinalWinningMixedDriverCm.factorAt (.inr p)) := by
    intro p
    refine (mWideOfPrep_other mPrep wideDone _ (fun i hEq => ?_)).symm
    have hSame := finishPort_inj hEq
    cases i <;> cases hSame
  have hWalk1 : ∀ p : Walk.Port,
      Walk.place [] T.nil [] p = mWide (CofinalWinningMixedDriverCm.factorAt (.inr p)) := by
    intro p
    rw [hWideWalk p]
    cases p with
    | ctx =>
      have hPort : CofinalWinningMixedDriverCm.factorAt (.inr .ctx) = CofinalPrepareReceiptsCm.scanCtxAt :=
        finishPort_inr_inl_nonCompact (.inr .ctx) (fun _ h => by cases h)
      rw [hPort]
      exact hScanCtx.symm
    | _ => exact (hScanBlank _ (by nofun)).symm
  have hView1 : ∀ p, NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil []) p =
      mWide (CofinalWinningMixedDriverCm.factorAt p) := by
    rintro (p | p)
    · rfl
    · exact hWalk1 p
  have hView2 : ∀ p, NarrowWideFactorMountCm.bank b2 (Walk.place [] .nil []) p =
      mNar (CofinalWinningMixedDriverCm.factorAt p) := by
    rintro (p | p)
    · rfl
    · exact (hWalk1 p).trans (hNarScanPres p).symm
  have hCompactFactor : ∀ i : Compact.Stack,
      CofinalWinningMixedDriverCm.factorAt (NarrowWideFactorMountCm.compactAt i) = .inl i :=
    fun i => CofinalWinningDriverCm.outputPort i
  refine ⟨fun _ => rfl, fun i => ?_, ?_, hView1, fun _ => rfl, fun i => ?_, hNarReply, hView2⟩
  · rw [hView1, hCompactFactor i]
  · change mWide (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort)))) = _
    have hPort : CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort))) =
        CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr WideReachedMainErasureCm.replyPort))) := rfl
    dsimp only [mWide]
    rw [hPort, ← mWideOfPrep_end mPrep wideDone (.inr WideReachedMainErasureCm.replyPort)]
    exact hWideReply
  · rw [hView2, hCompactFactor i]

/-! ### Section 4c. Stage-3 Odd-Narrow Plan Construction, Scale Bounds, & Store Transport -/

/-- Every entry `g ∈ gs` read by `rGroupedPool column N` satisfies `NarrowGroupedStripRawArchiveCm.RawGroup`
and `gs.length = auxGroups N`! -/
theorem rawGroups_of_rGroupedPool_read {N : ℕ} [NeZero N] (column : Parameters)
    {bits tail : List Bool}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hRead : (rGroupedPool column N).read bits = some (gs, tail)) :
    gs.length = auxGroups N ∧
    ∀ g ∈ gs, NarrowGroupedStripRawArchiveCm.RawGroup N (MGrp N) (nGrp N) (auxCount column N)
      (Wave3GConcreteOpeningWiringCm.groupOutcomes N (nGrp N) g) := by
  have go : ∀ (c : ℕ) (bs rem : List Bool)
      (out : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))),
      (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N (MGrp N) (nGrp N) (auxCount column N)) c).read bs =
        some (out, rem) →
      out.length = c ∧
      ∀ g ∈ out, NarrowGroupedStripRawArchiveCm.RawGroup N (MGrp N) (nGrp N) (auxCount column N)
        (Wave3GConcreteOpeningWiringCm.groupOutcomes N (nGrp N) g) := by
    intro c
    induction c with
    | zero =>
      intro bs rem out h
      simp only [FreshAuxPaidPoolCm.pool, Reader.read, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨rfl, fun _ h => nomatch h⟩
    | succ c ih =>
      intro bs rem out h
      rw [FreshAuxPaidPoolCm.pool, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at h
      obtain ⟨hd, mid, hHd, hTailBind⟩ := h
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hTailBind
      obtain ⟨tl, rem', hTl, hDone⟩ := hTailBind
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
      obtain ⟨rfl, _⟩ := hDone
      obtain ⟨hLen, hRest⟩ := ih mid rem' tl hTl
      refine ⟨by simp [hLen], ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hMem
      · cases g with
        | none => exact .empty rfl
        | some pair =>
          rcases pair with ⟨⟨Q, r⟩, xs⟩
          exact .live hHd
      · exact hRest g hMem
  exact go (auxGroups N) bits tail gs hRead

/-- Exact correspondence between each band job `bandJob` in `column.descending.map (ExactAuxJobCodecCm.job ...)`
and the corresponding `step ∈ room.chain` from `room.encoded`! -/
theorem step_bandJob_specs
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N)
    (descEq : column.descending = room.parameters.descending)
    (idx : Fin column.descending.length) :
    let allJobs := column.descending.map
      (ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric)
    let bandJob := allJobs[idx.val]'(by simp [allJobs, idx.isLt])
    let hRevLen : room.chain.reverse.length = column.descending.length := by
      rw [descEq]; exact room.encoded.length_eq
    let step := room.chain.reverse[idx.val]'(hRevLen.symm ▸ idx.isLt)
    step ∈ room.chain ∧
    bandJob.lower = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N ∧
    bandJob.upper = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.upper N ∧
    bandJob.band.sourceSpan =
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (((step.upper : ℝ) + room.narrow) / 2) N ∧
    bandJob.band.bulkSpan =
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N ∧
    bandJob.band.rational = bandJob.lower ∧
    bandJob.band.lower =
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N ∧
    bandJob.band.upper =
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N ∧
    bandJob.band.height = MGrp N ∧
    bandJob.band.fast = false := by
  intro allJobs bandJob hRevLen step
  have hEnc : List.Forall₂ (CofinalCommonBaseCm.carriesWithBase room.narrow room.algebraic
      room.parameters.base) room.chain.reverse column.descending :=
    descEq.symm ▸ room.encoded
  have hCar := List.forall₂_iff_get.mp hEnc |>.2 idx.val (hRevLen.symm ▸ idx.isLt) idx.isLt
  simp only [List.get_eq_getElem] at hCar
  obtain ⟨old, hOld, hSpecEq⟩ := hCar
  obtain ⟨hTL, hTU, hSS, hBS, hRat, hAL, hAU, _, hFast⟩ := hOld
  have hMem : step ∈ room.chain := List.mem_reverse.mp (List.getElem_mem _)
  have hAlpha : ∀ (c : ScaleBandJobCm.Coefficient) (r : ℚ),
      value c = r →
      ExactAuxJobCodecCm.alphabet (stockAuxPlan column margin N pos).numeric c =
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u r N := by
    intro c r hr
    rw [ExactAuxJobCodecCm.alphabet_exact]
    have hVal : ((c.numerator : ℝ) / (c.denominator : ℝ)) = (r : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hr
      simpa only [RationalBandSpecsCm.value, Rat.cast_div, Rat.cast_natCast] using this
    rw [hVal]
    rfl
  have hJobAt : bandJob = ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
      (column.descending[idx.val]'idx.isLt) := by
    simp [bandJob, allJobs]
  have hWid : ∀ (f : ScaleBandJobCm.Spec → ScaleBandJobCm.Coefficient),
      (f (CofinalCommonBaseCm.widened room.parameters.base old) = f old) →
      value (f (column.descending[idx.val]'idx.isLt)) = value (f old) := by
    intro f hf; rw [hSpecEq, hf]
  have hEqTL : value (column.descending[idx.val]'idx.isLt).targetLower = step.lower :=
    (hWid ScaleBandJobCm.Spec.targetLower rfl).trans hTL
  have hEqTU : value (column.descending[idx.val]'idx.isLt).targetUpper = step.upper :=
    (hWid ScaleBandJobCm.Spec.targetUpper rfl).trans hTU
  have hEqSS : value (column.descending[idx.val]'idx.isLt).sourceSpan = (step.upper + room.narrow) / 2 :=
    (hWid ScaleBandJobCm.Spec.sourceSpan rfl).trans hSS
  have hEqBS : value (column.descending[idx.val]'idx.isLt).bulkSpan = room.narrow :=
    (hWid ScaleBandJobCm.Spec.bulkSpan rfl).trans hBS
  have hEqRat : value (column.descending[idx.val]'idx.isLt).rational = step.lower :=
    (hWid ScaleBandJobCm.Spec.rational rfl).trans hRat
  have hEqAL : value (column.descending[idx.val]'idx.isLt).algebraicLower = room.algebraic :=
    (hWid ScaleBandJobCm.Spec.algebraicLower rfl).trans hAL
  have hEqAU : value (column.descending[idx.val]'idx.isLt).algebraicUpper = step.anchor :=
    (hWid ScaleBandJobCm.Spec.algebraicUpper rfl).trans hAU
  have hFastEq : (column.descending[idx.val]'idx.isLt).fast = false := by
    rw [hSpecEq]; exact hFast
  have hHtEq : ExactAuxDegreeMountCm.height (stockAuxPlan column margin N pos).numeric = MGrp N :=
    (ExactAuxDegreeMountCm.exact (stockAuxPlan column margin N pos).numeric).2
  refine ⟨hMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJobAt]; exact hAlpha _ _ hEqTL
  · rw [hJobAt]; exact hAlpha _ _ hEqTU
  · rw [hJobAt]
    have h1 := hAlpha _ _ hEqSS
    have hCast : (((step.upper + room.narrow) / 2 : ℚ) : ℝ) = ((step.upper : ℝ) + room.narrow) / 2 := by
      push_cast; rfl
    rwa [hCast] at h1
  · rw [hJobAt]; exact hAlpha _ _ hEqBS
  · rw [hJobAt]
    exact (hAlpha _ _ hEqRat).trans (hAlpha _ _ hEqTL).symm
  · rw [hJobAt]; exact hAlpha _ _ hEqAL
  · rw [hJobAt]; exact hAlpha _ _ hEqAU
  · rw [hJobAt]; exact hHtEq
  · rw [hJobAt]; exact hFastEq

/-- Monotonicity of `AuxiliaryPrintedScales.alphabet` in the exponent `E`. -/
theorem alphabet_mono_E {δ E₁ E₂ : ℝ} (hδ : 0 < δ) (hE : E₁ ≤ E₂) (N : ℕ) :
    AuxiliaryPrintedScales.alphabet δ E₁ N ≤ AuxiliaryPrintedScales.alphabet δ E₂ N := by
  unfold AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _)) hδ.le

private theorem H_div_size_tendsto_zero :
    Tendsto (fun N : ℕ => IntegerInputScales.H N / (N.size : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEv : ∀ᶠ N : ℕ in atTop,
      dist (IntegerInputScales.H N / (N.size : ℝ)) 0 < ε := by
    filter_upwards [IntegerInputScales.geometry,
      IntegerInputScales.Dtop.eventually_gt_atTop ((Real.log 2 / ε) ^ (3 : ℕ) + 1),
      eventually_ge_atTop (4 : ℕ)] with N ⟨hD1, hLam1, _, _, _⟩ hDBig hN4
    have hNPos : 0 < N := by omega
    have hDPos : 0 < IntegerInputScales.D N := by linarith
    have hLamPos : 0 < IntegerInputScales.lam N := by linarith
    have hSzPos : (0 : ℝ) < (N.size : ℝ) := by exact_mod_cast (Nat.size_pos.mpr hNPos)
    have hNLt : (N : ℝ) < (2 : ℝ) ^ N.size := by exact_mod_cast Nat.lt_size_self N
    have hLogNLt : Real.log (N : ℝ) < (N.size : ℝ) * Real.log 2 := by
      have h1 := Real.log_lt_log (by exact_mod_cast hNPos) hNLt
      rwa [Real.log_pow] at h1
    have hLogNEq : Real.log (N : ℝ) = IntegerInputScales.D N * IntegerInputScales.lam N := by
      unfold IntegerInputScales.D
      exact (div_mul_cancel₀ _ hLamPos.ne').symm
    have hHNonneg : 0 ≤ IntegerInputScales.H N := by
      unfold IntegerInputScales.H; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hHNonneg hSzPos.le)]
    have hRatioLe : IntegerInputScales.H N / (N.size : ℝ) ≤
        Real.log 2 / (IntegerInputScales.D N) ^ (2 / 3 : ℝ) := by
      have hSzGe : IntegerInputScales.D N * IntegerInputScales.lam N / Real.log 2 ≤ (N.size : ℝ) := by
        rw [div_le_iff₀ hLog2Pos]; linarith
      have h1 : IntegerInputScales.H N / (N.size : ℝ) ≤
          IntegerInputScales.H N / (IntegerInputScales.D N * IntegerInputScales.lam N / Real.log 2) :=
        div_le_div_of_nonneg_left hHNonneg (by positivity) hSzGe
      refine h1.trans_eq ?_
      unfold IntegerInputScales.H
      have hPow : (IntegerInputScales.D N) ^ (1 / 3 : ℝ) * (IntegerInputScales.D N) ^ (2 / 3 : ℝ) =
          IntegerInputScales.D N := by
        rw [← Real.rpow_add hDPos]; norm_num
      field_simp [hLamPos.ne', hLog2Pos.ne', (Real.rpow_pos_of_pos hDPos (2 / 3 : ℝ)).ne']
      nlinarith [hPow]
    have hDPowGt : Real.log 2 / ε < (IntegerInputScales.D N) ^ (2 / 3 : ℝ) := by
      have hBase : (Real.log 2 / ε) ^ (3 : ℕ) < IntegerInputScales.D N := by linarith
      have h1 : (Real.log 2 / ε) ^ (3 : ℕ) < ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hDPos.le]
        norm_num
        exact hBase
      have h2 : Real.log 2 / ε < (IntegerInputScales.D N) ^ (1 / 3 : ℝ) := by
        by_contra hLe
        push Not at hLe
        have := pow_le_pow_left₀ (by positivity) hLe 3
        linarith
      have hGe1 : (1 : ℝ) ≤ (IntegerInputScales.D N) ^ (1 / 3 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have hSq : (IntegerInputScales.D N) ^ (1 / 3 : ℝ) ≤ (IntegerInputScales.D N) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      exact h2.trans_le hSq
    have hLtEps : Real.log 2 / (IntegerInputScales.D N) ^ (2 / 3 : ℝ) < ε := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hDPos _)]
      have := (div_lt_iff₀ hε).mp hDPowGt
      linarith
    exact hRatioLe.trans_lt hLtEps
  exact eventually_atTop.mp hEv

private theorem alphabet_le_pow_size_div4_eventual {δ E : ℝ} (hδ : 0 < δ) (hE : 0 < E) (hE100 : E ≤ 100) :
    ∀ᶠ N : ℕ in atTop,
      AuxiliaryPrintedScales.alphabet δ E N ≤ 2 ^ (N.size / 4) ∧
      AuxiliaryPrintedScales.alphabet δ E N ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      AuxiliaryPrintedScales.alphabet δ E N ≤ LateUniformProbeFamily.width N := by
  have hSc := (AuxiliaryPrintedScales.alphabetScale δ E hδ hE).eventually
    (Iio_mem_nhds (lt_add_one E))
  have hHLog : Tendsto (fun N : ℕ => IntegerInputScales.H N / (N.size : ℝ)) atTop (𝓝 0) :=
    H_div_size_tendsto_zero
  have hEpsPos : (0 : ℝ) < (1 / 16 : ℝ) / (E + 1) := by positivity
  have hSmall := hHLog.eventually (Iio_mem_nhds hEpsPos)
  have hTB := FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0
  have hRatBits : ∀ᶠ N : ℕ in atTop,
      AuxiliaryPrintedScales.bits δ E N ≤ FifthOwnRationalPopulation.rationalBits N := by
    have h1 := (AuxiliaryPrintedScales.alphabetScale δ E hδ hE).eventually (Iio_mem_nhds (lt_add_one E))
    have hT0 := FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0
    have hRatLo : ∀ᶠ N : ℕ in atTop,
        (E + 1) * IntegerInputScales.H N <
          (FifthOwnRationalPopulation.rationalBits N : ℝ) * Real.log 2 := by
      have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hTScale : Tendsto (fun N : ℕ => (FifthWindowCase.timeBits N : ℝ) * Real.log 2 / IntegerInputScales.H N)
          atTop (𝓝 (83 / 100 : ℝ)) := by
        have hSc := (ActualFieldDegree.scale (δ := (83 / 100 : ℝ)) (by norm_num)).2
        refine hSc.congr fun N => ?_
        unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree
        push_cast; rfl
      have hEvT := hTScale.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 83 / 100))
      filter_upwards [hEvT, hT0] with N hT hH
      have hCeil : ((1024 : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)) ≤
          (FifthOwnRationalPopulation.rationalBits N : ℝ) := Nat.le_ceil _
      have h1 : (1 / 2 : ℝ) * IntegerInputScales.H N < (FifthWindowCase.timeBits N : ℝ) * Real.log 2 :=
        (lt_div_iff₀ hH).mp hT
      have hMul := mul_le_mul_of_nonneg_right hCeil hLog2Pos.le
      nlinarith
    filter_upwards [h1, hT0, hRatLo] with N hScN hH hRLo
    have hLogLt : Real.log (AuxiliaryPrintedScales.alphabet δ E N : ℝ) < (E + 1) * IntegerInputScales.H N :=
      (div_lt_iff₀ hH).mp hScN
    have hLogPow : Real.log (AuxiliaryPrintedScales.alphabet δ E N : ℝ) =
        (AuxiliaryPrintedScales.bits δ E N : ℝ) * Real.log 2 := by
      unfold AuxiliaryPrintedScales.alphabet
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hRealLt : (AuxiliaryPrintedScales.bits δ E N : ℝ) < (FifthOwnRationalPopulation.rationalBits N : ℝ) :=
      (mul_lt_mul_iff_left₀ hLog2Pos).mp (by linarith)
    exact_mod_cast hRealLt.le
  filter_upwards [hSc, hSmall, hTB, hRatBits, InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N hScN hSm hH hRB h64
  have hLogLt : Real.log (AuxiliaryPrintedScales.alphabet δ E N : ℝ) < (E + 1) * IntegerInputScales.H N :=
    (div_lt_iff₀ hH).mp hScN
  have hLogPow : Real.log (AuxiliaryPrintedScales.alphabet δ E N : ℝ) =
      (AuxiliaryPrintedScales.bits δ E N : ℝ) * Real.log 2 := by
    unfold AuxiliaryPrintedScales.alphabet
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hSzPos : (0 : ℝ) < (N.size : ℝ) := by exact_mod_cast (by omega : 0 < N.size)
  have hHLt : IntegerInputScales.H N < ((1 / 16 : ℝ) / (E + 1)) * (N.size : ℝ) :=
    (div_lt_iff₀ hSzPos).mp hSm
  have hLog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (show (1 / 2 : ℝ) < 0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have hBitsLe : AuxiliaryPrintedScales.bits δ E N ≤ N.size / 4 := by
    have hProd : (E + 1) * IntegerInputScales.H N < (1 / 16 : ℝ) * (N.size : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hHLt (by positivity : (0 : ℝ) < E + 1)
      have h2 : (E + 1) * ((1 / 16 : ℝ) / (E + 1) * (N.size : ℝ)) = (1 / 16 : ℝ) * (N.size : ℝ) := by
        field_simp
      linarith
    have hReal : (AuxiliaryPrintedScales.bits δ E N : ℝ) ≤ (N.size : ℝ) / 8 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (AuxiliaryPrintedScales.bits δ E N)]
    have hNat : 8 * AuxiliaryPrintedScales.bits δ E N ≤ N.size := by
      exact_mod_cast (show (8 : ℝ) * (AuxiliaryPrintedScales.bits δ E N : ℝ) ≤ (N.size : ℝ) by linarith)
    omega
  refine ⟨Nat.pow_le_pow_right (by decide) hBitsLe,
    Nat.pow_le_pow_right (by decide) hRB,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- Injectivity of `FieldArchiveDecodeCm.archive` on arbitrary `List T` via `FieldArchiveDecodeCm.run`
and `drawBlock_exec_zero_unique`! -/
theorem fieldArchive_inj {xs ys : List T}
    (h : FieldArchiveDecodeCm.archive xs = FieldArchiveDecodeCm.archive ys) : xs = ys := by
  have hRun₁ := FieldArchiveDecodeCm.run xs
  have hRun₂ := FieldArchiveDecodeCm.run ys
  rw [← h] at hRun₂
  have hBankEq := drawBlock_exec_zero_unique (B := FieldArchiveDecodeCm.block.draw) hRun₁.draw hRun₂.draw
  have hOutEq : tape (FieldArchiveDecodeCm.listTree xs) = tape (FieldArchiveDecodeCm.listTree ys) :=
    congrFun hBankEq .output
  have hTreeEq : FieldArchiveDecodeCm.listTree xs = FieldArchiveDecodeCm.listTree ys :=
    Wave3GConcreteGoldenStage2InstCm.treeIO_tape_inj hOutEq
  clear h hRun₁ hRun₂ hBankEq hOutEq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [FieldArchiveDecodeCm.listTree] at hTreeEq
  | cons x xs ih =>
    cases ys with
    | nil => simp [FieldArchiveDecodeCm.listTree] at hTreeEq
    | cons y ys =>
      simp only [FieldArchiveDecodeCm.listTree, List.foldr_cons] at hTreeEq
      obtain ⟨rfl, htl⟩ := T.pair.inj hTreeEq
      exact congrArg (x :: ·) (ih htl)

/-- Unified eventual scale & geometry inequalities across EVERY band `step ∈ room.chain` simultaneously
for Stage-3 Odd-Narrow plan construction and clean-shell soundness! -/
theorem narrow_band_scales_eventual
    {target : ℝ} {g : ℕ} (room : Room target g) (_hSub : RoomSubdivided room)
    (column : Parameters)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount) :
    ∀ᶠ N : ℕ in atTop,
      2 < 3 * MGrp N / 4 ∧
      LatePrivateCutoffs.units (B column) N ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      2 ^ AuxiliaryPrintedScales.bits Coppersmith.kappa_u ((room.narrow : ℝ) - Coppersmith.eta_copp) N ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N ∧
      ∀ step ∈ room.chain,
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower N ≤
          FifthOwnRationalPopulation.rationalCutoff N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.upper N ≤
          FifthOwnRationalPopulation.rationalCutoff N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N ≤
          FifthOwnRationalPopulation.rationalCutoff N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N ≤
          FifthOwnRationalPopulation.rationalCutoff N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.upper N < 3 * MGrp N / 4 ∧
        16 ≤ MGrp N * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u
          (((step.upper : ℝ) + room.narrow) / 2) N ∧
        16 ≤ MGrp N * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u
          (((step.upper : ℝ) + room.narrow) / 2) N ≤ LateUniformProbeFamily.width N ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N ≤
          LateUniformProbeFamily.width N ∧
        BulkJoinRadixWidthCm.keyBits (auxGroups N * auxCount column N + 2)
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N) ≤
          NarrowHistoryWidthMountCm.width N := by
  have hkPos : (0 : ℝ) < Coppersmith.kappa_u := by linarith [Coppersmith.kappa_u_bounds.1]
  have hNarPos : (0 : ℝ) < (room.narrow : ℝ) := Coppersmith.b_copp_pos.trans room.narrowLower
  have hBColLe : (B column : ℚ) ≤ 1024 := by
    have h1 : (B column : ℝ) ≤ 24 / 25 := by
      change (value column.base : ℝ) ≤ 24 / 25; rw [colEq]; exact room.commonCap
    exact_mod_cast (h1.trans (by norm_num : (24 / 25 : ℝ) ≤ 1024))
  -- Upper bound `E ≤ 3` covers all `step.lower`, `step.upper`, `step.anchor`, `room.narrow`
  have hAlpha3 := alphabet_le_pow_size_div4_eventual hkPos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hMGrpBig : ∀ᶠ N : ℕ in atTop,
      64 ≤ MGrp N ∧
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u 3 N < 3 * MGrp N / 4 := by
    have hHSc := (AuxiliaryPrintedScales.heightScale Coppersmith.kappa_u hkPos).eventually
      (Ioi_mem_nhds (half_lt_self (one_div_pos.mpr hkPos)))
    have hASc := (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u 3 hkPos (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (3 : ℝ) < 4))
    have hRatio : Tendsto (fun N : ℕ => IntegerInputScales.H N / FifthOwnRationalPopulation.workScale N)
        atTop (𝓝 0) := by
      have hEq : ∀ᶠ N : ℕ in atTop,
          IntegerInputScales.H N / FifthOwnRationalPopulation.workScale N =
            (FifthOwnRationalPopulation.rootScale N)⁻¹ := by
        filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hH
        unfold FifthOwnRationalPopulation.workScale
        rw [mul_comm, div_mul_eq_div_div, div_self hH.ne', one_div]
      exact (FifthOwnRationalPopulation.scaleTop.inv_tendsto_atTop).congr' (hEq.mono fun _ h => h.symm)
    have hHalfPos : (0 : ℝ) < (1 / Coppersmith.kappa_u) / 2 := half_pos (one_div_pos.mpr hkPos)
    have hSmallR := hRatio.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((1 / Coppersmith.kappa_u) / 2) / 8))
    have hWBig := FifthOwnRationalPopulation.workTop.eventually_gt_atTop
      (Real.log 256 / ((1 / Coppersmith.kappa_u) / 4))
    filter_upwards [hHSc, hASc, hSmallR, hWBig, FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0,
      FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hH hA hR hWB hW0 hT0
    have hLogM : ((1 / Coppersmith.kappa_u) / 2) * FifthOwnRationalPopulation.workScale N <
        Real.log (MGrp N : ℝ) := (lt_div_iff₀ hW0).mp hH
    have hLogA : Real.log (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u 3 N : ℝ) <
        4 * IntegerInputScales.H N := (div_lt_iff₀ hT0).mp hA
    have hHR : IntegerInputScales.H N <
        (((1 / Coppersmith.kappa_u) / 2) / 8) * FifthOwnRationalPopulation.workScale N :=
      (div_lt_iff₀ hW0).mp hR
    have hLog256 : Real.log 256 < ((1 / Coppersmith.kappa_u) / 4) * FifthOwnRationalPopulation.workScale N := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (1 / Coppersmith.kappa_u) / 4)).mp hWB
      linarith
    have hMPos : 0 < MGrp N := by
      by_contra h0
      have hEq0 : MGrp N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hEq0, Nat.cast_zero, Real.log_zero] at hLogM
      have hPosR : (0 : ℝ) < ((1 / Coppersmith.kappa_u) / 2) * FifthOwnRationalPopulation.workScale N :=
        mul_pos hHalfPos hW0
      linarith
    have hM256 : 256 < MGrp N := by
      have h1 : Real.log 256 < Real.log (MGrp N : ℝ) := by linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by norm_num), Real.exp_log (Nat.cast_pos.mpr hMPos)] at h2
      exact_mod_cast h2
    have hA4 : 4 * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u 3 N < MGrp N := by
      have hAPos : 0 < AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u 3 N := by
        unfold AuxiliaryPrintedScales.alphabet; positivity
      have hLog4 : Real.log 4 < Real.log 256 := Real.log_lt_log (by norm_num) (by norm_num)
      have hLogMul : Real.log ((4 * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u 3 N : ℕ) : ℝ) <
          Real.log (MGrp N : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_pos.mpr hAPos).ne']
        linarith
      have hExp := Real.exp_lt_exp.mpr hLogMul
      rw [Real.exp_log (by positivity), Real.exp_log (Nat.cast_pos.mpr hMPos)] at hExp
      exact_mod_cast hExp
    exact ⟨by omega, by omega⟩
  have hAuxSmall : ∀ᶠ N : ℕ in atTop, auxGroups N * auxCount column N + 2 ≤ 2 ^ N.size := by
    have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
      rw [auxEq, room.countValue]
      linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
    have hAuxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hAuxLe)
    have hU : Rate (X := fun _ => Unit) (13 / 100) (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit) (b := (13 / 100 : ℚ)) (by norm_num)
    have hCnt : Rate (X := fun _ => Unit) (13 / 100) (fun N _ => auxCount column N) :=
      hU.mono (Eventually.of_forall fun N _ => by
        unfold auxCount LatePrivateCutoffs.units
        apply Nat.pow_le_pow_right (by decide)
        apply Nat.ceil_mono
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAuxQ (Nat.cast_nonneg _)) (by norm_num))
    have hProd : Rate (X := fun _ => Unit) (13 / 100) (fun N _ => auxGroups N * auxCount column N + 2) :=
      ((((Rate.c 8).left Rate.bits).left hCnt).add ((Rate.c 2).widen (by norm_num))).mono
        (Eventually.of_forall fun N _ => by
          unfold auxGroups GroupedAuxNumeralsCm.groups; exact le_rfl)
    have hBnd := hProd.bound (1 / 100) (by norm_num)
    have hHDiv := H_div_size_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hBnd, hHDiv, InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N hP hH h64
    have hPx := hP ()
    have hSzPos : (0 : ℝ) < (N.size : ℝ) := by exact_mod_cast (by omega : 0 < N.size)
    have hHLt : IntegerInputScales.H N < (1 / 2 : ℝ) * (N.size : ℝ) := (div_lt_iff₀ hSzPos).mp hH
    have hLog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 :=
      (show (1 / 2 : ℝ) < 0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
    have hExpLe : Real.exp ((13 / 100 + 1 / 100 : ℝ) * IntegerInputScales.H N) ≤ (2 : ℝ) ^ N.size := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N.size), Real.log_pow]
      apply Real.exp_le_exp.mpr
      nlinarith
    exact_mod_cast hPx.trans hExpLe
  have hStepVals := Wave3GConcreteGoldenStage34InstCloseCm.peelingChain_steps_valid room.chain room.valid
  filter_upwards [hAlpha3, hMGrpBig, hAuxSmall, InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N ⟨hA3Pow, hA3Rat, hA3Unif⟩ ⟨hM64, hA3LtM⟩ hAux2Pow h64
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold LatePrivateCutoffs.units FifthOwnRationalPopulation.rationalCutoff FifthOwnRationalPopulation.rationalBits
    apply Nat.pow_le_pow_right (by decide)
    have hCast : ⌈(B column : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ =
        ⌈((B column : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)⌉₊ := by
      let q : ℚ := (B column : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)
      have hqCast : (q : ℝ) = ((B column : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100) := by
        dsimp only [q]; push_cast; rfl
      rw [← hqCast]
      exact le_antisymm
        (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (q : ℝ)))
        (Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q))
    rw [hCast]
    apply Nat.ceil_mono
    have hBR : ((B column : ℚ) : ℝ) ≤ 1024 := by exact_mod_cast hBColLe
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBR (Nat.cast_nonneg _)) (by norm_num)
  · exact alphabet_mono_E hkPos room.algebraicLow.le N
  · intro step hStep
    obtain ⟨hStepLo, hStepLt, hStepTop, hStepValid⟩ := hStepVals step hStep
    obtain ⟨hLoPos, hAdj, _, _, hAncLe, _⟩ := hStepValid
    have hLo3 : (step.lower : ℝ) ≤ 3 := by linarith
    have hUp3 : (step.upper : ℝ) ≤ 3 := by linarith
    have hNar3 : (room.narrow : ℝ) ≤ 3 := by linarith [room.wider, room.commonCap]
    have hSS3 : (((step.upper : ℝ) + room.narrow) / 2) ≤ 3 := by linarith
    have hAnc3 : (step.anchor : ℝ) ≤ 3 := by
      dsimp [RationalPeelingPlanCm.Step.real] at hAncLe
      linarith [room.marginPos]
    have hAPos : ∀ E, 1 ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u E N := fun E =>
      Nat.one_le_pow _ _ (by decide)
    have hAncLePow : AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N ≤ 2 ^ (N.size / 4) :=
      (alphabet_mono_E hkPos hAnc3 N).trans hA3Pow
    have hAncSz : (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N).size ≤ N.size := by
      have h1 := Nat.size_le_size hAncLePow
      rw [Nat.size_pow] at h1
      omega
    have hFldSz : (auxGroups N * auxCount column N + 2).size ≤ N.size + 1 := by
      have h1 := Nat.size_le_size hAux2Pow
      rw [Nat.size_pow] at h1
      exact h1
    refine ⟨(alphabet_mono_E hkPos hLo3 N).trans hA3Rat,
      (alphabet_mono_E hkPos hUp3 N).trans hA3Rat,
      (alphabet_mono_E hkPos hAnc3 N).trans hA3Rat,
      (alphabet_mono_E hkPos hNar3 N).trans hA3Rat,
      (alphabet_mono_E hkPos hUp3 N).trans_lt hA3LtM,
      (by omega : 16 ≤ MGrp N * 1).trans (Nat.mul_le_mul_left _ (hAPos _)),
      (by omega : 16 ≤ MGrp N * 1).trans (Nat.mul_le_mul_left _ (hAPos _)),
      (alphabet_mono_E hkPos hSS3 N).trans hA3Unif,
      (alphabet_mono_E hkPos hNar3 N).trans hA3Unif,
      ?_⟩
    unfold BulkJoinRadixWidthCm.keyBits NarrowHistoryWidthMountCm.width
    omega

/-! ### Section 4d. Zero-Work `ReachedRow` Reconstruction & `Row` Uniqueness (for `hRefEq`) -/

/-- Normalize `ReachedRow.work := 0` (leaving `index`, `row`, `answer`, `receipt`, `output`,
`sparse`, `observed`, `PreTrimSource`, and `MainReceipt` 100% invariant!). -/
@[expose] def zeroWorkRow {N : ℕ} (r : ReachedRow N) : ReachedRow N :=
  { r with work := 0 }

/-- Deterministic reconstruction of `original` (`picked.map Prod.fst |>.map zeroWorkRow`) purely
from `(rows, mainRecs)` — independent of Stage-2 coins and `ReachedRow.work`! -/
@[expose] def reconstructOriginal {N : ℕ} (rows : List (Row N)) (mainRecs : List (Record N)) :
    List (ReachedRow N) :=
  mainRecs.filterMap fun rec => (rows[rec.1]?).map fun row => ⟨rec.1, row, rec.2, 0⟩

theorem reconstructOriginal_eq_picked_zeroWork {N : ℕ}
    (lo hi minRows : ℕ)
    (rows : List (Row N))
    (completed : List (ReachedRow N))
    (numbered : List (Record N))
    (hRows : completed.map ReachedRow.row = rows)
    (hIdx : completed.map ReachedRow.index = List.range' 0 rows.length)
    (hRecs : completed.map (ReachedRow.receipt lo hi) = numbered.map (frame lo hi)) :
    let flags := MainOutcomeBitsCm.flags numbered
    let mainRecs := (((numbered.zip flags).filter Prod.snd).take (2 * minRows)).map Prod.fst
    let picked := ((completed.zip flags).filter Prod.snd).take (2 * minRows)
    reconstructOriginal rows mainRecs = (picked.map Prod.fst).map zeroWorkRow := by
  intro flags mainRecs picked
  have hLenComp : completed.length = rows.length := by
    have := congrArg List.length hRows; simpa using this
  have hLenNum : numbered.length = completed.length := by
    have := congrArg List.length hRecs; simp at this; exact this.symm
  have hAt : ∀ (i : ℕ) (hiC : i < completed.length),
      let r := completed[i]'hiC
      let entry := numbered[i]'(hiC.trans_eq hLenNum.symm)
      entry = (r.index, r.answer) ∧ rows[r.index]? = some r.row := by
    intro i hiC
    have hFrameEq : frame lo hi ((completed[i]'hiC).index, (completed[i]'hiC).answer) =
        frame lo hi (numbered[i]'(hiC.trans_eq hLenNum.symm)) := by
      have h1 := congrArg (fun l => l[i]?) hRecs
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiC,
        List.getElem?_eq_getElem (hiC.trans_eq hLenNum.symm), Option.map_some, Option.some.injEq] at h1
      exact h1
    have hPair : ((completed[i]'hiC).index, (completed[i]'hiC).answer) =
        numbered[i]'(hiC.trans_eq hLenNum.symm) :=
      frame_inj lo hi hFrameEq
    have hIdxI : (completed[i]'hiC).index = i := by
      have h1 := congrArg (fun l => l[i]?) hIdx
      have hiR : i < rows.length := hiC.trans_eq hLenComp
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiC,
        List.getElem?_range' hiR, Option.map_some, Option.some.injEq, Nat.zero_add, Nat.one_mul] at h1
      exact h1
    have hRowI : rows[i]? = some (completed[i]'hiC).row := by
      rw [← hRows, List.getElem?_map, List.getElem?_eq_getElem hiC]; rfl
    exact ⟨hPair.symm, hIdxI.symm ▸ hRowI⟩
  have hMapNum : numbered = completed.map (fun r => (r.index, r.answer)) := by
    apply List.ext_getElem (by simp [hLenNum])
    intro i h1 h2
    simp only [List.getElem_map]
    exact (hAt i (h1.trans_eq hLenNum)).1
  have hZipMapGen : ∀ (cs : List (ReachedRow N)) (fl : List Bool),
      (cs.map fun r => (r.index, r.answer)).zip fl =
        (cs.zip fl).map (fun p => ((p.1.index, p.1.answer), p.2)) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro fl
      cases fl with
      | nil => rfl
      | cons b bs => simp [ih bs]
  have hZipMap : numbered.zip flags =
      (completed.zip flags).map (fun p => ((p.1.index, p.1.answer), p.2)) := by
    rw [hMapNum]; exact hZipMapGen completed flags
  have hMainRecsEq : mainRecs = (picked.map Prod.fst).map (fun r => (r.index, r.answer)) := by
    dsimp only [mainRecs, picked]
    rw [hZipMap, List.filter_map, ← List.map_take, List.map_map, List.map_map]
    rfl
  rw [hMainRecsEq]
  unfold reconstructOriginal
  have hSubPicked : ∀ r ∈ picked.map Prod.fst, rows[r.index]? = some r.row := by
    intro r hr
    have hrC : r ∈ completed :=
      (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completed flags (2 * minRows)).subset hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrC
    exact (hAt i hi).2
  have go : ∀ xs : List (ReachedRow N), (∀ r ∈ xs, rows[r.index]? = some r.row) →
      (xs.map fun r => (r.index, r.answer)).filterMap
        (fun rec => (rows[rec.1]?).map fun row => ⟨rec.1, row, rec.2, 0⟩) =
      xs.map zeroWorkRow := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro hMem
      have hR := hMem r List.mem_cons_self
      simp only [List.map_cons, List.filterMap_cons, hR, Option.map_some]
      exact congrArg (zeroWorkRow r :: ·) (ih (fun x hx => hMem x (List.mem_cons_of_mem _ hx)))
  exact go (picked.map Prod.fst) hSubPicked

@[expose] def preTrimSource_map_zeroWorkRow {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {ends : Fin raw → Classes u v} {startClass : Classes u v}
    {t : Fibre startClass ends} {base cap : ℕ} {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t base cap ss) :
    Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t base cap (ss.map zeroWorkRow) where
  seed := src.seed
  visits := src.visits
  complete := src.complete
  initial := src.initial
  classes := src.classes
  numbered := by simpa [List.map_map, Function.comp_def, zeroWorkRow] using src.numbered
  payload := by simpa [List.map_map, Function.comp_def, zeroWorkRow] using src.payload

private theorem selected_map_zeroWorkRow {N : ℕ} :
    ∀ (xs : List (ReachedRow N)) (mask : List Bool),
      DescendantExpandedSparseCm.selected (xs.map zeroWorkRow) mask =
        (DescendantExpandedSparseCm.selected xs mask).map zeroWorkRow := by
  intro xs
  induction xs with
  | nil => intro mask; simp [DescendantExpandedSparseCm.selected]
  | cons a tl ih =>
    intro mask
    cases mask with
    | nil => simp [DescendantExpandedSparseCm.selected]
    | cons b bs =>
      unfold DescendantExpandedSparseCm.selected at ih ⊢
      cases b
      · simpa using ih bs
      · simpa using ih bs

def concreteMainOriginCert_map_zeroWorkRow
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    {rowCount : ℕ} {original : List (ReachedRow (u * v))} {mask : List Bool}
    (cert : ConcreteMainOriginCert setupOut rowCount original mask) :
    ConcreteMainOriginCert setupOut rowCount (original.map zeroWorkRow) mask where
  indexLt := fun r hr => by
    rw [selected_map_zeroWorkRow] at hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact cert.indexLt r0 hr0
  receiptOf := fun r hr =>
    let hEx : ∃ r0 ∈ DescendantExpandedSparseCm.selected original mask, zeroWorkRow r0 = r :=
      List.mem_map.mp (selected_map_zeroWorkRow original mask ▸ hr)
    let r0 := Classical.choose hEx
    let hr0 := (Classical.choose_spec hEx).1
    let hEq : zeroWorkRow r0 = r := (Classical.choose_spec hEx).2
    let rec0 := cert.receiptOf r0 hr0
    { records := rec0.records
      candidate := rec0.candidate
      saved := by rw [← hEq]; exact rec0.saved
      verified := by rw [← hEq]; exact rec0.verified
      units := by rw [← hEq]; exact rec0.units }
  atomCert := fun r hr => by
    rw [selected_map_zeroWorkRow] at hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact cert.atomCert r0 hr0

private theorem integer_inj : Function.Injective BitXCode.integer := by
  intro a b h
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m => exact congrArg Int.ofNat (BitYLocal.num_inj (T.pair.inj h).2)
    | negSucc m => cases (T.pair.inj h).1
  | negSucc n =>
    cases b with
    | ofNat m => cases (T.pair.inj h).1
    | negSucc m => exact congrArg Int.negSucc (BitYLocal.num_inj (T.pair.inj h).2)

private theorem residue_inj {N : ℕ} : Function.Injective (BitXCode.residue N) := by
  cases N with
  | zero => exact integer_inj
  | succ m =>
    intro a b h
    exact Fin.ext (BitYLocal.num_inj h)

/-- Injectivity of `FullPrivateParityCm.augmented ∘ Row.retained` on `CappedPrivateDescendantSlotCm.Row N`,
proving that `rowsA` is uniquely determined by `hA.rows` (inside `pOut.1 = .complete hA`)! -/
theorem row_augmented_inj {N : ℕ} :
    Function.Injective (fun r : Row N => FullPrivateParityCm.augmented r.retained) := by
  intro r₁ r₂ h
  dsimp only at h
  have hRet : r₁.retained = r₂.retained := by
    cases r1 : r₁.retained with
    | mk rt1 f1 =>
      cases r2 : r₂.retained with
      | mk rt2 f2 =>
        rw [r1, r2] at h
        unfold FullPrivateParityCm.augmented at h
        obtain ⟨hOrigPair, hFacEq⟩ := TenScreenPrivateParityCm.Row.mk.inj h
        have hRt : rt1 = rt2 := (T.pair.inj hOrigPair).1
        change f1 = f2 at hFacEq
        rw [hRt, hFacEq]
  have hOrig : r₁.original = r₂.original := by
    have hTree := congrArg TenScreenPrivateParityCm.Row.original hRet
    change BitYPrivate.rowTree r₁.original = BitYPrivate.rowTree r₂.original at hTree
    unfold BitYPrivate.rowTree BitYPrivate.pairCodeTree at hTree
    obtain ⟨hEnd, hScPair⟩ := T.pair.inj hTree
    obtain ⟨hA, hRP⟩ := T.pair.inj hEnd
    have hEndEq : r₁.original.endpoint = r₂.original.endpoint := by
      cases e1 : r₁.original.endpoint with
      | mk a1 r1' =>
        cases e2 : r₂.original.endpoint with
        | mk a2 r2' =>
          rw [e1, e2] at hA hRP
          exact congrArg₂ PrivateCanonicalProduct.PairCode.mk
            (BitYLocal.num_inj hA) (integer_inj (T.pair.inj hRP).1)
    have hScEq : r₁.original.scalar = r₂.original.scalar :=
      residue_inj (T.pair.inj hScPair).1
    cases o1 : r₁.original with
    | mk ep1 sc1 =>
      cases o2 : r₂.original with
      | mk ep2 sc2 =>
        rw [o1, o2] at hEndEq hScEq
        dsimp only at hEndEq hScEq
        rw [hEndEq, hScEq]
  have hFac : r₁.factors = r₂.factors := congrArg TenScreenPrivateParityCm.Row.factors hRet
  cases r₁; cases r₂; simp only at hOrig hFac; subst hOrig; subst hFac; rfl


end Wave3GConcreteGoldenMasterCloseCm
