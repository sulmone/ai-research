/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm
public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm
import all Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm
public import CofinalNativePrivateLandingCm
import all Wave3GConcreteOpeningWiringCm
import all Wave3GConcreteGoldenStage34InstCloseCm
import all Wave3GConcreteGoldenStage2ReadyCm
import all CofinalWinningDriverCm
import all Wave3GConcreteGoldenMasterCloseMidCm
import all Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm

@[expose] public section

/-! Top-level closure module for the Conditional Coppersmith ($C_m$) theorem:
assembles `Stage34ConcreteInstFullPackage rh grh` by wiring Stage 1 (`stage1_clearD_and_archives_eventual`
+ `normalizeStage1BridgeWithPStock`), Stage 2 (`stage12_clearD_to_stage34_exec` + `not_goldenCascadeBad_unpack`),
Stage 3 Wide (`wide_ready_and_paid_eventual` + `wide_queue_depth_and_good_eventual` +
`scan1_first_eq_none_of_nativeFault`), non-circular Stage 3 Odd-Narrow (`not_narrow_miss_of_auxBadFull`
+ `stage3_oddNarrow_exec_narrowBase_framed` + `oddNarrowTotalParamsOf_step_discharge`), and Stage 4
(`anchorErasureRes` + `not_concreteAuxBadFull_unpack` + `stage4_quota_on_witness_eventual` +
`buildFibreReplayAndMemberPackage`), exporting:
1. `subdivided_ideal_floor_data`
2. `completeFactorisation_coppersmith_conditional`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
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
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalWinningDriverCm (Tape finishPort receipt)
open NativeMixedLedger (Family FieldSlot slotID)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupScales SetupOpened
   probeFuel pfxOfTail pfxScreens pfxWidePool pfxAfterSetup rMainPool rWideProbe
   setupCoinsCap reader_read_take_fst)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan Stage1Point)
open Wave3GConcreteGoldenStage1BridgeCm
  (Stage1BridgeData stage1_clearD_and_archives_eventual)
open Wave3GConcreteGoldenStage1LiteralCm
  (literalOutcomeTree literalMainKey st1_literal_rows_and_key)
open Wave3GConcreteGoldenStages23Cm
  (WidePoolOut cleanExcl admitOnTail goldenCascadeBad not_goldenCascadeBad_unpack)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost concreteMainJobOf concreteMainJobOf_eventual)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2FrameCap stage2_frameCap_ge_30 preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenStage24EventualCm (stage2_mainOrigin_geometry_eventual)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   wideBudgetThird narrowTailBudget narrowBandBudget guardDepth_eq)
open Wave3GConcreteGoldenStage3ExecPackCm
  (SetupTailOut NarrowTailOut PhysicalStage34Readers concreteTailN concreteTailS
   concreteWideMidStep embedRecordsInWidePoolOut extractRecordsFromWidePoolOut)
open Wave3GConcreteGoldenWideExecBridgeCm
  (bookOfAfterMain bookOfAfterMain_spec mWideOfPrep mWideOfPrep_end mWideOfPrep_other
   widePickCap widePickCap_fits receiptOfWideItem wideNarrowRoomCap wideNarrowRoomCap_fits
   wideDemandCap wideDemandCap_fits wide_ready_and_paid_eventual scan1_first_eq_none_of_nativeFault)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenPhysReadersCm
  (tailAfterSetupCap wideQueueCap mainCascadeCap setup_caps_fit_of_sixteen
   concreteWideRawOf rWideProbe_concreteWideRawOf_read_of_setupOpened
   buildStage4ConcreteLedger_irrel_ready concreteMainJobOf_y_irrel
   guardedMainCascadeReader rawMainCascadeReader guardedWideQueueReader rawWideQueueReader)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (AdaptivePhysReadersConfig adaptivePhysReaders adaptiveNarrowReader adaptiveBandReaders
   adaptiveSummaryReader adaptiveNarrowLeafReader adaptiveBandReaders_depth_le
   adaptiveBandReaders_mean_eventual adaptiveBandAllowance_and_cutoffs_eventual
   adaptiveNarrowLeafReader_depth_le adaptiveNarrowLeafReader_read_embed
   hTailNDepth_of_adaptivePhys hTailSDepth_of_adaptivePhys hNLen_of_adaptivePhys)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots concreteMergedBook
   sparseTailBudget)
open Wave3GConcreteGoldenStage4ExecPackCm
  (concreteBodyOfOpened concreteCaps concreteSolverLimit)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits
   buildStage4ConcreteLedger wideItemsCert_of_book Stage34ExecInstBundle)
open Wave3GConcreteGoldenFibreMemberCm (concretePresents_of_stage2)
open Wave3GConcreteGoldenStage34InstCloseCm
  (RoomSubdivided rawBadGroupedCleanShell concreteAuxBadFull not_concreteAuxBadFull_unpack
   overrideRawReadersMainBounds concreteWideInput
   Stage34ConcreteInstFullPackage stage12_clearD_to_stage34_exec
   subdivided_ideal_floor_data_of_stage34_inst_full
   coppersmithGoal_of_stage34_inst_full
   SubdividedGoldenIdealFloorData)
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
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm

open CofinalNativePrivateLandingCm (searchStart)
open private rMainPool_depth_le from Wave3GConcreteOpeningWiringCm
open private rWideProbe_depth_le from Wave3GConcreteOpeningWiringCm
open private reader_read_exists_of_depth from Wave3GConcreteGoldenStage34InstCloseCm
open private mainPort_nonCompact from Wave3GConcreteGoldenStage2ReadyCm
open private publicOrPrivate from CofinalWinningDriverCm
open private batch_receipt_picked_eq_mainFrame from Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm
open private recordKeys_len_le_recordsTree_width from Wave3GConcreteGoldenMasterCloseMidCm
open private lapOverheadCap_rate_of_sizes from Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

/-! ### Section 1. Adaptive Physical-Reader & Admission Helpers -/

private theorem adaptiveWideMidStep_depth_le
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (hProbeLe : probeFuel (u * v) ≤ wideBudgetThird column fresh (u * v))
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) :
    (concreteWideMidStep column privateRates (adaptivePhysReaders cfg) wideRawOf y a).depth ≤
      wideBudgetThird column fresh (u * v) := by
  unfold concreteWideMidStep
  have hPr := rWideProbe_depth_le (B column) (u * v) (wideRawOf a)
  have hM : mainCascadeCap column fresh (u * v) ≤
      wideBudgetThird column fresh (u * v) - probeFuel (u * v) := min_le_right _ _
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
    (rWideProbe (B column) (u * v) (wideRawOf a)) _
    (mainCascadeCap column fresh (u * v)) (fun _ => by
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact Wave3GConcreteGoldenStage3InstCm.guardDepth_depth_le _ _ _)).trans ?_
  omega

private theorem adaptiveMainRead_of_job
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (afterWideProbe afterMain : List Bool) (receipts : List T) (numbered : List (Record (u * v)))
    (hJob : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain y (pOut, sOut) = some job)
    (hDepth : job.reader.depth ≤ mainCascadeCap column fresh (u * v))
    (hRead : job.reader.read afterWideProbe = some (receipts, afterMain))
    (hDecode : receipts.map cfg.decodeRec = numbered) :
    ((adaptivePhysReaders cfg).mainCascadeReader pOut sOut).read afterWideProbe =
      some ((((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * cfg.minRows)).map Prod.fst, afterMain) := by
  have hJob1 : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain (1, fun _ => 1) (pOut, sOut) = some job := by
    rwa [concreteMainJobOf_y_irrel rh grh column privateRates k odd
      hfit4 hgood cfg.loMain cfg.hiMain (1, fun _ => 1) y (pOut, sOut)]
  change (guardedMainCascadeReader rh grh column privateRates k fresh odd hfit4 hgood
    cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec pOut sOut).read afterWideProbe = _
  unfold guardedMainCascadeReader
  have hRawDepth : (rawMainCascadeReader rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec pOut sOut).depth ≤
      mainCascadeCap column fresh (u * v) := by
    unfold rawMainCascadeReader
    rw [hJob1]
    exact (Wave3GConcretePhaseChronologyCm.reader_depth_bind_done job.reader _).le.trans hDepth
  rw [guardDepth_eq hRawDepth]
  unfold rawMainCascadeReader
  rw [hJob1, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨receipts, afterMain, hRead, ?_⟩
  simp only [Reader.read, hDecode]

private theorem adaptiveWideRead_of_mount
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (QWide rWide : ℕ) (xsWide : List (Option ℤ))
    (mainRecs : List (Record (u * v)))
    (afterMain midN : List Bool) (wideOuts : List (Outcome (u * v) Word))
    (hWideField : sOut.1.2 = some ((QWide, rWide), xsWide))
    (hKeep : wideKeepConcrete column (u * v) QWide rWide xsWide)
    (hDepth : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)).depth ≤
      wideQueueCap column fresh (u * v))
    (hRead : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)).read afterMain =
      some (wideOuts, midN)) :
    ((adaptivePhysReaders cfg).wideQueueReader pOut sOut mainRecs).read afterMain =
      some (wideOuts, midN) := by
  change (guardedWideQueueReader rh grh column margin fresh pOut sOut mainRecs).read afterMain = _
  unfold guardedWideQueueReader
  have hRawEq : rawWideQueueReader rh grh column margin pOut sOut mainRecs =
      WideReachedQueueBookCm.reader
        (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) := by
    unfold rawWideQueueReader
    rw [hWideField]
    simp only [hKeep, ite_true]
  rw [hRawEq, guardDepth_eq hDepth]
  exact hRead

private theorem adaptiveWideMidStep_read_of_opened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k before fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (a : WidePoolOut)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (afterMain : List Bool) (receipts : List T) (numbered : List (Record (u * v)))
    (hJob : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain (x.1, x.2.1)
      (a.1, ((a.2, concreteWideRawOf (u * v) column a), some setupOut.wide.wordWide)) = some job)
    (hDepth : job.reader.depth ≤ mainCascadeCap column fresh (u * v))
    (hRead : job.reader.read setupOut.wide.afterWideProbe = some (receipts, afterMain))
    (hDecode : receipts.map cfg.decodeRec = numbered) :
    (concreteWideMidStep column privateRates (adaptivePhysReaders cfg)
      (concreteWideRawOf (u * v) column) (x.1, x.2.1) a).read setupOut.wide.afterWidePool =
      some (embedRecordsInWidePoolOut a
        ((((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
          (2 * cfg.minRows)).map Prod.fst), afterMain) :=
  Wave3GConcreteGoldenStage3ExecPackCm.concreteWideMidStep_read column privateRates
    (adaptivePhysReaders cfg) (concreteWideRawOf (u * v) column) (x.1, x.2.1) a
    setupOut.wide.afterWidePool setupOut.wide.afterWideProbe afterMain
    (some setupOut.wide.wordWide) _
    (rWideProbe_concreteWideRawOf_read_of_setupOpened setupOut a)
    (adaptiveMainRead_of_job cfg (x.1, x.2.1) a.1
      ((a.2, concreteWideRawOf (u * v) column a), some setupOut.wide.wordWide)
      job setupOut.wide.afterWideProbe afterMain receipts numbered hJob hDepth hRead hDecode)

private theorem admitOnTail_of_opened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {odd : Odd (u * v)} {pos : 0 < u * v}
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    (hadmit : CofinalPrivateOversampleAdmissionCm.admitted rh
      (Link1AcceptedClosure.production_character_grh grh)
      (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x)
    (hScrRead : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    {C : Type}
    (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C)
    (haRaw : letI : NeZero (u * v) := ⟨pos.ne'⟩
      a.1.2 = some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    admitOnTail (B privateRates) (ζ privateRates)
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood) (x.1, x.2.1) a := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨res, afterA', hRead', hHit⟩ := hadmit
  have hPair := Option.some.inj (hRead'.symm.trans hScrRead)
  have hAfterEq : afterA' = afterA := congrArg Prod.snd hPair
  have hfieldFits : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]; exact le_max_right _ _
  obtain ⟨rem', htake⟩ := reader_read_take_fst
    (rMainPool (u * v) (B column)) afterA s.toAdmitted.fresh
    (some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)) setupOut.main.afterMainPool
    hfieldFits setupOut.main.hMainField
  have htake' : (CofinalMainPoolAdmissionCm.field (u * v) (nMain (u * v)) 1 (B column)).read
      (afterA.take s.toAdmitted.fresh) =
      some (some (CofinalMainPoolLawCm.raw setupOut.main.leafMain), rem') := htake
  have hmeq : s.toAdmitted.mask (afterA'.take s.toAdmitted.fresh) =
      Wave3GConcreteGoldenStages23Cm.maskOfRaw
        (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood) a.1.2 := by
    rw [hAfterEq, s.mask_eq]
    change CofinalMainPoolAdmissionCm.onWord (N := u * v) (n := nMain (u * v)) (fields := 1)
      (B column) (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
      (afterA.take s.toAdmitted.fresh) = _
    rw [CofinalMainPoolAdmissionCm.onWord, htake', haRaw]
    rfl
  unfold admitOnTail
  rwa [← hmeq]

private theorem keys_len_le_factorScan_width {N : ℕ} (lo hi : ℕ) (r : Record N) :
    (PrivateDescendantTagsCm.keys lo hi r.2).length ≤
      width (BitTape.Private.FactorScan.tree r.2) := by
  cases hO : r.2 with
  | failed => simp [PrivateDescendantTagsCm.keys]
  | factor _ _ => simp [PrivateDescendantTagsCm.keys]
  | row rs =>
    change (PrivateDescendantTagsCm.recordKeys lo hi rs).length ≤ _
    have hT : width (BitTape.Private.Log.recordsTree rs) ≤
        width (BitTape.Private.FactorScan.tree (.row rs : Outcome N PrivateWordProduct.Records)) := by
      unfold BitTape.Private.FactorScan.tree
      rw [TreeIO.pair_width]; omega
    exact (recordKeys_len_le_recordsTree_width lo hi rs).trans hT

/-! ### Section 2. Eventual `WideReadyWitness` & Odd-Narrow Sound-Scale Helpers -/

private def concreteWideInputTight
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (pos : 0 < u * v) (hDegWide : nWide (B column) (u * v) + 2 ≤ (u * v).size)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ) (wideRaw : T)
    (hWideRaw : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
      (.row setupOut.wide.leafWide) wideRaw) :
    WideReachedContextCodecCm.Input :=
  ⟨rh, Link1AcceptedClosure.production_character_grh grh,
    ⟨u * v, nWide (B column) (u * v), MWide (B column) (u * v), 1,
      WideAuxJobInputCm.origin rowCount (u * v), wideRaw, setupOut.wide.leafWide, hWideRaw,
      (u * v).size,
      fun i => Nat.size_le_size (by
        rw [← setupOut.wide.hPWideForm none]; exact setupOut.wide.hPWideCoeff none i)⟩,
    pos, hDegWide⟩

private theorem wideMountedTight_reader_eq_concrete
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
        (concreteWideInputTight pos hDegWide setupOut rowCount wideRaw hWideRaw)) ps =
    WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v)
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide) ps :=
  (wideReachedQueueReader_congr
    (WideDirectContextBlockCm.mounted (wideRates column margin)
      (concreteWideInputTight pos hDegWide setupOut rowCount wideRaw hWideRaw))
    (WideDirectContextBlockCm.mounted (wideRates column margin)
      (concreteWideInput pos hDegWide setupOut rowCount wideRaw hWideRaw))
    rfl rfl rfl rfl rfl HEq.rfl rfl ps).trans
    (eq_of_heq (wideMounted_reader_eq_concrete pos hDegWide setupOut rowCount wideRaw hWideRaw ps))

private structure WideReadyWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (N : ℕ) where
  u : ℕ
  v : ℕ
  hu : Fact (2 < u)
  hv : Fact (2 < v)
  huv : u * v = N
  pos : 0 < u * v
  odd : Odd (u * v)
  hDegWide : nWide (B column) (u * v) + 2 ≤ (u * v).size
  s : ConcreteSetup rh grh column privateRates margin k odd pos
  x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
    (s.toAdmitted.before + s.toAdmitted.fresh)
  hA : History
  afterA : List Bool
  setupOut : @SetupOpened rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    s.toAdmitted.before s.toAdmitted.fresh x hA afterA
  rowCount : ℕ
  wideRaw : T
  hWideRaw : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
    (.row setupOut.wide.leafWide) wideRaw
  hBadSz :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    (WideReachedResidentRowCm.bad
      (concreteWideInputTight pos hDegWide setupOut rowCount wideRaw hWideRaw).row).natAbs.size ≤
        N.size ^ 3 + 1
  hRawCap :
    let nMax := max (nMain N) (max (nWide (B column) N) (nGrp N))
    let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
      (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10
    width wideRaw ≤
      32 * N.size + (nMax + 6) * (16 * tBits + 16 * N.size + 60) + 200 + width BitYSetup.Field.fetch
  hMWideLe : MWide (B column) N ≤ N

private theorem rowWCap_rate0
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common) :
    Rate (X := fun _ => Unit) 0 (fun N _ =>
      let nMax := max (nMain N) (max (nWide (B column) N) (nGrp N))
      let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10
      32 * N.size + (nMax + 6) * (16 * tBits + 16 * N.size + 60) + 200 + width BitYSetup.Field.fetch) := by
  let c := Rate.c (X := fun _ => Unit)
  let bits := Rate.bits (X := fun _ => Unit)
  obtain ⟨_, lower, _, _, _⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hBcolEq : (B column : ℝ) = ((WideEnumeratedCofinalPlanCm.rates column margin).base : ℝ) := rfl
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by linarith
  have hDWidePos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hNMaxR : Rate (X := fun _ => Unit) 0 (fun N _ => max (nMain N) (max (nWide (B column) N) (nGrp N))) :=
    bits.mono (by
      filter_upwards [
        eventually_gt_atTop (0 : ℕ),
        NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
          (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num),
        NativeProbeActualMetadata.degree_half_eventually (δ := RetimedWideGeometryCm.degreeRate (B column))
          hDWidePos.le,
        NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
          Coppersmith.kappa_u_pos.le] with N hPos h1 h2 h3 _
      have hW : nWide (B column) N + 2 = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
        Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin N
      have hG : Wave3GExactAuxDegree.degree N = ActualFieldDegree.degree Coppersmith.kappa_u N :=
        Wave3GExactAuxDegree.exact N hPos
      unfold nMain Wave3GPrivateTenMainInputs.degree nGrp at *
      omega)
  have hSigR : Rate (X := fun _ => Unit) 0 (fun N _ =>
      (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size) := by
    have hS0 : Rate (X := fun _ => Unit) 0 (fun N _ => (RetimedMainExactSetupCm.sigma N (B column)).size) :=
      Wave3GConcreteGoldenStage1Cm.sigma_size_rate_stage1 column.base.numerator column.base.denominator
        column.base.positive (B column) rfl
    exact ((hS0.add ((c 10).left bits)).add (c 10)).mono (Eventually.of_forall fun N _ => by
      unfold FiniteGaussianCost.radius
      have h0 := BitYArithmetic.size_mul (RetimedMainExactSetupCm.sigma N (B column)) (N.size ^ 10)
      have h1 := BitYArithmetic.size_pow N.size 10
      have h3 : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
      omega)
  have hNoiseR : Rate (X := fun _ => Unit) 0 (fun N _ =>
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
  have hTBitsR : Rate (X := fun _ => Unit) 0 (fun N _ =>
      max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) :=
    ((hSigR.add hNoiseR).add (c 10)).mono (Eventually.of_forall fun _ _ => by omega)
  have hProd : Rate (X := fun _ => Unit) 0 (fun N _ =>
      (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 6) *
        (16 * (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) +
          16 * N.size + 60)) :=
    ((hNMaxR.add (c 6)).mul ((((c 16).left hTBitsR).add ((c 16).left bits)).add (c 60))).widen (by norm_num)
  exact (((((c 32).left bits).add hProd).add (c 200)).add (c (width BitYSetup.Field.fetch)))

private theorem wide_ready_and_paid_on_witness_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common) :
    let X := WideReadyWitness rh grh column privateRates margin k
    ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      letI := w.hu
      letI := w.hv
      letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
      let xWide := concreteWideInputTight w.pos w.hDegWide w.setupOut w.rowCount w.wideRaw w.hWideRaw
      WideDirectCoefficientCm.Ready
        (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
        (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) ∧
      (∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xWide).field.Active R →
        WideDirectDescentCm.reportUnit
          (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
          (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) *
          LateInternalGatePrices.genus R.child ≤
        CofinalWideResidentGeometryCm.reports (wideRates column margin) ⟨xWide, rfl⟩) := by
  let X := WideReadyWitness rh grh column privateRates margin k
  let zOf : ∀ N, X N → CofinalWideResidentGeometryCm.Reached N := fun N w =>
    letI := w.hu
    letI := w.hv
    letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
    ⟨concreteWideInputTight w.pos w.hDegWide w.setupOut w.rowCount w.wideRaw w.hWideRaw, w.huv⟩
  have hDeg : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (CofinalWideResidentGeometryCm.resident (zOf N w)).d =
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N :=
    Eventually.of_forall fun N w => by
      rcases w with ⟨u, v, hu, hv, rfl, pos, odd, hDegWide, s, x, hA, afterA, setupOut,
        rowCount, wideRaw, hWideRaw, hBadSz, hRawCap, hMWideLe⟩
      exact Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin (u * v)
  have hHt : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (CofinalWideResidentGeometryCm.resident (zOf N w)).S.height =
        AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N :=
    Eventually.of_forall fun N w => by
      rcases w with ⟨u, v, hu, hv, rfl, pos, odd, hDegWide, s, x, hA, afterA, setupOut,
        rowCount, wideRaw, hWideRaw, hBadSz, hRawCap, hMWideLe⟩
      rfl
  have hElig : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (WideReachedResidentRowCm.bad (zOf N w).input.row).natAbs.size ≤ N.size ^ 3 + 1 :=
    Eventually.of_forall fun _ w => w.hBadSz
  have hArchRate : Rate (X := X) 0 (fun N w => width (zOf N w).input.row.raw) :=
    ((rowWCap_rate0 room column margin mp hm10000 colEq).pull (fun _ _ => ())).mono
      (Eventually.of_forall fun _ w => w.hRawCap)
  have hCoeffRate : Rate (X := X) 0 (fun N w => (zOf N w).input.row.B) :=
    Rate.bits.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨u, v, hu, hv, rfl, pos, odd, hDegWide, s, x, hA, afterA, setupOut,
        rowCount, wideRaw, hWideRaw, hBadSz, hRawCap, hMWideLe⟩
      exact le_rfl)
  have hHeightRate : Rate (X := X) 0 (fun N w => (zOf N w).input.row.height.size) :=
    Rate.bits.mono (Eventually.of_forall fun N w => by
      rcases w with ⟨u, v, hu, hv, rfl, pos, odd, hDegWide, s, x, hA, afterA, setupOut,
        rowCount, wideRaw, hWideRaw, hBadSz, hRawCap, hMWideLe⟩
      exact Nat.size_le_size hMWideLe)
  have hEv := wide_ready_and_paid_eventual room column margin mp hm10000 colEq
    zOf hDeg hHt hElig hArchRate hCoeffRate hHeightRate
  filter_upwards [hEv] with N hE w
  have hW := hE w
  have hCast : ∀ {N' : ℕ} (hN : N' = N) (xW : WideReachedContextCodecCm.Input) (hx : xW.row.N = N'),
      (WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted (wideRates column margin) xW)
          (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xW, hx.trans hN⟩) ∧
        ∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xW).field.Active R →
          WideDirectDescentCm.reportUnit (WideDirectContextBlockCm.mounted (wideRates column margin) xW)
            (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xW, hx.trans hN⟩) *
            LateInternalGatePrices.genus R.child ≤
          CofinalWideResidentGeometryCm.reports (wideRates column margin) ⟨xW, hx.trans hN⟩) →
      (WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted (wideRates column margin) xW)
          (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xW, hx⟩) ∧
        ∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xW).field.Active R →
          WideDirectDescentCm.reportUnit (WideDirectContextBlockCm.mounted (wideRates column margin) xW)
            (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xW, hx⟩) *
            LateInternalGatePrices.genus R.child ≤
          CofinalWideResidentGeometryCm.reports (wideRates column margin) ⟨xW, hx⟩) := by
    intro N' hN xW hx h; subst hN; exact h
  exact hCast w.huv _ rfl hW

private theorem narrow_bulkSpan_ge_4_and_lower_le_upper_eventual
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ)
    (descEq : column.descending = room.parameters.descending) :
    ∀ᶠ N : ℕ in atTop,
      4 ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N ∧
      ∀ (pos : 0 < N) (idx : Fin column.descending.length),
        let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
          (column.descending[idx.val]'idx.isLt)
        bandJob.band.lower ≤ bandJob.band.upper ∧
        4 ≤ bandJob.band.bulkSpan := by
  have hkPos : (0 : ℝ) < Coppersmith.kappa_u := Coppersmith.kappa_u_pos
  have hNarPos : (0 : ℝ) < (room.narrow : ℝ) := Coppersmith.b_copp_pos.trans room.narrowLower
  have h4 : ∀ᶠ N : ℕ in atTop, 4 ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N := by
    filter_upwards [
      (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u room.narrow hkPos hNarPos).eventually
        (Ioi_mem_nhds (by linarith : (room.narrow : ℝ) / 2 < room.narrow)),
      FifthOwnRationalPopulation.timeTop.eventually_gt_atTop (2 * Real.log 4 / room.narrow)] with N hSc hH
    have hHPos : 0 < IntegerInputScales.H N :=
      (div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hNarPos).trans hH
    have hLog := (lt_div_iff₀ hHPos).mp hSc
    have hGt4 : Real.log 4 < Real.log (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N : ℝ) := by
      have h1 : 2 * Real.log 4 < IntegerInputScales.H N * (room.narrow : ℝ) := (div_lt_iff₀ hNarPos).mp hH
      linarith
    have hPosA : (0 : ℝ) < (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((Real.log_lt_log_iff (by norm_num) hPosA).mp hGt4).le
  have hAlgLeAnc : ∀ step ∈ room.chain, ∀ N : ℕ,
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor N := by
    intro step hStep N
    obtain ⟨_, _, _, hStepValid⟩ :=
      Wave3GConcreteGoldenStage34InstCloseCm.peelingChain_steps_valid room.chain room.valid step hStep
    obtain ⟨_, _, _, hAncLo, _⟩ := hStepValid
    dsimp only [RationalPeelingPlanCm.Step.real] at hAncLo
    have hAlgLtAnc : (room.algebraic : ℝ) ≤ (step.anchor : ℝ) := by
      linarith [room.algebraicHigh, room.countLow, room.marginPos, hAncLo]
    exact alphabet_mono_E hkPos hAlgLtAnc N
  filter_upwards [h4] with N h4N
  refine ⟨h4N, fun pos idx => ?_⟩
  have hSp := step_bandJob_specs room column margin N pos descEq idx
  dsimp only at hSp
  have hJobEq : (column.descending.map
      (ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric))[idx.val]'(by simp [idx.isLt]) =
      ExactAuxJobCodecCm.job (stockAuxPlan column margin N pos).numeric
        (column.descending[idx.val]'idx.isLt) := List.getElem_map ..
  rw [hJobEq] at hSp
  exact ⟨by rw [hSp.2.2.2.2.2.2.1, hSp.2.2.2.2.2.2.2.1]; exact hAlgLeAnc _ hSp.1 N,
    by rw [hSp.2.2.2.2.1]; exact h4N⟩

private theorem readRows_depth_le_mainCascadeCap_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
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
        (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k),
        letI : NeZero (u * v) := ⟨pos.ne'⟩
        job.plan = MainRetimedMarkedReserveCm.plan (u * v) (B column) →
        job.setting = CofinalMainTotalSampleSettingCm.total (k := k) rh
          (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
          ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
           (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩ →
        job.rows.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) →
        Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job →
        job.reader.depth ≤ mainCascadeCap column s.toAdmitted.fresh (u * v) := by
  obtain ⟨hlow, _, hhigh, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hAux13 : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]; linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by linarith
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
  have hCeilR : Rate (X := fun _ => Unit) ((B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) := by
    have h0 : Rate (X := fun _ => Unit) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
        (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    have hEq : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) = (B privateRates : ℝ) + (z : ℝ) / 2 := by
      push_cast; linarith
    rwa [hEq] at h0
  have hRootR := Wave3GConcreteGoldenStage2InstCm.rootDepthCap_rate (X := fun _ => Unit) hlow hhigh
  have hNeedR : Rate (X := fun _ => Unit) ((B privateRates : ℝ) + (z : ℝ) / 2 + (B column : ℝ))
      (fun N _ => 20 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
        (N.size * Wave3GConcreteGoldenStage2InstCm.rootDepthCap (B column) N) +
        setupCoinsCap (auxCount column N) N + 100)) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    have hAuxR : Rate (X := fun _ => Unit) (5 / 8 : ℝ) (fun N _ => setupCoinsCap (auxCount column N) N) := by
      unfold setupCoinsCap probeFuel
      have hQ13 : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
        (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hAux13)
      have hU : Rate (X := fun _ => Unit) (13 / 100 : ℝ) (fun N _ => auxCount column N) :=
        (RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit) (b := (13 / 100 : ℚ)) (by norm_num)).widen (by norm_num) |>.mono
          (Eventually.of_forall fun N _ => by
            unfold auxCount LatePrivateCutoffs.units
            apply Nat.pow_le_pow_right (by decide)
            apply Nat.ceil_mono
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ13 (Nat.cast_nonneg _)) (by norm_num))
      have hPoly : Rate (X := fun _ => Unit) 0 (fun N _ => 20 * N.size ^ 37) :=
        (Rate.c 20).left (Rate.bits.pow 37)
      have hPF : Rate (X := fun _ => Unit) (5 / 8 : ℝ) (fun N _ => FixedCompactProbeBudgetCm.fuel N) :=
        FixedCompactProbeBudgetCm.fuel_rate (X := fun _ => Unit)
      have hGrp : Rate (X := fun _ => Unit) (13 / 100 : ℝ)
          (fun N _ => 160 * N.size ^ 38 * (auxCount column N + 1)) :=
        ((Rate.c 160).left (Rate.bits.pow 38)).left (hU.add ((Rate.c 1).widen (by norm_num)))
      have hAll := ((((hPoly.widen (by norm_num : (0 : ℝ) ≤ 5 / 8)).add hPF).add
        (hGrp.widen (by norm_num : (13 / 100 : ℝ) ≤ 5 / 8))).add hPF).add
        ((hPoly.widen (by norm_num : (0 : ℝ) ≤ 5 / 8)).add hPF)
      exact hAll.mono (Eventually.of_forall fun N _ => by omega)
    have hP1 := hCeilR.mul (Rate.bits.left hRootR)
    have hSum := (hP1.add (hAuxR.widen (by linarith))).add ((Rate.c 100).widen (by linarith))
    exact (Rate.c 20).left hSum
  have hStrict : (B privateRates : ℝ) + (z : ℝ) / 2 + (B column : ℝ) < coefficient k := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    have hBP : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
    linarith
  have hPubFit := CofinalScheduleBudgetSplitCm.fits k
    (Rate.c (X := fun _ => Unit) 0) hNeedR
    (by change (0 : ℝ) < coefficient k; linarith)
    (by change (B privateRates : ℝ) + (z : ℝ) / 2 + (B column : ℝ) < coefficient k; exact hStrict)
  have dp : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  filter_upwards [
    Wave3GConcreteGoldenStage2InstCm.root_depth_le_cap hlow hhigh,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ dp).eventually_ge_atTop 16,
    hPubFit] with
    N hRootDepth hHt16 hBudAll
  intro u v _ _ huv odd pos s hSc x hA afterA setupOut job
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  intro hPlanEq hSetEq hRowsLen hPaid
  have hQEq : job.setting.s.Q = setupOut.main.QMain := by
    rw [hSetEq]; exact setupOut.main.hleafMainQ
  have hREq : job.setting.s.r = setupOut.main.rMain := by
    rw [hSetEq]; exact setupOut.main.hleafMainR
  have hGeom : MainHybridParityCm.Geometry job.setting :=
    ⟨hQEq ▸ setupOut.main.hQMain, hREq ▸ setupOut.main.hrMain, hHt16⟩
  have hD1 := Wave3GConcreteGoldenStage2InstCm.readRows_depth_le job.plan job.setting job.lo job.hi
    (Wave3GConcreteGoldenStage2InstCm.rootDepthCap (B column) (u * v))
    (fun p hp => by
      rw [hPlanEq]; exact hRootDepth job.setting p hGeom hp.pos)
    job.start job.rows hPaid.fit
  have hD2 : job.reader.depth ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
        ((u * v).size * Wave3GConcreteGoldenStage2InstCm.rootDepthCap (B column) (u * v)) :=
    hD1.trans (Nat.mul_le_mul_right _ hRowsLen)
  have hBudLe : 20 * (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
        ((u * v).size * Wave3GConcreteGoldenStage2InstCm.rootDepthCap (B column) (u * v)) +
        setupCoinsCap (auxCount column (u * v)) (u * v) + 100) ≤ publicBudget k (u * v) :=
    hBudAll.2 ()
  have hFreshGe : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]; exact le_max_left _ _
  have hMainPoolLe : (rMainPool (u * v) (B column)).depth ≤ setupCoinsCap (auxCount column (u * v)) (u * v) := by
    have hMP := rMainPool_depth_le (u * v) (B column)
      hSc.hpos hSc.h64 (by have := hSc.hdeg2Main; omega) hSc.hradMain
    unfold setupCoinsCap; omega
  have hProbeLe : probeFuel (u * v) ≤ setupCoinsCap (auxCount column (u * v)) (u * v) := by
    unfold setupCoinsCap; omega
  have hTailLe : tailAfterSetupCap column (u * v) ≤ setupCoinsCap (auxCount column (u * v)) (u * v) := by
    have := Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add column (u * v); omega
  unfold mainCascadeCap Wave3GConcreteGoldenPhysReadersCm.postSetupRemBudget wideBudgetThird sparseTailBudget
  omega

private structure Scan1ExactWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (wideWordCap : ℕ → ℕ) (N : ℕ) where
  u : ℕ
  v : ℕ
  hu : Fact (2 < u)
  hv : Fact (2 < v)
  huv : u * v = N
  pos : 0 < u * v
  odd : Odd (u * v)
  s : ConcreteSetup rh grh column privateRates margin k odd pos
  hSc : SetupScales rh grh column k (u * v)
  x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
    (s.toAdmitted.before + s.toAdmitted.fresh)
  hA : History
  afterA : List Bool
  setupOut : @SetupOpened rh grh u v hu hv ⟨pos.ne'⟩ column (B privateRates) (ζ privateRates)
    s.toAdmitted.before s.toAdmitted.fresh x hA afterA
  st1 :
    let pt : Stage1Point rh grh column privateRates k N :=
      ⟨u, v, hu, hv, huv, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh, hSc, x, hA, afterA, setupOut⟩
    Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      (wFirst N pt) (wGrouped N pt) (wPrelude N pt) (wFeed N pt)
  hqId : st1.qSplit = splitQuery column privateRates margin (u * v) pos
  hpId : st1.pStock = stockAuxPlan column margin (u * v) pos
  lo : ℕ
  hi : ℕ
  M : ℕ
  minRows : ℕ
  rowsA : List (Row st1.qSplit.N)
  numberedA : List (Record st1.qSplit.N)
  hLoCut : lo ≤ FifthOwnRationalPopulation.rationalCutoff N
  hHiCut : hi ≤ FifthOwnRationalPopulation.rationalCutoff N
  hMLe : M ≤ stage2MCap column privateRates margin k N
  hMinEq : minRows = Wave3GPrivateTenRows32.target (u * v)
    (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))
  hKeyW : width st1.aKey.key ≤ stage2KeyW column k N
  hQLe : st1.aKey.s.Q ≤ N
  hRLe : st1.aKey.s.r ≤ N
  hRowsLenLe : rowsA.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)
  hNumLen : numberedA.length = rowsA.length
  hFrameW : ∀ r ∈ numberedA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M
  hOutW : ∀ r ∈ canonicalCompleted0 rowsA numberedA,
    (Packing.segment (r.output 0 lo hi)).length ≤ M + 1 ∧
    (Packing.segment (r.receipt lo hi)).length ≤ M + 1
  hReadA :
    (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA)
  wMain : ℕ
  wRec : ℕ
  wScanMain : ℕ
  wWide : ℕ
  wScan1 : ℕ
  xWide : WideReachedContextCodecCm.Input
  hxN : xWide.row.N = N
  qWide : ProbePlanNumbersCm.Query
  uWide : T
  loWide : ℕ
  hiWide : ℕ
  firstLoWide : ℕ
  firstHiWide : ℕ
  KWide : ℕ
  mainWide : List (Record N)
  hMainCap :
    let pt : Stage1Point rh grh column privateRates k N :=
      ⟨u, v, hu, hv, huv, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh, hSc, x, hA, afterA, setupOut⟩
    wMain ≤
    Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := N)
      (wFeed N pt) (CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (u * v) pos)
        st1.aKey.key lo hi)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
        (4 * stage2ArchWCap N + 4 * N.size + 40) + 100)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
      (Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates N
        (stage2ConcreteW column privateRates margin k (u * v) pos)
        (width st1.aKey.key) (stage2ArchWCap N) lo hi rowsA.length st1.aKey.s.Q st1.aKey.s.r 20)
      (Wave3GConcreteGoldenStage2ReadyCm.stage2Top
        (MainCofinalLevelMountCm.query (splitQuery column privateRates margin (u * v) pos)
          column.base.numerator column.base.denominator column.base.positive column.baseBound)
        (stage2FieldM column N) (stage2KeyW column k N))
      (stage2ConcreteW column privateRates margin k (u * v) pos) (fuel N)
  hRecCap : wRec ≤
    Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
      (stage2MCap column privateRates margin k N)
  hScanMainCap : wScanMain ≤
    Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap (stage2MCap column privateRates margin k N)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
  hWideEq : wWide = CofinalWideSharpPrefixRateCm.price (wideRates column margin)
    qWide ⟨xWide, hxN⟩ uWide loWide hiWide firstLoWide firstHiWide KWide mainWide
  hWideProps :
    (CofinalWideResidentGeometryCm.resident ⟨xWide, hxN⟩).d =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N ∧
    (CofinalWideResidentGeometryCm.resident ⟨xWide, hxN⟩).S.height =
      AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N ∧
    (WideReachedResidentRowCm.bad xWide.row).natAbs.size ≤ N.size ^ 3 + 1 ∧
    xWide.row.B = N.size ∧
    xWide.row.height = MWide (B column) N ∧
    xWide.row.n = nWide (B column) N ∧
    xWide.row.occurrence = 1 ∧
    xWide.row.ordinal ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N ∧
    qWide = qWideBase column privateRates margin (u * v) pos ∧
    uWide = WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) (MWide (B column) N) ∧
    width xWide.row.raw ≤
      32 * N.size + (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 6) *
        (16 * (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) +
          16 * N.size + 60) + 200 + width BitYSetup.Field.fetch ∧
    loWide = wideTop N ∧
    hiWide = FifthOwnRationalPopulation.rationalCutoff N ∧
    firstLoWide ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
    firstHiWide ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
    mainWide.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) N ∧
    KWide = wideDemandCap firstLoWide firstHiWide loWide hiWide mainWide ∧
    (∀ r ∈ mainWide, width (HistoryDemandSurveyCm.mainFrame firstLoWide firstHiWide r) ≤
      stage2MCap column privateRates margin k N)
  hScan1Cap :
    let itemsCap := 64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N
    let ordSz := (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N + itemsCap).size
    let cutSz := (FifthOwnRationalPopulation.rationalCutoff N).size
    let rawCap := ((wideWordCap N + 1) * (wideWordCap N + 4) *
        (20 * wideWordCap N + 4 * ordSz + 4 * cutSz + 81) + 8 * cutSz + 22) +
      wideWordCap N + 4 * N.size + 4 * ordSz + 4 * cutSz + 60
    wScan1 ≤ 4 * (itemsCap * (rawCap + 1)) + 20 +
      Walk.price WideReachedFactorPickCm.program (rawCap + 4 * N.size + 80) itemsCap

attribute [instance] Scan1ExactWitness.hu Scan1ExactWitness.hv

private theorem scan1_exact_bill_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (rFirst : Rate (15 / 8) wFirst) (rGrouped : Rate (15 / 8) wGrouped)
    (rPrelude : Rate (15 / 8) wPrelude) (rFeed : Rate 0 wFeed)
    (wideWordCap : ℕ → ℕ)
    (hWideWRate : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ w : Scan1ExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap N,
        letI := w.hu
        letI := w.hv
        let pt : Stage1Point rh grh column privateRates k N :=
          ⟨w.u, w.v, w.hu, w.hv, w.huv, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
            w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
        let wPrep := @fibreWPrepCap rh grh column privateRates margin k
          (wFirst N pt) (wGrouped N pt) (wPrelude N pt) (wFeed N pt)
          w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut
          w.st1 w.lo w.hi w.M w.minRows w.rowsA w.numberedA w.hA
        ∀ (d : MainFactorPickCm.Proper (w.u * w.v)),
          let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.u * w.v))
          let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.u * w.v))
          let wScan1Total := w.wScan1 + 1 +
            (ScheduledPrivateDivisorReturnCm.price (w.u * w.v) j f [] .nil d.val + 2)
          Wave3GConcreteRunsFromLandingCm.landingBill (w.u * w.v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k w.pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k w.pos (classEquiv.symm w.x.1) w.hA))
            (wFirst N pt + wGrouped N pt + wPrelude N pt + w.wMain +
              ((w.wRec + 1 +
                ((1 + 1 + (w.wScanMain + 1 + 3)) + 1 +
                  (((wPrep + 1 + ((w.wWide + 1 + wScan1Total) + 1 + (1 + 2))) + 2) + 1 +
                    ((tape T.nil).length + 2)))) + 2)) ≤
            publicBudget k (w.u * w.v) := by
  let X := Scan1ExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap
  let ptOf : ∀ N, X N → Stage1Point rh grh column privateRates k N := fun N w =>
    ⟨w.u, w.v, w.hu, w.hv, w.huv, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
      w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
  obtain ⟨hlow, _, hBcol2425Q, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBprivLo : (19 / 20 : ℝ) ≤ (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
  have hCeilR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) := by
    have h0 : Rate (X := X) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
        (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    have hEq : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) = (B privateRates : ℝ) + (z : ℝ) / 2 := by
      push_cast; linarith
    rwa [hEq] at h0
  have hMCapR : Rate (X := X) 0 (fun N _ => stage2MCap column privateRates margin k N) :=
    stage2MCap_rate0 room column privateRates z margin k zp colEq privateSlack marginBase
  have hCutSz : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    rationalCutoff_rate_1100.size
  have hSavedWR : Rate (X := X) 0 (fun N w => width (ProbePlanNumbersCm.saved w.st1.qSplit)) := by
    refine ((((Rate.c 4).left Rate.bits).add
      (Rate.c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)))).add (Rate.c 4)).mono
      (Eventually.of_forall fun N w => ?_)
    rw [w.hqId]
    change width (EnumeratedScheduleCm.packet (w.u * w.v)
      (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)) ≤ _
    unfold EnumeratedScheduleCm.packet
    rw [TreeIO.pair_width, w.huv]
    have := BitTape.Genus.width_num N; omega
  obtain ⟨_, _, _, hFieldMR0, hKeyWR0, _, _⟩ :=
    stage2_poly_caps_and_DB_eventual room column privateRates margin k colEq
  have hPrepR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w =>
      @fibreWPrepCap rh grh column privateRates margin k
        (wFirst N (ptOf N w)) (wGrouped N (ptOf N w)) (wPrelude N (ptOf N w)) (wFeed N (ptOf N w))
        w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut
        w.st1 w.lo w.hi w.M w.minRows w.rowsA w.numberedA w.hA) :=
    fibreWPrepCap_rate (X := X) rh grh column privateRates z margin k zp zSmall hBprivLo privateSlack
      (fun _ w => w.u) (fun _ w => w.v) (fun _ w => w.hu) (fun _ w => w.hv)
      (fun _ w => w.huv) (fun _ w => w.odd) (fun _ w => w.pos)
      (fun _ w => w.s) (fun _ w => w.x) (fun _ w => w.hA) (fun _ w => w.afterA) (fun _ w => w.setupOut)
      (fun N w => wFirst N (ptOf N w)) (fun N w => wGrouped N (ptOf N w))
      (fun N w => wPrelude N (ptOf N w)) (fun N w => wFeed N (ptOf N w))
      (fun _ w => w.st1) (fun _ w => w.hqId) (fun _ w => w.hpId)
      (fun _ w => w.lo) (fun _ w => w.hi) (fun _ w => w.M) (fun _ w => w.minRows)
      (fun _ w => w.rowsA) (fun _ w => w.numberedA) (fun _ w => w.hA)
      (fun _ w => w.x.2.1) (fun _ w => List.ofFn w.x.2.2) (fun _ w => w.afterA)
      (fun _ w => w.hReadA)
      (rFirst.pull ptOf) (rGrouped.pull ptOf) (rPrelude.pull ptOf)
      (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
      (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
      (hMCapR.mono (Eventually.of_forall fun _ w => w.hMLe))
      (((Rate.c 32).left (RetimedMainFloorSharpRateCm.units_rate (X := X) hBprivPos)).mono
        (Eventually.of_forall fun N w => by
          rw [w.hMinEq]
          change 32 * LatePrivateCutoffs.units (B privateRates) (w.u * w.v) ≤ _
          rw [w.huv]))
      ((hKeyWR0.pull fun _ _ => ()).mono (Eventually.of_forall fun _ w => w.hKeyW))
      hSavedWR
      (hCeilR.mono (Eventually.of_forall fun _ w => w.hRowsLenLe))
      (fun _ w => w.hNumLen) (fun _ w => w.hFrameW) (fun _ w => w.hOutW)
  have hTargetGe : (B privateRates : ℝ) + (z : ℝ) / 2 ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hUPrivR : Rate (X := X) (B privateRates : ℝ) (fun N _ => LatePrivateCutoffs.units (B privateRates) N) :=
    RetimedMainFloorSharpRateCm.units_rate hBprivPos
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  let sOfX : ∀ N, X N → MainLevelTapeNumbersCm.Input := fun N w =>
    MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.u * w.v) w.pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
  have hFM_X : Rate (X := X) 0 (fun N _ => stage2FieldM column N) := hFieldMR0.pull (fun _ _ => ())
  have hKW_X : Rate (X := X) 0 (fun N _ => stage2KeyW column k N) := hKeyWR0.pull (fun _ _ => ())
  obtain ⟨_, _, hW_X⟩ := Wave3GConcreteGoldenStage2ReadyCm.stage2_SUW_rates hBcolSubPos sOfX (fun _ w => w.huv) (fun _ _ => rfl)
    (c column.base.numerator.size) (c column.base.denominator.size) hFM_X hKW_X
  have hW_exact : Rate (X := X) 0 (fun N w => stage2ConcreteW column privateRates margin k (w.u * w.v) w.pos) :=
    hW_X.mono (Eventually.of_forall fun N w => by
      dsimp only [stage2ConcreteW, sOfX]
      have hF1 : stage2FieldM column (w.u * w.v) = stage2FieldM column N := congrArg (stage2FieldM column) w.huv
      have hK1 : stage2KeyW column k (w.u * w.v) = stage2KeyW column k N := congrArg (stage2KeyW column k) w.huv
      rw [hF1, hK1])
  have hTopFixed_X : Rate (X := X) (B column : ℝ) (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column N) (stage2KeyW column k N) +
      MainResidentFloorWorkCm.fixed (stage2ConcreteW column privateRates margin k (w.u * w.v) w.pos) (fuel N)) :=
    (Wave3GConcreteGoldenStage2ReadyCm.stage2Top_rate hlow hBcol2425Q sOfX (fun _ w => w.huv) (fun _ _ => rfl)
      (c column.base.numerator.size) (c column.base.denominator.size) hFM_X hKW_X).mono
      (Eventually.of_forall fun N w => by
        dsimp only [stage2ConcreteW, sOfX]
        have hF1 : stage2FieldM column (w.u * w.v) = stage2FieldM column N := congrArg (stage2FieldM column) w.huv
        have hK1 : stage2KeyW column k (w.u * w.v) = stage2KeyW column k N := congrArg (stage2KeyW column k) w.huv
        rw [hF1, hK1])
  have hWWCap : Rate (X := X) 0 (fun N _ => wideWordCap N) := hWideWRate.pull (fun _ _ => ())
  have hMainR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wMain) := by
    have hCtxR : Rate (X := X) 0 (fun N w =>
        CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.u * w.v) w.pos)
          w.st1.aKey.key w.lo w.hi) :=
      Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate (X := X)
        (fun N w => splitQuery column privateRates margin (w.u * w.v) w.pos)
        (fun _ w => w.st1.aKey.key) (fun _ w => w.lo) (fun _ w => w.hi)
        (fun _ w => w.huv) (hSavedWR.mono (Eventually.of_forall fun _ w => by rw [w.hqId]))
        (hKW_X.mono (Eventually.of_forall fun _ w => w.hKeyW))
        (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
        (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
    have hLoadR := (hCeilR.right ((((c 4).left stage2ArchWCap_rate0).add ((c 4).left bits)).add (c 40))).add ((c 100).widen (by linarith))
    have hOvR := lapOverheadCap_rate_of_sizes (X := X) MainSettledSettingCm.coordinates
      hW_exact (hKW_X.mono (Eventually.of_forall fun _ w => w.hKeyW)) stage2ArchWCap_rate0
      (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
      (hCutSz.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
      (hCeilR.mono (Eventually.of_forall fun _ w => w.hRowsLenLe)).size
      (bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hQLe))
      (bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hRLe))
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    exact (stage2MainWorkCap_rate (X := X)
      (a := 2 * (B privateRates : ℝ) + (z : ℝ) / 2) (b := (B privateRates : ℝ) + (z : ℝ) / 2) (b_top := (B column : ℝ))
      (top := fun N w => Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column N) (stage2KeyW column k N))
      (W := fun _ w => stage2ConcreteW column privateRates margin k (w.u * w.v) w.pos)
      (fuelC := fun N _ => fuel N) (by linarith) (by linarith)
      (rFeed.pull ptOf) hCtxR hLoadR hCeilR hOvR hTopFixed_X).mono
      (Eventually.of_forall fun _ w => w.hMainCap)
  have hRecR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wRec) :=
    ((stage2RecWorkCap_rate (X := X) hCeilR hMCapR).widen hTargetGe).mono
      (Eventually.of_forall fun _ w => w.hRecCap)
  have hScanMainR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wScanMain) := by
    have hCap : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N _ =>
        Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap (stage2MCap column privateRates margin k N)
          (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))) := by
      unfold Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap
      have hW := Walk.price_rate MainFactorPickCm.program hMCapR hCeilR
      exact ((hW.add ((c 4).left (hCeilR.right (hMCapR.add (c 1))))).add ((c 20).widen (by linarith))).mono
        (Eventually.of_forall fun _ _ => by dsimp only; omega)
    exact (hCap.widen hTargetGe).mono (Eventually.of_forall fun _ w => w.hScanMainCap)
  have hWideR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wWide) := by
    have hDWidePos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
      obtain ⟨_, lower, _, _, _⟩ :=
        Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
      unfold RetimedWideGeometryCm.degreeRate; linarith
    have hNWideR : Rate (X := X) 0 (fun N _ => nWide (B column) N) :=
      bits.mono (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually
          (δ := RetimedWideGeometryCm.degreeRate (B column)) hDWidePos.le] with N h _
        unfold nWide at *; omega)
    have hMWideSz : Rate (X := X) 0 (fun N _ => (MWide (B column) N).size) :=
      bits.mono (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hPos _
        apply Nat.size_le_size
        unfold MWide AuxiliaryPrintedScales.height
        apply Nat.floor_le_of_le
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hPos
        have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N : ℝ) := by
          unfold ActualFieldDegree.degree ActualFieldDegree.rounded
          exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target (RetimedWideGeometryCm.degreeRate (B column)) N - 1) / 2⌉₊ + 1)
        exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one]))
    have hRowWCapR : Rate (X := X) 0 (fun N _ =>
        32 * N.size + (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 6) *
          (16 * (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
            (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) +
            16 * N.size + 60) + 200 + width BitYSetup.Field.fetch) :=
      (rowWCap_rate0 room column margin mp hm10000 colEq).pull (fun _ _ => ())
    have hMainLenR : Rate (X := X) (B privateRates : ℝ) (fun N w => w.mainWide.length) :=
      ((c 64).left hUPrivR).mono (Eventually.of_forall fun _ w => w.hWideProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hWT : Rate (X := X) 0 (fun N _ => (wideTop N).size) := by
      have hA : Rate (X := X) (103 / 100) (fun N _ => wideTop N) := by
        refine ⟨by norm_num, fun η hη => ?_⟩
        filter_upwards [
          (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u (103 / 100) Coppersmith.kappa_u_pos (by norm_num)).eventually
            (gt_mem_nhds (by linarith : (103 / 100 : ℝ) < 103 / 100 + η)),
          FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hSc hHPos _
        have hLog := (div_lt_iff₀ hHPos).mp hSc
        have hPos : (0 : ℝ) < (wideTop N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
        rw [← Real.exp_log hPos]; exact Real.exp_le_exp.mpr hLog.le
      exact hA.size
    have hKWideR : Rate (X := X) 0 (fun N w => w.KWide) := by
      have hDom : Rate (X := X) 0 (fun N w =>
          (4 * (wideTop N).size + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 10) +
          w.mainWide.length.size +
          (stage2MCap column privateRates margin k N +
            ((stage2MCap column privateRates margin k N + 1) *
              (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2) +
            (stage2MCap column privateRates margin k N *
              (38 * ((wideTop N).size + (FifthOwnRationalPopulation.rationalCutoff N).size) + 320) + 88))) :=
        (((((c 4).left hWT).add ((c 4).left hCutSz)).add (c 10)).add hMainLenR.size).add
          ((hMCapR.add (((hMCapR.add (c 1)).left (((c 4).left hCutSz).add (c 6))).add (c 2))).add
            ((hMCapR.left (((c 38).left (hWT.add hCutSz)).add (c 320))).add (c 88)))
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      have hP := w.hWideProps
      rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold wideDemandCap
      have hB : width (BandLowerDependenciesCm.bounds (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N)) ≤
          4 * (wideTop N).size + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 10 := by
        unfold BandLowerDependenciesCm.bounds; rw [TreeIO.pair_width]
        have := BitTape.Genus.width_num (wideTop N)
        have := BitTape.Genus.width_num (FifthOwnRationalPopulation.rationalCutoff N); omega
      have hFold : ∀ (rs : List (Record N)),
          (∀ r ∈ rs, width (HistoryDemandSurveyCm.mainFrame w.firstLoWide w.firstHiWide r) ≤
            stage2MCap column privateRates margin k N) →
          rs.foldr (fun a acc => max acc (max (width (HistoryDemandSurveyCm.mainFrame w.firstLoWide w.firstHiWide a))
            (max (Survey.wr (HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) a))
              (HistoryDemandSurveyCm.mainFee (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) a)))) 0 ≤
            stage2MCap column privateRates margin k N +
              ((stage2MCap column privateRates margin k N + 1) *
                (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2) +
              (stage2MCap column privateRates margin k N *
                (38 * ((wideTop N).size + (FifthOwnRationalPopulation.rationalCutoff N).size) + 320) + 88) := by
        intro rs hrs; induction rs with
        | nil => exact Nat.zero_le _
        | cons a tl ih =>
          refine max_le (ih fun r hr => hrs r (List.mem_cons_of_mem _ hr)) ?_
          have hFW := hrs a List.mem_cons_self
          have hKL := (keys_len_le_mainFrame_width (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N)
            w.firstLoWide w.firstHiWide a).trans hFW
          have hWr : Survey.wr (HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) a) ≤
              (stage2MCap column privateRates margin k N + 1) *
                (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) + 2 := by
            unfold Survey.wr; rw [listTree_width_eq_sum]
            have hEach : ∀ p ∈ HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) a,
                width (num p) + 1 ≤ 4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6 := fun p hp => by
              have hpLe := mainKeys_mem_le_hi (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) a p hp
              have := BitTape.Genus.width_num p; have := Nat.size_le_size hpLe; omega
            have hSum := (sum_list_le_mul_max _ _ _ hEach).trans (Nat.mul_le_mul_right _ hKL)
            have hStep : stage2MCap column privateRates margin k N *
                (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) ≤
                (stage2MCap column privateRates margin k N + 1) *
                  (4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 6) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
            omega
          have hFee := (mainFee_le_of_mainFrame_width (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N)
            w.firstLoWide w.firstHiWide a).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFW) 88)
          omega
      have := hFold w.mainWide hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      omega
    have hOrdSz : Rate (X := X) 0 (fun N w => w.xWide.row.ordinal.size) := by
      refine ((hCeilR.size.add bits).add (c 10)).mono (Eventually.of_forall fun N w => ?_)
      have hLe := Nat.size_le_size w.hWideProps.2.2.2.2.2.2.2.1
      have h1 := BitYArithmetic.size_add (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) (2 * N)
      have h2 : (2 * N).size ≤ N.size + 2 := by
        have h := BitYArithmetic.size_mul 2 N
        have : (2 : ℕ).size = 2 := by decide
        omega
      omega
    have hWP := wide_prefix_work_rate_at_priv (X := X) room column privateRates z margin
      zp mp hm10000 colEq marginBase
      (fun _ w => w.qWide) (fun _ w => ⟨w.xWide, w.hxN⟩) (fun _ w => w.uWide)
      (fun _ w => w.mainWide) (fun _ w => w.loWide) (fun _ w => w.hiWide)
      (fun _ w => w.firstLoWide) (fun _ w => w.firstHiWide) (fun _ w => w.KWide)
      (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)
      (fun _ w => by rw [w.hWideProps.2.2.2.2.2.2.2.2.1]; exact w.huv)
      (fun _ w => by
        rw [w.hWideProps.2.2.2.2.2.2.2.2.1, attach_qWideBase_eq_splitQuery]
        exact Wave3GConcreteGoldenStage1Cm.splitQuery_mainFixed column privateRates margin (w.u * w.v) w.pos)
      (Eventually.of_forall fun _ w => w.hWideProps.1)
      (Eventually.of_forall fun _ w => w.hWideProps.2.1)
      (Eventually.of_forall fun _ w => w.hWideProps.2.2.1)
      (hRowWCapR.mono (Eventually.of_forall fun _ w => w.hWideProps.2.2.2.2.2.2.2.2.2.2.1))
      (bits.mono (Eventually.of_forall fun _ w => by rw [w.hWideProps.2.2.2.1]))
      (hMWideSz.mono (Eventually.of_forall fun _ w => by rw [w.hWideProps.2.2.2.2.1]))
      ((WideActualFreshSetupGeometryCm.rate (X := X) hNWideR hMWideSz).mono
        (Eventually.of_forall fun _ w => by
          unfold WideDirectContextBlockCm.payload
          rw [w.hxN, w.hWideProps.2.2.2.2.2.1, w.hWideProps.2.2.2.2.1, w.hWideProps.2.2.2.2.2.2.2.2.2.1]))
      ((c 2).mono (Eventually.of_forall fun _ w => by rw [w.hWideProps.2.2.2.2.2.2.1]; decide))
      hOrdSz
      (Eventually.of_forall fun _ w => by rw [w.hWideProps.2.2.2.2.2.2.2.2.2.2.2.2.1])
      hMainLenR hKWideR
      (Eventually.of_forall fun _ w => by
        rw [w.hWideProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hF := wideDemandCap_fits w.firstLoWide w.firstHiWide w.loWide w.hiWide w.mainWide
        exact ⟨hF.1, hF.2.1, fun y hy => ⟨(hF.2.2 y hy).1, (hF.2.2 y hy).2.1⟩⟩)
    exact hWP.mono (Eventually.of_forall fun _ w => by rw [w.hWideEq])
  have hScan1R : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wScan1) := by
    have hItems : Rate (X := X) (B privateRates : ℝ)
        (fun N _ => 64 * LatePrivateCutoffs.units (B privateRates) N *
          stage2MCap column privateRates margin k N) :=
      ((c 64).left hUPrivR).right hMCapR
    have hOrdSz : Rate (X := X) 0 (fun N _ =>
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N +
          64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N).size) := by
      refine (((hCeilR.size.add bits).add hItems.size).add (c 10)).mono (Eventually.of_forall fun N _ => ?_)
      have h1 := BitYArithmetic.size_add
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N)
        (64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N)
      have h2 := BitYArithmetic.size_add
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) (2 * N)
      have h3 : (2 * N).size ≤ N.size + 2 := by
        have h := BitYArithmetic.size_mul 2 N
        have : (2 : ℕ).size = 2 := by decide
        omega
      omega
    have hRawCapR : Rate (X := X) 0 (fun N _ =>
        let itemsCap := 64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N
        let ordSz := (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N + itemsCap).size
        let cutSz := (FifthOwnRationalPopulation.rationalCutoff N).size
        ((wideWordCap N + 1) * (wideWordCap N + 4) *
            (20 * wideWordCap N + 4 * ordSz + 4 * cutSz + 81) + 8 * cutSz + 22) +
          wideWordCap N + 4 * N.size + 4 * ordSz + 4 * cutSz + 60) :=
      ((((((((hWWCap.add (c 1)).left (hWWCap.add (c 4))).left
        ((((((c 20).left hWWCap).add ((c 4).left hOrdSz)).add ((c 4).left hCutSz)).add (c 81)))).add
        ((c 8).left hCutSz)).add (c 22)).add hWWCap).add ((c 4).left bits)).add
        ((c 4).left hOrdSz)).add ((c 4).left hCutSz) |>.add (c 60)
    have hWalkR := Walk.price_rate (X := X) WideReachedFactorPickCm.program
      ((hRawCapR.add ((c 4).left bits)).add (c 80)) hItems
    have hCap : Rate (X := X) (B privateRates : ℝ) (fun N _ =>
        let itemsCap := 64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N
        let ordSz := (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N + itemsCap).size
        let cutSz := (FifthOwnRationalPopulation.rationalCutoff N).size
        let rawCap := ((wideWordCap N + 1) * (wideWordCap N + 4) *
            (20 * wideWordCap N + 4 * ordSz + 4 * cutSz + 81) + 8 * cutSz + 22) +
          wideWordCap N + 4 * N.size + 4 * ordSz + 4 * cutSz + 60
        4 * (itemsCap * (rawCap + 1)) + 20 +
          Walk.price WideReachedFactorPickCm.program (rawCap + 4 * N.size + 80) itemsCap) :=
      (((c 4).left (hItems.right (hRawCapR.add (c 1)))).add ((c 20).widen hBprivPos.le)).add hWalkR
    exact (hCap.widen (by linarith)).mono (Eventually.of_forall fun _ w => w.hScan1Cap)
  have hEv := scan1_earlyBillFits_eventual rh grh room column privateRates
    z margin k zp zSmall mp mr genEq colEq privateSlack marginBase hclock (X := X)
    (fun N (w : X N) => wFirst N (ptOf N w)) (fun N (w : X N) => wGrouped N (ptOf N w))
    (fun N (w : X N) => wPrelude N (ptOf N w))
    (fun _ w => w.wMain) (fun _ w => w.wRec) (fun _ w => w.wScanMain)
    (fun N w => @fibreWPrepCap rh grh column privateRates margin k
      (wFirst N (ptOf N w)) (wGrouped N (ptOf N w)) (wPrelude N (ptOf N w)) (wFeed N (ptOf N w))
      w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut
      w.st1 w.lo w.hi w.M w.minRows w.rowsA w.numberedA w.hA)
    (fun _ w => w.wWide) (fun _ w => w.wScan1)
    (rFirst.pull ptOf) (rGrouped.pull ptOf) (rPrelude.pull ptOf)
    hMainR hRecR hScanMainR hPrepR hWideR hScan1R
  filter_upwards [hEv] with N hE w
  letI := w.hu
  letI := w.hv
  dsimp only
  intro d
  exact hE w w.u w.v w.huv w.pos w.x.1 w.x.2.1 (List.ofFn w.x.2.2) w.afterA
    w.hA w.hReadA d

private structure Stage2EarlyExactWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (N : ℕ) where
  pt : Stage1Point rh grh column privateRates k N
  huv : pt.u * pt.v = N
  lo : ℕ
  hi : ℕ
  key : T
  rowsLen : ℕ
  Q : ℕ
  r : ℕ
  loadCost : ℕ
  hLoCut : lo ≤ FifthOwnRationalPopulation.rationalCutoff N
  hHiCut : hi ≤ FifthOwnRationalPopulation.rationalCutoff N
  hKeyWLe : width key ≤ stage2KeyW column k N
  hRowsLenLe : rowsLen ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)
  hQLe : Q ≤ N
  hRLe : r ≤ N
  hLoadLe : loadCost ≤ rowsLen * (4 * stage2ArchWCap N + 4 * N.size + 40) + 100

private theorem stage2_early_bill_with_fixed_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (rFirst : Rate (15 / 8) wFirst) (rGrouped : Rate (15 / 8) wGrouped)
    (rPrelude : Rate (15 / 8) wPrelude) (rFeed : Rate 0 wFeed) :
    let X := Stage2EarlyExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed
    ∀ᶠ N : ℕ in atTop, ∀ (w : X N),
      letI := w.pt.hu
      letI := w.pt.hv
      (screens rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm w.pt.x.1) (fun i => classEquiv.symm (w.pt.x.2.1 i)) empty).read (List.ofFn w.pt.x.2.2) =
          some (.complete w.pt.hA, w.pt.afterA) →
      ∀ (completed : List (ReachedRow (w.pt.u * w.pt.v)))
        (numbered : List (Record (w.pt.u * w.pt.v)))
        (d : MainFactorPickCm.Proper (w.pt.u * w.pt.v)),
        let W := stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos
        let sLvl := MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
          column.base.numerator column.base.denominator column.base.positive column.baseBound
        let top := Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl
          (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v))
        let M := stage2FrameCap (w.pt.u * w.pt.v) W (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi
        let ov := Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
          MainSettledSettingCm.coordinates (w.pt.u * w.pt.v) W (width w.key) (stage2ArchWCap (w.pt.u * w.pt.v))
          w.lo w.hi w.rowsLen w.Q w.r 20
        completed.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) →
        numbered.length = completed.length →
        (completed.map ReachedRow.work).sum ≤
          completed.length * (ov + N.size * (top + MainResidentFloorWorkCm.fixed W (fuel (w.pt.u * w.pt.v)))) →
        MainReceiptProjectionCm.fits w.lo w.hi M completed →
        MainFactorPickCm.Fits w.lo w.hi M numbered →
        let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.pt.u * w.pt.v))
        let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.pt.u * w.pt.v))
        let ctxFare := CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
          w.key w.lo w.hi
        let wMain := Wave3GConcreteStages23ExecCm.mainRestWork (wFeed N w.pt) ctxFare
          w.loadCost (completed.map ReachedRow.work).sum
        let wRec := CofinalPublicReceiptCostCm.receiptWork
          (batch (ReachedRow.output 0 w.lo w.hi) completed).length
          (batch (ReachedRow.receipt w.lo w.hi) completed).length completed.length M
        Wave3GConcreteRunsFromLandingCm.landingBill (w.pt.u * w.pt.v)
          (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k w.pt.pos))
          (Wave3GConcreteRunsFromLandingCm.privMaxLen
            (privateOut column privateRates margin k w.pt.pos (classEquiv.symm w.pt.x.1) w.pt.hA))
          (wFirst N w.pt + wGrouped N w.pt + wPrelude N w.pt + wMain +
            ((wRec + 1 +
              ((1 + 1 + (MainReachedFactorReturnCm.scanFee w.lo w.hi M numbered + 1 +
                (ScheduledPrivateDivisorReturnCm.price (w.pt.u * w.pt.v) j f [] .nil d.val + 2))) + 1 +
                ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
          publicBudget k (w.pt.u * w.pt.v) := by
  intro X
  obtain ⟨hlow, _, hBcol2425Q, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
  have hCeilR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) := by
    have h0 : Rate (X := X) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
        (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    have hEq : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) = (B privateRates : ℝ) + (z : ℝ) / 2 := by
      push_cast; linarith
    rwa [hEq] at h0
  obtain ⟨_, _, _, hFieldMR0, hKeyWR0, _, _⟩ :=
    stage2_poly_caps_and_DB_eventual room column privateRates margin k colEq
  let sOfX : ∀ N, X N → MainLevelTapeNumbersCm.Input := fun N w =>
    MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
  have hFM_X : Rate (X := X) 0 (fun N _ => stage2FieldM column N) := hFieldMR0.pull (fun _ _ => ())
  have hKW_X : Rate (X := X) 0 (fun N _ => stage2KeyW column k N) := hKeyWR0.pull (fun _ _ => ())
  obtain ⟨_, _, hW_X⟩ := Wave3GConcreteGoldenStage2ReadyCm.stage2_SUW_rates hBcolSubPos sOfX (fun _ w => w.huv) (fun _ _ => rfl)
    (Rate.c column.base.numerator.size) (Rate.c column.base.denominator.size) hFM_X hKW_X
  have hW_exact : Rate (X := X) 0 (fun N w => stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos) :=
    hW_X.mono (Eventually.of_forall fun N w => by
      dsimp only [stage2ConcreteW, sOfX]
      have hF1 : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg (stage2FieldM column) w.huv
      have hK1 : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg (stage2KeyW column k) w.huv
      rw [hF1, hK1])
  have hTop_X : Rate (X := X) (B column : ℝ) (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v)) +
      MainResidentFloorWorkCm.fixed (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        (fuel (w.pt.u * w.pt.v))) :=
    (Wave3GConcreteGoldenStage2ReadyCm.stage2Top_rate hlow hBcol2425Q sOfX (fun _ w => w.huv) (fun _ _ => rfl)
      (Rate.c column.base.numerator.size) (Rate.c column.base.denominator.size) hFM_X hKW_X).mono
      (Eventually.of_forall fun N w => by
        dsimp only [stage2ConcreteW, sOfX]
        have hF1 : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg (stage2FieldM column) w.huv
        have hK1 : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg (stage2KeyW column k) w.huv
        rw [hF1, hK1, congrArg fuel w.huv])
  have hRowsLenR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.rowsLen) :=
    hCeilR.mono (Eventually.of_forall fun _ w => w.hRowsLenLe)
  have hM_X : Rate (X := X) 0 (fun N w =>
      stage2FrameCap (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi) :=
    (Wave3GConcreteGoldenStage2ReadyCm.stage2FrameCap_rate (X := X)
      hW_exact stage2ArchWCap_rate0 hRowsLenR
      (rationalCutoff_rate_1100.mono (Eventually.of_forall fun _ w => w.hLoCut))
      (rationalCutoff_rate_1100.mono (Eventually.of_forall fun _ w => w.hHiCut))).mono
      (Eventually.of_forall fun N w => by
        have hA : stage2ArchWCap (w.pt.u * w.pt.v) = stage2ArchWCap N := congrArg _ w.huv
        rw [hA]; conv_lhs => arg 1; rw [w.huv])
  have hLoadR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.loadCost) :=
    ((hRowsLenR.right ((((Rate.c 4).left stage2ArchWCap_rate0).add ((Rate.c 4).left Rate.bits)).add (Rate.c 40))).add
      ((Rate.c 100).widen (by linarith))).mono (Eventually.of_forall fun _ w => w.hLoadLe)
  have hCtxR : Rate (X := X) 0 (fun N w =>
      CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
        w.key w.lo w.hi) := by
    have hSavedW : Rate (X := X) 0 (fun N w =>
        width (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos))) := by
      refine ((((Rate.c 4).left Rate.bits).add
        (Rate.c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)))).add (Rate.c 4)).mono
        (Eventually.of_forall fun N w => ?_)
      change width (EnumeratedScheduleCm.packet (w.pt.u * w.pt.v)
        (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)) ≤ _
      unfold EnumeratedScheduleCm.packet; rw [TreeIO.pair_width, w.huv]
      have := BitTape.Genus.width_num N; omega
    exact Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate (X := X)
      (fun N w => splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
      (fun _ w => w.key) (fun _ w => w.lo) (fun _ w => w.hi)
      (fun _ w => w.huv) hSavedW
      (hKW_X.mono (Eventually.of_forall fun _ w => w.hKeyWLe))
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
  have hOvR : Rate (X := X) 0 (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
        (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        (width w.key) (stage2ArchWCap (w.pt.u * w.pt.v)) w.lo w.hi w.rowsLen w.Q w.r 20) :=
    (lapOverheadCap_rate_of_sizes (X := X) MainSettledSettingCm.coordinates
      hW_exact (hKW_X.mono (Eventually.of_forall fun _ w => w.hKeyWLe)) stage2ArchWCap_rate0
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
      hRowsLenR.size
      (Rate.bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hQLe))
      (Rate.bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hRLe))).mono
      (Eventually.of_forall fun N w => by
        have hA : stage2ArchWCap (w.pt.u * w.pt.v) = stage2ArchWCap N := congrArg stage2ArchWCap w.huv
        rw [hA]; conv_lhs => arg 2; rw [w.huv])
  have hEv := Wave3GConcreteGoldenStage24EventualCm.stage2_earlyBillFits_eventual rh grh room column privateRates
    z margin k zp zSmall mp mr genEq colEq privateSlack marginBase hclock (X := X)
    (fun N (w : X N) => wFirst N w.pt) (fun N (w : X N) => wGrouped N w.pt)
    (fun N (w : X N) => wPrelude N w.pt) (fun N (w : X N) => wFeed N w.pt)
    (fun _ w => CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
      w.key w.lo w.hi) (fun _ w => w.loadCost)
    (fun _ w => stage2FrameCap (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
      (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi)
    (fun _ w => Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
      (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
      (width w.key) (stage2ArchWCap (w.pt.u * w.pt.v)) w.lo w.hi w.rowsLen w.Q w.r 20)
    (fun N w => Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
      (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v)) +
      MainResidentFloorWorkCm.fixed (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        (fuel (w.pt.u * w.pt.v)))
    (rFirst.pull fun _ (w : X _) => w.pt) (rGrouped.pull fun _ (w : X _) => w.pt)
    (rPrelude.pull fun _ (w : X _) => w.pt) (rFeed.pull fun _ (w : X _) => w.pt)
    hCtxR hLoadR hM_X hOvR hTop_X
  filter_upwards [hEv] with N hE w
  letI := w.pt.hu
  letI := w.pt.hv
  intro hcomp completed numbered d
  dsimp only
  intro hCLen hNLen hSum hFitsR hFitsF
  exact hE w w.pt.u w.pt.v w.huv w.pt.pos w.pt.x.1 w.pt.x.2.1 (List.ofFn w.pt.x.2.2) w.pt.afterA
    w.pt.hA hcomp w.lo w.hi completed numbered d hCLen hNLen hSum hFitsR hFitsF

/-! ### Section 3. Pointwise `Stage34ExecInstBundle` Assembly -/

private theorem stage2FrameCap_mono_bounds {N W archW e₁ e₂ lo₁ lo₂ hi₁ hi₂ : ℕ}
    (he : e₁ ≤ e₂) (hlo : lo₁ ≤ lo₂) (hhi : hi₁ ≤ hi₂) :
    stage2FrameCap N W archW e₁ lo₁ hi₁ ≤ stage2FrameCap N W archW e₂ lo₂ hi₂ := by
  unfold stage2FrameCap CofinalReachedMainSurveyWidthCm.envelope CofinalMainSurveyWidthCm.traffic
    Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
  have hse := Nat.size_le_size he
  have hsl := Nat.size_le_size hlo
  have hsh := Nat.size_le_size hhi
  have h1 := Nat.mul_le_mul_left (BitTape.Private.FactorScan.bound N W)
    (show 38 * (lo₁.size + hi₁.size) + 335 ≤ 38 * (lo₂.size + hi₂.size) + 335 by omega)
  have h2 := Nat.mul_le_mul_left (BitTape.Private.FactorScan.bound N W)
    (show 16 * BitTape.Private.FactorScan.bound N W + 4 * e₁.size + 260 ≤
      16 * BitTape.Private.FactorScan.bound N W + 4 * e₂.size + 260 by omega)
  dsimp only
  omega

private theorem loadPrice_le_linear {N : ℕ} (rows : List (Row N)) (archW : ℕ)
    (h : ∀ r ∈ rows, width r.archive ≤ archW) :
    CappedPrivateDescendantBatchCm.loadPrice rows ≤
      rows.length * (4 * archW + 4 * N.size + 40) + 100 := by
  unfold CappedPrivateDescendantBatchCm.loadPrice CappedPrivateDescendantWalkCm.source
  have hB : (batch Row.archive rows).length ≤ rows.length * (archW + 1) :=
    batch_length Row.archive rows h
  have h4 : 4 * (rows.length * (archW + 1)) ≤ rows.length * (4 * archW + 4 * N.size + 40) := by
    rw [show 4 * (rows.length * (archW + 1)) = rows.length * (4 * archW + 4) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem receiptWork_le_stage2RecWorkCap {N : ℕ} (rs : List (ReachedRow N)) (lo hi M : ℕ)
    (hFit : MainReceiptProjectionCm.fits lo hi M rs) :
    CofinalPublicReceiptCostCm.receiptWork
      (batch (ReachedRow.output 0 lo hi) rs).length
      (batch (ReachedRow.receipt lo hi) rs).length rs.length M ≤
    Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rs.length M := by
  have hRec : (batch (ReachedRow.receipt lo hi) rs).length ≤ rs.length * M := by
    have go : ∀ xs : List (ReachedRow N), MainReceiptProjectionCm.fits lo hi M xs →
        (batch (ReachedRow.receipt lo hi) xs).length ≤ xs.length * M := by
      intro xs; induction xs with
      | nil => intro _; simp [batch]
      | cons r tl ih =>
        intro hF
        have h1 := (hF r List.mem_cons_self).2.2.2
        have h2 := ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))
        simp only [batch, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (tl.length * M) M]
        exact Nat.add_le_add h1 h2
    exact go rs hFit
  have hOut : (batch (ReachedRow.output 0 lo hi) rs).length ≤ rs.length * (M + 1) :=
    batch_length (ReachedRow.output 0 lo hi) rs (fun r hr => (hFit r hr).2.1)
  unfold Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap CofinalPublicReceiptCostCm.receiptWork
  omega

private theorem stage2RecWorkCap_mono {r₁ r₂ M₁ M₂ : ℕ} (hr : r₁ ≤ r₂) (hM : M₁ ≤ M₂) :
    Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap r₁ M₁ ≤
      Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap r₂ M₂ := by
  unfold Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap CofinalPublicReceiptCostCm.receiptWork
  have h1 := Nat.mul_le_mul hr (Nat.add_le_add_right hM 1)
  have h2 := Nat.mul_le_mul hr hM
  have hU := Wave3GConcreteGoldenSingleBandWorkBaseCm.walk_unit_mono MainReceiptProjectionCm.program hM
  have h3 := Nat.mul_le_mul hr (Nat.add_le_add_right hU 2)
  omega

private theorem mainScanFee_le_stage2ScanFeeCap {N : ℕ} (lo hi M : ℕ) (rs : List (Record N))
    (hFrm : ∀ r ∈ rs, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M) :
    MainReachedFactorReturnCm.scanFee lo hi M rs ≤
      Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap M rs.length := by
  have hB : (batch (HistoryDemandSurveyCm.mainFrame lo hi) rs).length ≤ rs.length * (M + 1) :=
    batch_length (HistoryDemandSurveyCm.mainFrame lo hi) rs hFrm
  unfold MainReachedFactorReturnCm.scanFee Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap
  dsimp only
  omega

private theorem stage2ScanFeeCap_mono {M₁ M₂ r₁ r₂ : ℕ} (hM : M₁ ≤ M₂) (hr : r₁ ≤ r₂) :
    Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap M₁ r₁ ≤
      Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap M₂ r₂ := by
  unfold Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap
  have h1 := Nat.mul_le_mul hr (Nat.add_le_add_right hM 1)
  have h2 := Wave3GConcreteGoldenSingleBandWorkBaseCm.walk_price_mono MainFactorPickCm.program hM hr
  dsimp only
  omega

private theorem widePickCap_le_of_rawCap {N : ℕ} (xs : List (WideReachedQueueArchiveCm.Item N))
    (rawCap : ℕ) (hRaw : ∀ it ∈ xs, width it.raw ≤ rawCap) :
    widePickCap xs ≤ rawCap + 4 * N.size + 80 := by
  induction xs with
  | nil => unfold widePickCap; simp
  | cons a tl ih =>
    unfold widePickCap at ih ⊢
    simp only [List.foldr_cons]
    have h1 := hRaw a List.mem_cons_self
    have h2 : width (MainFactorPickCm.saved (WideReachedFactorPickCm.pick a)) ≤ 4 * N.size + 30 := by
      cases hP : WideReachedFactorPickCm.pick a with
      | none =>
        have hN0 : width (MainFactorPickCm.saved (N := N) none) = 1 := rfl
        omega
      | some d =>
        change width (BitTape.Private.Capture.Slot.discovered .nil d.val) ≤ 4 * N.size + 30
        unfold BitTape.Private.Capture.Slot.discovered BitTape.Private.Capture.Slot.closed
        simp only [TreeIO.pair_width, TreeIO.nil_width]
        have hT : width (T.tag 2) ≤ 10 := by decide
        have hD : d.val.size ≤ N.size := Nat.size_le_size d.property.2.1.le
        have hW := BitTape.Genus.width_num d.val
        omega
    have h3 := ih (fun y hy => hRaw y (List.mem_cons_of_mem _ hy))
    omega

private theorem eight_mul_size_le (m : ℕ) (hm : 128 ≤ m) : 8 * m.size ≤ m := by
  have hsz : 8 ≤ m.size := by
    by_contra h
    push Not at h
    have hlt : m < 2 ^ 7 := Nat.size_le.mp (by omega)
    omega
  have hpow : 2 ^ (m.size - 1) ≤ m := by
    by_contra h
    push Not at h
    have hle : m.size ≤ m.size - 1 := Nat.size_le.mpr h
    omega
  have h8 : ∀ k : ℕ, 8 ≤ k → 8 * k ≤ 2 ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk8 : 8 ≤ k
      · have h1 := ih hk8
        have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel]
        omega
      · have : k = 7 := by omega
        subst this; decide
  exact (h8 m.size hsz).trans hpow

private theorem wideReceipt_mainFrame_le_stage23 {N cap M wordCap lo hi cut : ℕ}
    (it : WideReachedQueueArchiveCm.Item N)
    (hOcc : it.occurrence = 1)
    (hOrd : it.ordinal ≤ cap + 2 * N + cap * M)
    (hPrime : it.prime ≤ N)
    (hWord : ∀ w, it.reply = .row w → width (BitTape.Private.Log.wordTree w) ≤ wordCap)
    (hHi : hi ≤ cut)
    (hCapM : 8 * cap.size + 20 ≤ M)
    (hM128 : 128 ≤ M) :
    width (HistoryDemandSurveyCm.mainFrame lo hi (receiptOfWideItem it).record) ≤
      M + (wordCap + 1) * (wordCap + 1) * (4 * cut.size + 20) + 100 * N.size + 400 := by
  have hOrdSz : it.ordinal.size ≤ cap.size + N.size + M.size + 4 := by
    have h0 := Nat.size_le_size hOrd
    have h1 := BitYArithmetic.size_add (cap + 2 * N) (cap * M)
    have h2 := BitYArithmetic.size_add cap (2 * N)
    have h3 := BitYArithmetic.size_mul 2 N
    have h4 := BitYArithmetic.size_mul cap M
    have h5 : (2 : ℕ).size = 2 := by decide
    omega
  have hFrm := (wideItem_raw_rule_room_le it lo hi (cap.size + N.size + M.size + 4) N.size wordCap
    hOcc hOrdSz (Nat.size_le_size hPrime) hWord).2.2.1
  have hM8 : 8 * M.size ≤ M := eight_mul_size_le M hM128
  have hHiSz : hi.size ≤ cut.size := Nat.size_le_size hHi
  have hPoly : wordCap + wordCap * wordCap * (4 * hi.size + 2) ≤
      (wordCap + 1) * (wordCap + 1) * (4 * cut.size + 20) := by
    have hA : wordCap * wordCap * (4 * hi.size + 2) ≤ wordCap * wordCap * (4 * cut.size + 20) :=
      Nat.mul_le_mul_left _ (by omega)
    have hB : wordCap ≤ (2 * wordCap + 1) * (4 * cut.size + 20) := by
      have : wordCap * 1 ≤ (2 * wordCap + 1) * (4 * cut.size + 20) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hC : (wordCap + 1) * (wordCap + 1) * (4 * cut.size + 20) =
        wordCap * wordCap * (4 * cut.size + 20) + (2 * wordCap + 1) * (4 * cut.size + 20) := by ring
    omega
  omega

private theorem wideKeepConcrete_of_slotRun
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    wideKeepConcrete column (u * v) setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide := by
  obtain ⟨xs', draw, formed⟩ := SharedRootDrawCm.slot_reached setupOut.wide.hWideSlotRun
  have hSupp : ∀ {σ j d : ℕ} {w t : List Bool} {xs : List (Option ℤ)},
      RoughDyadicCoefficientCursor.run σ j d w = some (xs, t) →
      ∀ i, (FifthIncoming.drawCoordinate xs i).natAbs ≤ FiniteGaussianCost.radius σ j := by
    intro σ j d; induction d with
    | zero =>
      intro w t xs h i
      cases h
      simp [FifthIncoming.drawCoordinate]
    | succ d ih =>
      intro w t xs h i
      rw [RoughDyadicCoefficientCursor.run] at h
      cases hs : RoughDyadicCoefficientCursor.scalarCursor σ j (j ^ 24) w with
      | none => rw [hs] at h; cases h
      | some p1 =>
        obtain ⟨z, tail1⟩ := p1
        rw [hs] at h
        dsimp only [Option.bind] at h
        cases hr : RoughDyadicCoefficientCursor.run σ j d tail1 with
        | none => rw [hr] at h; cases h
        | some p2 =>
          obtain ⟨zs, last⟩ := p2
          rw [hr] at h
          cases h
          have hz := (BitYGaussian.scalar_out hs).2
          cases i with
          | zero => simpa [FifthIncoming.drawCoordinate, BitYGaussian.legal] using hz
          | succ i => exact ih hr i
  have hFin : BitNumericalFieldSetup.finish (N := u * v)
      (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v)))
      (.row (setupOut.wide.QWide, setupOut.wide.rWide)) xs' = .row setupOut.wide.leafWide := by
    rw [BitNumericalFieldSetup.finish_eq]; exact formed.symm
  unfold BitNumericalFieldSetup.finish at hFin
  cases hRun : BitNumericalFieldSetup.run (N := u * v) setupOut.wide.QWide setupOut.wide.rWide
      (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
        setupOut.wide.QWide setupOut.wide.rWide) xs' with
  | failed => simp [hRun] at hFin
  | factor _ _ => simp [hRun] at hFin
  | row F =>
    simp only [hRun, Outcome.row.injEq] at hFin
    have hXsEq : xs' = setupOut.wide.xsWide := by
      have h1 : setupOut.wide.leafWide.coefficients = xs' := by rw [← hFin]
      exact h1.symm.trans setupOut.wide.hleafWideCoeffs
    have hFEq : F = MainParentChildIncidences.tapeForm setupOut.wide.QWide setupOut.wide.rWide
        (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
          setupOut.wide.QWide setupOut.wide.rWide) xs' := by
      unfold BitNumericalFieldSetup.run at hRun
      cases hg1 : BitNumericalRationalSetup.guard (setupOut.wide.QWide : ZMod (u * v)) with
      | error e => rw [hg1] at hRun; cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
      | ok u1 =>
        rw [hg1] at hRun; dsimp only at hRun
        by_cases hNone : none ∈ xs'
        · simp only [ite_eq_left hNone] at hRun; cases hRun
        · simp only [ite_eq_right hNone] at hRun
          by_cases hC1 : PhysicalFieldSetup.content (MainParentChildIncidences.tapeForm
              setupOut.wide.QWide setupOut.wide.rWide
              (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
                setupOut.wide.QWide setupOut.wide.rWide) xs') = 1
          · simp only [ite_eq_left hC1] at hRun
            cases hg2 : BitNumericalRationalSetup.guard (N := u * v) _ with
            | error e => rw [hg2] at hRun; cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
            | ok u2 =>
              rw [hg2] at hRun; dsimp only at hRun
              cases hg3 : BitNumericalRationalSetup.guard (N := u * v) _ with
              | error e => rw [hg3] at hRun; cases e <;> simp [BitNumericalRationalSetup.finishGuard] at hRun
              | ok u3 => rw [hg3] at hRun; exact (Outcome.row.inj hRun).symm
          · simp only [ite_eq_right hC1] at hRun; split_ifs at hRun
    have hAcc : PhysicalAcceptedMoments.accept (N := u * v) setupOut.wide.QWide setupOut.wide.rWide
        (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
          setupOut.wide.QWide setupOut.wide.rWide) xs' := by
      unfold PhysicalAcceptedMoments.accept
      rw [← BitNumericalFieldSetup.run_eq, hRun, hFEq]
    subst hXsEq
    exact ⟨setupOut.wide.hQWide, setupOut.wide.hrWide, hSupp draw, hAcc⟩

private theorem wideForm_eq_leafWide
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide = setupOut.wide.leafWide.field := by
  have hKeep := wideKeepConcrete_of_slotRun setupOut
  obtain ⟨xs', _, formed⟩ := SharedRootDrawCm.slot_reached setupOut.wide.hWideSlotRun
  have hFin : BitNumericalFieldSetup.finish (N := u * v)
      (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v)))
      (.row (setupOut.wide.QWide, setupOut.wide.rWide)) xs' = .row setupOut.wide.leafWide := by
    rw [BitNumericalFieldSetup.finish_eq]; exact formed.symm
  unfold BitNumericalFieldSetup.finish at hFin
  cases hRun : BitNumericalFieldSetup.run (N := u * v) setupOut.wide.QWide setupOut.wide.rWide
      (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v))
        setupOut.wide.QWide setupOut.wide.rWide) xs' with
  | failed => simp [hRun] at hFin
  | factor _ _ => simp [hRun] at hFin
  | row F =>
    simp only [hRun, Outcome.row.injEq] at hFin
    have hXsEq : xs' = setupOut.wide.xsWide := by
      have h1 : setupOut.wide.leafWide.coefficients = xs' := by rw [← hFin]
      exact h1.symm.trans setupOut.wide.hleafWideCoeffs
    have hLeafF : setupOut.wide.leafWide.field = F := by rw [← hFin]
    have hAcc := hKeep.2.2.2
    unfold PhysicalAcceptedMoments.accept at hAcc
    rw [← BitNumericalFieldSetup.run_eq, ← hXsEq, hRun] at hAcc
    rw [hLeafF, Outcome.row.inj hAcc, hXsEq]
    rfl

private theorem wideTop_hit_concrete_of_opened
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
    (p : ℕ) (bits tail : List Bool) (w : Word)
    (hTop : (WideDirectContextBlockCm.mounted (wideRates column margin)
      (concreteWideInputTight pos hDegWide setupOut rowCount wideRaw hWideRaw)).top p bits =
      some (.row w, tail)) :
    (wideMountConcrete rh grh column margin (u * v)
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide).top p bits =
      some (.row w, tail) := by
  let cTight : RelaxedDispatchCm.Mount (u * v) :=
    WideDirectContextBlockCm.mounted (wideRates column margin)
      (concreteWideInputTight pos hDegWide setupOut rowCount wideRaw hWideRaw)
  let cConc : RelaxedDispatchCm.Mount (u * v) :=
    wideMountConcrete rh grh column margin (u * v)
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide
  have h1 : WideReachedQueueBookCm.reader cTight [p] = WideReachedQueueBookCm.reader cConc [p] :=
    wideMountedTight_reader_eq_concrete (margin := margin) pos hDegWide setupOut rowCount wideRaw hWideRaw [p]
  have hR := congrArg (fun r => r.read bits) h1
  change ((RelaxedTerminalReaderCm.rootReader cTight p).bind
      (fun o => FairCursorLaw.mapped (.done []) (List.cons o))).read bits =
    ((RelaxedTerminalReaderCm.rootReader cConc p).bind
      (fun o => FairCursorLaw.mapped (.done []) (List.cons o))).read bits at hR
  rw [FairStoppedSuffix.Reader.execute_bind, FairStoppedSuffix.Reader.execute_bind,
    RelaxedTerminalReaderCm.root_eq, RelaxedTerminalReaderCm.root_eq] at hR
  have hTop' : cTight.top p bits = some (.row w, tail) := hTop
  rw [hTop'] at hR
  cases hC : cConc.top p bits with
  | none => rw [hC] at hR; cases hR
  | some pair =>
    rcases pair with ⟨o1, t1⟩
    rw [hC] at hR
    change some ([.row w], tail) = some ([o1], t1) at hR
    have hP := Prod.mk.inj (Option.some.inj hR)
    cases (List.cons.inj hP.1).1
    cases hP.2
    rfl

private theorem batch_receipt_picked_eq_mainFrame_any {N : ℕ} (lo hi minRows : ℕ)
    (completed : List (ReachedRow N)) (numbered : List (Record N))
    (hEq : completed.map (ReachedRow.receipt lo hi) = numbered.map (HistoryDemandSurveyCm.mainFrame lo hi)) :
    (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
      (((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows))).reverse =
    (batch (HistoryDemandSurveyCm.mainFrame lo hi)
      ((((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)).map Prod.fst)).reverse := by
  have goT : ∀ (t : ℕ) (cs : List (ReachedRow N)) (ns : List (Record N)) (fs : List Bool),
      cs.map (ReachedRow.receipt lo hi) = ns.map (HistoryDemandSurveyCm.mainFrame lo hi) →
      (((cs.zip fs).filter Prod.snd).take t).map (ReachedRow.receipt lo hi ∘ Prod.fst) =
        (((ns.zip fs).filter Prod.snd).take t).map (HistoryDemandSurveyCm.mainFrame lo hi ∘ Prod.fst) := by
    intro t; induction t with
    | zero => intro _ _ _ _; simp
    | succ t' iht =>
      intro cs; induction cs with
      | nil => intro ns fs h1; cases ns <;> simp at h1 ⊢
      | cons c cs' ihc =>
        intro ns fs h1; cases ns with
        | nil => simp at h1
        | cons n ns' =>
          simp only [List.map_cons, List.cons.injEq] at h1
          cases fs with
          | nil => simp
          | cons f fs' =>
            simp only [List.zip_cons_cons, List.filter_cons]
            cases f with
            | false => exact ihc ns' fs' h1.2
            | true =>
              exact congrArg₂ List.cons h1.1 (iht cs' ns' fs' h1.2)
  have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
      batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
    unfold batch; rw [List.flatMap_map]
  congr 1
  rw [hbf, hbf, List.map_map]
  exact congrArg (fun xs => xs.flatMap Packing.segment)
    (goT (2 * minRows) completed numbered (MainOutcomeBitsCm.flags numbered) hEq)

private theorem mkTag_records_eq (ls : List PrivateCompletionMaskCm.Certificate) :
    PrivateCompletionDictionaryCm.records
      (ls.map (fun c => (⟨c.1, c.2, trivial⟩ : PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True)))) = ls := by
  induction ls with
  | nil => rfl
  | cons c tl ih =>
    cases c with
    | mk p w =>
      change (p, w) :: PrivateCompletionDictionaryCm.records
        (tl.map (fun c => (⟨c.1, c.2, trivial⟩ : PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True)))) = (p, w) :: tl
      exact congrArg (List.cons (p, w)) ih

private theorem qualified_records_map_mkTag (report : List Bool)
    (ws ns : List PrivateCompletionMaskCm.Certificate) :
    PrivateCompletionDictionaryCm.records
      (WideCompletionGateCm.qualified report
        (ws.map (fun c => (⟨c.1, c.2, trivial⟩ : PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True))))
        (ns.map (fun c => (⟨c.1, c.2, trivial⟩ : PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True))))) =
    WideCompletionGateCm.qualified report ws ns := by
  rw [WideErasureUseCm.records_qualified, mkTag_records_eq, mkTag_records_eq]

private theorem assemble_stage34_bundle_from_anchor
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {column privateRates : Parameters} {z margin : ℚ} {k : ℕ}
    {wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k)}
    {wideWordCap : ℕ → ℕ}
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v} {big : 1 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {hSc : SetupScales rh grh column k (u * v)}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    {hMatch : SetupProposalsMatched setupOut}
    (headBand : ScaleBandJobCm.Spec)
    {st1 :
      let pt : Stage1Point rh grh column privateRates k (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
        (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)}
    (A : FibreAnchorData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh room column privateRates z margin k
      wFirst wGrouped wPrelude wFeed wideWordCap odd pos big s hSc x hA afterA setupOut hMatch st1)
    (hFirstJob0 : let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      A.lo = firstJob0.lower ∧ A.hi = firstJob0.upper)
    (hSeedsEq : st1.MMainSeed = MMain (u * v) ∧ st1.MWideSeed = MWide (B column) (u * v) ∧
      st1.MGrpSeed = MGrp (u * v))
    (hColsRefEq : A.colsRef = Nat.find (Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready setupOut hMatch
      st1.MMainSeed st1.MWideSeed st1.MGrpSeed st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide
      st1.hTypedGrp st1.hAccGrp))
    (hCountCallEq : A.countCall = concreteCountCall setupOut.groupedPool.aTailGrp.length
      (Nat.find (Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready setupOut hMatch
        st1.MMainSeed st1.MWideSeed st1.MGrpSeed st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide
        st1.hTypedGrp st1.hAccGrp)))
    (hRowCountTake : A.rowCount =
      (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length)
    (hCapEqCeil : cap = PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))
    (hCapA0 : (st1.hqN ▸ A.rowsA : List (Row (u * v))).map (fun r => FullPrivateParityCm.augmented r.retained) =
      hA.rows.take cap)
    (h32Count : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ (anchorErasureRes A).mask.count true)
    (hQuotaEv : ∀ w : QuotaWitness rh grh room column privateRates (u * v),
      CofinalFormedSparseQuotaCm.Quota w.ledger.records w.ledger.count)
    (hPktFit : ∀ l : Ledger (u * v),
      CofinalFormedSparseQuotaCm.Quota l.records l.count →
      l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
        sparseTailBudget column s.toAdmitted.fresh (u * v))
    (hSparseMidS : sparseTailBudget column s.toAdmitted.fresh (u * v) ≤ A.midS.length)
    (hMainBadProps : (st1.hqN ▸ st1.aKey).bad ≠ 0 ∧
      (setupOut.main.PMain none).A ∣ (st1.hqN ▸ st1.aKey).bad ∧
      (st1.hqN ▸ st1.aKey).bad.natAbs.size ≤ (u * v).size ^ 3 + 1)
    {W_wide : ℕ}
    (cWide : RelaxedDispatchCm.Mount (u * v))
    (hWideBadProps : cWide.field.bad ≠ 0 ∧ (setupOut.wide.PWide none).A ∣ cWide.field.bad ∧
      cWide.field.bad.natAbs.size ≤ (u * v).size ^ 3 + 1 ∧
      WideDirectCoefficientCm.Ready cWide W_wide ∧ RelaxedTerminalParityCm.Geometry cWide ∧
      cWide.field.F (Fin.last cWide.field.d) = (setupOut.wide.PWide none).A ∧
      cWide.field.S.base ≤ wideLower column (u * v))
    (bookWide :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let psWide := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
      WideReachedQueueBookCm.Book cWide psWide)
    (hBookOutEq :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let psWide := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
      WideReachedQueueBookCm.outcome cWide psWide bookWide = (A.hXWideProps.1 ▸ A.wideOuts))
    (hOrdCov :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
        (A.hXWideProps.1 ▸ A.wideOuts)
      let allRules := WideCompletionGateCm.eligible A.narSum.report
        (WideReachedQueueArchiveCm.rules wideItems0) ++
        ReachedNarrowMultiRuleFramesCm.rules A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
      PairedBandRuleSemanticsCm.OrderedCoverage (wideLower column (u * v)) allRules)
    (hPaidMainRecs :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let rowsA0 : List (Row (u * v)) := st1.hqN ▸ A.rowsA
      let origA := reconstructOriginal rowsA0 mainRecs0
      ∀ r ∈ origA,
        CofinalMainStockReceiptCm.StockRecord (FifthOwnRationalPopulation.rationalCutoff (u * v)) r.answer ∧
        ∀ data, r.answer = .row data →
          (∀ (p : ℕ) (sZ : ZMod p), p.Prime → wideLower column (u * v) < p →
            ¬ (p : ℤ) ∣ (st1.hqN ▸ st1.aKey).bad → ∀ rec ∈ data, MainWordIdealParity.word rec.2 p sZ = 0))
    (hRawA : ∀ mRule ∈ A.narSum.firstMulti ++ A.narSum.laterMulti,
      CofinalOddIndexedColumnRunCm.Raw
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v)) mRule)
    (hMainRecsLenEq :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      mainRecs0.length = 2 * A.minRows)
    (hMinLe64 : 2 * A.minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v))
    (hProjMain : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsMain st1.rowsMain =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        [setupOut.main.leafMain])
    (hProjWide : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsWide st1.rowsWide =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        [setupOut.wide.leafWide])
    (hProjGrp : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsGrp st1.rowsGrp =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp))
    (hEr1Take :
      let rowCount := (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let psWide := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
      let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v)) psWide
        (A.hXWideProps.1 ▸ A.wideOuts)
      let wideCerts := wideItems.filterMap WideReachedQueueArchiveCm.Item.cert
      let narrowCerts := (A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate
      let wRad := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0,
          (u * v).size⟩
      let req := CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
      Survey.largest req ≤ wRad ∧
      (∀ k' ∈ PrivateRadixQueriesCm.keys req 0, k' < 2 ^ wRad) ∧
      (PrivateRadixQueriesCm.keys req 0).length ≤ 2 ^ wRad ∧
      (∀ c ∈ WideCompletionGateCm.qualified A.narSum.report wideCerts narrowCerts,
        PrivateRadixQueriesCm.primeKey c.1 < 2 ^ wRad))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (hpOut : pOut = (.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)))
    (hsOut : sOut =
      ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
        some setupOut.groupedProbe.wordGrp),
        some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
        some setupOut.wide.wordWide))
    (hMainReadPhys :
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
        odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
      let phys := adaptivePhysReaders cfg
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      (phys.mainCascadeReader pOut sOut).read setupOut.wide.afterWideProbe = some (mainRecs0, A.tailMain))
    (hWideReadPhys :
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
        odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
      let phys := adaptivePhysReaders cfg
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      (phys.wideQueueReader pOut sOut mainRecs0).read A.tailMain = some (A.hXWideProps.1 ▸ A.wideOuts, A.midN))
    (hNarReadPhys :
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
        odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
      let phys := adaptivePhysReaders cfg
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      (phys.narrowSummaryReader pOut (sOut, mainRecs0, A.hXWideProps.1 ▸ A.wideOuts)).read A.midN =
        some (A.narSum, A.midS))
    (hTailSDepth :
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
        odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
      let phys := adaptivePhysReaders cfg
      ∀ p, (concreteTailS column privateRates phys p).depth ≤ sparseTailBudget column s.toAdmitted.fresh (u * v))
    (hAdmitS :
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      admitOnTail (B privateRates) (ζ privateRates)
        (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood) (x.1, x.2.1)
        (pOut, ((sOut, mainRecs0, A.hXWideProps.1 ▸ A.wideOuts), A.narSum))) :
    let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
    let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
      odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
    let phys := adaptivePhysReaders cfg
    ∃ b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
        x hA afterA setupOut hMatch,
      32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true := by
  let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
  let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
    odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
  let phys := adaptivePhysReaders cfg
  let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
  let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
    (2 * A.minRows)).map Prod.fst
  let psWide := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
  let wOuts0 := A.hXWideProps.1 ▸ A.wideOuts
  let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v)) psWide wOuts0
  let res := anchorErasureRes A
  let rowsA0 : List (Row (u * v)) := st1.hqN ▸ A.rowsA
  let origA := reconstructOriginal rowsA0 mainRecs0
  let allRules := WideCompletionGateCm.eligible A.narSum.report
    (WideReachedQueueArchiveCm.rules wideItems0) ++
    ReachedNarrowMultiRuleFramesCm.rules A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
  let peelLimA := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origA res.mask)
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  let flags := screenFlags rh (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) (List.ofFn x.2.2)
  have hNumIdx0 : numberedA0.map Prod.fst = List.range' 0 rowsA0.length := by
    have go : ∀ {N' : ℕ} (hN : N' = u * v) (ns : List (Record N')) (rs : List (Row N')),
        ns.map Prod.fst = List.range' 0 rs.length →
        (hN ▸ ns : List (Record (u * v))).map Prod.fst = List.range' 0 (hN ▸ rs : List (Row (u * v))).length := by
      rintro _ rfl _ _ h; exact h
    exact go st1.hqN A.numberedA A.rowsA A.hNumIdxA
  have hMainRecsSub : ∀ r ∈ mainRecs0, r ∈ numberedA0 := by
    intro r hr
    obtain ⟨⟨r', b⟩, hMem, rfl⟩ := List.mem_map.mp hr
    exact (List.of_mem_zip (List.mem_filter.mp (List.mem_of_mem_take hMem)).1).1
  have hMainRecsIdxLt : ∀ r ∈ mainRecs0, r.1 < rowsA0.length := by
    intro r hr
    have hMem : r.1 ∈ List.range' 0 rowsA0.length := hNumIdx0 ▸ List.mem_map_of_mem (hMainRecsSub r hr)
    rcases List.mem_range'.mp hMem with ⟨i, hi', heq⟩; omega
  have hOrigMapA : origA.map (fun r => (r.index, r.answer)) = mainRecs0 :=
    reconstructOriginal_map_idx_ans rowsA0 mainRecs0 hMainRecsIdxLt
  have hOrigLenEq : origA.length = mainRecs0.length :=
    reconstructOriginal_length_eq rowsA0 mainRecs0 hMainRecsIdxLt
  have hQuotaAndMidS : ∀ (big' : 1 < u * v) (hShape : origA.length = res.mask.length)
      (mc : ConcreteMainOriginCert setupOut A.rowCount origA res.mask),
      let ref := buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
        A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShape res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mc A.wideCert A.narrowCert
      CofinalFormedSparseQuotaCm.Quota ref.records ref.count ∧
      32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ ref.count ∧
      Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ A.midS.length := by
    intro big' hShape mc ref
    have hBind := stage4_binding_of_concrete big' setupOut hMatch body A.colsRef A.countCall
      A.readyRef A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
      A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA A.narSum.report origA res.mask
      res.hLatch hShape res.hActualMask
      (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
      mc A.wideCert A.narrowCert
      (st1.hqN ▸ st1.aKey).bad hMainBadProps.1 hMainBadProps.2.1
      cWide.field.bad hWideBadProps.1 hWideBadProps.2.1
      (wideLower column (u * v)) (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v))
      hWideBadProps.2.2.2.1 hWideBadProps.2.2.2.2.1
      (hWideBadProps.2.2.2.2.2.1.symm ▸ hWideBadProps.2.1)
      hWideBadProps.2.2.2.2.2.2 rfl psWide bookWide
      (by dsimp only [wideItems0, wOuts0]; rw [hBookOutEq])
      (by rw [hOrigMapA, res.hMaskDef, qualified_records_map_mkTag]) hOrdCov
      (fun r hr => (hPaidMainRecs r hr).1)
      (fun r hr data hData p sZ hp hY hNB rec hRec =>
        (hPaidMainRecs r (by
          obtain ⟨⟨r', b⟩, hMem, rfl⟩ := List.mem_map.mp hr
          exact (List.of_mem_zip (List.mem_filter.mp hMem).1).1)).2
          data hData p sZ hp hY hNB rec hRec)
      hRawA
    have hRefCnt : ref.count = res.mask.count true := rfl
    have hRet32 : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ ref.count := hRefCnt ▸ h32Count
    let wQ : QuotaWitness rh grh room column privateRates (u * v) := {
      u := u, v := v, hu := inferInstance, hv := inferInstance, huv := rfl, pos := pos,
      before := s.toAdmitted.before, fresh := s.toAdmitted.fresh, x := x, hA := hA, afterA := afterA,
      setupOut := setupOut, hMatch := hMatch,
      mainBad := (st1.hqN ▸ st1.aKey).bad, mainBadNz := hMainBadProps.1,
      mainLead := hMainBadProps.2.1, mainBadSz := hMainBadProps.2.2,
      wideBad := cWide.field.bad, wideBadNz := hWideBadProps.1,
      wideLead := hWideBadProps.2.1, wideBadSz := hWideBadProps.2.2.1,
      ledger := ref, hBind := ⟨hBind⟩, hRet := hRet32
    }
    have hQuota := hQuotaEv wQ
    have hRecsLen64 : ref.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) := by
      have h1 : ref.records.length = ref.count := by
        dsimp only [PrivateMixedDriverTailCm.Ledger.records, PrivateMixedDriverTailCm.Ledger.count]
        have hS := congrArg List.length ref.selected
        simp only [List.length_map] at hS ⊢
        exact hS.trans (DescendantExpandedSparseCm.selected_count ref.original ref.mask ref.shape)
      have h2 : ref.count ≤ origA.length := by
        rw [hRefCnt, hShape]; exact List.count_le_length
      exact h1.trans_le (h2.trans ((hOrigLenEq.trans hMainRecsLenEq).trans_le hMinLe64))
    exact ⟨hQuota, hRet32, (hPktFit ref hQuota hRecsLen64).trans hSparseMidS⟩
  obtain ⟨hShapeA, mcA, ⟨⟨memberOf, anchorLedgerEq⟩⟩⟩ :=
    buildFibreReplayAndMemberPackage A (fun big' q hq hSh mc =>
      let h := hQuotaAndMidS big' hSh mc
      ⟨hq ▸ h.2.1, h.2.2⟩)
  let readyExB := Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready setupOut hMatch
    st1.MMainSeed st1.MWideSeed st1.MGrpSeed st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide
    st1.hTypedGrp st1.hAccGrp
  have hCountCallB : concreteCountCall setupOut.groupedPool.aTailGrp.length (Nat.find readyExB) ≤ A.countCall :=
    hColsRefEq ▸ A.hCountCallRef
  have hRefBridge : ∀ (big' : 1 < u * v),
      buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
        A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mcA A.wideCert A.narrowCert =
      buildStage4ConcreteLedger big' setupOut body (Nat.find readyExB) A.countCall (Nat.find_spec readyExB)
        hCountCallB res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mcA A.wideCert A.narrowCert := fun big' =>
    buildStage4ConcreteLedger_irrel_ready big' big' setupOut body A.colsRef (Nat.find readyExB) A.countCall
      A.readyRef (Nat.find_spec readyExB) A.hCountCallRef hCountCallB res.erasure wideItems0
      (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems .nil .nil
      A.lo A.hi A.rowCount peelLimA A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask _
      mcA A.wideCert A.narrowCert
  have hPrinted0 : A.receipts = numberedA0.map (frame A.lo A.hi) := by
    have go : ∀ {N' : ℕ} (hN : N' = u * v) (ns : List (Record N')),
        ns.map (frame A.lo A.hi) = (hN ▸ ns : List (Record (u * v))).map (frame A.lo A.hi) := by
      rintro _ rfl _; rfl
    exact A.hPrintedA.trans (go st1.hqN A.numberedA)
  have hSelfCoupled := fibre_stage12_coupled_source rh grh x.1 x.2.1 (List.ofFn x.2.2) afterA hA
    A.hreadA A.hunit A.hnoEarlySlot cap A.lo A.hi A.minRows rowsA0 hCapA0 numberedA0 A.receipts hNumIdx0 hPrinted0
    (selfFibre x.1 x.2.1)
  obtain ⟨_hSelf, rowsSelf, ssSelf, srcSelf, _, _, _, _, _, hFlagsSelf, hSubSelf, hEqSelf⟩ := hSelfCoupled
  have hOrigSubSelf : origA.Sublist ssSelf := by
    dsimp only [origA]; rw [← hEqSelf rfl]; exact hSubSelf
  have hRowsTake0 : rowsA0.map (fun r => FullPrivateParityCm.augmented r.retained) =
      hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)) :=
    hCapEqCeil ▸ hCapA0
  let hCastMember : ∀ (big' : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
      (q : ℕ) (positive : 0 < q) (t : Fibre x.1 (endpointClasses x.1 x.2.1))
      {L1 L2 : Ledger (u * v)} (hL : L1 = L2),
      Wave3GConcreteGoldenStage4ExecPackCm.ExactMemberStage4Inputs column privateRates margin k
        setupOut.groupedPool.aTailGrp.length pos big'
        rh (Link1AcceptedClosure.production_character_grh grh) x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
        t (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) L1
        (concreteFamilyOfOpened setupOut) body (concreteCaps (concreteFamilyOfOpened setupOut) L1) q positive
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0 →
      Wave3GConcreteGoldenStage4ExecPackCm.ExactMemberStage4Inputs column privateRates margin k
        setupOut.groupedPool.aTailGrp.length pos big'
        rh (Link1AcceptedClosure.production_character_grh grh) x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
        t (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) L2
        (concreteFamilyOfOpened setupOut) body (concreteCaps (concreteFamilyOfOpened setupOut) L2) q positive
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0 :=
    fun _ _ _ _ _ _ _ _ hL m => cast (by rw [hL]) m
  have hTransportLedger : ∀ (big' : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
      (q : ℕ) (positive : 0 < q) {L1 L2 : Ledger (u * v)} (hL : L1 = L2)
      (m : Wave3GConcreteGoldenStage4ExecPackCm.ExactMemberStage4Inputs column privateRates margin k
        setupOut.groupedPool.aTailGrp.length pos big'
        rh (Link1AcceptedClosure.production_character_grh grh) x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
        (selfFibre x.1 x.2.1) (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) L1
        (concreteFamilyOfOpened setupOut) body (concreteCaps (concreteFamilyOfOpened setupOut) L1) q positive
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0),
      (hCastMember big' columns ready q positive (selfFibre x.1 x.2.1) hL m).ledger = m.ledger := by
    rintro big' columns ready q positive _ _ rfl m; rfl
  have hRefEq : ∀ (big' : 1 < u * v),
      phys.ledgerOfSummary (x.1, x.2.1) (pOut, ((sOut, mainRecs0, wOuts0), A.narSum)) =
      buildStage4ConcreteLedger big' setupOut body (Nat.find readyExB) A.countCall (Nat.find_spec readyExB)
        hCountCallB res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mcA A.wideCert A.narrowCert := by
    intro big'
    dsimp only [phys, adaptivePhysReaders, cfg, masterAdaptiveCfg]
    have hCanon := canonicalLedgerExtract_eq_buildStage4ConcreteLedger pos big firstJob0.lower firstJob0.upper
      setupOut hMatch st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide st1.hTypedGrp st1.hAccGrp
      hProjMain hProjWide hProjGrp rowsA0 hRowsTake0 mainRecs0 wOuts0 A.narSum pOut sOut hpOut hsOut hEr1Take
    have hMove : ∀ (rc lo' hi' mM mW mG : ℕ)
        (hrc : rc = A.rowCount) (hlo : lo' = A.lo) (hhi : hi' = A.hi)
        (hmM : mM = st1.MMainSeed) (hmW : mW = st1.MWideSeed) (hmG : mG = st1.MGrpSeed)
        (hEr' :
          let commonLo := wideLower column (u * v)
          let hiCut := FifthOwnRationalPopulation.rationalCutoff (u * v)
          let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rc (u * v)) psWide wOuts0
          let wideCerts := wideItems.filterMap WideReachedQueueArchiveCm.Item.cert
          let narrowCerts := (A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate
          let wRad := CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info commonLo hiCut mainRecs0, (u * v).size⟩
          let req := CappedPrivateDescendantDemandCm.requests commonLo hiCut mainRecs0
          Survey.largest req ≤ wRad ∧
          (∀ k' ∈ PrivateRadixQueriesCm.keys req 0, k' < 2 ^ wRad) ∧
          (PrivateRadixQueriesCm.keys req 0).length ≤ 2 ^ wRad ∧
          (∀ c ∈ WideCompletionGateCm.qualified A.narSum.report wideCerts narrowCerts,
            PrivateRadixQueriesCm.primeKey c.1 < 2 ^ wRad))
        (L : Option (Ledger (u * v))),
        (let commonLo := wideLower column (u * v)
         let hiCut := FifthOwnRationalPopulation.rationalCutoff (u * v)
         let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rc (u * v)) psWide wOuts0
         let wideCerts := wideItems.filterMap WideReachedQueueArchiveCm.Item.cert
         let ms := A.narSum.firstMulti ++ A.narSum.laterMulti
         let narrowCerts := ms.map Multi.certificate
         let wRad := CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info commonLo hiCut mainRecs0, (u * v).size⟩
         let M_er := erasureMCap commonLo lo' hi' wRad mainRecs0 wideCerts narrowCerts A.narSum.report
         let mkTag : PrivateCompletionMaskCm.Certificate →
             PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True) := fun c => ⟨c.1, c.2, trivial⟩
         let hMF := erasureMCap_fits commonLo lo' hi' wRad mainRecs0 wideCerts narrowCerts A.narSum.report
         let resC := Wave3GConcreteGoldenWideExecBridgeCm.buildWideErasureConcrete (valid := fun _ _ => True)
           (canonicalBand0 lo' hi' mainRecs0 A.narSum.firstMulti A.narSum.laterMulti)
           (canonicalSource0 lo' hi' mainRecs0) mainRecs0 (wideCerts.map mkTag) (narrowCerts.map mkTag)
           A.narSum.report commonLo lo' hi' wRad M_er
           (canonicalBand0_readMain lo' hi' mainRecs0 A.narSum.firstMulti A.narSum.laterMulti)
           (canonicalSource0_sourceMain lo' hi' mainRecs0)
           hMF.1 hMF.2.1 hMF.2.2.1 hMF.2.2.2.1 hEr'.1 hMF.2.2.2.2.1 hEr'.2.1 hEr'.2.2.1
           (fun c hc => ⟨hEr'.2.2.2 c (by rw [qualified_records_map_mkTag] at hc; exact hc),
             hMF.2.2.2.2.2 c (by rw [qualified_records_map_mkTag] at hc; exact hc)⟩)
         let allR := WideCompletionGateCm.eligible A.narSum.report (WideReachedQueueArchiveCm.rules wideItems) ++
           ReachedNarrowMultiRuleFramesCm.rules rc ms
         let pLim := concretePeelLimit allR (DescendantExpandedSparseCm.selected origA resC.mask)
         ∀ (hSh : origA.length = resC.mask.length)
           (hPF : ∀ r ∈ DescendantExpandedSparseCm.selected origA resC.mask,
             ∀ row, r.sparse 0 = some row → ReadyPeelFits pLim allR row)
           (mc : ConcreteMainOriginCert setupOut rc origA resC.mask)
           (wc : ConcreteWideItemsCert setupOut rc wideItems)
           (nc : ConcreteNarrowMultiCert setupOut rc ms A.narSum.pastItems A.narSum.frontItems),
           let readyEx := Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready setupOut hMatch
             mM mW mG st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide st1.hTypedGrp st1.hAccGrp
           let cols0 := Nat.find readyEx
           let cc0 := concreteCountCall setupOut.groupedPool.aTailGrp.length cols0
           let body0 := concreteBodyOfOpened setupOut mM mW mG
             st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
           L = some (buildStage4ConcreteLedger big setupOut body0 cols0 cc0 (Nat.find_spec readyEx) le_rfl
             resC.erasure wideItems ms A.narSum.pastItems A.narSum.frontItems .nil .nil lo' hi' rc pLim
             A.narSum.report origA resC.mask resC.hLatch hSh resC.hActualMask hPF mc wc nc)) →
        L.getD (Wave3GConcreteGoldenStage4InstCm.emptyLedger (u * v)) =
          buildStage4ConcreteLedger big' setupOut body (Nat.find readyExB) A.countCall (Nat.find_spec readyExB)
            hCountCallB res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
            A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
            A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
            (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
            mcA A.wideCert A.narrowCert := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hEr' L hL
      have hEqL := hL hShapeA (fun _ hr _ hSp => concretePeelLimit_fits allRules
        (DescendantExpandedSparseCm.selected origA res.mask) hr hSp) mcA A.wideCert A.narrowCert
      rw [hEqL, Option.getD_some]
      have hIrrelCC : ∀ (cc1 cc2 : ℕ) (hcc : cc1 = cc2)
          (hc1 : concreteCountCall setupOut.groupedPool.aTailGrp.length (Nat.find readyExB) ≤ cc1)
          (hc2 : concreteCountCall setupOut.groupedPool.aTailGrp.length (Nat.find readyExB) ≤ cc2),
          buildStage4ConcreteLedger big setupOut body (Nat.find readyExB) cc1 (Nat.find_spec readyExB) hc1
            res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
            A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
            A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
            (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
            mcA A.wideCert A.narrowCert =
          buildStage4ConcreteLedger big' setupOut body (Nat.find readyExB) cc2 (Nat.find_spec readyExB) hc2
            res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
            A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
            A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
            (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
            mcA A.wideCert A.narrowCert := by
        rintro _ _ rfl hc1 hc2
        exact buildStage4ConcreteLedger_irrel_ready big big' setupOut body (Nat.find readyExB) (Nat.find readyExB) _
          (Nat.find_spec readyExB) (Nat.find_spec readyExB) hc1 hc2 res.erasure wideItems0
          (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems .nil .nil
          A.lo A.hi A.rowCount peelLimA A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask _
          mcA A.wideCert A.narrowCert
      exact hIrrelCC _ A.countCall hCountCallEq.symm le_rfl hCountCallB
    exact hMove _ firstJob0.lower firstJob0.upper (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
      hRowCountTake.symm hFirstJob0.1.symm hFirstJob0.2.symm hSeedsEq.1.symm hSeedsEq.2.1.symm hSeedsEq.2.2.symm
      hEr1Take _ hCanon
  let b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys x hA afterA setupOut hMatch := {
    MMainSeed := st1.MMainSeed, MWideSeed := st1.MWideSeed, MGrpSeed := st1.MGrpSeed,
    outsMain := st1.outsMain, rowsMain := st1.rowsMain,
    outsWide := st1.outsWide, rowsWide := st1.rowsWide,
    outsGrp := st1.outsGrp, rowsGrp := st1.rowsGrp,
    hTypedMain := st1.hTypedMain, hAccMain := st1.hAccMain,
    hTypedWide := st1.hTypedWide, hAccWide := st1.hAccWide,
    hTypedGrp := st1.hTypedGrp, hAccGrp := st1.hAccGrp,
    countCall := A.countCall, hCountCall := hCountCallB,
    erasure := res.erasure, wideItems := wideItems0,
    firstMulti := A.narSum.firstMulti, laterMulti := A.narSum.laterMulti,
    pastItems := A.narSum.pastItems, frontItems := A.narSum.frontItems,
    aux := .nil, ctx := .nil, lo := A.lo, hi := A.hi, minRows := A.minRows, rowCount := A.rowCount,
    peelLimit := peelLimA, cap := cap, flags := flags,
    report := A.narSum.report, original := origA, mask := res.mask,
    hLatch := res.hLatch, hShape := hShapeA, hActualMask := res.hActualMask,
    hPeelFits := fun _ hr _ hSp => concretePeelLimit_fits allRules
      (DescendantExpandedSparseCm.selected origA res.mask) hr hSp,
    hTrimLen := (hOrigLenEq.trans hMainRecsLenEq).le,
    hMinLe := hMinLe64,
    mainCert := mcA, wideCert := A.wideCert, narrowCert := A.narrowCert,
    hQuotaRef := fun big' => by
      dsimp only; rw [← hRefBridge big']; exact (hQuotaAndMidS big' hShapeA mcA).1,
    presents := fun big' => concretePresents_of_stage2 srcSelf _ hFlagsSelf _ hOrigSubSelf,
    afterWideProbe := setupOut.wide.afterWideProbe, afterMain := A.tailMain, midN := A.midN, midS := A.midS,
    pOut := pOut, sOut := sOut, mainRecs := mainRecs0, wideOuts := wOuts0, narSum := A.narSum,
    hAfterSetup := by rw [hpOut, hsOut]; exact setupOut.hpfxAfterSetup,
    hMainRead := hMainReadPhys, hWideRead := hWideReadPhys,
    hNarRead := hNarReadPhys, hTailSDepth := hTailSDepth, hAdmitS := hAdmitS,
    hRefEq := hRefEq,
    hMidSLen := fun big' => by
      dsimp only; rw [← hRefBridge big']; exact (hQuotaAndMidS big' hShapeA mcA).2.2,
    memberOf := fun big' columns ready q positive hq t =>
      hCastMember big' columns ready q positive t (hRefBridge big')
        (memberOf big' columns ready q positive hq t),
    anchorLedgerEq := fun big' columns ready q positive hq => by
      dsimp only
      rw [hTransportLedger big' columns ready q positive (hRefBridge big')
        (memberOf big' columns ready q positive hq (selfFibre x.1 x.2.1)),
        anchorLedgerEq big' columns ready q positive hq, hRefBridge big']
  }
  exact ⟨b, h32Count⟩

set_option maxHeartbeats 80000000 in
private theorem build_stage34_bundle_at_point
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (wideWordCap : ℕ → ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (hSc : SetupScales rh grh column k (u * v))
    (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (hCutLeN : FifthOwnRationalPopulation.rationalCutoff (u * v) ≤ u * v)
    (hGrpShellMean : letI : NeZero (u * v) := ⟨pos.ne'⟩
      (Wave3GConcreteOpeningWiringCm.rGroupedPool column (u * v)).mean
        (fun gs => PrivateVirtualUniform.indicator (rawBadGroupedCleanShell rh grh room (u * v) gs)) ≤ (1 / 40 : ℝ))
    (hPktFit : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ l : Ledger (u * v),
        CofinalFormedSparseQuotaCm.Quota l.records l.count →
        l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
        Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
          sparseTailBudget column s.toAdmitted.fresh (u * v))
    (h16 : letI : NeZero (u * v) := ⟨pos.ne'⟩
      16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh)
    (hRecogCutoffs : ∀ step ∈ room.chain,
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower (u * v) ∧
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor (u * v) ∧
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v))
    (hBandScales :
      2 < 3 * MGrp (u * v) / 4 ∧
      LatePrivateCutoffs.units (B column) (u * v) ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      2 ^ AuxiliaryPrintedScales.bits Coppersmith.kappa_u ((room.narrow : ℝ) - Coppersmith.eta_copp) (u * v) ≤
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v) ∧
      ∀ step ∈ room.chain,
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.lower (u * v) ≤
          FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.upper (u * v) ≤
          FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor (u * v) ≤
          FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v) ≤
          FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.upper (u * v) < 3 * MGrp (u * v) / 4 ∧
        16 ≤ MGrp (u * v) * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u
          (((step.upper : ℝ) + room.narrow) / 2) (u * v) ∧
        16 ≤ MGrp (u * v) * AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u
          (((step.upper : ℝ) + room.narrow) / 2) (u * v) ≤ LateUniformProbeFamily.width (u * v) ∧
        AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v) ≤
          LateUniformProbeFamily.width (u * v) ∧
        BulkJoinRadixWidthCm.keyBits (auxGroups (u * v) * auxCount column (u * v) + 2)
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u step.anchor (u * v)) ≤
          NarrowHistoryWidthMountCm.width (u * v))
    (hElem :
      1 < u * v ∧
      64 ≤ (u * v).size ∧
      MMain (u * v) ≤ u * v ∧
      MWide (B column) (u * v) ≤ u * v ∧
      MGrp (u * v) ≤ u * v ∧
      1 ≤ nMain (u * v) ∧
      1 ≤ nWide (B column) (u * v) ∧
      1 ≤ nGrp (u * v) ∧
      2 * (nMain (u * v) + 2) ≤ (u * v).size ∧
      2 * (nWide (B column) (u * v) + 2) ≤ (u * v).size ∧
      2 * (nGrp (u * v) + 2) ≤ (u * v).size ∧
      1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      1 ≤ 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ∧
      64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) ∧
      WideAuxNumericScheduleCm.rationalCutoff (wideRates column margin) (u * v)
          (nWide (B column) (u * v) + 2) ≤ wideTop (u * v) ∧
      wideTop (u * v) ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      (∀ R ∈ (WideAuxNumericScheduleCm.schedule (wideRates column margin) (u * v)
          (nWide (B column) (u * v) + 2) (MWide (B column) (u * v))).first ::
          (WideAuxNumericScheduleCm.schedule (wideRates column margin) (u * v)
            (nWide (B column) (u * v) + 2) (MWide (B column) (u * v))).tail,
        R.width ≤ LateUniformProbeFamily.width (u * v)) ∧
      bandItemsCap privateRates (stage2MCap column privateRates margin k) wideWordCap (u * v)
        column.descending.length ≤ 2 * (u * v) ∧
      3 * (u * v).size ^ 2 ≤ stage2FrameCap (u * v)
        (stage2ConcreteW column privateRates margin k (u * v) pos)
        (stage2ArchWCap (u * v)) 0 0 0 ∧
      8 * (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates)).size + 20 ≤
        stage2FrameCap (u * v)
          (stage2ConcreteW column privateRates margin k (u * v) pos)
          (stage2ArchWCap (u * v)) 0 0 0)
    (hFactorScanDB : stage2FactorScanCap column privateRates margin k (u * v) ≤
      ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊)
    (hNarLeWideLo : AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v) ≤
      wideLower column (u * v))
    (hScratchLen :
      (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v))).length +
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).length +
        ([] : List Cell).length ≤ 12 * (u * v).size + 40)
    (hWideWordEv :
      2 * (u * v).size ≤ wideWordCap (u * v) ∧
      ∀ (Q r : ℕ) (xs : List (Option ℤ)),
        Q ∈ FifthIncoming.fieldPrimes (MWide (B column) (u * v)) →
        r ∈ FifthIncoming.offsets (MWide (B column) (u * v)) →
        (∀ j, (Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v)) Q r xs j).natAbs ≤ u * v) →
        (Wave3GWideScheduleBaseCm.wideField rh (Link1AcceptedClosure.production_character_grh grh)
          (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)) Q r xs).bad.natAbs.size ≤
            (u * v).size ^ 3 + 1 →
        ∀ (p : ℕ) (bits tail : List Bool) (w : Word),
          let c := wideMountConcrete rh grh column margin (u * v) Q r xs
          p.size ≤ (u * v).size →
          c.top p bits = some (.row w, tail) →
          width (BitTape.Private.Log.wordTree w) ≤ wideWordCap (u * v) ∧
          ∀ lo hi, (HistoryDemandSurveyCm.mainKeys lo hi ((0, .row [((p, 1), w)]) : Record (u * v))).length ≤
            wideWordCap (u * v))
    (hNarSide : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      bandJob.band.base ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.rational ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      BulkJoinRadixWidthCm.keyBits (auxGroups (u * v) * auxCount column (u * v) + 2) bandJob.band.upper ≤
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
    (hNarBulk4 : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      bandJob.band.lower ≤ bandJob.band.upper ∧ 4 ≤ bandJob.band.bulkSpan)
    (headBand : ScaleBandJobCm.Spec) (restBands : List ScaleBandJobCm.Spec)
    (hDesc : column.descending = headBand :: restBands)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (hadmit : CofinalPrivateOversampleAdmissionCm.admitted rh
      (Link1AcceptedClosure.production_character_grh grh)
      (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x)
    (hfault : ∃ p, failed column privateRates margin k pos rh
      (Link1AcceptedClosure.production_character_grh grh)
      (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hScrRead : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
    (hCleanGs : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ¬ rawBadGroupedCleanShell rh grh room (u * v) setupOut.groupedPool.gs)
    (hNotCasc :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      ¬ goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
        s.toAdmitted.before s.toAdmitted.fresh
        (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
          firstJob0.lower firstJob0.upper) x)
    (hNotAux :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
        odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
      let phys := adaptivePhysReaders cfg
      let rdr := overrideRawReadersMainBounds column privateRates firstJob0.lower firstJob0.upper
        phys (concreteWideRawOf (u * v) column)
      ¬ concreteAuxBadFull rh grh column privateRates margin
        s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide
        (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
        (rawBadGroupedCleanShell rh grh room (u * v))
        rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
        rdr.dfltCN rdr.rawTailN rdr.rawRsN x)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (hJobDepthCap : letI : NeZero (u * v) := ⟨pos.ne'⟩
      job.reader.depth ≤ mainCascadeCap column s.toAdmitted.fresh (u * v))
    (hJobAll :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
      let outTuple : Wave3GConcreteGoldenStages23Cm.SetupOut :=
        ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
          ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
            some setupOut.groupedProbe.wordGrp),
            some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
            some setupOut.wide.wordWide))
      concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
        firstJob0.lower firstJob0.upper (x.1, x.2.1) outTuple = some job ∧
      Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
      job.reader.depth ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) ∧
      job.eligible = (fun row =>
        CofinalPrivateOversampleEligibleCm.representedRow
          (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) row.retained) ∧
      job.rows.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows ∧
      job.plan = MainRetimedMarkedReserveCm.plan (u * v) (B column) ∧
      job.setting = CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩)
    (st1_0 :
      let pt : Stage1Point rh grh column privateRates k (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
        (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt))
    (hSt1Lit :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      st1_0.rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
        setupOut.main.leafMain.coefficients setupOut.main.leafMain.field] ∧
      st1_0.rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field] ∧
      st1_0.rowsGrp = ((setupOut.groupedPool.gs.flatMap
        (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map literalOutcomeTree ∧
      st1_0.aKey.key = literalMainKey column privateRates margin k (u * v) pos
        setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain ∧
      st1_0.qSplit = splitQuery column privateRates margin (u * v) pos ∧
      st1_0.firstJob :: st1_0.restJobs =
        column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric) ∧
      (CofinalAuxInputCm.output st1_0.pStock).left =
        (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left ∧
      st1_0.grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
        tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
          (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))) ∧
      st1_0.wideTape (.inl (.inl (.inr (some false)))) =
        tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nWide (B column) (u * v)) 0 0
          (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))))
    (hStage2Setting :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let qSplit := splitQuery column privateRates margin (u * v) pos
      let sLvl := MainCofinalLevelMountCm.query qSplit
        column.base.numerator column.base.denominator column.base.positive column.baseBound
      let cPlan := MainRetimedMarkedReserveCm.plan (u * v) (MainLevelTapeNumbersCm.B sLvl)
      let S := Wave3GConcreteGoldenStage2ReadyCm.stage2S sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
      let U := Wave3GConcreteGoldenStage2ReadyCm.stage2U sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
      let W := stage2ConcreteW column privateRates margin k (u * v) pos
      let cost := Wave3GConcreteGoldenStage2ReadyCm.stage2Cost sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
      let top := Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
      ∃ aLit : BitTape.Private.Entry.Setting k (u * v),
        aLit.key = literalMainKey column privateRates margin k (u * v) pos
          setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain ∧
        Wave3GConcreteGoldenStage34InstCloseCm.SameMainField aLit
          (CofinalMainTotalSampleSettingCm.total (k := k) rh
            (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
            ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
             (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩) ∧
        Ready cPlan aLit S U W ∧
        Paid cPlan aLit S U W cost top ∧
        (u * v).size + 1 ≤ W ∧
        BitTape.Private.Source.output (u * v) (desk (u * v) U) (fuel (u * v)) ≤ W ∧
        top + MainResidentFloorWorkCm.fixed W (fuel (u * v)) ≤
          BitReachedDescentCharge.perLaunchBudget (u * v) ∧
        MainHybridParityCm.Geometry aLit ∧
        MainActualResidentDispatchCm.Bound cPlan aLit
          (CofinalMainCorrectedKeyCm.selectors qSplit
            column.base.numerator column.base.denominator column.base.positive column.baseBound).1
          (CofinalMainCorrectedKeyCm.selectors qSplit
            column.base.numerator column.base.denominator column.base.positive column.baseBound).2
          (MainResidentFloorDispatchCm.stored cPlan
            (MainSettledProbeCountCm.countPacket
              (MainSettledProbeCountCm.raw setupOut.main.PMain setupOut.main.bookMain)
              (MainSettledProbeCountCm.count setupOut.main.PMain))) ∧
        width aLit.key ≤ stage2KeyW column k (u * v))
    (hStage2Geom :
      let pt : Stage1Point rh grh column privateRates k (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      ∀ (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
          (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)),
        MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey ∧
        RetimedMainFloorOverrideCm.rational st1.qSplit.N ≤
          FifthOwnRationalPopulation.rationalCutoff st1.qSplit.N ∧
        (∀ p, (st1.cPlan.first st1.aKey p).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N) ∧
        (∀ h j q (sZ : ZMod q),
          (st1.cPlan.later st1.aKey q sZ h j).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N) ∧
        RetimedMainFloorOverrideCm.search st1.qSplit.N st1.cPlan.floor ≤
          LateUniformProbeFamily.width st1.qSplit.N ∧
        (letI : NeZero (u * v) := ⟨pos.ne'⟩
         (setupOut.main.PMain none).Q = (st1.hqN ▸ st1.aKey).s.Q ∧
         (setupOut.main.PMain none).r = (st1.hqN ▸ st1.aKey).s.r ∧
         (st1.hqN ▸ st1.aKey).s.n + 2 = nMain (u * v) + 2 ∧
         HEq (BitYSetup.Field.Guard.F (st1.hqN ▸ st1.aKey).s) (setupOut.main.PMain none).form))
    (hStage2Early :
      ∀ w : Stage2EarlyExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed (u * v),
        letI := w.pt.hu
        letI := w.pt.hv
        (screens rh (Link1AcceptedClosure.production_character_grh grh)
          (classEquiv.symm w.pt.x.1) (fun i => classEquiv.symm (w.pt.x.2.1 i)) empty).read (List.ofFn w.pt.x.2.2) =
            some (.complete w.pt.hA, w.pt.afterA) →
        ∀ (completed : List (ReachedRow (w.pt.u * w.pt.v)))
          (numbered : List (Record (w.pt.u * w.pt.v)))
          (d : MainFactorPickCm.Proper (w.pt.u * w.pt.v)),
          let W := stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos
          let sLvl := MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
            column.base.numerator column.base.denominator column.base.positive column.baseBound
          let top := Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl
            (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v))
          let M := stage2FrameCap (w.pt.u * w.pt.v) W (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi
          let ov := Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
            MainSettledSettingCm.coordinates (w.pt.u * w.pt.v) W (width w.key) (stage2ArchWCap (w.pt.u * w.pt.v))
            w.lo w.hi w.rowsLen w.Q w.r 20
          completed.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) →
          numbered.length = completed.length →
          (completed.map ReachedRow.work).sum ≤
          completed.length * (ov + (u * v).size * (top + MainResidentFloorWorkCm.fixed W (fuel (w.pt.u * w.pt.v)))) →
          MainReceiptProjectionCm.fits w.lo w.hi M completed →
          MainFactorPickCm.Fits w.lo w.hi M numbered →
          let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.pt.u * w.pt.v))
          let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.pt.u * w.pt.v))
          let ctxFare := CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
            w.key w.lo w.hi
          let wMain := Wave3GConcreteStages23ExecCm.mainRestWork (wFeed (u * v) w.pt) ctxFare
            w.loadCost (completed.map ReachedRow.work).sum
          let wRec := CofinalPublicReceiptCostCm.receiptWork
            (batch (ReachedRow.output 0 w.lo w.hi) completed).length
            (batch (ReachedRow.receipt w.lo w.hi) completed).length completed.length M
          Wave3GConcreteRunsFromLandingCm.landingBill (w.pt.u * w.pt.v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k w.pt.pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k w.pt.pos (classEquiv.symm w.pt.x.1) w.pt.hA))
            (wFirst (u * v) w.pt + wGrouped (u * v) w.pt + wPrelude (u * v) w.pt + wMain +
              ((wRec + 1 +
                ((1 + 1 + (MainReachedFactorReturnCm.scanFee w.lo w.hi M numbered + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (w.pt.u * w.pt.v) j f [] .nil d.val + 2))) + 1 +
                  ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
            publicBudget k (w.pt.u * w.pt.v))
    (hWideReadyPaid :
      ∀ w : WideReadyWitness rh grh column privateRates margin k (u * v),
        letI := w.hu
        letI := w.hv
        letI : NeZero (w.u * w.v) := ⟨w.pos.ne'⟩
        let xWide := concreteWideInputTight w.pos w.hDegWide w.setupOut w.rowCount w.wideRaw w.hWideRaw
        WideDirectCoefficientCm.Ready
          (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
          (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) ∧
        (∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xWide).field.Active R →
          WideDirectDescentCm.reportUnit
            (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
            (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) *
            LateInternalGatePrices.genus R.child ≤
          CofinalWideResidentGeometryCm.reports (wideRates column margin) ⟨xWide, rfl⟩))
    (hWideQueueGood :
      ∀ (mainRecs : List (Record (u * v))),
        letI : NeZero (u * v) := ⟨pos.ne'⟩
        WideReachedStockLiveCm.RationalPrimes mainRecs →
        mainRecs.length ≤ 64 * wideColumns privateRates (u * v) →
        48 * wideColumns privateRates (u * v) ≤ (MainOutcomeBitsCm.flags mainRecs).count true →
        Survey.largest (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) ≤
          ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊ →
        (∀ r ∈ mainRecs,
          (HistoryDemandSurveyCm.mainKeys (wideTop (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v)) r).length ≤
              stage2MCap column privateRates margin k (u * v)) →
        (∀ Q r xs, wideKeepConcrete column (u * v) Q r xs →
          (WideReachedQueueBookCm.reader (wideMountConcrete rh grh column margin (u * v) Q r xs)
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)).depth ≤
            wideQueueCap column s.toAdmitted.fresh (u * v)) ∧
        Wave3GConcreteGoldenStage3InstCm.concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
          (wideBudgetThird column s.toAdmitted.fresh (u * v)) mainRecs)
    (hScan1Early :
      ∀ w : Scan1ExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap (u * v),
        letI := w.hu
        letI := w.hv
        let pt : Stage1Point rh grh column privateRates k (u * v) :=
          ⟨w.u, w.v, w.hu, w.hv, w.huv, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
            w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
        let wPrep := @fibreWPrepCap rh grh column privateRates margin k
          (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)
          w.u w.v w.hu w.hv w.odd w.pos w.s w.x w.hA w.afterA w.setupOut
          w.st1 w.lo w.hi w.M w.minRows w.rowsA w.numberedA w.hA
        ∀ (d : MainFactorPickCm.Proper (w.u * w.v)),
          let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.u * w.v))
          let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.u * w.v))
          let wScan1Total := w.wScan1 + 1 +
            (ScheduledPrivateDivisorReturnCm.price (w.u * w.v) j f [] .nil d.val + 2)
          Wave3GConcreteRunsFromLandingCm.landingBill (w.u * w.v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k w.pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k w.pos (classEquiv.symm w.x.1) w.hA))
            (wFirst (u * v) pt + wGrouped (u * v) pt + wPrelude (u * v) pt + w.wMain +
              ((w.wRec + 1 +
                ((1 + 1 + (w.wScanMain + 1 + 3)) + 1 +
                  (((wPrep + 1 + ((w.wWide + 1 + wScan1Total) + 1 + (1 + 2))) + 2) + 1 +
                    ((tape T.nil).length + 2)))) + 2)) ≤
            publicBudget k (w.u * w.v))
    (hBandMean :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
        (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × NarrowTailOut u v)
        (i : Fin column.descending.length),
        (adaptiveBandReaders rh grh room column privateRates s.toAdmitted.fresh
          (canonicalBandStepSpecOf rh grh column privateRates margin pos) y aN i).mean
          (fun b => PrivateVirtualUniform.indicator (b = true)) ≤
          Wave3GConcreteGoldenStage34InstCloseCm.narrowBandThreshold40 column)
    (hNarAllow :
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let nMax := max (nMain (u * v)) (max (nWide (B column) (u * v)) (nGrp (u * v)))
      let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v).size).size
        (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (u * v)) (u * v).size).size + 10
      let rowWCap := 32 * (u * v).size + (nMax + 6) * (16 * tBits + 16 * (u * v).size + 60) + 200 + width BitYSetup.Field.fetch
      ∀ (idx : Fin column.descending.length)
        (mainAll : List (Record (u * v)))
        (past front : List CorrectedPrivateSurveyCm.Public)
        (b : Wave3GConcreteGoldenNarrowPlanBridgeCm.ShiftedBandPlanBundle
          setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
          (canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp)
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt))
          mainAll past front),
        CanonicalBandBundlePred column setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp _ _ past front b →
        setupOut.groupedPool.aTailGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) →
        (((setupOut.groupedPool.gs.flatMap
          (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map
          literalOutcomeTree).foldr (fun y acc => max acc (TreeIO.width y)) 0 ≤ rowWCap →
        (BandTargetWindowFramesCm.windows
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt)).band
          (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests
            (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
              (column.descending[idx.val]'idx.isLt)) mainAll past front))).length ≤
          bandTasksCap privateRates (stage2MCap column privateRates margin k) wideWordCap (u * v) idx.val →
        b.spec.totalTickets ≤ 2 ^ (64 * (u * v).size) ∧
        b.spec.totalAllowance ≤
          Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap column
            s.toAdmitted.fresh (u * v))
    (hErCapsEv :
      ∀ (firstLo firstHi rowCount : ℕ)
        (mainRecs : List (Record (u * v))) (wideOuts : List (Outcome (u * v) Word))
        (firstMulti laterMulti : List Multi) (report : List Bool),
        mainRecs.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
        (∀ r ∈ mainRecs, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤
          stage2MCap column privateRates margin k (u * v)) →
        (∀ m ∈ firstMulti ++ laterMulti, m.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)) →
        let commonLo := wideLower column (u * v)
        let hiCut := FifthOwnRationalPopulation.rationalCutoff (u * v)
        let psWide := WideMainDemandCm.primes (wideTop (u * v)) hiCut mainRecs
        let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v)) psWide wideOuts
        let wideCerts := wideItems.filterMap WideReachedQueueArchiveCm.Item.cert
        let narrowCerts := (firstMulti ++ laterMulti).map Multi.certificate
        let wRad := CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info commonLo hiCut mainRecs, (u * v).size⟩
        let req := CappedPrivateDescendantDemandCm.requests commonLo hiCut mainRecs
        Survey.largest req ≤ wRad ∧
        (∀ k' ∈ PrivateRadixQueriesCm.keys req 0, k' < 2 ^ wRad) ∧
        (PrivateRadixQueriesCm.keys req 0).length ≤ 2 ^ wRad ∧
        (∀ c ∈ WideCompletionGateCm.qualified report wideCerts narrowCerts,
          PrivateRadixQueriesCm.primeKey c.1 < 2 ^ wRad))
    (hQuotaEv : ∀ w : QuotaWitness rh grh room column privateRates (u * v),
      CofinalFormedSparseQuotaCm.Quota w.ledger.records w.ledger.count)
    (hBillEventual :
      let ptOf : ∀ (w : FibreBillWitness rh grh room column privateRates z margin k
          wFirst wGrouped wPrelude wFeed wideWordCap (u * v)),
          Stage1Point rh grh column privateRates k (w.u * w.v) :=
        fun w => ⟨w.u, w.v, w.hu, w.hv, rfl, w.pos, w.odd, w.s.toAdmitted.before, w.s.toAdmitted.fresh,
          w.hSc, w.x, w.hA, w.afterA, w.setupOut⟩
      ∀ w : FibreBillWitness rh grh room column privateRates z margin k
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
          (Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v))
          (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v))
          (Wave3GConcreteGoldenFibreMemberCm.stage4TotalStagesWorkCap w.M w.receipts.length
            (wFirst (w.u * w.v) (ptOf w)) (wGrouped (w.u * w.v) (ptOf w)) (wPrelude (w.u * w.v) (ptOf w))
            (Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := w.st1.qSplit.N)
              (wFeed (w.u * w.v) (ptOf w)) (CofinalMainSignedContextCm.fare w.st1.qSplit w.st1.aKey.key w.lo w.hi)
              (CappedPrivateDescendantBatchCm.loadPrice w.rowsT) w.rowsT.length w.overheadT w.top w.W (fuel w.st1.qSplit.N))
            (Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap w.rowsT.length w.M)
            (@fibreWPrepCap rh grh column privateRates margin k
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
            (Wave3GConcreteGoldenFibreCloseBridgeCm.resumeCopyWorkCap w.dT w.rowCount accCount + 1 +
              Wave3GConcreteGoldenDriverWorkCm.driverWorkCap (w.setupOut.groupedPool.aTailGrp.length + 2) w.ledgerT D)) ≤
          publicBudget k (u * v)) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
    let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
      odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
    let phys := adaptivePhysReaders cfg
    ∃ b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
        x hA afterA setupOut hMatch,
      32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
  let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
    odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
  let phys := adaptivePhysReaders cfg
  let wideRawOf := concreteWideRawOf (u * v) column
  let rdr := overrideRawReadersMainBounds column privateRates firstJob0.lower firstJob0.upper phys wideRawOf
  let pt : Stage1Point rh grh column privateRates k (u * v) :=
    ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
      hSc, x, hA, afterA, setupOut⟩
  -- 1. Normalize Stage-1 bridge with literal `pStock = stockAuxPlan`, `aKey = aLit`, literal archives
  obtain ⟨aLit, hALitKey, hALitSame, hReadyLit, hPaidLit, hInFitsLit, hOutFitsLit, hBudgetLit,
    hGeomLit, hBoundLit, hKeyWLit⟩ := hStage2Setting
  let st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt) :=
    normalizeStage1BridgeWithPStock st1_0 headBand restBands hDesc aLit hBoundLit hGeomLit hALitSame
      hSt1Lit.2.2.2.2.1 (hALitKey.trans hSt1Lit.2.2.2.1.symm)
      hSt1Lit.2.2.2.2.2.1 hSt1Lit.2.2.2.2.2.2.1 hSt1Lit.2.2.2.2.2.2.2.1 hSt1Lit.2.2.2.2.2.2.2.2
      hSt1Lit.1 hSt1Lit.2.1 hSt1Lit.2.2.1
  have hQSplitEq : st1.qSplit = splitQuery column privateRates margin (u * v) pos := rfl
  have hPStockEq : st1.pStock = stockAuxPlan column margin (u * v) pos := rfl
  have hSt1FirstJob : st1.firstJob = firstJob0 := rfl
  have hSt1JobsEq : st1.firstJob :: st1.restJobs =
      column.descending.map (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric) := by
    change firstJob0 :: restBands.map _ = _; rw [hDesc]; rfl
  have hContigFull := stockAuxPlan_contiguous_bands room column margin (u * v) pos descEq
    (by change column.descending.map _ = _; rw [hDesc]; rfl)
  have hHiTop : st1.firstJob.upper = wideTop (u * v) := hContigFull.1
  have hLoLeHi : st1.firstJob.lower ≤ st1.firstJob.upper := hContigFull.2.1
  have hContig : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs
      (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
      st1.firstJob.lower st1.restJobs := hContigFull.2.2
  have hJob0Side := hNarSide ⟨0, by rw [hDesc]; exact Nat.zero_lt_succ _⟩
  have hJob0EqIdx : ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
      (column.descending[0]'(by rw [hDesc]; exact Nat.zero_lt_succ _)) = st1.firstJob := by
    simp only [hDesc, List.getElem_cons_zero]; rfl
  rw [hJob0EqIdx] at hJob0Side
  have hLoHiCut : st1.firstJob.lower ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      st1.firstJob.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) :=
    ⟨hLoLeHi.trans hJob0Side.2.2.2.1, hJob0Side.2.2.2.1⟩
  have hSeedsEq : st1.MMainSeed = MMain (u * v) ∧ st1.MWideSeed = MWide (B column) (u * v) ∧
      st1.MGrpSeed = MGrp (u * v) ∧ st1.QN = 0 ∧ st1.rN = 0 ∧ st1.QW = 0 ∧ st1.rW = 0 :=
    by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRowsMainEq : st1.rowsMain = [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q
      setupOut.main.leafMain.r setupOut.main.leafMain.coefficients setupOut.main.leafMain.field] :=
    hSt1Lit.1
  have hRowsWideEq : st1.rowsWide = [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q
      setupOut.wide.leafWide.r setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field] :=
    hSt1Lit.2.1
  have hRowsGrpEq : st1.rowsGrp = ((setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map literalOutcomeTree :=
    hSt1Lit.2.2.1
  have hOutsEq : st1.outsMain = [.row setupOut.main.leafMain] ∧
      st1.outsWide = [.row setupOut.wide.leafWide] ∧
      st1.outsGrp = (setupOut.groupedPool.gs.flatMap
        (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse :=
    by exact ⟨rfl, rfl, rfl⟩
  have hGrpCountLe : setupOut.groupedPool.aTailGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) ∧
      st1.rowsGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) := by
    have hPoolInv : ∀ {A : Type} (slot : Reader A) (P : A → Prop),
        (∀ bits a rest, slot.read bits = some (a, rest) → P a) →
        ∀ (n : ℕ) (bits rest : List Bool) (xs : List A),
          (FreshAuxPaidPoolCm.pool slot n).read bits = some (xs, rest) →
          xs.length = n ∧ ∀ a ∈ xs, P a := by
      intro A slot P hP n; induction n with
      | zero =>
        intro bits rest xs h
        simp only [FreshAuxPaidPoolCm.pool, Reader.read, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact ⟨rfl, by simp⟩
      | succ n ih =>
        intro bits rest xs h
        simp only [FreshAuxPaidPoolCm.pool, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at h
        obtain ⟨a, mid, ha, rs, rest', hRest, hDone⟩ := h
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
        have hIh := ih mid rest' rs hRest
        rw [← hDone.1, List.length_cons, hIh.1]
        exact ⟨rfl, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hP _ _ _ ha
          · exact hIh.2 x htl⟩
    have hGrpItem : ∀ bits g rest,
        (GroupedAuxFairCm.group (u * v) (MGrp (u * v)) (nGrp (u * v)) (auxCount column (u * v))).read bits =
          some (g, rest) →
        ∀ a xs, g = some (a, xs) → xs.length = auxCount column (u * v) := by
      intro bits g rest hg a xs hEq
      unfold GroupedAuxFairCm.group at hg
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hg
      obtain ⟨out, mid, _, hRest⟩ := hg
      cases out with
      | failed =>
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRest
        rw [← hRest.1] at hEq; cases hEq
      | factor _ _ =>
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRest
        rw [← hRest.1] at hEq; cases hEq
      | row addr =>
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest
        obtain ⟨xs', rem', hXs, hDone⟩ := hRest
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
        rw [← hDone.1] at hEq
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hEq.symm)
        exact (hPoolInv _ (fun _ => True) (fun _ _ _ _ => trivial) _ _ _ _ hXs).1
    obtain ⟨hLenGs, hGsEach⟩ := hPoolInv _ _ hGrpItem _ _ _ _ setupOut.groupedPool.hGroupedPool
    have hGrpFlatLen : (setupOut.groupedPool.gs.flatMap
        (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).length ≤
        auxGroups (u * v) * auxCount column (u * v) := by
      have go : ∀ gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)),
          (∀ g ∈ gs, ∀ a xs, g = some (a, xs) → xs.length = auxCount column (u * v)) →
          (gs.flatMap (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).length ≤
            gs.length * auxCount column (u * v) := by
        intro gs; induction gs with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hAll
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hHd : (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)) hd).length ≤
              auxCount column (u * v) := by
            cases hd with
            | none => simp [Wave3GConcreteOpeningWiringCm.groupOutcomes]
            | some pair =>
              rcases pair with ⟨⟨Q, r⟩, xs⟩
              simp only [Wave3GConcreteOpeningWiringCm.groupOutcomes, List.length_map]
              exact (hAll _ List.mem_cons_self (Q, r) xs rfl).le
          have hTl := ih (fun g hg => hAll g (List.mem_cons_of_mem _ hg))
          omega
      exact (go setupOut.groupedPool.gs hGsEach).trans (by rw [hLenGs])
    have hRowsLen : st1.rowsGrp.length ≤ auxGroups (u * v) * auxCount column (u * v) := by
      rw [hRowsGrpEq, List.length_map, List.length_reverse]; exact hGrpFlatLen
    exact ⟨setupOut.groupedPool.hmGrpBound, hRowsLen⟩
  have hGrpAddr : ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
      a.Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)) ∧ a.r ∈ FifthIncoming.offsets (MGrp (u * v)) := by
    intro a ha
    have hSlot : ∃ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
        SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i = a := by
      rcases List.mem_cons.mp ha with rfl | htl
      · exact ⟨none, rfl⟩
      · obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem htl
        exact ⟨some ⟨idx, hIdx⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hSlot
    exact ⟨setupOut.groupedProbe.hQGrp i, setupOut.groupedProbe.hrGrp i⟩
  have hGrpCoeff : ∀ a ∈ setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp,
      ∀ j, (a.field j).natAbs ≤ u * v := by
    intro a ha j
    rcases List.mem_cons.mp ha with rfl | htl
    · have hF : SharedProbeTablesCm.forms (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl none =
          (setupOut.groupedProbe.PGrp none).form := setupOut.groupedProbe.hPGrpForm none
      change (SharedProbeTablesCm.forms (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl none j).natAbs ≤ u * v
      rw [hF]; exact setupOut.groupedProbe.hPGrpCoeff none j
    · obtain ⟨idx, hIdx, rfl⟩ := List.getElem_of_mem htl
      have hF : SharedProbeTablesCm.forms (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl (some ⟨idx, hIdx⟩) =
          (setupOut.groupedProbe.PGrp (some ⟨idx, hIdx⟩)).form := setupOut.groupedProbe.hPGrpForm (some ⟨idx, hIdx⟩)
      change (SharedProbeTablesCm.forms (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl (some ⟨idx, hIdx⟩) j).natAbs ≤ u * v
      rw [hF]; exact setupOut.groupedProbe.hPGrpCoeff (some ⟨idx, hIdx⟩) j
  have hMainCoeff : ∀ j, (setupOut.main.leafMain.field j).natAbs ≤ u * v := fun j => by
    rw [← setupOut.main.hPMainForm none]; exact setupOut.main.hPMainCoeff none j
  have hWideCoeff : ∀ j, (setupOut.wide.leafWide.field j).natAbs ≤ u * v := fun j => by
    rw [← setupOut.wide.hPWideForm none]; exact setupOut.wide.hPWideCoeff none j
  have hProposalTape := hProposalTape_of_opened rh grh odd hSc hElem.2.2.1 hElem.2.2.2.1
    hElem.2.2.2.2.1 hElem.2.2.2.2.2.1 hElem.2.2.2.2.2.2.1 hElem.2.2.2.2.2.2.2.1
    setupOut hMatch hRowsMainEq hRowsWideEq hRowsGrpEq
  have hMainPB0 := proposal_probe_bounds (setupOut.main.PMain none) hElem.2.1
    hElem.2.2.2.2.2.2.2.2.1 (setupOut.main.hPMainCoeff none)
  have hWidePB0 := proposal_probe_bounds (setupOut.wide.PWide none) hElem.2.1
    hElem.2.2.2.2.2.2.2.2.2.1 (setupOut.wide.hPWideCoeff none)
  have hGrpPB : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i) ≤ (u * v).size ^ 8 ∧
      ∀ q : Fin (NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i)),
        (setupOut.groupedProbe.bookGrp i q).val.p.size ≤ (20 * (u * v).size ^ 6) ^ 8 + 1 := fun i =>
    let h := proposal_probe_bounds (setupOut.groupedProbe.PGrp i) hElem.2.1
      hElem.2.2.2.2.2.2.2.2.2.2.1 (setupOut.groupedProbe.hPGrpCoeff i)
    ⟨h.1, fun q => h.2.2 (setupOut.groupedProbe.bookGrp i q)⟩
  obtain ⟨hGeoSt1, hFloorCut, hTopV, hLaterV, hFloorV, hSameMain⟩ := hStage2Geom st1
  have hMainQRLe : st1.aKey.s.Q ≤ MMain (u * v) ∧ st1.aKey.s.r ≤ MMain (u * v) := by
    have hQ : st1.aKey.s.Q = setupOut.main.leafMain.Q := st1.aKey_Q_eq
    have hR : st1.aKey.s.r = setupOut.main.leafMain.r := st1.aKey_r_eq
    rw [hQ, hR]
    have hQM : setupOut.main.leafMain.Q ∈ FifthIncoming.fieldPrimes (MMain (u * v)) :=
      setupOut.main.hleafMainQ ▸ setupOut.main.hQMain
    have hRM : setupOut.main.leafMain.r ∈ FifthIncoming.offsets (MMain (u * v)) :=
      setupOut.main.hleafMainR ▸ setupOut.main.hrMain
    exact ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hQM).1).2,
      (Finset.mem_Ioc.mp hRM).2.trans (Nat.div_le_of_le_mul (by omega))⟩
  have hRLeN : st1.aKey.s.r ≤ u * v := hMainQRLe.2.trans hElem.2.2.1
  -- 2. Stage-2 deterministic execution (`stage12_clearD_to_stage34_exec`) + `not_goldenCascadeBad_unpack`
  let cap := PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)
  let minRows := Wave3GPrivateTenRows32.target (u * v)
    (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))
  have hCapEqCeil : cap = CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) :=
    PrivateOversamplePortsCm.ceiling_eq (privateQuery privateRates (u * v) pos)
  have hMinEq32 : minRows = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) := rfl
  have hMinLe64 : 2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) := by
    rw [hMinEq32]; omega
  -- `hA.rows.length ≤ cap` from `hadmit` + `hScrRead`
  have hHArowsLenLe : hA.rows.length ≤ cap := by
    obtain ⟨res', afterA', hscr', hhit⟩ := hadmit
    have hsame : (CofinalIdealPrivatePrefixCm.Result.complete hA, afterA) = (res', afterA') :=
      Option.some.inj (hScrRead.symm.trans hscr')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
    have hupper : CofinalPrivateFullQuotaOversampleCm.predicted
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) ≤ cap := by
      rw [hCapEqCeil, CofinalPrivateFullQuotaOversampleCm.charged_count]; exact hhit.2
    have hcompLen := CofinalPrivateFullQuotaOversampleCm.completed_count rh
      (Link1AcceptedClosure.production_character_grh grh) pos
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty hA hScrRead
    simp only [empty, List.length_nil, Nat.zero_add] at hcompLen
    exact hcompLen.trans hupper
  have hHATakeEq : hA.rows.take cap = hA.rows := List.take_of_length_le hHArowsLenLe
  -- Reconstruct bounded `rowsA0` with `rowsA0.map augmented = hA.rows` and `width row.archive ≤ stage2ArchWCap`
  have h4UV : 4 ≤ u * v := by
    have hu : 2 < u := Fact.out
    have hv : 2 < v := Fact.out
    exact Nat.mul_le_mul hu.le hv.le
  obtain ⟨rowsBnd, hRowsBndMap, hRowsBndProp⟩ := stage2_rows_of_history_bounded rh
    (Link1AcceptedClosure.production_character_grh grh) h4UV
    (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) (List.ofFn x.2.2) afterA hA hScrRead
  let rowsA0 : List (Row (u * v)) := job.rows
  let rowsA : List (Row st1.qSplit.N) := rowsA0
  have hRowsTake0 : rowsA0.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap := by
    rw [hHATakeEq]; exact hJobAll.2.2.2.2.1
  have hRowsLenLe : rowsA.length ≤ cap := by
    have hL := congrArg List.length hJobAll.2.2.2.2.1
    simp only [List.length_map] at hL
    exact hL.le.trans hHArowsLenLe
  have hRowsLenCeil : rowsA.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) :=
    hRowsLenLe.trans_eq hCapEqCeil
  have hRowsA0Prop : ∀ row ∈ rowsA0, row.original.endpoint.a ≤ u * v ∧ width row.archive ≤ stage2ArchWCap (u * v) := by
    intro row hrow
    have hMem : FullPrivateParityCm.augmented row.retained ∈
        rowsBnd.map (fun r => FullPrivateParityCm.augmented r.retained) := by
      rw [hRowsBndMap, ← hJobAll.2.2.2.2.1]
      exact List.mem_map_of_mem hrow
    obtain ⟨row', hrow', hEq⟩ := List.mem_map.mp hMem
    have hFacEq : row'.retained.factors = row.retained.factors := by
      simpa only [FullPrivateParityCm.augmented] using congrArg TenScreenPrivateParityCm.Row.factors hEq
    have hOrigEq : row'.retained.original = row.retained.original :=
      (T.pair.inj (congrArg TenScreenPrivateParityCm.Row.original hEq)).1
    have hRetEq : row'.retained = row.retained := by
      cases hr1 : row'.retained
      cases hr2 : row.retained
      simp only [hr1, hr2] at hFacEq hOrigEq
      congr 1
    have hAEq : row.original.endpoint.a = row'.original.endpoint.a := by
      rw [← row.norm, ← row'.norm]
      exact congrArg SmallPart.value hFacEq.symm
    have hArchEq : row.archive = row'.archive := congrArg PrivateCompletionMaskCm.record hRetEq.symm
    have hp := hRowsBndProp row' hrow'
    exact ⟨hAEq ▸ hp.1, hArchEq ▸ hp.2⟩
  have hCapsFit := setup_caps_fit_of_sixteen hSc h16
  -- Show `job.reader.depth ≤ setupOut.wide.afterWideProbe.length`
  have hAfterWideProbeLen : s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) ≤
      setupOut.wide.afterWideProbe.length := by
    obtain ⟨cUsed, hSp, hUsedLe, _⟩ :=
      Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ setupOut.hpfxAfterSetup
    have hTot : (List.ofFn x.2.2).length = s.toAdmitted.before + s.toAdmitted.fresh := List.length_ofFn
    rw [hSp, List.length_append] at hTot
    have hScrB : (pfxScreens rh grh (x.1, x.2.1)).depth ≤ s.toAdmitted.before :=
      (CofinalProductionWordDepthCm.prefixes rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))).1.trans_eq s.before_eq.symm
    have hMainP := rMainPool_depth_le (u * v) (B column)
      hSc.hpos hSc.h64 (by have := hSc.hdeg2Main; omega) hSc.hradMain
    have hTailS := Wave3GConcreteGoldenPhysReadersCm.tailAfterSetup_depth_le hSc
    have hPfxD : (pfxAfterSetup rh grh column (x.1, x.2.1)).depth ≤
        s.toAdmitted.before + setupCoinsCap (auxCount column (u * v)) (u * v) := by
      unfold pfxAfterSetup pfxOfTail
      refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh (x.1, x.2.1)) _
        (20 * (u * v).size ^ 37 + tailAfterSetupCap column (u * v)) (fun res => by
          refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column)) _
            (tailAfterSetupCap column (u * v)) (fun outM => by
              rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
              exact hTailS (res, outM))).trans ?_
          omega)).trans ?_
      have hEqCap := Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add column (u * v)
      omega
    omega
  obtain ⟨receipts, tailMain, hJobRead⟩ :=
    reader_read_exists_of_depth job.reader
      setupOut.wide.afterWideProbe (hJobAll.2.2.1.trans hAfterWideProbeLen)
  have hJobLoHiStart : job.lo = firstJob0.lower ∧ job.hi = firstJob0.upper ∧ job.start = 0 := by
    have hEq := hJobAll.1
    unfold concreteMainJobOf at hEq
    dsimp only at hEq
    split_ifs at hEq with h1 h2
    cases hRec : CofinalMainTotalSampleSettingCm.recover (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil _ _ _ with
    | none => rw [hRec] at hEq; cases hEq
    | some aSet => rw [hRec] at hEq; cases Option.some.inj hEq; exact ⟨rfl, rfl, rfl⟩
  have hJobLoEq : job.lo = firstJob0.lower := hJobLoHiStart.1
  have hJobHiEq : job.hi = firstJob0.upper := hJobLoHiStart.2.1
  have hJobStartEq : job.start = 0 := hJobLoHiStart.2.2
  have hObsA : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey st1.firstJob.lower st1.firstJob.upper
      0 rowsA).read setupOut.wide.afterWideProbe = some (receipts, tailMain) := by
    have hCongr := Wave3GConcreteGoldenStage34InstCloseCm.readRows_congr_of_field_eq
      st1.cPlan (a₁ := st1.aKey) (a₂ := job.setting)
      (by rw [hJobAll.2.2.2.2.2.2]; exact hALitSame)
      st1.firstJob.lower st1.firstJob.upper 0 rowsA0
    change (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey st1.firstJob.lower st1.firstJob.upper
      0 rowsA0).read setupOut.wide.afterWideProbe = _
    rw [hCongr]
    change (MainJoinedSignedDriverCm.readRows job.plan job.setting job.lo job.hi job.start job.rows).read
      setupOut.wide.afterWideProbe = _ at hJobRead
    rw [hJobAll.2.2.2.2.2.1, hJobLoEq, hJobHiEq, hJobStartEq] at hJobRead
    exact hJobRead
  -- Stage 2 constants & `Served` for `hLocalFitsOf` and `hEarlyBillFits`
  let sLvl := MainCofinalLevelMountCm.query (splitQuery column privateRates margin (u * v) pos)
    column.base.numerator column.base.denominator column.base.positive column.baseBound
  let S := Wave3GConcreteGoldenStage2ReadyCm.stage2S sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
  let U := Wave3GConcreteGoldenStage2ReadyCm.stage2U sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
  let W := stage2ConcreteW column privateRates margin k (u * v) pos
  let cost := Wave3GConcreteGoldenStage2ReadyCm.stage2Cost sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
  let top := Wave3GConcreteGoldenStage2ReadyCm.stage2Top sLvl (stage2FieldM column (u * v)) (stage2KeyW column k (u * v))
  let archW := stage2ArchWCap (u * v)
  let M := stage2FrameCap st1.qSplit.N W archW rowsA.length st1.firstJob.lower st1.firstJob.upper
  have hMLeCap : M ≤ stage2MCap column privateRates margin k (u * v) := by
    dsimp only [M, stage2MCap]
    rw [dite_eq_left pos]
    exact stage2FrameCap_mono_bounds hRowsLenCeil hLoHiCut.1 hLoHiCut.2
  have hServeSt1 : BitTape.Private.Entry.Served MainResidentFloorWorkCm.engine
      st1.aKey.key st1.qSplit.N W (MainHybridReaderCm.source st1.cPlan st1.aKey) := by
    have hserv := CofinalMainCallbackOutputRateCm.served hReadyLit hPaidLit hInFitsLit hOutFitsLit hBudgetLit
    intro p prime small coins tail o hit
    obtain ⟨u', hcut, hwo, hrun⟩ := hserv p prime small hit
    exact ⟨u', hcut, hwo.trans hOutFitsLit, hrun⟩
  have hLocalFitsOf : ∀ (rowsT : List (Row st1.qSplit.N)) (completedT : List (ReachedRow st1.qSplit.N)),
      rowsT.length = rowsA.length →
      (∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N ∧ width row.archive ≤ archW) →
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt st1.firstJob.lower st1.firstJob.upper) = receipts →
      ∀ data ∈ completedT, ∀ {answer coins tail},
        BitDirectPrivateSlots.primes (MainHybridReaderCm.source st1.cPlan st1.aKey) data.row.factors coins =
          some (answer, tail) →
        MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates st1.aKey.key
          st1.firstJob.lower st1.firstJob.upper data.index st1.aKey.s.Q st1.aKey.s.r 20 W 0 data.row answer + 2 ≤
        Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
          MainSettledSettingCm.coordinates st1.qSplit.N W (width st1.aKey.key)
          archW st1.firstJob.lower st1.firstJob.upper rowsT.length st1.aKey.s.Q st1.aKey.s.r 20 := by
    intro rowsT completedT _ hBndT hRowsT hIdxT _ data hData answer coins tail hHit
    have hRowIn : data.row ∈ rowsT := by rw [← hRowsT]; exact List.mem_map_of_mem hData
    have hIdxLt : data.index ≤ rowsT.length := by
      have hMem : data.index ∈ List.range' 0 rowsT.length := by
        rw [← hIdxT]; exact List.mem_map_of_mem hData
      have := List.mem_range'.mp hMem
      omega
    exact Wave3GConcreteGoldenStage2ReadyCm.lap_localFits_of_served hServeSt1 data.row data.index
      (hBndT data.row hRowIn).1 hIdxLt (hBndT data.row hRowIn).2 hHit
  -- Execute Stage 2 directly (`stage2_mainRest_exec_clearD` -> `stage2_receipt_mount_exec`
  -- -> `stage2_no_early_main_factor` -> `fibre_stage2_mPrep_exec_bounded`)
  obtain ⟨hFirstA, hGroupedA, hPreludeA, hLiveA, hKeyA, hPlanA, hBandsA, hCapLedgerA, hMinA, hCompNonDA⟩ :=
    st1.hExecH hA
  have hSavedRowsA : st1.outPreludeOf hA
      (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rowsA.map fun row => FullPrivateParityCm.augmented row.retained)).reverse := by
    change _ = (PrivateArchiveCapCm.stream (rowsA0.map fun r => FullPrivateParityCm.augmented r.retained)).reverse
    rw [hRowsTake0]; exact hCapLedgerA
  let lo := st1.firstJob.lower
  let hi := st1.firstJob.upper
  obtain ⟨completedA, cMainRef, numberedA, hRowsA, hIdxA, hRecsA, hPrintedA, hNumOrdA, _hCertA,
    hPaidRowA, hSplitMain, hMainExecA, hContA⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD st1.mounted hReadyLit hPaidLit hInFitsLit hOutFitsLit
      (source privateRates k pos) (st1.outPreludeOf hA) hLiveA lo hi [] hKeyA hPlanA
      (fun r hr => (hRowsA0Prop r hr).1) hSavedRowsA hObsA
  simp only [List.append_nil] at hMainExecA hContA
  have hNumIdxA : numberedA.map Prod.fst = List.range' 0 rowsA.length := hNumOrdA.trans hIdxA
  have hCompLenEq : completedA.length = rowsA.length := by
    have := congrArg List.length hRowsA; simpa only [List.length_map] using this
  have hNumLenEq : numberedA.length = completedA.length := by
    have h1 := congrArg List.length hRecsA; have h2 := congrArg List.length hPrintedA
    simp only [List.length_map] at h1 h2; omega
  have hServW : BitTape.Private.Entry.Served MainResidentFloorWorkCm.engine
      st1.aKey.key st1.qSplit.N W (MainHybridReaderCm.source st1.cPlan st1.aKey) := hServeSt1
  have hCompIdx : ∀ r ∈ completedA, r.index ≤ rowsA.length := by
    intro r hr
    have hmem : r.index ∈ List.range' 0 rowsA.length := hIdxA ▸ List.mem_map_of_mem hr
    rcases List.mem_range'.mp hmem with ⟨i, hi', heq⟩; omega
  have hCompArch : ∀ r ∈ completedA, width r.row.archive ≤ archW := fun r hr =>
    (hRowsA0Prop r.row (hRowsA ▸ List.mem_map_of_mem hr)).2
  have hCompAns : ∀ r ∈ completedA, width (BitTape.Private.FactorScan.tree r.answer) ≤
      BitTape.Private.FactorScan.bound st1.qSplit.N W := by
    intro r hr
    obtain ⟨ans, coins, tail, hhit, hfitr, hansEq, _⟩ := hPaidRowA r hr
    rw [hansEq]; exact CofinalReachedMainSurveyWidthCm.returned hServW r.row hfitr hhit
  have hRecFitsA := Wave3GConcreteGoldenStage2ReadyCm.stage2_recFits_of_served
    (W := W) (archW := archW) (endOrdinal := rowsA.length) (lo := lo) (hi := hi)
    completedA hCompIdx hCompArch hCompAns
  have hNumIdxLe : ∀ t ∈ numberedA, t.1 ≤ rowsA.length := by
    intro t ht
    have hmem : t.1 ∈ List.range' 0 rowsA.length := hNumIdxA ▸ List.mem_map_of_mem ht
    rcases List.mem_range'.mp hmem with ⟨i, hi', heq⟩; omega
  have hNumAns : ∀ t ∈ numberedA, width (BitTape.Private.FactorScan.tree t.2) ≤
      BitTape.Private.FactorScan.bound st1.qSplit.N W := by
    intro t ht
    have hmem : frame lo hi t ∈ completedA.map (ReachedRow.receipt lo hi) := by
      rw [hRecsA, hPrintedA]; exact List.mem_map_of_mem ht
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    have hEqOut : BitTape.Private.FactorScan.tree t.2 = BitTape.Private.FactorScan.tree r.answer :=
      congrArg (fun x : T => x.left.right) hreq.symm
    rw [hEqOut]; exact hCompAns r hr
  obtain ⟨hFitsFactorA, hFrameW⟩ := Wave3GConcreteGoldenStage2ReadyCm.stage2_pickFits_and_frameWidth_of_served
    (W := W) (archW := archW) (endOrdinal := rowsA.length) (lo := lo) (hi := hi)
    numberedA hNumIdxLe hNumAns
  let outPreludeA' := CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hA)
  let outMainA := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeA' st1.qSplit.N lo hi rowsA.length st1.aKey.key
      (batch (ReachedRow.output 0 lo hi) completedA).reverse)
    (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mSA := ExpandedRadixRecoveryCm.overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMainA
  let mRecA := ExpandedRadixRecoveryCm.overlay receipt mSA
    (CofinalMainReceiptMountCm.installed (fun p => mSA (.inr p))
      (batch (ReachedRow.receipt lo hi) completedA).reverse)
  obtain ⟨hEmptyH, hEmptyW, _hMinS, hCompS⟩ := Wave3GConcreteGoldenStage2ReadyCm.compactIn_of_outPrelude_clearD
    (source privateRates k pos) (st1.outPreludeOf hA) st1.qSplit.N lo hi rowsA.length st1.aKey.key
    (batch (ReachedRow.output 0 lo hi) completedA).reverse minRows u v
    (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
    (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] hMinA hCompNonDA
  have hSavedSA : mSA (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completedA).reverse :=
    ExpandedRadixRecoveryCm.overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMainA
      (i := CofinalMainSignedContextCm.signedPort)
      (congrArg some (mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)))
  obtain ⟨hRecExecA, hHistRecA, _hSignedRecA, hCompRecA⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mSA lo hi M completedA
      hSavedSA hEmptyH hEmptyW hRecFitsA
  have hHistRecNum : mRecA CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedA).reverse := by
    dsimp only [mRecA]; rw [hHistRecA]; congr 1
    have hmap : completedA.map (ReachedRow.receipt lo hi) =
        numberedA.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecsA.trans hPrintedA
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  have hCompProjRec : CofinalWideFirstMainFactorMountCm.compactProjection mRecA =
      Compact.setup (Compact.bin (u * v))
        (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] [] [] := by
    have heq : CofinalWideFirstMainFactorMountCm.compactProjection mRecA =
        CofinalWideFirstMainFactorMountCm.compactProjection mSA := by funext p; exact hCompRecA p
    rw [heq]; exact hCompS
  have hCutMain : afterA = (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef) ++ tailMain := by
    simp only [st1.hAfterSplit, hSplitMain, List.append_assoc]
  -- Bound `(completedA.map ReachedRow.work).sum` via `MainPaidSignedLedgerCm.work_bound`
  let ov := Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
    st1.qSplit.N W (width st1.aKey.key) archW lo hi rowsA.length st1.aKey.s.Q st1.aKey.s.r 20
  have hWorkSumA : (completedA.map ReachedRow.work).sum ≤
      completedA.length * (ov + (u * v).size * (top + MainResidentFloorWorkCm.fixed W (fuel st1.qSplit.N))) := by
    apply MainPaidSignedLedgerCm.work_bound 0 MainSettledSettingCm.coordinates st1.aKey.key lo hi
      st1.aKey.s.Q st1.aKey.s.r 20 W (top + MainResidentFloorWorkCm.fixed W (fuel st1.qSplit.N)) ov
      (MainHybridReaderCm.source st1.cPlan st1.aKey) completedA hPaidRowA
    intro data hmem answer coins tail hhit
    exact hLocalFitsOf rowsA completedA rfl hRowsA0Prop hRowsA hIdxA hRecsA data hmem hhit
  -- Rule out early main factor via `stage2_no_early_main_factor` + `hStage2Early`
  have hLoadLe : CappedPrivateDescendantBatchCm.loadPrice rowsA ≤
      rowsA.length * (4 * archW + 4 * (u * v).size + 40) + 100 :=
    loadPrice_le_linear rowsA archW (fun r hr => (hRowsA0Prop r hr).2)
  have hNoFactorA : MainFactorPickCm.first numberedA = Option.none := by
    refine Wave3GConcreteGoldenStages23Cm.stage2_no_early_main_factor odd pos s x hfault hA
      afterA tailMain hScrRead hCutMain hFirstA hGroupedA hPreludeA hMainExecA hContA hRecExecA
      (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
      (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) []
      lo hi M numberedA hFitsFactorA hHistRecNum hCompProjRec (fun d => ?_)
    let w2 : Stage2EarlyExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed (u * v) := {
      pt := pt, huv := rfl, lo := lo, hi := hi, key := st1.aKey.key, rowsLen := rowsA.length,
      Q := st1.aKey.s.Q, r := st1.aKey.s.r, loadCost := CappedPrivateDescendantBatchCm.loadPrice rowsA,
      hLoCut := hLoHiCut.1, hHiCut := hLoHiCut.2, hKeyWLe := hKeyWLit, hRowsLenLe := hRowsLenCeil,
      hQLe := hMainQRLe.1.trans hElem.2.2.1, hRLe := hRLeN, hLoadLe := hLoadLe
    }
    exact hStage2Early w2 hScrRead completedA numberedA d
      (hCompLenEq.le.trans hRowsLenCeil) hNumLenEq hWorkSumA hRecFitsA hFitsFactorA
  -- Execute Stage-2 trim & prep via `fibre_stage2_mPrep_exec_bounded`
  have hMPrepResA := fibre_stage2_mPrep_exec_bounded st1 hQSplitEq lo hi M minRows W archW
    rfl rfl rfl rowsA rowsA completedA numberedA receipts hRowsA hRecsA hPrintedA hNumIdxA
    rfl rfl hFrameW (fun r hr => (hRowsA0Prop r hr).2) hNumAns hA
  obtain ⟨_, _, _, wPrepA, hWPrepALe, hTrimPrepA, hPostA⟩ := hMPrepResA.2 completedA numberedA hRowsA hRecsA hPrintedA
  let completed0A := canonicalCompleted0 rowsA numberedA
  let outMain0A := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeA' st1.qSplit.N lo hi rowsA.length st1.aKey.key
      (batch (ReachedRow.output 0 lo hi) completed0A).reverse)
    (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mS0A := ExpandedRadixRecoveryCm.overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain0A
  let mRec0A := ExpandedRadixRecoveryCm.overlay receipt mS0A
    (CofinalMainReceiptMountCm.installed (fun p => mS0A (.inr p))
      (batch (ReachedRow.receipt lo hi) completed0A).reverse)
  let mPrepA := mPrepExplicit mRec0A (st1.outPreludeOf hA) st1.qSplit lo hi minRows rowsA.length
    st1.firstJob st1.restJobs numberedA completed0A
  -- Unpack `¬ goldenCascadeBad`
  have hCasc := not_goldenCascadeBad_unpack rh grh odd pos column privateRates margin k marginBase s
    (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood lo hi) x hA afterA
    hadmit hScrRead hNotCasc setupOut job hJobAll.1 hJobAll.2.1 hJobAll.2.2.1 hJobAll.2.2.2.1
    hJobAll.2.2.2.2.1 receipts tailMain hJobRead numberedA completedA
    (hNumLenEq.trans hCompLenEq) hNumLenEq.symm
    (by rw [hJobLoEq, hJobHiEq]; exact hPrintedA) hNoFactorA minRows hMinLe64
  let mainRecs0 := (((numberedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take
    (2 * minRows)).map Prod.fst
  have hMainRecsLenEq : mainRecs0.length = 2 * minRows := by
    dsimp only [mainRecs0]; rw [List.length_map]
    have hL := hCasc.2.2.2.2
    have hEqZip : (((numberedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows)).length =
        (((completedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows)).length := by
      have go : ∀ {α β : Type} (xs : List α) (ys : List β) (fs : List Bool),
          xs.length = ys.length → ((xs.zip fs).filter Prod.snd).length = ((ys.zip fs).filter Prod.snd).length := by
        intro α β xs; induction xs with
        | nil => intro ys fs h; cases ys <;> simp at h ⊢
        | cons a xs' ih =>
          intro ys fs h; cases ys with
          | nil => simp at h
          | cons b ys' =>
            cases fs with
            | nil => simp
            | cons f fs' =>
              simp only [List.zip_cons_cons, List.filter_cons]
              cases f <;> simp [ih ys' fs' (by simp at h; omega)]
      simp only [List.length_take, go numberedA completedA _ hNumLenEq]
    rw [hEqZip]
    exact hL
  have hMainRecsLen64 : mainRecs0.length ≤ 64 * wideColumns privateRates (u * v) := by
    rw [hMainRecsLenEq]; exact hMinLe64
  have hMainRecsFlagsTrue : ∀ r ∈ mainRecs0, MainOutcomeBitsCm.successful r.2 = true := by
    intro r hr
    obtain ⟨⟨r', b⟩, hMem, rfl⟩ := List.mem_map.mp hr
    have hFil := List.mem_of_mem_take hMem
    obtain ⟨hZip, hBTrue⟩ := List.mem_filter.mp hFil
    dsimp only at hBTrue; subst hBTrue
    have go : ∀ (xs : List (Record (u * v))) (p : Record (u * v) × Bool),
        p ∈ xs.zip (xs.map fun r => MainOutcomeBitsCm.successful r.2) →
        MainOutcomeBitsCm.successful p.1.2 = p.2 := by
      intro xs; induction xs with
      | nil => intro p hp; cases hp
      | cons a tl ih =>
        intro p hp; simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | htl
        · rfl
        · exact ih p htl
    exact go numberedA (r', true) hZip
  have hMainRecsCount48 : 48 * wideColumns privateRates (u * v) ≤ (MainOutcomeBitsCm.flags mainRecs0).count true := by
    have hAllT : (MainOutcomeBitsCm.flags mainRecs0).count true = mainRecs0.length := by
      have go : ∀ rs : List (Record (u * v)), (∀ r ∈ rs, MainOutcomeBitsCm.successful r.2 = true) →
          (MainOutcomeBitsCm.flags rs).count true = rs.length := by
        intro rs; induction rs with
        | nil => intro _; rfl
        | cons r tl ih =>
          intro h; change (MainOutcomeBitsCm.successful r.2 :: MainOutcomeBitsCm.flags tl).count true = tl.length + 1
          rw [h r List.mem_cons_self, List.count_cons_self, ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
      exact go mainRecs0 hMainRecsFlagsTrue
    rw [hAllT, hMainRecsLenEq, hMinEq32]; change 48 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ _; omega
  have hMainRecsSub : ∀ r ∈ mainRecs0, r ∈ numberedA := fun r hr => by
    obtain ⟨⟨r', b⟩, hMem, rfl⟩ := List.mem_map.mp hr
    exact (List.of_mem_zip (List.mem_filter.mp (List.mem_of_mem_take hMem)).1).1
  have hMainRecsPrimes : WideReachedStockLiveCm.RationalPrimes mainRecs0 := by
    intro idx data hMem
    have hMemNum := hMainRecsSub (idx, .row data) hMem
    have hFrameIn : frame lo hi ((idx, .row data) : Record st1.qSplit.N) ∈ completedA.map (ReachedRow.receipt lo hi) := by
      rw [hRecsA, hPrintedA]; exact List.mem_map_of_mem hMemNum
    obtain ⟨rr, hrr, hReq⟩ := List.mem_map.mp hFrameIn
    have hAnsEq : MainInternalChildLoop.Outcome.row data = rr.answer :=
      ReachedNarrowCRTMainReceiptObservationCm.outcome_inj (congrArg (fun t : T => t.left.right) hReq.symm)
    have hP := paidRow_stock_and_parity st1.geom hFloorCut (hPaidRowA rr hrr)
    have hP2 := (hP.2 data hAnsEq.symm).2
    intro rec hRec a ha pe hpe
    exact (hP2 rec hRec).2 a ha pe hpe
  have hMainRecsLargest : Survey.largest (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) ≤
      ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊ := by
    refine (Survey.largest_le.mpr fun ks hks => ?_).trans hFactorScanDB
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hks
    have hBound : BitTape.Private.FactorScan.bound st1.qSplit.N W ≤
        stage2FactorScanCap column privateRates margin k (u * v) := by
      unfold stage2FactorScanCap; rw [dite_eq_left pos]; exact le_rfl
    exact (CofinalMainSurveyWidthCm.keys_width r (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v))).trans ((hNumAns r (hMainRecsSub r hr)).trans hBound)
  have hMainRecsKeysCap : ∀ lo' hi', ∀ r ∈ mainRecs0,
      (HistoryDemandSurveyCm.mainKeys lo' hi' r).length ≤ stage2MCap column privateRates margin k (u * v) := by
    intro lo' hi' r hr
    exact (keys_len_le_mainFrame_width lo' hi' lo hi r).trans ((hFrameW r (hMainRecsSub r hr)).trans hMLeCap)
  -- 3. Stage-3 Wide execution & `scan1` early-factor elimination
  have hDegWideLe : nWide (B column) (u * v) + 2 ≤ (u * v).size := by have := hElem.2.2.2.2.2.2.2.2.2.1; omega
  have hWideRawRel : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
      (.row setupOut.wide.leafWide)
      (WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field) := by
    have hT := st1.hTypedWide
    rw [hOutsEq.2.1, hRowsWideEq] at hT
    exact (List.forall₂_cons.mp hT).1
  let wideRaw0 := WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
    setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field
  let xWide := concreteWideInputTight pos hDegWideLe setupOut rowsA.length wideRaw0 hWideRawRel
  have hWideBadGeom := wide_bad_and_geometry_of_opened (margin := margin) pos hElem.2.1 hDegWideLe setupOut rowsA.length
    wideRaw0 hWideRawRel
  let wWR : WideReadyWitness rh grh column privateRates margin k (u * v) := {
    u := u, v := v, hu := inferInstance, hv := inferInstance, huv := rfl, pos := pos, odd := odd,
    hDegWide := hDegWideLe, s := s, x := x, hA := hA, afterA := afterA, setupOut := setupOut,
    rowCount := rowsA.length, wideRaw := wideRaw0, hWideRaw := hWideRawRel,
    hBadSz := hWideBadGeom.2.2.2.1,
    hRawCap := hProposalTape.2.2.2.2.2.2.2.2.2.2.1 wideRaw0 (by rw [hRowsWideEq]; exact List.mem_cons_self),
    hMWideLe := hElem.2.2.2.1
  }
  obtain ⟨hWideReady, hWidePaid⟩ := hWideReadyPaid wWR
  obtain ⟨hWideQueueCapAll, hWideGood⟩ := hWideQueueGood mainRecs0 hMainRecsPrimes hMainRecsLen64
    hMainRecsCount48 hMainRecsLargest (hMainRecsKeysCap (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))
  have hKeepWide : wideKeepConcrete column (u * v) setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide :=
    wideKeepConcrete_of_slotRun setupOut
  have hWideDepthCap : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)).depth ≤
      wideQueueCap column s.toAdmitted.fresh (u * v) :=
    hWideQueueCapAll setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide hKeepWide
  have hWideMntEq := wideMountedTight_reader_eq_concrete (margin := margin) pos hDegWideLe setupOut rowsA.length wideRaw0 hWideRawRel
    (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
  have hWideDepthMnt : (WideReachedQueueBookCm.reader
      (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)).depth ≤
      wideQueueCap column s.toAdmitted.fresh (u * v) := by
    rw [hWideMntEq]; exact hWideDepthCap
  have hTailMainLen : wideQueueCap column s.toAdmitted.fresh (u * v) ≤ tailMain.length := by
    obtain ⟨cMUsed, hSpM, hMUsedLe, _⟩ :=
      Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ hJobRead
    have hLenAW := hAfterWideProbeLen
    have hLenSp : setupOut.wide.afterWideProbe.length = cMUsed.length + tailMain.length := by
      rw [hSpM, List.length_append]
    have hMLe := hMUsedLe.trans hJobDepthCap
    have hSumCaps := hCapsFit.2.2.2
    have hCapEq := Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add column (u * v)
    unfold sparseTailBudget at hSumCaps
    omega
  obtain ⟨wideOuts, midN, hWideReadMnt⟩ := reader_read_exists_of_depth
    (WideReachedQueueBookCm.reader (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0))
    tailMain (hWideDepthMnt.trans hTailMainLen)
  have hWideReadConc : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide)
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)).read
      tailMain = some (wideOuts, midN) := by rw [← hWideMntEq]; exact hWideReadMnt
  let psWide := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
  let wideItems0 :=
    WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowsA.length (u * v)) psWide wideOuts
  have hWideOutsLen : wideOuts.length = psWide.length :=
    wideReachedQueueReader_length _ _ _ _ _ hWideReadMnt
  -- Exact coin split for `wideRun` on `mPrepA`
  let fairWide := Wave3GSparseFiniteLossCm.streamOfBits tailMain
  have hCovTailMain : Draw.Covers fairWide 0 tailMain :=
    Wave3GSparseFiniteLossCm.covers_streamOfBits tailMain
  have hMPrepPortsA := mPrepExplicit_main_and_compact_ports st1 hQSplitEq hSeedsEq hA lo hi minRows
    rowsA.length numberedA completed0A
  let bookWideA := bookOfAfterMain (WideDirectContextBlockCm.mounted (wideRates column margin) xWide) psWide tailMain
  have hBookOutEqA : WideReachedQueueBookCm.outcome (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      psWide bookWideA = wideOuts :=
    (bookOfAfterMain_spec (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      psWide fairWide tailMain midN wideOuts (hWideDepthMnt.trans hTailMainLen) hCovTailMain hWideReadMnt).2
  let KWideA := wideDemandCap lo hi (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
  have hKWideFitsA := wideDemandCap_fits lo hi (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0
  let qWide := qWideBase column privateRates margin (u * v) pos
  let uWide := WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))
  let wideStoreA : Store WideDirectContextWireCm.Wide Cell := fun i => mPrepA (CofinalWidePortsMountCm.fieldAt i)
  let sourceWideA : Store WideMainDemandCm.Base Cell :=
    fun i => mPrepA (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort
      (.inr (.inl (.inl (.inl i)))))))
  let maskWideA : Store WideQualifiedMaskCm.Port Cell :=
    fun i => mPrepA (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr (.inr (.inr i))))))
  let cWide := WideDirectContextBlockCm.mounted (wideRates column margin) xWide
  have hWideGeomTight : RelaxedTerminalParityCm.Geometry cWide :=
    ⟨hWideBadGeom.2.2.2.2.1.1, hWideBadGeom.2.2.2.2.1.2⟩
  let wideDoneEndA : Store NarrowWideDirectRecoveryCm.Direct Cell :=
    WideEnumeratedReachedPrefixCm.bank
      (WideEnumeratedContextWireCm.done (wideRates column margin) wideStoreA xWide
        (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
      (WideReachedMainErasureCm.bank
        (WideReachedMainErasureCm.queueEnd cWide sourceWideA
          (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
          xWide.row.occurrence xWide.row.ordinal mainRecs0
          (WideReachedQueueArchiveCm.items xWide.row.occurrence xWide.row.ordinal psWide
            (WideReachedQueueBookCm.outcome cWide psWide bookWideA)))
        (WideReachedMainErasureCm.exportEnd
          (WideReachedQueueArchiveCm.items xWide.row.occurrence xWide.row.ordinal psWide
            (WideReachedQueueBookCm.outcome cWide psWide bookWideA)))
        maskWideA)
  let mWideA := mWideOfPrep mPrepA wideDoneEndA
  have hMainRecsPickedEq :
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completed0A.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows))).reverse =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) mainRecs0).reverse :=
    batch_receipt_picked_eq_mainFrame lo hi minRows rowsA numberedA receipts
      (by omega) hNumIdxA hPrintedA
  have hSourceMainWideA : sourceWideA CappedPrivateDescendantBatchCm.descendantPort =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) mainRecs0).reverse := by
    have hPort : finishPort (.inr (NarrowWideDirectRecoveryCm.directPort
        (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort)))))) =
        CofinalOversampleMainTrimCm.driverWideAt := by
      unfold finishPort publicOrPrivate
      have hNot : ¬ ∃ k' : Compact.Stack,
          CofinalNarrowWideStageCm.compactAt k' =
            .inr (NarrowWideDirectRecoveryCm.directPort
              (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))))) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNot]; rfl
    change mPrepA (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort
      (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))))))) = _
    rw [hPort]
    dsimp only [mPrepA, mRec0A, mS0A, outMain0A, outPreludeA']
    rw [hPostA.driver_receipts_eq.2.2]
    exact batch_receipt_picked_eq_mainFrame_any lo hi minRows completedA numberedA (hRecsA.trans hPrintedA)
  have hGeomA : wideStoreA WideDirectContextWireCm.geometryAt = tape (WideDirectContextBlockCm.payload xWide uWide) := by
    change mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = _
    dsimp only [mPrepA, mRec0A, mS0A, outMain0A, outPreludeA']
    rw [hMPrepPortsA.2.2.2.2.1, st1.hOutWideGeom, hQSplitEq]
    have hWG := Wave3GConcreteGoldenStage1Cm.hWideGeom_eq rh grh column privateRates margin k (u * v) pt
    dsimp only [Wave3GConcreteGoldenStage1Cm.qFam] at hWG
    unfold WideDirectContextBlockCm.payload
    rw [hWG.1, hWG.2]; rfl
  have hArchWideA : wideStoreA WideDirectContextWireCm.rowsAt = tape (WideReachedResidentRowCm.entry xWide.row) := by
    change mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = _
    dsimp only [mPrepA, mRec0A, mS0A, outMain0A, outPreludeA']
    rw [hMPrepPortsA.2.2.2.2.2.1, hRowsWideEq]
    simp only [FieldArchiveDecodeCm.archive, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, WideReachedResidentRowCm.entry]; rfl
  have hWideStartA : ∀ i,
      (WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.start wideStoreA xWide
          (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
        (WideEnumeratedReachedPrefixCm.vacant
          (WideReachedMainErasureCm.bank
            (WideReachedMainErasureCm.queueStart cWide sourceWideA (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v)) xWide.row.occurrence xWide.row.ordinal)
            (WideReachedMainErasureCm.exportStart []) maskWideA))) i =
      mPrepA (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) := by
    have h0 := mPrepExplicit_hWideStart (N := u * v) column margin (source privateRates k pos) outMain0A
      (batch (ReachedRow.receipt lo hi) completed0A).reverse (st1.outPreludeOf hA)
      st1.qSplit qWide xWide lo hi minRows rowsA.length st1.firstJob st1.restJobs
      numberedA completed0A rfl rfl rfl rfl
      (wideSaved_qWideBase_eq_splitQuery column privateRates margin (u * v) pos)
      hHiTop hMPrepPortsA.2.2.2.2.2.2.2.2.2.1
    exact h0
  obtain ⟨cWideRef, _leftWideA, _hSplitWA, hTailMainSplit, _hCovBookA, _hCovWA, hOutWideEqA, hWideExecA⟩ :=
    wideRun_exact_split_afterMain (wideRates column margin) qWide xWide uWide wideStoreA
      hGeomA hArchWideA hWideReady hWidePaid sourceWideA mainRecs0 maskWideA
      (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) lo hi KWideA
      le_rfl hSourceMainWideA hKWideFitsA.1 hKWideFitsA.2.1 hKWideFitsA.2.2
      fairWide tailMain midN wideOuts (hWideDepthMnt.trans hTailMainLen) hCovTailMain hWideReadMnt
      mPrepA mWideA hWideStartA
      (fun i => mWideOfPrep_end mPrepA wideDoneEndA i)
      (fun p hp => mWideOfPrep_other mPrepA wideDoneEndA p hp)
  -- Wide word properties (`wide_items_word_props`) BEFORE `scan1` so `widePickCap` fits `Scan1ExactWitness.hScan1Cap`!
  have hWideActiveWidths : ∀ R, cWide.field.Active R → R.width ≤ LateUniformProbeFamily.width (u * v) := by
    intro R hAct
    have hMem : R ∈ cWide.field.S.first :: cWide.field.S.tail := by
      cases hAct with
      | head => exact List.mem_cons_self
      | tail _ h => exact List.mem_cons_of_mem _ h
    exact hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hMem
  have hWideRatLeTop : cWide.rational ≤ wideTop (u * v) := hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWideQLeN : cWide.field.Q ≤ u * v := by
    have hQM : setupOut.wide.leafWide.Q ∈ FifthIncoming.fieldPrimes (MWide (B column) (u * v)) :=
      setupOut.wide.hleafWideQ ▸ setupOut.wide.hQWide
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQM).1).2.trans hElem.2.2.2.1
  have hWideRLeN : cWide.field.r ≤ u * v := by
    have hRM : setupOut.wide.leafWide.r ∈ FifthIncoming.offsets (MWide (B column) (u * v)) :=
      setupOut.wide.hleafWideR ▸ setupOut.wide.hrWide
    exact ((Finset.mem_Ioc.mp hRM).2.trans (Nat.div_le_of_le_mul (by omega))).trans hElem.2.2.2.1
  have hWideFormEq : Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide = setupOut.wide.leafWide.field :=
    wideForm_eq_leafWide setupOut
  have hWideFormCoeff : ∀ j, (Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide j).natAbs ≤ u * v := fun j => by
    rw [hWideFormEq]; exact hWideCoeff j
  have hBadSzConc : (Wave3GWideScheduleBaseCm.wideField rh (Link1AcceptedClosure.production_character_grh grh)
      (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide).bad.natAbs.size ≤ (u * v).size ^ 3 + 1 := by
    have hEqBad : (Wave3GWideScheduleBaseCm.wideField rh (Link1AcceptedClosure.production_character_grh grh)
        (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide).bad = cWide.field.bad := by
      change (BitIntegerProbeCursor.numbers (u * v) (nWide (B column) (u * v))
          (Wave3GWideScheduleBaseCm.wideForm (u * v) (nWide (B column) (u * v))
            setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide)
          (LateUniformProbeFamily.width (u * v))).bad =
        (BitIntegerProbeCursor.numbers (u * v) (nWide (B column) (u * v))
          setupOut.wide.leafWide.field (LateUniformProbeFamily.width (u * v))).bad
      rw [hWideFormEq]
    rw [hEqBad]; exact hWideBadGeom.2.2.2.1
  have hWideTopWordCap : ∀ p bits tail w, p.size ≤ (u * v).size → cWide.top p bits = some (.row w, tail) →
      width (BitTape.Private.Log.wordTree w) ≤ wideWordCap (u * v) := by
    intro p bits tail w hPSz hTop
    have hTopConc := wideTop_hit_concrete_of_opened (margin := margin) pos hDegWideLe setupOut rowsA.length
      wideRaw0 hWideRawRel p bits tail w hTop
    exact (hWideWordEv.2 setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide
      hKeepWide.1 hKeepWide.2.1 hWideFormCoeff hBadSzConc p bits tail w hPSz hTopConc).1
  have hMainKeysLeM : ∀ r ∈ mainRecs0,
      (HistoryDemandSurveyCm.mainKeys (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) r).length ≤ M := fun r hr =>
    (keys_len_le_mainFrame_width (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
      lo hi r).trans (hFrameW r (hMainRecsSub r hr))
  have hWideItemsProps := wide_items_word_props (rowCount := rowsA.length) cWide hWideReady hWideGeomTight
    hWideActiveWidths hWideRatLeTop hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pos hWideQLeN hWideRLeN
    hWideTopWordCap mainRecs0 hMainKeysLeM tailMain midN wideOuts hWideReadMnt hCutLeN
  -- Rule out `WideReachedFactorPickCm.first wideItems0 = some d` via `scan1_first_eq_none_of_nativeFault` + `hScan1Early`!
  have hWideExtraA := mPrepExplicit_and_mirrored_extra_ports (source privateRates k pos) outMain0A
    (batch (ReachedRow.receipt lo hi) completed0A).reverse (st1.outPreludeOf hA) st1.qSplit
    lo hi minRows rowsA.length st1.firstJob st1.restJobs numberedA completed0A
  have hReplyPortA : wideDoneEndA (.inr WideReachedMainErasureCm.replyPort) =
      (batch WideReachedQueueArchiveCm.Item.raw wideItems0).reverse := by
    change (batch WideReachedQueueArchiveCm.Item.raw
      (WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowsA.length (u * v)) psWide
        (WideReachedQueueBookCm.outcome cWide psWide bookWideA))).reverse = _
    dsimp only [cWide, psWide, wideItems0]
    rw [hBookOutEqA]
  have hScan1ViewA := build_scan12_views mPrepA wideDoneEndA wideItems0 hPostA.hScanCtxAt
    hWideExtraA.2.2.1 hReplyPortA mWideA (fun _ => rfl) (by
      have hPort : CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort))) =
          finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr WideReachedMainErasureCm.replyPort))) := rfl
      dsimp only [mWideA]
      rw [hPort, ← mWideOfPrep_end mPrepA wideDoneEndA (.inr WideReachedMainErasureCm.replyPort)]
      exact hReplyPortA)
  have hCompactMWideA : ∀ i : Compact.Stack,
      Compact.setup (Compact.bin (u * v))
        (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] [] [] i =
      NarrowWideFactorMountCm.bank (fun i => mWideA (CofinalWinningMixedDriverCm.factorAt (.inl i)))
        (Walk.place [] .nil []) (NarrowWideFactorMountCm.compactAt i) := by
    intro i
    rw [← hScan1ViewA.2.1 i]
    have h1 : mWideOfPrep mPrepA wideDoneEndA (.inl i) = mPrepA (.inl i) :=
      (mWideOfPrep_other mPrepA wideDoneEndA (.inl i) (fun j hj => by
        unfold finishPort publicOrPrivate at hj
        split_ifs at hj with hHit
        obtain ⟨k', hk'⟩ := hHit
        cases j with
        | inl p => cases hk'
        | inr p =>
          unfold CofinalNarrowWideStageCm.compactAt NarrowWideDirectRecoveryCm.directPort
            NarrowWideFactorMountCm.compactAt NarrowWideFactorMountCm.tailAt
            NarrowWideFactorMountCm.wideAt at hk'
          cases hk')).symm
    change Compact.setup _ _ _ [] [] [] i = mWideOfPrep mPrepA wideDoneEndA (.inl i)
    rw [h1]
    dsimp only [mPrepA, mRec0A, mS0A, outMain0A, outPreludeA']
    exact (hMPrepPortsA.2.2.1 i).symm
  have hWideNoFac : WideReachedFactorPickCm.first wideItems0 = none := by
    have hCutWide : afterA = (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ cWideRef)) ++ midN := by
      simp only [hCutMain, hTailMainSplit, List.nil_append, List.append_assoc]
    refine scan1_first_eq_none_of_nativeFault odd pos s x hfault hA afterA
      st1.cFirst st1.cGrouped st1.cPrelude cMainRef [] cWideRef midN hScrRead hCutWide
      hFirstA hGroupedA hPreludeA hMainExecA hContA hRecExecA lo hi M numberedA
      hFitsFactorA hHistRecNum hNoFactorA hTrimPrepA hWideExecA
      (fun i => mWideA (CofinalWinningMixedDriverCm.factorAt (.inl i)))
      (fun i => mWideA (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl i)))))
      (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
      (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) []
      wideItems0 (widePickCap wideItems0) (widePickCap_fits wideItems0)
      hScan1ViewA.1 hCompactMWideA hScan1ViewA.2.2.1 hScan1ViewA.2.2.2.1 (fun d _ => ?_)
    -- Apply `hScan1Early` on `Scan1ExactWitness` + monotonicity of `landingBill`!
    have hMainCapA : Wave3GConcreteStages23ExecCm.mainRestWork (wFeed (u * v) pt)
        (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsA) (completedA.map ReachedRow.work).sum ≤
        Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := u * v)
          (wFeed (u * v) pt)
          (CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (u * v) pos)
            st1.aKey.key lo hi)
          (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
            (4 * archW + 4 * (u * v).size + 40) + 100)
          (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates))
          ov top W (fuel (u * v)) := by
      have hLoad0 : CappedPrivateDescendantBatchCm.loadPrice rowsA ≤
          CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
            (4 * archW + 4 * (u * v).size + 40) + 100 :=
        hLoadLe.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hRowsLenCeil) 100)
      have hWork0 : (completedA.map ReachedRow.work).sum ≤
          CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
            (ov + (u * v).size * (top + MainResidentFloorWorkCm.fixed W (fuel (u * v)))) :=
        hWorkSumA.trans (Nat.mul_le_mul_right _ (hCompLenEq.le.trans hRowsLenCeil))
      unfold Wave3GConcreteStages23ExecCm.mainRestWork Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add (Nat.add_le_add_right hLoad0 1) (Nat.add_le_add_right hWork0 1)) _) _) 2
    have hRecCapA : CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completedA).length
        (batch (ReachedRow.receipt lo hi) completedA).length completedA.length M ≤
        Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap
          (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates))
          (stage2MCap column privateRates margin k (u * v)) := by
      have h1 := receiptWork_le_stage2RecWorkCap completedA lo hi M hRecFitsA
      have h2 := stage2RecWorkCap_mono (hCompLenEq.le.trans hRowsLenCeil) hMLeCap
      exact h1.trans h2
    have hScanMainCapA : MainReachedFactorReturnCm.scanFee lo hi M numberedA ≤
        Wave3GConcreteGoldenFibreMemberCm.stage2ScanFeeCap (stage2MCap column privateRates margin k (u * v))
          (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates)) := by
      have h1 := mainScanFee_le_stage2ScanFeeCap lo hi M numberedA hFrameW
      have h2 := stage2ScanFeeCap_mono hMLeCap ((hNumLenEq.trans hCompLenEq).le.trans hRowsLenCeil)
      exact h1.trans h2
    have hScan1CapA :
        let itemsCap := 64 * LatePrivateCutoffs.units (B privateRates) (u * v) * stage2MCap column privateRates margin k (u * v)
        let ordSz := (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) + 2 * (u * v) + itemsCap).size
        let cutSz := (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
        let rawCap := ((wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
            (20 * wideWordCap (u * v) + 4 * ordSz + 4 * cutSz + 81) + 8 * cutSz + 22) +
          wideWordCap (u * v) + 4 * (u * v).size + 4 * ordSz + 4 * cutSz + 60
        WideReachedFactorReturnCm.inspectFee wideItems0 (widePickCap wideItems0) ≤
          4 * (itemsCap * (rawCap + 1)) + 20 +
            Walk.price WideReachedFactorPickCm.program (rawCap + 4 * (u * v).size + 80) itemsCap := by
      intro itemsCap ordSz cutSz rawCap
      have hItemsLen64 : wideItems0.length ≤ itemsCap :=
        hWideItemsProps.1.trans (Nat.mul_le_mul hMainRecsLen64 hMLeCap)
      have hEachRaw : ∀ it ∈ wideItems0, width it.raw ≤ rawCap := by
        intro it hit
        have hp := hWideItemsProps.2 it hit
        have hOrdLe : it.ordinal ≤ CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) +
            2 * (u * v) + itemsCap := by
          have h1 := hp.2.1
          unfold WideAuxJobInputCm.origin at h1
          exact h1.trans (Nat.add_le_add (Nat.add_le_add_right hRowsLenCeil _) hItemsLen64)
        exact (wideItem_raw_rule_room_le it lo hi ordSz cutSz (wideWordCap (u * v))
          hp.1 (Nat.size_le_size hOrdLe) (Nat.size_le_size hp.2.2.1)
          (fun w hw => (hp.2.2.2 w hw).2.1)).2.1
      have hPickCapLe : widePickCap wideItems0 ≤ rawCap + 4 * (u * v).size + 80 :=
        widePickCap_le_of_rawCap wideItems0 rawCap hEachRaw
      have hBatchLe : (batch WideReachedQueueArchiveCm.Item.raw wideItems0).length ≤ itemsCap * (rawCap + 1) :=
        (batch_length WideReachedQueueArchiveCm.Item.raw wideItems0 hEachRaw).trans
          (Nat.mul_le_mul_right _ hItemsLen64)
      have hWalkLe := Wave3GConcreteGoldenSingleBandWorkBaseCm.walk_price_mono
        WideReachedFactorPickCm.program hPickCapLe hItemsLen64
      unfold WideReachedFactorReturnCm.inspectFee
      omega
    have hOutW0 : ∀ r ∈ canonicalCompleted0 rowsA numberedA,
        (Packing.segment (r.output 0 lo hi)).length ≤ M + 1 ∧
        (Packing.segment (r.receipt lo hi)).length ≤ M + 1 := by
      have h0 := hMPrepResA.1 (canonicalCompleted0 rowsA numberedA)
        (canonicalCompleted0_spec lo hi rowsA numberedA receipts (by omega) hNumIdxA hPrintedA).1
        (canonicalCompleted0_spec lo hi rowsA numberedA receipts (by omega) hNumIdxA hPrintedA).2.1
        (canonicalCompleted0_spec lo hi rowsA numberedA receipts (by omega) hNumIdxA hPrintedA).2.2
      intro r hr
      refine ⟨?_, (h0 r hr).2.2.2.trans (Nat.le_succ M)⟩
      change (TreeIO.tape (r.output 0 lo hi) ++ [Cell.last]).length ≤ M + 1
      rw [List.length_append, List.length_singleton, TreeIO.tape_len]
      exact Nat.add_le_add_right (h0 r hr).2.1 1
    let wS1 : Scan1ExactWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap (u * v) := {
      u := u, v := v, hu := inferInstance, hv := inferInstance, huv := rfl, pos := pos, odd := odd,
      s := s, hSc := hSc, x := x, hA := hA, afterA := afterA, setupOut := setupOut, st1 := st1,
      hqId := rfl, hpId := rfl, lo := lo, hi := hi, M := M, minRows := minRows,
      rowsA := rowsA, numberedA := numberedA, hLoCut := hLoHiCut.1, hHiCut := hLoHiCut.2,
      hMLe := hMLeCap, hMinEq := rfl, hKeyW := hKeyWLit,
      hQLe := hMainQRLe.1.trans hElem.2.2.1, hRLe := hRLeN, hRowsLenLe := hRowsLenCeil,
      hNumLen := hNumLenEq.trans hCompLenEq, hFrameW := hFrameW, hOutW := hOutW0, hReadA := hScrRead,
      wMain := Wave3GConcreteStages23ExecCm.mainRestWork (wFeed (u * v) pt)
        (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsA) (completedA.map ReachedRow.work).sum,
      wRec := CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completedA).length
        (batch (ReachedRow.receipt lo hi) completedA).length completedA.length M,
      wScanMain := MainReachedFactorReturnCm.scanFee lo hi M numberedA,
      wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin) qWide ⟨xWide, rfl⟩ uWide
        (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) lo hi KWideA mainRecs0,
      wScan1 := WideReachedFactorReturnCm.inspectFee wideItems0 (widePickCap wideItems0),
      xWide := xWide, hxN := rfl, qWide := qWide, uWide := uWide,
      loWide := wideTop (u * v), hiWide := FifthOwnRationalPopulation.rationalCutoff (u * v),
      firstLoWide := lo, firstHiWide := hi, KWide := KWideA, mainWide := mainRecs0,
      hMainCap := hMainCapA, hRecCap := hRecCapA, hScanMainCap := hScanMainCapA,
      hWideEq := rfl,
      hWideProps := ⟨Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin (u * v), rfl,
        hWideBadGeom.2.2.2.1, rfl, rfl, rfl, rfl,
        by change WideAuxJobInputCm.origin rowsA.length (u * v) ≤ _; unfold WideAuxJobInputCm.origin; exact Nat.add_le_add_right hRowsLenCeil _,
        rfl, rfl,
        hProposalTape.2.2.2.2.2.2.2.2.2.2.1 wideRaw0 (by rw [hRowsWideEq]; exact List.mem_cons_self),
        rfl, rfl, hLoHiCut.1, hLoHiCut.2, hMainRecsLen64, rfl,
        fun r hr => (hFrameW r (hMainRecsSub r hr)).trans hMLeCap⟩,
      hScan1Cap := hScan1CapA
    }
    have hBillS1 := hScan1Early wS1 d
    have hMonoAux : ∀ a b : ℕ, a ≤ b →
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
          (Wave3GConcreteRunsFromLandingCm.privMaxLen
            (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
          (wFirst (u * v) pt + wGrouped (u * v) pt + wPrelude (u * v) pt + wS1.wMain +
            ((wS1.wRec + 1 +
              ((1 + 1 + (wS1.wScanMain + 1 + 3)) + 1 +
                (((a + 1 + ((wS1.wWide + 1 + (wS1.wScan1 + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (u * v)
                    (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
                    (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] .nil d.val + 2))) + 1 + (1 + 2))) + 2) + 1 +
                  ((tape T.nil).length + 2)))) + 2)) ≤
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
          (Wave3GConcreteRunsFromLandingCm.privMaxLen
            (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
          (wFirst (u * v) pt + wGrouped (u * v) pt + wPrelude (u * v) pt + wS1.wMain +
            ((wS1.wRec + 1 +
              ((1 + 1 + (wS1.wScanMain + 1 + 3)) + 1 +
                (((b + 1 + ((wS1.wWide + 1 + (wS1.wScan1 + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (u * v)
                    (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
                    (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] .nil d.val + 2))) + 1 + (1 + 2))) + 2) + 1 +
                  ((tape T.nil).length + 2)))) + 2)) := fun a b hab => by
      clear * - hab; unfold Wave3GConcreteRunsFromLandingCm.landingBill; omega
    exact (hMonoAux wPrepA _ hWPrepALe).trans hBillS1
  -- Build `wideCert : ConcreteWideItemsCert` from `bookWideA`
  have hWideCertA : ConcreteWideItemsCert setupOut rowsA.length wideItems0 := by
    have hC0 := wideItemsCert_of_book setupOut hMatch rowsA.length cWide
      hMatch.wide.Q hMatch.wide.r rfl (heq_of_eq (setupOut.wide.hPWideForm none).symm)
      (hWideRatLeTop.trans hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) psWide
      (fun p hp => (WideDemandRangesCm.selected mainRecs0 (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) p hp).2.1)
      hElem.2.2.2.2.2.2.2.2.2.2.2.1 hRoughCut bookWideA
      (fun p _ bits tail w hTop => wide_box_of_top_hit hWideReady hWideGeomTight hWideActiveWidths hTop)
    have hItemsEq : WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowsA.length (u * v)) psWide
        (WideReachedQueueBookCm.outcome cWide psWide bookWideA) = wideItems0 :=
      congrArg (WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowsA.length (u * v)) psWide) hBookOutEqA
    exact hItemsEq ▸ hC0
  -- 4. Non-circular Stage-3 Odd-Narrow (`not_narrow_miss_of_auxBadFull` -> `stage3_oddNarrow_exec_narrowBase_framed`)
  let pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw :=
    (.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain))
  let sOut : SetupTailOut :=
    ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
      some setupOut.groupedProbe.wordGrp),
      some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
      some setupOut.wide.wordWide)
  have hMainReadPhys : (phys.mainCascadeReader pOut sOut).read setupOut.wide.afterWideProbe =
      some (mainRecs0, tailMain) :=
    adaptiveMainRead_of_job cfg (x.1, x.2.1) pOut sOut job setupOut.wide.afterWideProbe tailMain
      receipts numberedA hJobAll.1 hJobDepthCap hJobRead (by
        rw [hPrintedA, List.map_map]
        have go : ∀ rs : List (Record (u * v)),
            rs.map (Wave3GConcreteGoldenPhysReadersCm.canonicalDecodeRec lo hi ∘ frame lo hi) = rs := by
          intro rs; induction rs with
          | nil => rfl
          | cons r tl ih =>
            simp only [List.map_cons, Function.comp_apply, canonicalDecodeRec_frame, ih]
        exact go numberedA)
  have hWideReadPhys : (phys.wideQueueReader pOut sOut mainRecs0).read tailMain = some (wideOuts, midN) :=
    adaptiveWideRead_of_mount cfg pOut sOut setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide
      mainRecs0 tailMain midN wideOuts rfl hKeepWide hWideDepthCap hWideReadConc
  let aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × NarrowTailOut u v :=
    (pOut, (sOut, mainRecs0, wideOuts))
  have hpfxN : (pfxOfTail rh grh (B column) (concreteTailN column privateRates phys) (x.1, x.2.1)).read
      (List.ofFn x.2.2) = some (aN, midN) :=
    Wave3GConcreteGoldenStage3ExecPackCm.pfxOfTail_concreteTailN_read rh grh column privateRates phys
      (x.1, x.2.1) (List.ofFn x.2.2) setupOut.wide.afterWideProbe tailMain midN pOut sOut mainRecs0 wideOuts
      setupOut.hpfxAfterSetup hMainReadPhys hWideReadPhys
  have hTailNDepth := hTailNDepth_of_adaptivePhys cfg hSc hCapsFit.1
  have hTailSDepth := hTailSDepth_of_adaptivePhys cfg hSc hCapsFit.1
  have hBeforeScr : (pfxScreens rh grh (x.1, x.2.1)).depth ≤ s.toAdmitted.before :=
    (CofinalProductionWordDepthCm.prefixes rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))).1.trans_eq s.before_eq.symm
  have hNLen := hNLen_of_adaptivePhys cfg hSc h16 x hBeforeScr (x.1, x.2.1) aN midN hpfxN
  have hadmitN := admitOnTail_of_opened s hadmit hScrRead setupOut aN rfl
  have hNotAux_cfg :
      let phys := adaptivePhysReaders cfg
      let rdr := overrideRawReadersMainBounds column privateRates firstJob0.lower firstJob0.upper phys wideRawOf
      ¬ concreteAuxBadFull rh grh column privateRates margin
        s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide
        (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
        (rawBadGroupedCleanShell rh grh room (u * v))
        rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
        rdr.dfltCN rdr.rawTailN rdr.rawRsN x := hNotAux
  have hBandMean_cfg : ∀ i : Fin column.descending.length,
      (adaptiveBandReaders rh grh room column privateRates s.toAdmitted.fresh cfg.stepSpecOf
        (x.1, x.2.1) aN i).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤
        Wave3GConcreteGoldenStage34InstCloseCm.narrowBandThreshold40 column := by
    have hEq : cfg.stepSpecOf = canonicalBandStepSpecOf rh grh column privateRates margin pos := rfl
    rw [hEq]
    exact hBandMean (x.1, x.2.1) aN
  have hNLen_cfg : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates s.toAdmitted.fresh cfg.stepSpecOf
        (x.1, x.2.1) aN)).depth ≤ midN.length := by
    have hEq : (adaptivePhysReaders cfg).narrowBandReaders =
        adaptiveBandReaders rh grh room column privateRates s.toAdmitted.fresh cfg.stepSpecOf := rfl
    rw [← hEq]
    exact hNLen
  have hNotNarRes :=
    not_narrow_miss_of_auxBadFull cfg s.h64 hEnvWide
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
      (rawBadGroupedCleanShell rh grh room (u * v)) wideRawOf firstJob0.lower firstJob0.upper x hNotAux_cfg
      aN midN hTailNDepth hpfxN hadmitN hBandMean_cfg hNLen_cfg
  let narSum := hNotNarRes.choose
  let midS := hNotNarRes.choose_spec.choose
  have hNarReadRaw := hNotNarRes.choose_spec.choose_spec.1
  have hNarReadPhys := hNotNarRes.choose_spec.choose_spec.2.1
  have hNoMiss := hNotNarRes.choose_spec.choose_spec.2.2.1
  have hNarReadRaw' : (adaptiveNarrowReader rh grh room column s.toAdmitted.fresh
      (canonicalBandStepSpecOf rh grh column privateRates margin pos)
      (aN.1, aN.2.1.1.1) mainRecs0 wideOuts).read midN = some (narSum, midS) := by
    have hEq : cfg.stepSpecOf = canonicalBandStepSpecOf rh grh column privateRates margin pos := rfl
    rw [← hEq]; exact hNarReadRaw
  have hNarReportLen : narSum.report.length = (narSum.firstMulti ++ narSum.laterMulti).length :=
    adaptiveNarrowReader_report_len_eq_multis_of_no_miss rh grh room column privateRates margin pos
      s.toAdmitted.fresh (aN.1, aN.2.1.1.1) mainRecs0 wideOuts midN midS narSum hNarReadRaw' hNoMiss
  -- Wide receipt properties for Odd-Narrow execution
  let rsInst0 : List (WideNarrowReceiptCm.Receipt (u * v)) := wideItems0.map receiptOfWideItem
  let mainRecsU : List (Record (u * v)) := mainRecs0
  have hWideRecKeys : ∀ lo' hi', ∀ r ∈ rsInst0.map WideNarrowReceiptCm.Receipt.record,
      (HistoryDemandSurveyCm.mainKeys lo' hi' r).length ≤ wideWordCap (u * v) := by
    intro lo' hi' r hr
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hrc
    cases hRep : it.reply with
    | failed => simp [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep,
        HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys]
    | factor _ _ => simp [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep,
        HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys]
    | row w =>
      have hRecEq : (receiptOfWideItem it).record = (it.ordinal, .row [((it.prime, 1), w)]) := by
        simp [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep]
      rw [hRecEq]
      obtain ⟨_, hHitFn⟩ := wideQueue_item_hit cWide psWide (WideAuxJobInputCm.origin rowsA.length (u * v))
        tailMain midN wideOuts hWideReadMnt it hit
      obtain ⟨bits, rem, hTop⟩ := hHitFn w hRep
      have hPSz : it.prime.size ≤ (u * v).size := Nat.size_le_size ((hWideItemsProps.2 it hit).2.2.1.trans hCutLeN)
      have hTopConc := wideTop_hit_concrete_of_opened (margin := margin) pos hDegWideLe setupOut rowsA.length
        wideRaw0 hWideRawRel it.prime bits rem w hTop
      exact (hWideWordEv.2 setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide
        hKeepWide.1 hKeepWide.2.1 hWideFormCoeff hBadSzConc it.prime bits rem w hPSz hTopConc).2 lo' hi'
  have hWideRecPrimes : WideReachedStockLiveCm.RationalPrimes (rsInst0.map WideNarrowReceiptCm.Receipt.record) := by
    intro idx data hMem
    obtain ⟨rc, hrc, hEq⟩ := List.mem_map.mp hMem
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hrc
    have hData := congrArg Prod.snd hEq
    cases hRep : it.reply with
    | failed => simp [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep] at hData
    | factor _ _ => simp [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep] at hData
    | row w =>
      simp only [receiptOfWideItem, WideNarrowReceiptCm.Receipt.record, WideNarrowReceiptCm.group, hRep,
        Outcome.row.injEq] at hData
      subst hData
      intro rec hRec a ha pe hpe
      simp only [List.mem_singleton] at hRec; subst hRec
      exact ((hWideItemsProps.2 it hit).2.2.2 w hRep).2.2.2 a ha pe hpe |>.1
  have hMainAllFrmW : ∀ r ∈ mainRecsU ++ rsInst0.map WideNarrowReceiptCm.Receipt.record,
      width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤
        stage23MainAllFrameWCap column privateRates margin k wideWordCap (u * v) := by
    intro r hr
    rcases List.mem_append.mp hr with hM | hW
    · have h1 := (hFrameW r (hMainRecsSub r hM)).trans hMLeCap
      unfold stage23MainAllFrameWCap
      exact h1.trans (by clear * -; omega)
    · obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hW
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hrc
      have hp := hWideItemsProps.2 it hit
      have hOrigLe : it.ordinal ≤ CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) +
          2 * (u * v) +
          CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
            stage2MCap column privateRates margin k (u * v) := by
        have h1 : it.ordinal ≤ rowsA.length + 2 * (u * v) + wideItems0.length := hp.2.1
        have h2 : wideItems0.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) *
            stage2MCap column privateRates margin k (u * v) :=
          hWideItemsProps.1.trans (Nat.mul_le_mul hMainRecsLen64 hMLeCap)
        have h64Cap : 64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
            CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) :=
          hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h3 := Nat.mul_le_mul_right (stage2MCap column privateRates margin k (u * v)) h64Cap
        exact h1.trans (Nat.add_le_add (Nat.add_le_add_right hRowsLenCeil _) (h2.trans h3))
      have hCapM : 8 * (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates)).size + 20 ≤
          stage2MCap column privateRates margin k (u * v) :=
        hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
          ((stage2FrameCap_mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).trans hMLeCap)
      have hM128 : 128 ≤ stage2MCap column privateRates margin k (u * v) := by
        have h64 : 64 ≤ (u * v).size := hElem.2.1
        have hSq : 64 * 64 ≤ (u * v).size ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul h64 h64
        have h3 : 3 * (u * v).size ^ 2 ≤ stage2MCap column privateRates margin k (u * v) :=
          hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
            ((stage2FrameCap_mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).trans hMLeCap)
        omega
      exact wideReceipt_mainFrame_le_stage23 it hp.1 hOrigLe (hp.2.2.1.trans hCutLeN)
        (fun w hw => (hp.2.2.2 w hw).2.1) hLoHiCut.2 hCapM hM128
  have hStepDisc := oddNarrowTotalParamsOf_step_discharge setupOut
    (stage2MCap column privateRates margin k) wideWordCap
    (stage23MainAllFrameWCap column privateRates margin k wideWordCap)
    rowsA.length mainRecs0 wideOuts lo hi hMainRecsLen64 hMainRecsKeysCap hWideOutsLen
    hWideRecKeys hMainAllFrmW hGrpPB
  have hSideNarrow : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      bandJob.band.base ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.rational ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.band.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      bandJob.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      BulkJoinRadixWidthCm.keyBits (setupOut.groupedPool.aTailGrp.length + 2) bandJob.band.upper ≤
        NarrowHistoryWidthMountCm.width (u * v) ∧
      2 * bandJob.upper < MGrp (u * v) ∧ 4 < MGrp (u * v) ∧ MGrp (u * v) ≤ u * v ∧
      nGrp (u * v) + 2 + 1 ≤ u * v ∧ MGrp (u * v) ^ (nGrp (u * v) + 2) ≤ u * v ∧
      2 * bandJob.band.sourceSpan ≤ MGrp (u * v) ∧ 4 ≤ bandJob.band.sourceSpan ∧
      16 ≤ bandJob.band.height * bandJob.band.sourceSpan ∧
      16 ≤ bandJob.band.height * bandJob.band.bulkSpan ∧
      max bandJob.band.sourceSpan bandJob.band.bulkSpan ≤ bandJob.band.height ∧
      (nGrp (u * v) + 3) * (u * v) * bandJob.band.height ^ (nGrp (u * v) + 2) ≤ (u * v) ^ 3 ∧
      bandJob.band.height * bandJob.band.height ≤ (u * v) ^ 3 ∧
      (bandJob.upper + 1) * (auxGroups (u * v) * auxCount column (u * v)) *
        NarrowGroupedStripTranscriptCm.scheduledCap (u * v) .source * (3 * (u * v).size) <
        2 ^ NarrowHistoryWidthMountCm.width (u * v) := by
    intro idx
    have hS := hNarSide idx
    have hKeyMono : BulkJoinRadixWidthCm.keyBits (setupOut.groupedPool.aTailGrp.length + 2)
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt)).band.upper ≤
        BulkJoinRadixWidthCm.keyBits (auxGroups (u * v) * auxCount column (u * v) + 2)
          (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
            (column.descending[idx.val]'idx.isLt)).band.upper := by
      unfold BulkJoinRadixWidthCm.keyBits
      have := Nat.size_le_size (Nat.add_le_add_right hGrpCountLe.1 2); omega
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hKeyMono.trans hS.2.2.2.2.1, hS.2.2.2.2.2⟩
  have hStepSoundScales : ∀ idx : Fin column.descending.length,
      let bandJob := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric
        (column.descending[idx.val]'idx.isLt)
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤ bandJob.lower ∧
      Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff rh grh ≤ bandJob.band.upper ∧
      bandJob.band.lower ≤ bandJob.band.upper ∧
      4 ≤ bandJob.band.bulkSpan ∧
      2 ^ AuxiliaryPrintedScales.bits Coppersmith.kappa_u ((room.narrow : ℝ) - Coppersmith.eta_copp) (u * v) ≤
        bandJob.band.lower := by
    intro idx
    have hSp := step_bandJob_specs room column margin (u * v) pos descEq idx
    dsimp only at hSp
    rw [List.getElem_map] at hSp
    have hRec := hRecogCutoffs _ hSp.1
    exact ⟨hSp.2.1.symm ▸ hRec.1, hSp.2.2.2.2.2.2.2.1.symm ▸ hRec.2.1,
      (hNarBulk4 idx).1, (hNarBulk4 idx).2, hSp.2.2.2.2.2.2.1.symm ▸ hBandScales.2.2.1⟩
  have hUCapLe : (((setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map
      literalOutcomeTree).foldr (fun y acc => max acc (TreeIO.width y)) 0 ≤
      32 * (u * v).size + (max (nMain (u * v)) (max (nWide (B column) (u * v)) (nGrp (u * v))) + 6) *
        (16 * (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v).size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise (u * v)) (u * v).size).size + 10) +
          16 * (u * v).size + 60) + 200 + width BitYSetup.Field.fetch := by
    have hAll := hProposalTape.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hRowsGrpEq] at hAll
    have go : ∀ (xs : List T) (B0 : ℕ), (∀ y ∈ xs, TreeIO.width y ≤ B0) →
        xs.foldr (fun y acc => max acc (TreeIO.width y)) 0 ≤ B0 := by
      intro xs B0; induction xs with
      | nil => intro _; exact Nat.zero_le _
      | cons a tl ih =>
        intro h; exact max_le (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h a List.mem_cons_self)
    exact go _ _ hAll
  -- Per-fibre Odd-Narrow execution callback `hNarExecOf` (also yields `Finished` on `mInstA`)
  have hRowCountEqHA : rowsA.length = (hA.rows.take cap).length := by
    change rowsA0.length = _
    have := congrArg List.length hRowsTake0; simpa only [List.length_map] using this
  let hdrW := width (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
    (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
  let bookW := width (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))
  let Ucap := st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
  let narArchCap := oddNarrowItemArchWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
  let narFrmCap := oddNarrowItemFrameWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
  let T_nar := oddNarrowTotalParamsOf column privateRates margin
    (stage2MCap column privateRates margin k) wideWordCap
    (stage23MainAllFrameWCap column privateRates margin k wideWordCap) (u * v) pos
    setupOut.groupedPool.aTailGrp.length st1.rowsGrp.length Ucap hdrW bookW
  have hNarExecOf :
      ∀ (hT : History) (mInst : Store Tape Cell),
        (∀ p, NarrowFirstResultHandoffCm.bank
          (HistoryDemandEmitCm.surveyState
            (HistoryOpenedBandCm.state
              (initialSeedFirst (batch (HistoryDemandSurveyCm.mainFrame lo hi)
                (mainRecsU ++ rsInst0.map WideNarrowReceiptCm.Receipt.record)).reverse)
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
          List.Forall₂ (Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence (N := u * v)
            (m := setupOut.groupedPool.aTailGrp.length)
            (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
            (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)))
            (st1.firstJob :: st1.restJobs) outs ∧
          CofinalOddNarrowReachedClockCm.work (buildOddNarrowReach d) ≤
            Wave3GConcreteGoldenSingleBandWorkCm.oddNarrowTotalWorkCap T_nar ∧
          ((narSum.pastItems ++ narSum.frontItems).length ≤
            bandItemsCap privateRates (stage2MCap column privateRates margin k) wideWordCap (u * v)
              column.descending.length ∧
            ∀ it ∈ narSum.pastItems ++ narSum.frontItems,
              width it.job.archive.tree ≤ narArchCap ∧
              width (CorrectedArchiveFrameCm.frame it.job) ≤ narFrmCap) ∧
          CofinalOddTwoPassRationalReceiptCm.Finished
            (mainRecsU ++ rsInst0.map WideNarrowReceiptCm.Receipt.record)
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
            hi narSum.firstMulti narSum.laterMulti
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) := by
    intro hT mInst hStartOn hOutBlank
    have hSGrpArch : preludeSetupBank (st1.outPreludeOf hT) CompactSourcePlanCm.archivePort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.archivePort := by
      have h1 := (st1.hGrpTapePortH hT (GroupedAuxProbeMountCm.basePort (.inr none))).trans st1.hGrpArchiveTape
      rw [hRowsGrpEq] at h1; exact h1
    have hSGrpHdr : preludeSetupBank (st1.outPreludeOf hT) CompactSourcePlanCm.headerPort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.headerPort := by
      have h1 := (st1.hGrpTapePortH hT (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false))))).trans
        hSt1Lit.2.2.2.2.2.2.2.1
      exact h1
    have hSGrpBook : preludeSetupBank (st1.outPreludeOf hT) CompactSourcePlanCm.bookPort =
        canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp CompactSourcePlanCm.bookPort := by
      exact (st1.hGrpTapePortH hT (GroupedAuxProbeMountCm.basePort (.inl (.inl .x)))).trans (st1.hGrpScanTape .x)
    have hRes := stage3_oddNarrow_exec_narrowBase_framed rh grh room column privateRates margin k descEq
      odd pos s x hA afterA setupOut hMatch rowsA.length hRowCountEqHA
      (aN.1, aN.2.1.1.1) rfl rfl rfl mainRecsU wideOuts hMainRecsLen64 hMainRecsPrimes
      (stage2MCap column privateRates margin k) wideWordCap hMainRecsKeysCap hWideOutsLen
      hWideRecKeys hWideRecPrimes (preludeSetupBank (st1.outPreludeOf hT)) hSGrpArch hSGrpHdr hSGrpBook
      mInst (initialSeedFirst (batch (HistoryDemandSurveyCm.mainFrame lo hi)
        (mainRecsU ++ rsInst0.map WideNarrowReceiptCm.Receipt.record)).reverse)
      st1.firstJob st1.restJobs hSt1JobsEq hContig hLoLeHi rfl hStartOn hOutBlank
      hGrpAddr hGrpCoeff hSideNarrow
      (fun idx past front b hPred hTasks => hNarAllow idx _ past front b hPred hGrpCountLe.1 hUCapLe hTasks)
      narArchCap narFrmCap T_nar (by dsimp only [T_nar, Ucap]; rw [hRowsGrpEq]; exact hStepDisc.1)
      (by dsimp only [T_nar, Ucap]; rw [hRowsGrpEq]; exact hStepDisc.2.1)
      (by dsimp only [T_nar, Ucap, narArchCap, narFrmCap]; rw [hRowsGrpEq]; exact hStepDisc.2.2)
      (Wave3GSparseFiniteLossCm.streamOfBits midN) midN midS narSum hNarReadRaw'
      (Wave3GSparseFiniteLossCm.covers_streamOfBits midN) hNoMiss hCleanGs hRoughCut hStepSoundScales
    rcases hRes with ⟨d, outs, h⟩
    have h14 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h16 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨d, outs, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h14.1, ⟨h16.1, fun it hit => ⟨(h16.2 it hit).2.2.1, (h16.2 it hit).2.2.2⟩⟩, h14.2.2.2⟩
  -- Instantiate `hNarExecOf` at `hA` on `mInstA` to obtain `dA`, `outsA`, `hFinA`, `narrowCert`, `hRawA`, `cNarRef`
  have hMInstABase := mInst_startOn_and_outBlank_of_mMir lo hi mainRecsU rsInst0
    (preludeSetupBank (st1.outPreludeOf hA)) st1.firstJob st1.restJobs mPrepA wideDoneEndA
    (fun p => by
      dsimp only [mPrepA, mRec0A, mS0A, outMain0A, outPreludeA']
      rw [Wave3GConcreteGoldenOddNarrowReachCm.historyPort_inl_eq_historyAt, hPostA.history_eq p,
        hMainRecsPickedEq]; rfl)
    hWideExtraA.1 hWideExtraA.2.1
  have hNarA := hNarExecOf hA _ hMInstABase.2.1 hMInstABase.2.2
  let dA := hNarA.choose
  let outsA := hNarA.choose_spec.choose
  have hDA := hNarA.choose_spec.choose_spec
  have hMidNSplitA : midN = (dA.front ++ dA.back) ++ midS := hDA.2.2.2.1
  have hItemsSumA := hDA.2.2.2.2.2.2.2.2.2.2.1
  have hMultisSumA := hDA.2.2.2.2.2.2.2.2.2.2.2.1
  have hEvidsA := hDA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hItemsCapA := hDA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFinA := hDA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hJobSpecsCert : ∀ j ∈ st1.firstJob :: st1.restJobs,
      j.band.height = MGrp (u * v) ∧
      j.band.lower = AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic (u * v) ∧
      16 ≤ j.band.height * j.band.sourceSpan ∧
      16 ≤ j.band.height * j.band.bulkSpan ∧
      max j.band.sourceSpan j.band.bulkSpan ≤ LateUniformProbeFamily.width (u * v) ∧
      j.lower ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
    intro j hj
    rw [hSt1JobsEq] at hj
    obtain ⟨idx, hIdxLt, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_map] at hIdxLt
    have hSp := step_bandJob_specs room column margin (u * v) pos descEq ⟨idx, hIdxLt⟩
    have hBs := hBandScales.2.2.2 _ hSp.1
    dsimp only at hSp
    rw [List.getElem_map] at hSp ⊢
    exact ⟨hSp.2.2.2.2.2.2.2.2.1, hSp.2.2.2.2.2.2.1,
      by rw [hSp.2.2.2.2.2.2.2.2.1, hSp.2.2.2.1]; exact hBs.2.2.2.2.2.1,
      by rw [hSp.2.2.2.2.2.2.2.2.1, hSp.2.2.2.2.1]; exact hBs.2.2.2.2.2.2.1,
      max_le (by rw [hSp.2.2.2.1]; exact hBs.2.2.2.2.2.2.2.1) (by rw [hSp.2.2.2.2.1]; exact hBs.2.2.2.2.2.2.2.2.1),
      by rw [hSp.2.1]; exact hBs.1, by rw [hSp.2.2.1]; exact hBs.2.1⟩
  have hBelowWide : rowsA.length + (narSum.pastItems ++ narSum.frontItems).length ≤
      WideAuxJobInputCm.origin rowsA.length (u * v) := by
    unfold WideAuxJobInputCm.origin
    have := hItemsCapA.1.trans hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  obtain ⟨narrowCertA, hRawA⟩ := concreteNarrowMultiCert_and_raw_of_bandCertEvidence
    setupOut hMatch hRoughCut rowsA.length (st1.firstJob :: st1.restJobs) outsA
    narSum.firstMulti narSum.laterMulti narSum.pastItems narSum.frontItems
    hItemsSumA hMultisSumA hEvidsA hGrpAddr hJobSpecsCert hBelowWide
  have hNarCountOrigin : rowsA.length + ReachedNarrowMultiRuleFramesCm.count (narSum.firstMulti ++ narSum.laterMulti) ≤
      WideAuxJobInputCm.origin rowsA.length (u * v) := by
    have hCntEq : ReachedNarrowMultiRuleFramesCm.count (narSum.firstMulti ++ narSum.laterMulti) =
        (narSum.pastItems ++ narSum.frontItems).length := by
      have h1 := congrArg List.length narrowCertA.archivesEq
      have hL : (NarrowOddCertificateSurveyCm.archives (narSum.pastItems ++ narSum.frontItems)).length =
          (narSum.pastItems ++ narSum.frontItems).length := by
        unfold NarrowOddCertificateSurveyCm.archives; exact List.length_map ..
      have hR : ((narSum.firstMulti ++ narSum.laterMulti).flatMap Multi.archives).length =
          ReachedNarrowMultiRuleFramesCm.count (narSum.firstMulti ++ narSum.laterMulti) := by
        unfold ReachedNarrowMultiRuleFramesCm.count
        induction (narSum.firstMulti ++ narSum.laterMulti) with
        | nil => rfl
        | cons m tl ih => simp [List.flatMap_cons, List.length_append, ih]
      omega
    omega
  -- 5. Stage-4 erasure, `FibreAnchorData`, `not_concreteAuxBadFull_unpack` -> `32 * units priv ≤ mask.count true`
  have hNarParCut : ∀ m ∈ narSum.firstMulti ++ narSum.laterMulti,
      m.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
    intro m hm
    rw [hMultisSumA] at hm
    obtain ⟨bOut, hbOut, hmB⟩ := List.mem_flatMap.mp hm
    obtain ⟨idx, hIdxLt, rfl⟩ := List.getElem_of_mem hbOut
    have hLenEq := hEvidsA.length_eq
    have hEv := (List.forall₂_iff_get.mp hEvidsA).2 idx (by omega) hIdxLt
    have hJMem : (st1.firstJob :: st1.restJobs)[idx]'(by omega) ∈ st1.firstJob :: st1.restJobs :=
      List.getElem_mem _
    exact (hEv.parentPrime m hmB).2.2.trans (hJobSpecsCert _ hJMem).2.2.2.2.2.2
  have hEr1 := hErCapsEv lo hi rowsA.length mainRecs0 wideOuts narSum.firstMulti narSum.laterMulti narSum.report
    hMainRecsLen64 (fun r hr => (hFrameW r (hMainRecsSub r hr)).trans hMLeCap) hNarParCut
  have hErFits := erasureMCap_fits (wideLower column (u * v)) lo hi
    (CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info (wideLower column (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0, (u * v).size⟩)
    mainRecs0 (WideReachedQueueArchiveCm.certificates wideItems0)
    ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate) narSum.report
  have hMainRecsPos : 1 ≤ mainRecs0.length := by
    rw [hMainRecsLenEq, hMinEq32]; have := hElem.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have hErCaps :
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
      (∀ k' ∈ PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) 0, k' < 2 ^ wRad) ∧
      (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) 0).length ≤ 2 ^ wRad ∧
      (∀ c ∈ WideCompletionGateCm.qualified narSum.report
          (WideReachedQueueArchiveCm.certificates wideItems0)
          ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate),
        PrivateRadixQueriesCm.primeKey c.1 < 2 ^ wRad ∧ width (PrivateCompletionDictionaryCm.record c) ≤ M_er) :=
    ⟨hMainRecsPos, hErFits.1, hErFits.2.1, hErFits.2.2.1, hErFits.2.2.2.1,
      hEr1.1, hErFits.2.2.2.2.1, hEr1.2.1, hEr1.2.2.1,
      fun c hc => ⟨hEr1.2.2.2 c hc, hErFits.2.2.2.2.2 c hc⟩⟩
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  let cols0 := concreteColsExplicit setupOut
  let K_prop := concretePropExplicit setupOut
  let ready0 := concreteColsExplicit_ready setupOut hMatch st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide st1.hTypedGrp st1.hAccGrp
  let readySplit := concreteColsExplicit_readySplit setupOut hMatch st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.hTypedMain st1.hAccMain st1.hTypedWide st1.hAccWide st1.hTypedGrp st1.hAccGrp
  have readyEx : ∃ cols, BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols := ⟨cols0, ready0⟩
  let colsRef := Nat.find readyEx
  let readyRef := Nat.find_spec readyEx
  have hColsRefLe : colsRef ≤ cols0 := Nat.find_min' readyEx ready0
  let countCall := concreteCountCall setupOut.groupedPool.aTailGrp.length colsRef
  have hCountCall0 : countCall ≤ concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 := by
    unfold countCall concreteCountCall; omega
  have hSideJobsA : ∀ j ∈ st1.firstJob :: st1.restJobs,
      j.band.height = MGrp (u * v) ∧ 16 ≤ j.band.height * j.band.sourceSpan ∧
      16 ≤ j.band.height * j.band.bulkSpan ∧ max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
      j.band.height ≤ u * v ∧ j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      j.lower ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
    intro j hj; rw [hSt1JobsEq] at hj
    obtain ⟨idx, hIdxLt, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_map] at hIdxLt
    have hSp := step_bandJob_specs room column margin (u * v) pos descEq ⟨idx, hIdxLt⟩
    have hS := hNarSide ⟨idx, hIdxLt⟩
    have hBs := hBandScales.2.2.2 _ hSp.1
    dsimp only at hSp
    rw [List.getElem_map] at hSp ⊢
    exact ⟨hSp.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hSp.2.2.2.2.2.2.2.2.1]; exact hElem.2.2.2.2.1,
      hS.2.2.2.1, by rw [hSp.2.1]; exact hBs.1⟩
  have hMExpA : 3 * (u * v).size ^ 2 ≤ M :=
    hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (stage2FrameCap_mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  have hIdxMA : 8 * rowsA.length.size + 20 ≤ M := by
    have h1 : 8 * rowsA.length.size + 20 ≤
        8 * (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates)).size + 20 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.size_le_size hRowsLenCeil)) 20
    have h2 := hElem.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      (stage2FrameCap_mono_bounds (N := u * v) (W := W) (archW := archW)
        (Nat.zero_le rowsA.length) (Nat.zero_le st1.firstJob.lower) (Nat.zero_le st1.firstJob.upper))
    exact h1.trans h2
  have hAfterAllA : afterA = (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ (cWideRef ++ (dA.front ++ dA.back)))) ++ midS :=
    hCutMain.trans (by rw [hTailMainSplit, hMidNSplitA]; simp only [List.nil_append, List.append_assoc])
  let A : FibreAnchorData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh room column privateRates z margin k wFirst wGrouped wPrelude wFeed wideWordCap
      odd pos hElem.1 s hSc x hA afterA setupOut hMatch st1 := {
    hreadA := hScrRead, hunit := hunit, hnoEarlySlot := hnoEarlySlot,
    hQSplitEq := rfl, hPStockEq := rfl, hKeyW := hKeyWLit, hSeedsEq := hSeedsEq,
    hRowsMainEq := hRowsMainEq, hRowsWideEq := hRowsWideEq, hRowsGrpEq := hRowsGrpEq,
    hOutsEq := hOutsEq, hGrpCountLe := hGrpCountLe, hGrpAddr := hGrpAddr, hGrpCoeff := hGrpCoeff,
    hMainCoeff := hMainCoeff, hWideCoeff := hWideCoeff, hProposalTape := hProposalTape,
    hMainPB := ⟨hMainPB0.1, fun q => hMainPB0.2.2 (setupOut.main.bookMain none q)⟩,
    hWidePB := ⟨hWidePB0.1, fun q => hWidePB0.2.2 (setupOut.wide.bookWide none q)⟩,
    hGrpPB := hGrpPB, hSameMain := hSameMain, hRoughCut := hRoughCut, hRLeN := hRLeN,
    cost := cost, readyRun := hReadyLit, paidRun := hPaidLit, inputFits := hInFitsLit, outputFits := hOutFitsLit,
    hGeo := hGeoSt1, hFloorCut := hFloorCut, hTopV := hTopV, hLaterV := hLaterV, hFloorV := hFloorV,
    archW := archW, lo := lo, hi := hi, M := M, minRows := minRows, rowCount := rowsA.length,
    hCapEq := rfl, hWEq := rfl, hTopEq := rfl, hArchWEq := rfl, hLoEq := rfl, hHiEq := rfl,
    hHiTop := hHiTop, hLoLeHi := hLoLeHi, hMinEq := rfl,
    rowsA := rowsA, hRowCntEq := rfl, hRowsLenLe := hRowsLenLe, hCapA := hRowsTake0, hMEq := rfl,
    afterWideProbe := setupOut.wide.afterWideProbe, cMainRef := cMainRef, tailMain := tailMain,
    receipts := receipts, completedA := completedA, numberedA := numberedA,
    hObsA := hObsA, hSplitA := hSplitMain, hRowsA := hRowsA, hRecsA := hRecsA, hPrintedA := hPrintedA,
    hNumIdxA := hNumIdxA, hFitsFactorA := hFitsFactorA, hNoFactorA := hNoFactorA,
    hFrameW := hFrameW, hNumAns := hNumAns, hMainQRLe := hMainQRLe, hLoHiCut := hLoHiCut,
    hMExp := hMExpA, hIdxM := hIdxMA, hLocalFitsOf := hLocalFitsOf,
    xWide := xWide, hxN := rfl,
    hXWideProps := ⟨rfl, rfl, rfl, Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin (u * v),
      rfl, hWideBadGeom.2.2.2.1, rfl, rfl, rfl, rfl⟩,
    hWideReady := hWideReady, hWidePaid := hWidePaid,
    fairWide := fairWide, midN := midN, midS := midS, cWideRef := cWideRef, cNarRef := dA.front ++ dA.back,
    wideOuts := wideOuts, hAfterAll := hAfterAllA, hTailMainSplit := hTailMainSplit, hMidNSplit := hMidNSplitA,
    hCovTailMain := hCovTailMain, hWideDepthLe := hWideDepthMnt.trans hTailMainLen, hWideRead := hWideReadMnt,
    hWideNoFac := hWideNoFac, hWideWordCap := ⟨hWideWordEv.1, hWideItemsProps⟩,
    narSum := narSum, hNoMiss := hNoMiss, hNarReportLen := hNarReportLen, hNarCountOrigin := hNarCountOrigin,
    hJobsLen := by rw [hSt1JobsEq, List.length_map], hSideJobs := hSideJobsA,
    hNarExecOf := fun hT mInst hS hB =>
      let h := hNarExecOf hT mInst hS hB
      let hp := h.choose_spec.choose_spec
      ⟨h.choose, h.choose_spec.choose, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    colsRef := colsRef, readyRef := readyRef, cols0 := cols0, K_prop := K_prop,
    ready0 := ready0, readySplit := readySplit, hCols0Eq := rfl, hKPropEq := rfl,
    hColsRefLe := hColsRefLe, countCall := countCall, hCountCallRef := le_rfl, hCountCall0 := hCountCall0,
    hErCaps := hErCaps, hScratchLen := hScratchLen, wideCert := hWideCertA, narrowCert := narrowCertA,
    hBillEventual := hBillEventual
  }
  -- Build anchor erasure & prove `32 * units priv ≤ res.mask.count true` via `not_concreteAuxBadFull_unpack`!
  let res := anchorErasureRes A
  let origA := reconstructOriginal rowsA0 mainRecs0
  let allRules := WideCompletionGateCm.eligible narSum.report (WideReachedQueueArchiveCm.rules wideItems0) ++
    ReachedNarrowMultiRuleFramesCm.rules rowsA.length (narSum.firstMulti ++ narSum.laterMulti)
  let peelLimA := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origA res.mask)
  have hMainRecsIdxLt : ∀ r ∈ mainRecs0, r.1 < rowsA0.length := fun r hr => by
    have hMem : r.1 ∈ List.range' 0 rowsA0.length := hNumIdxA ▸ List.mem_map_of_mem (hMainRecsSub r hr)
    rcases List.mem_range'.mp hMem with ⟨i, hi', heq⟩; omega
  have hShapeA0 : origA.length = res.mask.length :=
    (reconstructOriginal_length_eq rowsA0 mainRecs0 hMainRecsIdxLt).trans res.hMaskLen.symm
  have hOrigMapA : origA.map (fun r => (r.index, r.answer)) = mainRecs0 :=
    reconstructOriginal_map_idx_ans rowsA0 mainRecs0 hMainRecsIdxLt
  have hPaidMainRecs : ∀ r ∈ origA,
      CofinalMainStockReceiptCm.StockRecord (FifthOwnRationalPopulation.rationalCutoff (u * v)) r.answer ∧
      ∀ data, r.answer = .row data →
        (∀ (p : ℕ) (sZ : ZMod p), p.Prime → wideLower column (u * v) < p →
          ¬ (p : ℤ) ∣ (st1.hqN ▸ st1.aKey).bad → ∀ rec ∈ data, MainWordIdealParity.word rec.2 p sZ = 0) := by
    intro r hr
    have hInPair : (r.index, r.answer) ∈ mainRecs0 := hOrigMapA ▸ List.mem_map_of_mem hr
    have hFrameIn : frame lo hi ((r.index, r.answer) : Record st1.qSplit.N) ∈ completedA.map (ReachedRow.receipt lo hi) := by
      rw [hRecsA, hPrintedA]; exact List.mem_map_of_mem (hMainRecsSub _ hInPair)
    obtain ⟨rr, hrr, hReq⟩ := List.mem_map.mp hFrameIn
    have hAnsEq : r.answer = rr.answer :=
      ReachedNarrowCRTMainReceiptObservationCm.outcome_inj (congrArg (fun t : T => t.left.right) hReq.symm)
    have hP := paidRow_stock_and_parity st1.geom hFloorCut (hPaidRowA rr hrr)
    refine ⟨hAnsEq ▸ hP.1, fun data hData => (hP.2 data (hAnsEq.symm.trans hData)).1⟩
  -- Anchor `ConcreteMainOriginCert` via `fibre_mainCert_and_origRow`
  have hMC_aux := fibre_mainCert_and_origRow odd pos s x hA afterA setupOut st1
    hReadyLit hPaidLit hInFitsLit hOutFitsLit hGeoSt1 hFloorCut hTopV hLaterV hFloorV
    hSameMain hRoughCut hRLeN lo hi M minRows rowsA.length rowsA numberedA receipts
    setupOut.wide.afterWideProbe tailMain rfl (fun row hrow => (hRowsA0Prop row hrow).1)
    hFrameW hPrintedA hA hSavedRowsA hObsA res.mask
  let mcA0 : ConcreteMainOriginCert setupOut rowsA.length origA res.mask := hMC_aux.1.some
  let ref0 := buildStage4ConcreteLedger hElem.1 setupOut body colsRef countCall readyRef le_rfl
    res.erasure wideItems0 (narSum.firstMulti ++ narSum.laterMulti) narSum.pastItems narSum.frontItems
    .nil .nil lo hi rowsA.length peelLimA narSum.report origA res.mask
    res.hLatch hShapeA0 res.hActualMask
    (fun _ hr _ hSp => concretePeelLimit_fits allRules (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
    mcA0 hWideCertA narrowCertA
  have hRef0Count : ref0.count = res.mask.count true := rfl
  let wideOutsU : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) := wideOuts
  let wideItemsU : List (WideReachedQueueArchiveCm.Item (u * v)) := wideItems0
  have h32Count : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ res.mask.count true := by
    -- Apply `not_concreteAuxBadFull_unpack` to `ref0`!
    let aW : WidePoolOut := (pOut, ((some setupOut.main.wordMain, setupOut.groupedPool.gs),
      some setupOut.groupedProbe.wordGrp))
    let cConc := wideMountConcrete rh grh column margin (u * v) setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide
    have hWidePoolRead : (Wave3GConcreteGoldenStages23Cm.goldenWidePool (B column) (u * v)
        (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).read
        setupOut.groupedProbe.afterGroupedProbe = some (some cConc, setupOut.wide.afterWidePool) := by
      unfold Wave3GConcreteGoldenStages23Cm.goldenWidePool CofinalWideFirstFieldLawCm.fields
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide),
        setupOut.wide.afterWidePool, setupOut.wide.hWidePool, ?_⟩
      simp only [Reader.read, Option.bind_some, WideReachedOriginalTapeCm.reached, hKeepWide, ite_true]; rfl
    have hMidRead := adaptiveWideMidStep_read_of_opened setupOut cfg aW job tailMain receipts numberedA
      (by
        -- `concreteMainJobOf` only inspects `a.1.1` and `a.1.2`, which match `hJobAll.1`!
        exact hJobAll.1)
      hJobDepthCap hJobRead (by
        rw [hPrintedA, List.map_map]
        have go : ∀ rs : List (Record (u * v)),
            rs.map (Wave3GConcreteGoldenPhysReadersCm.canonicalDecodeRec lo hi ∘ frame lo hi) = rs := by
          intro rs; induction rs with
          | nil => rfl
          | cons r tl ih =>
            simp only [List.map_cons, Function.comp_apply, canonicalDecodeRec_frame, ih]
        exact go numberedA)
    have hNoFacBook : ¬ WideReachedQueueBookCm.foundFactor wideOuts := by
      have hMapRep : wideItems0.map WideReachedQueueArchiveCm.Item.reply = wideOuts := by
        have go : ∀ (i : ℕ) (ps : List ℕ) (os : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)),
            ps.length = os.length →
            (WideReachedQueueArchiveCm.items 1 i ps os).map WideReachedQueueArchiveCm.Item.reply = os := by
          intro i ps os hL; induction ps generalizing i os with
          | nil => cases os with | nil => rfl | cons _ _ => simp at hL
          | cons p ps ih => cases os with | nil => simp at hL | cons o os =>
            simp only [WideReachedQueueArchiveCm.items, List.map_cons, ih (i + 1) os (by simpa using hL)]
        exact go _ psWide wideOuts hWideOutsLen.symm
      intro hF
      have hSome := (WideReachedFactorPickCm.found_iff wideItems0).mpr (hMapRep.symm ▸ hF)
      rw [hWideNoFac] at hSome; cases hSome
    have hCompleteNar : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0).flatten,
        p ≤ wideTop (u * v) →
        PrivateCompletionMaskCm.covered ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate) p = true := by
      have hC := narrow_complete_of_finished hFinA
      intro p hp hLe
      have hKeysMono : ∀ (o : MainInternalChildLoop.Outcome (u * v) PrivateWordProduct.Records) (q : ℕ),
          q ∈ PrivateDescendantTagsCm.keys (wideLower column (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v)) o →
          q ∈ PrivateDescendantTagsCm.keys
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v)) o := by
        intro o q hq
        cases o with
        | failed => cases hq
        | factor _ _ => cases hq
        | row rows =>
          simp only [PrivateDescendantTagsCm.keys, PrivateDescendantTagsCm.recordKeys,
            PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hq ⊢
          obtain ⟨r, hr, a, ha, hp'⟩ := hq
          rw [BandLowerDependenciesCm.prime_mem] at hp'
          exact ⟨r, hr, a, ha, (BandLowerDependenciesCm.prime_mem _ _ _ _).mpr
            ⟨lt_of_le_of_lt hNarLeWideLo hp'.1, hp'.2.1, hp'.2.2⟩⟩
      have hpNar : p ∈ (CappedPrivateDescendantDemandCm.requests
          (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.narrow (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0).flatten := by
        obtain ⟨ks, hKs, hpKs⟩ := List.mem_flatten.mp hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hKs
        exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hr, hKeysMono r.2 p hpKs⟩
      exact hC p hpNar (by dsimp only [hi]; rw [hHiTop]; exact hLe)
    let q0 := 32 * LatePrivateCutoffs.units (B privateRates) (u * v)
    have hq0Pos : 0 < q0 := hElem.2.2.2.2.2.2.2.2.2.2.2.2.1
    let slots0 := concreteRecipeSlots (concreteFamilyOfOpened setupOut) body colsRef readyRef
    let outDummy : Store PrivateMixedDriverTailCm.Tape Cell := fun p =>
      if p = PrivateMixedDriverTailCm.tagAt then
        [(chosen ref0 (concreteCaps (concreteFamilyOfOpened setupOut) ref0) 0 q0 hq0Pos 0 slots0
          (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).tag]
      else []
    have hMainOfEmbed : rdr.mainOf (x.1, x.2.1) aW (embedRecordsInWidePoolOut aW mainRecsU) = mainRecsU :=
      Wave3GConcreteGoldenStage3ExecPackCm.extractRecordsFromWidePoolOut_embed aW mainRecsU
    have hUnp := not_concreteAuxBadFull_unpack rh grh column privateRates margin s.h64 hEnvWide
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
      (rawBadGroupedCleanShell rh grh room (u * v)) hGrpShellMean
      rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
      rdr.dfltCN rdr.rawTailN rdr.rawRsN x hA afterA hScrRead setupOut hNotAux
      aW setupOut.groupedProbe.afterGroupedProbe setupOut.hpfxWidePool
      (admitOnTail_of_opened s hadmit hScrRead setupOut aW rfl)
      cConc setupOut.wide.afterWidePool hWidePoolRead
      (embedRecordsInWidePoolOut aW mainRecsU) tailMain
      (adaptiveWideMidStep_depth_le cfg wideRawOf hCapsFit.2.1 (x.1, x.2.1) aW)
      hMidRead (by rw [hMainOfEmbed]; exact hWideGood)
      wideOutsU midN (by rw [hMainOfEmbed]; exact hWideReadConc)
      (concreteFamilyOfOpened setupOut) body ref0 (concreteCaps (concreteFamilyOfOpened setupOut) ref0) 0 q0 hq0Pos 0
      slots0 (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
      ((narSum.firstMulti ++ narSum.laterMulti).map Multi.certificate) narSum.report midS
      (adaptiveNarrowLeafReader_depth_le rh grh room column privateRates s.toAdmitted.fresh
        cfg.stepSpecOf cfg.measuredCountOf cfg.narrowCertsOf (x.1, x.2.1) aW _ cConc wideOutsU)
      (by
        have hL := adaptiveNarrowLeafReader_read_embed rh grh room column privateRates s.toAdmitted.fresh
          cfg.stepSpecOf cfg.measuredCountOf cfg.narrowCertsOf (x.1, x.2.1) aW mainRecsU cConc wideOutsU
          midN midS narSum hNarReadRaw
        have hMC : cfg.measuredCountOf aW mainRecsU wideOutsU narSum = ref0.count := by
          rw [hRef0Count]
          dsimp only [cfg, masterAdaptiveCfg]
          rw [canonicalMeasuredCountOf_eq_mask_count column aW rowsA.length mainRecsU wideOutsU narSum]
          exact congrArg (List.count true) (by rw [res.hMaskDef, qualified_records_map_mkTag]; rfl)
        rwa [hMC] at hL)
      aN midN hTailNDepth hpfxN hadmitN
      (fun i => adaptiveBandReaders_depth_le rh grh room column privateRates s.toAdmitted.fresh cfg.stepSpecOf (x.1, x.2.1) aN i)
      hBandMean_cfg hNLen_cfg
      (fun remMiss hFalse => by rw [hNoMiss]; exact Bool.false_ne_true)
      outDummy (by simp [outDummy]) le_rfl
      (by rw [hMainOfEmbed]; exact hCompleteNar)
      hNoFacBook res.erased res.erased (by
        rw [res.hActualMask, res.hMaskDef, qualified_records_map_mkTag, hMainOfEmbed]
        congr 1
        exact successfulDescendantMask_wideCerts_ord_irrel mainRecsU psWide 1
          (WideAuxJobInputCm.origin rowsA.length (u * v)) 1 rdr.ordinal wideOutsU _ narSum.report
          (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))
    rw [← hRef0Count]; exact hUnp.2.2.2.2.1
  -- Discharge `hSparseMidS`, `hProj*`, and delegate to `assemble_stage34_bundle_from_anchor`!
  have hMainBadProps := main_bad_props_of_opened odd pos s
    (by have h := hElem.2.2.2.2.2.2.2.2.1; clear * - h; omega) setupOut st1
  have hWideReadMntU : (WideReachedQueueBookCm.reader
      (cWide : RelaxedDispatchCm.Mount (u * v)) psWide).read tailMain = some (wideOutsU, midN) :=
    hWideReadMnt
  have hOrdCov : PairedBandRuleSemanticsCm.OrderedCoverage (wideLower column (u * v)) allRules :=
    orderedCoverage_of_finished_and_wide hNarLeWideLo hWideRatLeTop hWideReadMntU
      (by
        have hXsEq : mainRecsU ++ rsInst0.map WideNarrowReceiptCm.Receipt.record =
            mainRecsU ++ wideItemsU.map (fun it => (receiptOfWideItem it).record) :=
          congrArg (mainRecsU ++ ·)
            (@List.map_map _ _ _ WideNarrowReceiptCm.Receipt.record receiptOfWideItem wideItemsU)
        have go : ∀ {xs1 xs2 : List (Record (u * v))} {a b : ℕ} (hx : xs1 = xs2) (h : a = b) {base m1 m2 d},
            CofinalOddTwoPassRationalReceiptCm.Finished xs1 base a m1 m2 d →
            CofinalOddTwoPassRationalReceiptCm.Finished xs2 base b m1 m2 d := by
          rintro _ _ _ _ rfl rfl _ _ _ _ hf; exact hf
        exact go hXsEq hHiTop hFinA) narSum.report
  have hSparseMidS : sparseTailBudget column s.toAdmitted.fresh (u * v) ≤ midS.length := by
    have hpfxS : (pfxOfTail rh grh (B column) (concreteTailS column privateRates phys) (x.1, x.2.1)).read
        (List.ofFn x.2.2) = some ((pOut, ((sOut, mainRecs0, wideOuts), narSum)), midS) :=
      Wave3GConcreteGoldenStage3ExecPackCm.pfxOfTail_concreteTailS_read rh grh column privateRates phys
        (x.1, x.2.1) (List.ofFn x.2.2) setupOut.wide.afterWideProbe tailMain midN midS pOut sOut mainRecs0
        wideOuts narSum setupOut.hpfxAfterSetup hMainReadPhys hWideReadPhys hNarReadPhys
    obtain ⟨cS, hSpS, hUsedS, _⟩ :=
      Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix _ _ _ _ hpfxS
    have hTot : (List.ofFn x.2.2).length = s.toAdmitted.before + s.toAdmitted.fresh := List.length_ofFn
    rw [hSpS, List.length_append] at hTot
    have hMainP := rMainPool_depth_le (u * v) (B column)
      hSc.hpos hSc.h64 (by have h := hSc.hdeg2Main; clear * - h; omega) hSc.hradMain
    have hPfxSD : (pfxOfTail rh grh (B column) (concreteTailS column privateRates phys) (x.1, x.2.1)).depth ≤
        s.toAdmitted.before + (rMainPool (u * v) (B column)).depth + sparseTailBudget column s.toAdmitted.fresh (u * v) := by
      unfold pfxOfTail
      have hInner : ∀ res', (rMainPool (u * v) (B column) |>.bind fun outM =>
          (concreteTailS column privateRates phys (res', outM)).bind fun t =>
            FairCursorLaw.mapped (.done ((res', outM), t)) id).depth ≤
          (rMainPool (u * v) (B column)).depth + sparseTailBudget column s.toAdmitted.fresh (u * v) := fun res' =>
        (Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column)) _
          (sparseTailBudget column s.toAdmitted.fresh (u * v)) (fun outM => by
            change ((concreteTailS column privateRates phys (res', outM)).bind fun t =>
              .done ((res', outM), t)).depth ≤ _
            rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
            exact hTailSDepth (res', outM)))
      have hOuter := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh (x.1, x.2.1)) _
        ((rMainPool (u * v) (B column)).depth + sparseTailBudget column s.toAdmitted.fresh (u * v)) hInner
      exact hOuter.trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_right hBeforeScr _)
    have hCapEq := Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add column (u * v)
    have hMainLeFresh : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
      have h1 : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans h16
      clear * - hMainP hCapEq h1; omega
    have hUsedLe := hUsedS.trans hPfxSD
    have hBudDef : sparseTailBudget column s.toAdmitted.fresh (u * v) =
        (s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth) / 2 := rfl
    clear * - hTot hUsedLe hMainLeFresh hBudDef
    omega
  -- Discharge `hProjMain`, `hProjWide`, `hProjGrp`, and `hEr1Take`!
  have hProjMain : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsMain st1.rowsMain =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        [setupOut.main.leafMain] := by
    rw [hOutsEq.1, hRowsMainEq]; rfl
  have hProjWide : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsWide st1.rowsWide =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        [setupOut.wide.leafWide] := by
    rw [hOutsEq.2.1, hRowsWideEq]; rfl
  have hProjGrp : Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload st1.outsGrp st1.rowsGrp =
      BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) := by
    have go : ∀ (os : List (Outcome (u * v) (Accepted (nGrp (u * v))))),
        Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload os (os.map literalOutcomeTree) =
        BitYPrivate.listTree (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
          (AcceptedFieldArchiveCm.accepted os) := by
      intro os; induction os with
      | nil => rfl
      | cons o tl ih =>
        cases o with
        | failed => simp [Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload, AcceptedFieldArchiveCm.accepted,
            literalOutcomeTree, ih]
        | factor _ _ => simp [Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload, AcceptedFieldArchiveCm.accepted,
            literalOutcomeTree, ih]
        | row a =>
          simp only [List.map_cons, AcceptedFieldArchiveCm.accepted, BitYPrivate.listTree,
            Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload, literalOutcomeTree]
          exact congrArg (T.pair _) ih
    rw [hRowsGrpEq, ← hOutsEq.2.2, go, st1.hAccGrp]
  have hEr1Take := hErCapsEv lo hi
    (hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos))).length
    mainRecs0 wideOuts narSum.firstMulti narSum.laterMulti narSum.report
    hMainRecsLen64 (fun r hr => (hFrameW r (hMainRecsSub r hr)).trans hMLeCap) hNarParCut
  have hWideLeadEqA : cWide.field.F (Fin.last cWide.field.d) = (setupOut.wide.PWide none).A := by
    have hF := setupOut.wide.hPWideForm none
    change setupOut.wide.leafWide.field (Fin.last _) = _; rw [← hF]
  exact assemble_stage34_bundle_from_anchor headBand A
    ⟨rfl, rfl⟩ ⟨hSeedsEq.1, hSeedsEq.2.1, hSeedsEq.2.2.1⟩ rfl rfl
    hRowCountEqHA rfl hRowsTake0
    h32Count hQuotaEv hPktFit hSparseMidS
    ⟨hMainBadProps.2.1, hMainBadProps.2.2.1, hMainBadProps.2.2.2⟩
    cWide ⟨hWideBadGeom.2.1, hWideBadGeom.2.2.1, hWideBadGeom.2.2.2.1, hWideReady, hWideGeomTight,
      hWideLeadEqA, hWideBadGeom.2.2.2.2.2.le⟩
    bookWideA hBookOutEqA hOrdCov hPaidMainRecs hRawA hMainRecsLenEq hMinLe64
    hProjMain hProjWide hProjGrp hEr1Take
    pOut sOut rfl rfl hMainReadPhys hWideReadPhys hNarReadPhys hTailSDepth
    (admitOnTail_of_opened s hadmit hScrRead setupOut (pOut, ((sOut, mainRecs0, wideOuts), narSum)) rfl)

/-! ### Section 4. `Stage34ConcreteInstFullPackage` & Final Public Exports -/

private theorem stage34_concrete_inst_full_package
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    Stage34ConcreteInstFullPackage rh grh := by
  intro target g room hSubdiv column privateRates z margin k padding
    zp zSmall mp mr hm10000 k15 hk hgen colEq colSlack privateSlack marginBase
    descEq auxColEq algColEq hclock
  obtain ⟨headBand, restBands, hDesc⟩ :=
    Wave3GConcreteGoldenStage1Cm.descending_nonempty room column descEq
  obtain ⟨wFirst, wGrouped, wPrelude, wFeed, rFirst, rGrouped, rPrelude, rFeed, hSt1Ev⟩ :=
    stage1_clearD_and_archives_eventual rh grh room column privateRates z margin k padding
      zp zSmall mp mr hm10000 k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock
  obtain ⟨wideWordCap0, hWWR0, hWWEv0⟩ :=
    wide_word_cap_eventual rh grh room column margin mp hm10000 colEq
  let wideWordCap : ℕ → ℕ := fun N => max (wideWordCap0 N) (2 * N.size)
  have hWWR : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N) :=
    (hWWR0.add ((Rate.c 2).left Rate.bits)).mono (Eventually.of_forall fun N _ => by
      dsimp only [wideWordCap]; omega)
  have hRowWCapR0 := rowWCap_rate0 room column margin mp hm10000 colEq
  have hMainKRate0 : Rate (X := fun _ => Unit) 0 (fun N _ => stage2MCap column privateRates margin k N) :=
    stage2MCap_rate0 room column privateRates z margin k zp colEq privateSlack marginBase
  have hDBPoly := (stage2_poly_caps_and_DB_eventual room column privateRates margin k colEq).2.2.2.2.2.2
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := by
    obtain ⟨hlow, _, _, _, _⟩ :=
      Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
    linarith
  have hAux13 : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]; linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hCutLeNEv : ∀ᶠ N : ℕ in atTop, FifthOwnRationalPopulation.rationalCutoff N ≤ N := by
    filter_upwards [
      rate_eventually_lt_two_pow_size ((Rate.c (X := fun _ => Unit) 2).left rationalCutoff_rate_1100),
      eventually_gt_atTop (0 : ℕ)] with N hLt hPos
    have h1 := hLt ()
    have hSzPos : 1 ≤ N.size := Nat.size_pos.mpr hPos
    have hPow : 2 ^ (N.size - 1) ≤ N := by
      by_contra h
      push Not at h
      have hLe : N.size ≤ N.size - 1 := Nat.size_le.mpr h
      omega
    have h2 : 2 ^ N.size = 2 * 2 ^ (N.size - 1) := by
      conv_lhs => rw [show N.size = (N.size - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  filter_upwards [
    Wave3GConcreteGoldenStage34InstCloseCm.goldenPhasePredicatesFull_bounds_eventual rh grh room
      column privateRates z margin k zp zSmall mp hm10000 colEq auxColEq privateSlack marginBase hclock,
    Wave3GConcreteGoldenStage34InstCloseCm.grouped_clean_shell_all_bands_eventual rh grh room
      column auxColEq hSubdiv,
    adaptiveBandAllowance_and_cutoffs_eventual (X := fun _ => Unit) rh grh room column privateRates
      z margin k zp mp mr hgen colEq auxColEq privateSlack marginBase hclock
      (fun _ _ => 0) (fun _ _ => 0) ((Rate.c 0).widen (by linarith)) (Rate.c 0) (by norm_num),
    narrow_band_scales_eventual room hSubdiv column colEq auxColEq,
    elementary_stage34_scales_eventual room column privateRates z margin k zp zSmall mp hm10000
      colEq privateSlack marginBase hclock wideWordCap hWWR,
    hDBPoly,
    alphabet_narrow_le_wideLower_eventual room column colEq,
    scratch_len_eventually_le k,
    hWWEv0,
    narrow_exec_side_conditions_eventual rh grh room column privateRates margin mp descEq auxColEq,
    narrow_bulkSpan_ge_4_and_lower_le_upper_eventual room column margin descEq,
    hSt1Ev,
    st1_literal_rows_and_key rh grh room column privateRates z margin k padding
      zp zSmall mp mr hm10000 k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock,
    stage1_pStock_left_eq_eventual rh grh room column privateRates z margin k padding
      zp zSmall mp mr hm10000 k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock,
    stage1_rowsGrp_literal_eventual rh grh room column privateRates margin k padding hk colEq auxColEq,
    stage2_literal_setting_ready_paid_eventual rh grh room column privateRates z margin k
      zp colEq privateSlack marginBase,
    stage2_mainOrigin_geometry_eventual rh grh room column privateRates z margin k
      zp colEq privateSlack marginBase,
    stage2_early_bill_with_fixed_eventual rh grh room column privateRates z margin k
      zp zSmall mp mr hgen colEq privateSlack marginBase hclock wFirst wGrouped wPrelude wFeed
      rFirst rGrouped rPrelude rFeed,
    wide_ready_and_paid_on_witness_eventual rh grh room column privateRates margin k mp hm10000 colEq,
    wide_queue_depth_and_good_eventual rh grh room column privateRates z margin k zp mp hm10000
      colEq auxColEq privateSlack marginBase hclock (stage2MCap column privateRates margin k) hMainKRate0,
    scan1_exact_bill_eventual rh grh room column privateRates z margin k zp zSmall mp mr hm10000
      hgen colEq privateSlack marginBase hclock wFirst wGrouped wPrelude wFeed
      rFirst rGrouped rPrelude rFeed wideWordCap hWWR,
    adaptiveBandReaders_mean_eventual rh grh room column privateRates,
    narrow_band_allowance_rate_eventual rh grh room hSubdiv column privateRates z margin k
      zp mp colEq auxColEq descEq privateSlack marginBase hclock
      (fun N =>
        let nMax := max (nMain N) (max (nWide (B column) N) (nGrp N))
        let tBits := max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10
        32 * N.size + (nMax + 6) * (16 * tBits + 16 * N.size + 60) + 200 + width BitYSetup.Field.fetch)
      (stage2MCap column privateRates margin k) wideWordCap hRowWCapR0 hMainKRate0 hWWR,
    erasure_caps_of_measured_eventual room column privateRates colEq marginBase
      (X := fun _ => Unit) (fun N _ => stage2MCap column privateRates margin k N) hMainKRate0,
    stage4_quota_on_witness_eventual rh grh room column privateRates z k zp colEq auxColEq
      privateSlack marginBase hclock,
    stage1234_fibre_bill_fits_publicBudget_eventual rh grh room hSubdiv column privateRates z margin k
      zp zSmall mp mr hm10000 hgen colEq privateSlack marginBase descEq auxColEq hclock
      wFirst wGrouped wPrelude wFeed rFirst rGrouped rPrelude rFeed wideWordCap hWWR,
    readRows_depth_le_mainCascadeCap_eventual rh grh room column privateRates z margin k
      zp colEq auxColEq privateSlack marginBase hclock,
    hCutLeNEv] with
    N hPhaseBounds hGrpShell hRecog16 hBandSc hElem hDB hNarLeWL hScratch hWW0 hNarSide hNarB4
    hSt1N hSt1Lit1 hSt1Lit2 hSt1Lit3 hS2Set hS2Geom hS2Early hWReadyPaid hWQueueGood hScan1Ev
    hBandMeanN hNarAllowN hErCapsN hQuotaN hBillN hReadDepthCap hCutLeN
  intro valid oddN roughN u v hu hv hN cop odd pos s hSc hEnvWide
  subst hN
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let firstJob0 := ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric headBand
  let cfg := masterAdaptiveCfg rh grh room column privateRates margin k s.toAdmitted.fresh
    odd pos s.hfit4 s.hgood firstJob0.lower firstJob0.upper
  let phys := adaptivePhysReaders cfg
  let wideRawOf := concreteWideRawOf (u * v) column
  refine ⟨firstJob0.lower, firstJob0.upper, phys, wideRawOf, ?_⟩
  intro rdr x hA afterA hadmit hfault hScrRead hunit hnoEarlySlot hNotCasc hNotAux setupOut hMatch hCleanGs
    job hJobEq hJobPaid
  obtain ⟨_, hRoughN, hPerFactor⟩ := hPhaseBounds
  obtain ⟨_, hPktFit, hJobAllEv, _⟩ := hPerFactor valid oddN roughN u v rfl odd pos s
  obtain ⟨job', hJobEq', hJobPaid', hJobD', hJobElig', hJobRows', hJobPlan', hJobSet'⟩ :=
    hJobAllEv firstJob0.lower firstJob0.upper x hA afterA hadmit hScrRead setupOut
  have hJobSame : job' = job := Option.some.inj (hJobEq'.symm.trans hJobEq)
  subst hJobSame
  have hHArowsLenLe : hA.rows.length ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
    obtain ⟨res', afterA', hscr', hhit⟩ := hadmit
    have hsame : (CofinalIdealPrivatePrefixCm.Result.complete hA, afterA) = (res', afterA') :=
      Option.some.inj (hScrRead.symm.trans hscr')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
    have hupper : CofinalPrivateFullQuotaOversampleCm.predicted
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
      rw [CofinalPrivateFullQuotaOversampleCm.charged_count]; exact hhit.2
    have hcompLen := CofinalPrivateFullQuotaOversampleCm.completed_count rh
      (Link1AcceptedClosure.production_character_grh grh) pos
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty hA hScrRead
    simp only [empty, List.length_nil, Nat.zero_add] at hcompLen
    exact hcompLen.trans hupper
  have hJobRowsLenLe : job'.rows.length ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
    have := congrArg List.length hJobRows'; simp only [List.length_map] at this; exact this.le.trans hHArowsLenLe
  have hJobDepthCap := hReadDepthCap u v rfl odd pos s hSc x hA afterA setupOut job'
    hJobPlan' hJobSet' hJobRowsLenLe hJobPaid'
  obtain ⟨st1_0⟩ := hSt1N u v rfl odd pos s hSc x hA afterA setupOut
  have hL1 := hSt1Lit1 u v rfl odd pos s hSc x hA afterA setupOut _ _ _ _ st1_0
  have hL2 := hSt1Lit2 u v rfl odd pos s hSc x hA afterA setupOut _ _ _ _ st1_0
  have hL3 := hSt1Lit3 u v rfl odd pos s hSc x hA afterA setupOut _ _ _ _ st1_0
  have hElemUV :
      1 < u * v ∧ 64 ≤ (u * v).size ∧ MMain (u * v) ≤ u * v ∧ MWide (B column) (u * v) ≤ u * v ∧
      MGrp (u * v) ≤ u * v ∧ 1 ≤ nMain (u * v) ∧ 1 ≤ nWide (B column) (u * v) ∧ 1 ≤ nGrp (u * v) ∧
      2 * (nMain (u * v) + 2) ≤ (u * v).size ∧ 2 * (nWide (B column) (u * v) + 2) ≤ (u * v).size ∧
      2 * (nGrp (u * v) + 2) ≤ (u * v).size ∧ 1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      1 ≤ 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ∧
      64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) ∧
      WideAuxNumericScheduleCm.rationalCutoff (wideRates column margin) (u * v)
          (nWide (B column) (u * v) + 2) ≤ wideTop (u * v) ∧
      wideTop (u * v) ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      (∀ R ∈ (WideAuxNumericScheduleCm.schedule (wideRates column margin) (u * v)
          (nWide (B column) (u * v) + 2) (MWide (B column) (u * v))).first ::
          (WideAuxNumericScheduleCm.schedule (wideRates column margin) (u * v)
            (nWide (B column) (u * v) + 2) (MWide (B column) (u * v))).tail,
        R.width ≤ LateUniformProbeFamily.width (u * v)) ∧
      bandItemsCap privateRates (stage2MCap column privateRates margin k) wideWordCap (u * v)
        column.descending.length ≤ 2 * (u * v) ∧
      3 * (u * v).size ^ 2 ≤ stage2FrameCap (u * v)
        (stage2ConcreteW column privateRates margin k (u * v) pos) (stage2ArchWCap (u * v)) 0 0 0 ∧
      8 * (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates)).size + 20 ≤
        stage2FrameCap (u * v)
          (stage2ConcreteW column privateRates margin k (u * v) pos) (stage2ArchWCap (u * v)) 0 0 0 := by
    simpa only [dite_eq_left pos] using hElem
  exact build_stage34_bundle_at_point rh grh room column privateRates z margin k marginBase descEq
    wFirst wGrouped wPrelude wFeed wideWordCap odd pos s hSc hEnvWide
    (hRoughN roughN) hCutLeN (hGrpShell oddN roughN) hPktFit
    (hRecog16.2.2 u v odd pos rfl s).1 hRecog16.1 hBandSc hElemUV hDB hNarLeWL hScratch
    ⟨le_max_right _ _, fun Q r xs hQ hR hC hB p bits tail w hPS hT =>
      let h := hWW0 Q r xs hQ hR hC hB p bits tail w hPS hT
      ⟨h.1.trans (le_max_left _ _), fun lo' hi' => (h.2 lo' hi').trans (le_max_left _ _)⟩⟩
    (hNarSide pos) (hNarB4.2 pos) headBand restBands hDesc x hA afterA hadmit hfault hScrRead
    hunit hnoEarlySlot setupOut hMatch hCleanGs hNotCasc hNotAux job' hJobDepthCap
    ⟨hJobEq', hJobPaid', hJobD', hJobElig', hJobRows', hJobPlan', hJobSet'⟩
    st1_0 ⟨hL1.1, hL1.2.1, hL3, hL1.2.2.2.1, hL1.2.2.2.2.1, hL1.2.2.2.2.2.2.2.2.2, hL2.1, hL2.2.1, hL2.2.2⟩
    (hS2Set u v rfl odd pos s x hA afterA setupOut)
    (fun st1 => hS2Geom u v rfl odd pos s x hA afterA setupOut hMatch _ _ _ _ st1)
    hS2Early hWReadyPaid (hWQueueGood oddN roughN u v odd pos rfl s hEnvWide)
    hScan1Ev
    (fun y aN i => hBandMeanN u v rfl s.toAdmitted.fresh
      (canonicalBandStepSpecOf rh grh column privateRates margin pos) y aN i)
    (fun idx mainAll past front b hPred hMLen hULen hTLen =>
      hNarAllowN u v odd pos rfl s idx setupOut.groupedPool.aTailGrp.length
        setupOut.groupedPool.gs setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
        mainAll past front b hPred hMLen hULen hTLen)
    (hErCapsN ()) hQuotaN hBillN

/-- Exported `SubdividedGoldenIdealFloorData rh grh` for Release 6.0.0. -/
theorem subdivided_ideal_floor_data
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    SubdividedGoldenIdealFloorData rh grh :=
  subdivided_ideal_floor_data_of_stage34_inst_full rh grh
    (stage34_concrete_inst_full_package rh grh)

/-- Exported Conditional Coppersmith ($C_m$) theorem for Release 6.0.0. -/
theorem completeFactorisation_coppersmith_conditional :
    RiemannHypothesis → PaperTheorem.PrimitiveDirichletGRH → ChallengeShapeAudit.CoppersmithGoal :=
  fun rh grh => coppersmithGoal_of_stage34_inst_full rh grh
    (stage34_concrete_inst_full_package rh grh)

end Wave3GConcreteGoldenMasterCloseFinalNeonTopCm

#print axioms Wave3GConcreteGoldenMasterCloseFinalNeonTopCm.subdivided_ideal_floor_data
#print axioms Wave3GConcreteGoldenMasterCloseFinalNeonTopCm.completeFactorisation_coppersmith_conditional
