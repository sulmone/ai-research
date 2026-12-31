/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAdmittedUnpackCm
public import Wave3GConcreteGoldenStage1BaseCm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenStage3ExecPackCm_draft
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import Wave3GConcreteGoldenExecInstCm_draft
public import WideContextFromSlotCm
public import PeelingSubdivisionCm
public import BitOrderedBaseSeed
public import GroupedAuxTargetLossCm
public import NarrowScheduledGroupedMissCm
public import NarrowNativeShellGroupedCm
public import CofinalOversampleSelectedPlanCm
public import CofinalAdmittedArithmeticCm
public import Batteries.Tactic.OpenPrivate
import all BitOrderedBaseSeed
public import Wave3GConcreteOpeningWiringCm
import all Wave3GConcreteOpeningWiringCm
public import Wave3GAuxOneSlotAndProbeCm
import all Wave3GAuxOneSlotAndProbeCm
public import Wave3GAuxSourcePopulation
import all Wave3GAuxSourcePopulation
public import FixedCofinalParametersCm
import all FixedCofinalParametersCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all RationalBandSpecsCm
import all CofinalExecutablePlanCm
import all CofinalWideUniformDemandAppendCm
import all PrivateThenSetupCm
import all RelaxedTerminalReaderCm
import all CompactFactorReturnCm
import all CofinalHistoryResidentMountCm
import all CofinalMainSignedSchedulerCm
import all CofinalGroupedAndWideCm
import all GroupedAuxAfterMainCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all Wave3GConcreteGoldenStage1BaseCm
import all Wave3GConcreteGoldenOddNarrowReachCm
import all CofinalNativePrivateLandingCm
import all CofinalSplitPrivateColumnPlanCm
import all CompactSourceTemplateCm
import all NarrowOddHitSelectCm
import all RetimedMainSigmaNumbersCm
import all FullPrivateParityCm

public section

/-! Stage 1 -> Stage 2 -> Stage 3 -> Stage 4 Closure & `.auxiliary` `rGroupedPool`
Clean-Word Split (`Wave3GConcreteGoldenStage34InstCloseCm`):

1. **Peeling-Chain Subdivision & `selected_subdivided`**:
   - Refines any `Room target g` via `PeelingSubdivisionCm.restrict_band` (`refineRoom`) without
     altering `narrow`, `common`, `auxiliaryCount`, `algebraic`, `margin`, or `reserve`, ensuring
     every `step ∈ room.chain` simultaneously satisfies:
     `(step.upper : ℝ) - step.lower ≤ room.margin / 8`,
     `(step.upper : ℝ) - step.lower ≤ (room.common : ℝ) - room.narrow`, and
     `(step.upper : ℝ) - step.lower + Coppersmith.eta_copp ≤ 3 / 10`.
   - `selected_subdivided` produces the cofinal plan tuple `(target, g, room, column, privateRates,
     ζ, margin, k, padding)` with `RoomSubdivided room`.

2. **`.auxiliary` `rGroupedPool` Clean-Word Split (`1 / 20 + 1 / 40 + 1 / 40 = 1 / 10`, Zero Reordering!)**:
   - Upgrades `concreteAuxBad` to `concreteAuxBadFull` splitting
     `Wave3GConstantBatch.phasePrice .auxiliary = 1 / 10` into:
     - `1 / 20` for Wide short-erasure (`goldenWideShort`),
     - `1 / 40` for GroupedAux clean-anchor-shell fault (`groupedCleanShellBad` on
       `pfxGroupedPool` + `rGroupedPool` in its exact physical Stage-1 position), and
     - `1 / 40` for multi-band Narrow `reportGap` fault (`narrowReportGapBad` at per-band
       threshold `1 / (40 * (column.descending.length + 1))`).
   - Proves `concreteAuxBadFull_room_eventual` unconditionally under room hypotheses and
     `not_concreteAuxBadFull_unpack` delivering BOTH `¬ rawBadGs setupOut.groupedPool.gs` AND
     per-band `reportGap = false` -> `LaterBandTargetLatchCm.missed report = false` &
     `32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count`.

3. **Concrete Analytic Grouped-Pool All-Bands Clean-Shell Bound (`grouped_clean_shell_all_bands_eventual`)**:
   - Uses `NarrowNativeShellGroupedCm.selected`, `BitOrderedBaseSeed.seed`,
     `NarrowScheduledCapsCm.band_debt`, `GroupedAuxCensoredMissCm.address`,
     `Wave3GMainTerminalGuard.rejection`, and `GroupedAuxTargetLossCm.eventual_groups` (at `K = 5`,
     union-bounded over all rough primes `pTag ∈ [alphabet kappa_u step.lower N,
     alphabet kappa_u step.upper N]` and all `step ∈ room.chain`) to prove
     `(rGroupedPool column N).mean (fun gs => indicator (rawBadGroupedCleanShell ... gs)) ≤ 1 / 40`
     eventually on actual accepted grouped auxiliary fields `leaf ∈ groupedAcceptedFields N (nGrp N) gs`!

4. **End-to-End Stage 1 (`clearSourceD`) -> Stage 2 (`Stage2ReadyCm`) -> Stage 3 (`OddNarrowReachCm`)
   -> Stage 4 (`ExecInstCm` with fixed `ReadyPeelFits`) -> `GoldenIdealFloorData` & `CoppersmithGoal`**:
   - Proves `configured_nonD_eq_setup` bridging `FreshSetupBootCm.configured` + `clearSourceD` to
     `compactIn_of_outPrelude_clearD` and `stage2_concrete_exec_from_prelude_clearD`.
   - Defines `OddNarrowConcretePackage` and proves `stage34_concrete_inst_of_odd_narrow` closing
     `Stage34ConcreteInstFullPackage rh grh`, `SubdividedGoldenIdealFloorData rh grh`, and
     `ChallengeShapeAudit.CoppersmithGoal` with ZERO `sorry`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage34InstCloseCm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.Private.Entry (Setting)
open TreeIO (tape state width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
open Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales (alphabet height)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open RationalBandSpecsCm (value encode value_encode carries)
open CofinalCommonBaseCm (widened carriesWithBase)
open CofinalExecutablePlanCm (withSlack)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open RamifiedTranslation (A)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open PrivateVirtualUniform (prob indicator)
open CofinalIdealWinningFloorCm (Seeded readEvent)
open BatchStageTraceCm (Phase)
open CofinalOversampleProductionObservedCm
  (checked failed earlyPrivateWinner returnedWinner source privateOut)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open Wave3GRealizedCRTViewCm (FibrePackage)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open CofinalWinningDriverCm (Tape receipt canContinue)
open BitYSetup.Field (OutcomeR Strong baseForm)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup idealFloorData_of_concrete_setup)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups probeFuel
   pfxScreens pfxOfTail pfxMainProbe pfxGroupedPool pfxGroupedProbe pfxWideProbe pfxWidePool
   pfxAfterSetup rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
   tailGroupedPool tailGroupedProbe tailWidePool tailWideProbe
   badMainProbe badGroupedProbe badWideProbe
   setupCoinsCap SetupScales MainStageOpened GroupedPoolOpened GroupedProbeOpened
   WideStageOpened SetupOpened groupOutcomes groupedAcceptedFields wideAcceptedField)
open private postMain_subStage_bound rMainPool_depth_le rGroupedPool_depth_le
  rWidePool_depth_le rMainProbe_depth_le from Wave3GConcreteOpeningWiringCm
open private slot_exponential_aux from Wave3GAuxOneSlotAndProbeCm
open private height_sq from Wave3GAuxSourcePopulation
open private at_most_one from FixedCofinalParametersCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open Wave3GConcreteGoldenStage1Cm
  (setupBadStrict setupBad_imp_strict setupBadStrict_room_eventual
   not_setupBadStrict_concrete_unpack
   splitQuery stockAuxPlan SplitAuxDecodeHyp Stage1ProbeBudgets
   stage1ProbeBudgets_of_poly_A Stage1Point)
open Wave3GConcreteGoldenStages23Cm
  (SetupOut cleanExcl admitOnTail admitOnTail_cover pfxWidePool_depth_le
   goldenWidePool wideGoodGuarded goldenWideShort goldenNarrowMiss
   goldenCascadeBad goldenCascadeBad_room_eventual not_goldenCascadeBad_unpack
   WidePoolOut Stage23Executed golden_stage3_quota_and_no_miss)
open Wave3GConcreteGoldenStage2InstCm
  (concreteMainJobOf concreteMainJobOf_eventual Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2_hybrid_ready_paid stage2_SUW_rates stage2Top_rate stage2Top_within_launch
   lapOverheadCap_rate stage2_row_work_sum_le stage2_total_work_rate_oversampled_full
   stage2FrameCap stage2FrameCap_rate preludeSetupBank initialSeedFirst
   compactIn_of_outPrelude_clearD stage2_concrete_exec_from_prelude_clearD
   stage2_fibre_replay_clearD)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   concreteWideGood wideBudgetThird narrowTailBudget narrowBandBudget
   guardDepth guardDepth_depth_le guardDepth_eq
   guardBandReader guardBandReader_depth_le guardBandReader_mean_le guardBandReader_eq
   reader_depth_bind_reachable fields_depth_eq fields_reachable wideEnvPos_eventual
   guardedWideMidStep guardedWideNextLeaf guardedNarrowTail)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm
  (sparseTailBudget concreteSparseBad concreteSparseBad_room_eventual
   sparsePacketLen_fits_sparseTailBudget_eventual not_concreteSparseBad_unpack
   concreteFamilyOfOpened concreteKeepFn concreteMergedBook
   SetupProposalsMatched concreteRecipeSlots concreteFieldsOfOpened
   concreteFields_quota_eventual
   concrete_rough_below_rationalCutoff_eventual)
open Wave3GConcreteGoldenOddNarrowReachCm
  (TwoPassOddNarrowData buildOddNarrowReach twoPass_oddNarrow_exec_and_finished
   returned_oddNarrow_stage4_ports oddNarrow_scheduled_band_rate oddNarrow_reach_work_rate
   oddNarrow_room_paying_eventual NarrowMultiCertFields narrowMultiCert_from_commit_and_reports
   buildPostNarrowSnapshot postNarrowSurveyLimit buildPostNarrowSurveyFit
   buildPostNarrowFieldTrace BandReadOut NarrowAfterWideOut narrowAfterWide
   narrowAfterWide_depth_le narrowAfterWide_read_coins
   missed_eq_false_iff commitQueue_missed_false_of_all_some
   narrowBand_no_miss_of_same_word_clean)
open Wave3GConcreteGoldenStage3ExecPackCm
  (Stage34RawReaders PhysicalStage34Readers SetupTailOut NarrowTailOut
   concreteTailN concreteTailS concreteWideMidStep concreteStage34RawReaders
   concreteWideMidStep_read pfxOfTail_concreteTailN_read pfxOfTail_concreteTailS_read
   Stage12ToStage3Bridge build_postStage2Stage3Inputs stage3_exec_from_stage12
   stage3_exec_to_mixed stage23_fibre_executed_replay)
open Wave3GConcreteGoldenStage4ExecPackCm
  (golden_stage4_work_fits_publicBudget_at_rate
   ExactMemberStage4Inputs ConcreteStage4WitnessPack stage4_witness_pack_fibrePackage)
open Wave3GConcreteGoldenExecInstCm
  (ReadyPeelFits concretePeelLimit concretePeelLimit_fits
   ConcreteMainOriginCert ConcreteWideItemsCert wideItemsCert_of_book ConcreteNarrowMultiCert
   buildStage4ConcreteLedger Stage34ExecInstBundle buildConcreteStage4WitnessPack
   stage34_exec_inst_fibrePackage)
open scoped Classical Topology Polynomial

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 180000
set_option linter.style.haveILetI false

private theorem reader_read_exists_of_depth {α : Type*} (r : Reader α) (bs : List Bool)
    (h : r.depth ≤ bs.length) : ∃ a rem, r.read bs = some (a, rem) := by
  induction r generalizing bs with
  | done a => exact ⟨a, bs, rfl⟩
  | draw l r' ihl ihr =>
    cases bs with
    | nil => simp [Reader.depth] at h
    | cons b rest =>
      simp only [Reader.depth, List.length_cons] at h
      cases b with
      | false => exact ihl rest (by omega)
      | true => exact ihr rest (by omega)

private theorem exactBits_read_len : ∀ (m : ℕ) (bits word rest : List Bool),
    (Wave3GAuxOneSlotAndProbeCm.exactBits m).read bits = some (word, rest) →
    word.length = m
  | 0, _, _, _, h => by
    simp only [Wave3GAuxOneSlotAndProbeCm.exactBits, Reader.read, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | m + 1, [], _, _, h => by simp [Wave3GAuxOneSlotAndProbeCm.exactBits, Reader.read] at h
  | m + 1, b :: bs, word, rest, h => by
    cases b <;>
      · simp only [Wave3GAuxOneSlotAndProbeCm.exactBits, Reader.read] at h
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at h
        obtain ⟨w', rem', hw', hdone⟩ := h
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
        rw [← hdone.1, List.length_cons, exactBits_read_len m bs w' rem' hw']

/-! ## Section 1. Peeling-Chain Subdivision & `selected_subdivided` -/

section PeelingSubdivision

private theorem peelingChain_end_ge {B m u v : ℝ} :
    ∀ (ys : List PeelingStepR),
      PeelingChainValidAt B kappa_u eta_copp m ys u v → u ≤ v
  | [], h => le_of_eq h
  | _ :: tl, ⟨hStart, hStep, hRest⟩ =>
      (hStart.symm.trans_lt hStep.2.1).le.trans (peelingChain_end_ge tl hRest)

/-- Every step `t` in a valid peeling chain on `[u, v]` satisfies `u ≤ t.lower < t.upper ≤ v`
and `PeelingStepValidAt B kappa_u eta_copp m t.real`. -/
theorem peelingChain_steps_valid {B m u v : ℝ} :
    ∀ (xs : List RationalPeelingPlanCm.Step),
      PeelingChainValidAt B kappa_u eta_copp m (xs.map RationalPeelingPlanCm.Step.real) u v →
      ∀ t ∈ xs,
        u ≤ (t.lower : ℝ) ∧
        (t.lower : ℝ) < (t.upper : ℝ) ∧
        (t.upper : ℝ) ≤ v ∧
        PeelingStepValidAt B kappa_u eta_copp m t.real
  | [], _, _, ht => nomatch ht
  | s :: rest, ⟨hStart, hValid, hTail⟩, t, ht => by
      have hStartEq : u = (s.lower : ℝ) := hStart.symm
      have hSLt : (s.lower : ℝ) < (s.upper : ℝ) := hValid.2.1
      rcases List.mem_cons.mp ht with rfl | hMem
      · refine ⟨le_of_eq hStartEq, hSLt, ?_, hValid⟩
        exact peelingChain_end_ge (rest.map RationalPeelingPlanCm.Step.real) hTail
      · obtain ⟨hLo, hLt, hHi, hVal⟩ := peelingChain_steps_valid rest hTail t hMem
        have hULo : u ≤ (s.upper : ℝ) := (hStartEq.trans_lt hSLt).le
        exact ⟨hULo.trans hLo, hLt, hHi, hVal⟩

private theorem concat_peelingChain {B m u v w : ℝ} {xs ys : List PeelingStepR}
    (hx : PeelingChainValidAt B kappa_u eta_copp m xs u v)
    (hy : PeelingChainValidAt B kappa_u eta_copp m ys v w) :
    PeelingChainValidAt B kappa_u eta_copp m (xs ++ ys) u w := by
  induction xs generalizing u with
  | nil =>
    change u = v at hx
    subst hx
    exact hy
  | cons _ _ ih =>
    exact ⟨hx.1, hx.2.1, ih hx.2.2⟩

private theorem grid_capped {B m : ℝ} (s : RationalPeelingPlanCm.Step)
    (mp : 0 < m) (top : (s.upper : ℝ) ≤ 103 / 100)
    (old : PeelingStepValidAt B kappa_u eta_copp m s.real)
    (stride : ℚ) (pos : 0 < (stride : ℝ)) :
    ∀ (n : ℕ) (u : ℚ), (s.lower : ℝ) ≤ u → (u : ℝ) + n * stride ≤ s.upper →
      ∃ xs : List RationalPeelingPlanCm.Step,
        PeelingChainValidAt B kappa_u eta_copp m
          (xs.map RationalPeelingPlanCm.Step.real) u ((u : ℝ) + n * stride) ∧
        ∀ t ∈ xs, (t.upper : ℝ) - t.lower = stride ∧ t.anchor = s.anchor := by
  intro n
  induction n with
  | zero =>
    intro u _ _
    exact ⟨[], by simp [PeelingChainValidAt], by simp⟩
  | succ n ih =>
    intro u lower upper
    let v : ℚ := u + stride
    have hv : (v : ℝ) = (u : ℝ) + stride := by simp [v]
    have endpoint : (v : ℝ) + n * stride = (u : ℝ) + (n + 1 : ℕ) * stride := by
      rw [hv, Nat.cast_succ]; ring
    have mid : (v : ℝ) ≤ (s.upper : ℝ) := by
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le
      linarith only [h, endpoint, upper]
    have uv : (u : ℝ) < v := by linarith only [hv, pos]
    obtain ⟨xs, chain, edges⟩ := ih v (lower.trans uv.le) (endpoint.trans_le upper)
    refine ⟨⟨u, v, s.anchor⟩ :: xs, ?_, ?_⟩
    · rw [← endpoint]
      exact ⟨rfl, PeelingSubdivisionCm.restrict_band mp top old lower uv mid, chain⟩
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨by linarith only [hv], rfl⟩
      · exact edges t rest

/-- Subdivide a single peeling step `s` to width `≤ min (m / 8) cap` while preserving `m`. -/
theorem subdivide_step_capped {B m cap : ℝ} (s : RationalPeelingPlanCm.Step)
    (mp : 0 < m) (mc : m ≤ 1) (hcap : 0 < cap)
    (top : (s.upper : ℝ) ≤ 103 / 100)
    (old : PeelingStepValidAt B kappa_u eta_copp m s.real) :
    ∃ xs : List RationalPeelingPlanCm.Step,
      PeelingChainValidAt B kappa_u eta_copp m
        (xs.map RationalPeelingPlanCm.Step.real) s.lower s.upper ∧
      ∀ t ∈ xs,
        (t.upper : ℝ) - t.lower ≤ m / 8 ∧
        (t.upper : ℝ) - t.lower ≤ cap ∧
        (t.upper : ℝ) - t.lower + eta_copp ≤ 3 / 10 ∧
        t.anchor = s.anchor := by
  let w := min (m / 8) cap
  have hwp : 0 < w := lt_min (by positivity) hcap
  have positive : (s.lower : ℝ) < s.upper := old.2.1
  obtain ⟨n, big⟩ := exists_nat_gt (((s.upper : ℝ) - s.lower) / w)
  let count := n + 1
  let stride := (s.upper - s.lower) / (count : ℚ)
  have cp : 0 < (count : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have cast : (stride : ℝ) = ((s.upper : ℝ) - s.lower) / count := by simp [stride]
  have sp : 0 < (stride : ℝ) := by rw [cast]; exact div_pos (sub_pos.mpr positive) cp
  have smallW : (stride : ℝ) ≤ w := by
    rw [cast, div_le_iff₀ cp]
    have bought := (div_lt_iff₀ hwp).mp big
    dsimp only [count]
    push_cast
    nlinarith only [bought, hwp]
  have smallM : (stride : ℝ) ≤ m / 8 := smallW.trans (min_le_left _ _)
  have smallC : (stride : ℝ) ≤ cap := smallW.trans (min_le_right _ _)
  have endpoint : (s.lower : ℝ) + count * stride = (s.upper : ℝ) := by
    rw [cast]; field_simp [cp.ne']; ring
  obtain ⟨xs, chain, edges⟩ := grid_capped s mp top old stride sp count s.lower le_rfl endpoint.le
  refine ⟨xs, endpoint ▸ chain, ?_⟩
  intro t mem
  obtain ⟨hw, anchor⟩ := edges t mem
  have eta : eta_copp ≤ (1251 : ℝ) / 10000 := by
    unfold eta_copp; linarith only [b_copp_bounds.2, a_copp_bounds.1]
  exact ⟨hw.trans_le smallM, hw.trans_le smallC, by linarith only [hw, smallM, mc, eta], anchor⟩

/-- Refine an entire valid peeling chain on `[u, 103 / 100]` to step width `≤ min (m / 8) cap`. -/
theorem refine_chain_capped {B m cap u : ℝ} {xs : List RationalPeelingPlanCm.Step}
    (mp : 0 < m) (mc : m ≤ 1) (hcap : 0 < cap)
    (chain : PeelingChainValidAt B kappa_u eta_copp m
      (xs.map RationalPeelingPlanCm.Step.real) u (103 / 100)) :
    ∃ ys : List RationalPeelingPlanCm.Step,
      PeelingChainValidAt B kappa_u eta_copp m
        (ys.map RationalPeelingPlanCm.Step.real) u (103 / 100) ∧
      ∀ t ∈ ys,
        (t.upper : ℝ) - t.lower ≤ m / 8 ∧
        (t.upper : ℝ) - t.lower ≤ cap ∧
        (t.upper : ℝ) - t.lower + eta_copp ≤ 3 / 10 := by
  have tops : ∀ t ∈ xs, (t.upper : ℝ) ≤ 103 / 100 :=
    fun t ht => (peelingChain_steps_valid xs chain t ht).2.2.1
  induction xs generalizing u with
  | nil => exact ⟨[], chain, by simp⟩
  | cons s rest ih =>
    obtain ⟨start, valid, tail⟩ := chain
    obtain ⟨first, firstChain, firstEdges⟩ :=
      subdivide_step_capped s mp mc hcap (tops s List.mem_cons_self) valid
    obtain ⟨more, moreChain, moreEdges⟩ :=
      ih tail (fun t ht => tops t (List.mem_cons_of_mem _ ht))
    refine ⟨first ++ more, ?_, ?_⟩
    · rw [List.map_append, ← start]
      exact concat_peelingChain firstChain moreChain
    · intro t mem
      rcases List.mem_append.mp mem with h1 | h2
      · obtain ⟨e1, e2, e3, _⟩ := firstEdges t h1
        exact ⟨e1, e2, e3⟩
      · exact moreEdges t h2

/-- Subdivision predicate on `Room target g`: every step has width `≤ room.margin / 8`
(for `NarrowScheduledCapsCm.band_debt`), width `≤ room.common - room.narrow`
(so `2 * W - u ≤ B column ≤ B column + margin / 8` for `oddNarrow_scheduled_band_rate`), and
`width + eta_copp ≤ 3 / 10` (for `NarrowNativeShellGroupedCm.selected`). -/
@[expose] def RoomSubdivided {target : ℝ} {g : ℕ} (room : Room target g) : Prop :=
  ∀ step ∈ room.chain,
    (step.upper : ℝ) - step.lower ≤ room.margin / 8 ∧
    (step.upper : ℝ) - step.lower ≤ (room.common : ℝ) - room.narrow ∧
    (step.upper : ℝ) - step.lower + eta_copp ≤ 3 / 10

private theorem snoc_forall₂ {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {a : α} {b : β}
    (h : List.Forall₂ R xs ys) (hab : R a b) :
    List.Forall₂ R (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hd _ ih => exact .cons hd ih

private theorem reverse_forall₂ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    simp only [List.reverse_cons]
    exact snoc_forall₂ ih hd

/-- Subdivide any `r0 : Room target g` into `r : Room target g` satisfying `RoomSubdivided r`
while keeping `narrow`, `common`, `auxiliaryCount`, `algebraic`, `margin`, and `reserve` identical! -/
def refineRoom {target : ℝ} {g : ℕ} (r0 : Room target g) :
    { r : Room target g //
      RoomSubdivided r ∧
      r.narrow = r0.narrow ∧
      r.common = r0.common ∧
      r.auxiliaryCount = r0.auxiliaryCount ∧
      r.algebraic = r0.algebraic ∧
      r.margin = r0.margin ∧
      r.reserve = r0.reserve ∧
      r.parameters.base = r0.parameters.base ∧
      r.parameters.slack = r0.parameters.slack ∧
      r.parameters.auxiliaryCount = r0.parameters.auxiliaryCount ∧
      r.parameters.algebraic = r0.parameters.algebraic } :=
  have hChainNe : r0.chain ≠ [] := by
    intro hNil
    have hVal := r0.valid
    rw [hNil, List.map_nil] at hVal
    change (r0.narrow : ℝ) = 103 / 100 at hVal
    linarith [r0.wider, r0.commonCap, hVal]
  have hMarginHalfEta : 2 * r0.margin ≤ eta_copp := by
    cases hEq : r0.chain with
    | nil => exact (hChainNe hEq).elim
    | cons hd tl =>
      have hVal := r0.valid
      rw [hEq, List.map_cons] at hVal
      obtain ⟨_, ⟨_, _, _, al, ah, _⟩, _⟩ := hVal
      change ((r0.narrow : ℝ) - eta_copp) + r0.margin ≤ hd.real.a1 at al
      change hd.real.a1 + r0.margin ≤ (r0.narrow : ℝ) at ah
      linarith only [al, ah]
  have hEta13 : eta_copp ≤ 13 / 100 := by
    linarith only [eta_add_a, a_copp_bounds.1, b_copp_bounds.2]
  have hEtaLow : (1 / 8 : ℝ) ≤ eta_copp := by
    linarith only [eta_add_a, a_copp_bounds.2, b_copp_bounds.1]
  have hMarginLe1 : r0.margin ≤ 1 := by linarith [hMarginHalfEta, hEta13]
  have hGapPos : 0 < (r0.common : ℝ) - r0.narrow := sub_pos.mpr r0.wider
  let subEx := refine_chain_capped r0.marginPos hMarginLe1 hGapPos r0.valid
  let ys := Classical.choose subEx
  have hYs := Classical.choose_spec subEx
  have hB0 : 0 ≤ r0.narrow := by
    have hB0R : (0 : ℝ) ≤ r0.narrow := (b_copp_pos.trans r0.narrowLower).le
    exact_mod_cast hB0R
  have hB1 : r0.narrow ≤ 1 := by
    have hB1R : (r0.narrow : ℝ) ≤ 1 := r0.wider.le.trans (r0.commonCap.trans (by norm_num))
    exact_mod_cast hB1R
  have hAlgPos : (0 : ℝ) < r0.algebraic := by
    linarith only [r0.algebraicLow, r0.narrowLower, b_copp_bounds.1, hEta13]
  have hA0 : 0 ≤ r0.algebraic := by exact_mod_cast hAlgPos.le
  have hAuxPos : (0 : ℝ) < r0.auxiliaryCount := by
    linarith [r0.countLow, hMarginHalfEta, hEtaLow]
  have hA1 : r0.algebraic ≤ 1 := by
    have h1 : (r0.algebraic : ℝ) ≤ 1 := by
      linarith only [r0.algebraicHigh, hAuxPos, r0.wider, r0.commonCap, r0.marginPos]
    exact_mod_cast h1
  let psEx := RationalBandSpecsCm.schedule hB0 hB1 hA0 hA1 r0.marginPos le_rfl hYs.1
  let ps := Classical.choose psEx
  have hPs : List.Forall₂ (carries r0.narrow r0.algebraic) ys ps := Classical.choose_spec psEx
  let newParams : Parameters :=
    { r0.parameters with
      descending := ps.reverse.map (widened r0.parameters.base) }
  have hEncoded : List.Forall₂
      (carriesWithBase r0.narrow r0.algebraic newParams.base) ys.reverse newParams.descending := by
    change List.Forall₂ (carriesWithBase r0.narrow r0.algebraic r0.parameters.base)
      ys.reverse (ps.reverse.map (widened r0.parameters.base))
    have hRev := reverse_forall₂ hPs
    generalize ys.reverse = as at hRev ⊢
    generalize ps.reverse = bs at hRev ⊢
    induction hRev with
    | nil => exact .nil
    | @cons step spec _ _ head _ ih => exact .cons ⟨spec, head, rfl⟩ ih
  let rNew : Room target g :=
    { parameters := newParams
      narrow := r0.narrow
      common := r0.common
      auxiliaryCount := r0.auxiliaryCount
      algebraic := r0.algebraic
      margin := r0.margin
      reserve := r0.reserve
      chain := ys
      narrowLower := r0.narrowLower
      wider := r0.wider
      commonCap := r0.commonCap
      marginPos := r0.marginPos
      reservePos := r0.reservePos
      valid := hYs.1
      baseValue := r0.baseValue
      countValue := r0.countValue
      algebraicValue := r0.algebraicValue
      countLow := r0.countLow
      countHigh := r0.countHigh
      algebraicLow := r0.algebraicLow
      algebraicHigh := r0.algebraicHigh
      encoded := hEncoded
      contained := r0.contained
      room := r0.room
      rate := r0.rate }
  ⟨rNew, ⟨hYs.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Subdivided oversampled plan selector: produces the exact cofinal plan tuple of
`CofinalOversampleSelectedPlanCm.selected` together with `RoomSubdivided room`! -/
theorem selected_subdivided (ε : ℝ) (positive : 0 < ε) :
    ∃ (target : ℝ) (g : ℕ) (room : Room target g) (column privateRates : Parameters)
      (ζ margin : ℚ) (k padding : ℕ),
      RoomSubdivided room ∧
      0 < (ζ : ℝ) ∧ (ζ : ℝ) ≤ 1 / 4000 ∧ (ζ : ℝ) / 32 ≤ ε / 2 ∧
      0 < (margin : ℝ) ∧ (margin : ℝ) ≤ room.reserve ∧ 15 ≤ k ∧
      k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding ∧ gen k = g ∧
      value column.base = room.common ∧ value column.slack = ζ ∧ value privateRates.slack = ζ ∧
      (value column.base : ℝ) < value privateRates.base ∧
      2 * (value privateRates.base : ℝ) + (ζ : ℝ) < coefficient k ∧
      coefficient k < C_m + ε / 4 ∧
      column.descending = room.parameters.descending ∧
      column.auxiliaryCount = room.parameters.auxiliaryCount ∧
      column.algebraic = room.parameters.algebraic := by
  obtain ⟨target, g, room0, z, margin, z0, z1, _, _, _tp, te, zp, zs, zfit, mp, mr0, _, _, _, _, _, _⟩ :=
    CofinalSelectedNativePlanCm.select ε positive
  let ref := refineRoom room0
  let room := ref.1
  obtain ⟨hSub, _, _hComEq, _, _, _, hResEq, _, _, _, _⟩ := ref.2
  have mr : (margin : ℝ) ≤ room.reserve := hResEq ▸ mr0
  let col0 := withSlack room.parameters z z0 z1
  have baseEq : value col0.base = room.common := room.baseValue
  have zero : 0 < (room.common : ℝ) := (b_copp_pos.trans room.narrowLower).trans room.wider
  have upper : (room.common : ℝ) < 1 := room.commonCap.trans_lt (by norm_num)
  have gapB : (room.common : ℝ) < (room.common : ℝ) + room.reserve / 4 :=
    lt_add_of_pos_right _ (div_pos room.reservePos (by norm_num))
  obtain ⟨Bpriv, lower, high⟩ := exists_rat_btwn (lt_min upper gapB)
  have B0 : 0 ≤ Bpriv := by exact_mod_cast (zero.trans lower).le
  have B1 : Bpriv ≤ 1 := by exact_mod_cast high.le.trans (min_le_left _ _)
  let priv0 := CofinalSplitPrivateColumnPlanCm.withBase col0 Bpriv B0 B1
  have privateEq : value priv0.base = Bpriv := by
    change value (encode Bpriv B0 (B1.trans (by norm_num))) = Bpriv
    exact value_encode _ _ _
  let token0 := CofinalSplitPrivateColumnPlanCm.literal col0 priv0 margin
  obtain ⟨k0, ⟨_, _, generation0, inner0, outer0⟩, _⟩ :=
    ((room.cofinal_for token0).and_eventually (eventually_ge_atTop (15 : ℕ))).exists
  have roomFits0 : 2 * (value priv0.base : ℝ) < coefficient k0 := by
    rw [privateEq]
    have small := high.trans_le (min_le_right _ _)
    change room.workRate < coefficient k0 at inner0
    unfold Room.workRate at inner0
    linarith only [small, inner0, room.reservePos]
  have outer0' : coefficient k0 < C_m + ε / 4 := by
    change (BitYCutoffCm.coefficient (gen k0) : ℝ) < C_m + target / 4 at outer0
    unfold coefficient
    linarith only [outer0, te]
  have gapZ : 0 < coefficient k0 - 2 * (value priv0.base : ℝ) := sub_pos.mpr roomFits0
  obtain ⟨ζ, ζPos, ζBound⟩ := exists_rat_btwn (lt_min zp gapZ)
  have narrower := ζBound.le.trans (min_le_left _ _)
  have ζ0 : 0 ≤ ζ := (Rat.cast_nonneg (K := ℝ)).mp ζPos.le
  have ζ1 : ζ ≤ 1 := by exact_mod_cast (narrower.trans (zs.trans (by norm_num)) : (ζ : ℝ) ≤ 1)
  let column := withSlack col0 ζ ζ0 ζ1
  let privateRates := withSlack priv0 ζ ζ0 ζ1
  have colSlack : value column.slack = ζ := value_encode ζ ζ0 (ζ1.trans (by norm_num))
  have privSlack : value privateRates.slack = ζ := value_encode ζ ζ0 (ζ1.trans (by norm_num))
  obtain ⟨next, ⟨pad, literalEq, generation, _, _⟩, nextLate⟩ :=
    ((room.cofinal_for (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)).and_eventually
      (eventually_ge_atTop (15 : ℕ))).exists
  have genEq : gen next = gen k0 := generation.trans generation0.symm
  have sameCoeff : coefficient next = coefficient k0 := by
    unfold coefficient; rw [genEq]
  have separated : (value column.base : ℝ) < value privateRates.base := by
    change (value col0.base : ℝ) < value priv0.base
    rwa [baseEq, privateEq]
  have hClock : 2 * (value privateRates.base : ℝ) + (ζ : ℝ) < coefficient next := by
    change 2 * (value priv0.base : ℝ) + (ζ : ℝ) < coefficient next
    rw [sameCoeff]
    linarith only [ζBound.trans_le (min_le_right _ _)]
  exact ⟨target, g, room, column, privateRates, ζ, margin, next, pad, hSub,
    ζPos, narrower.trans zs,
    (div_le_div_of_nonneg_right narrower (by norm_num)).trans zfit,
    mp, mr, nextLate, literalEq, generation, baseEq, colSlack, privSlack,
    separated, hClock, sameCoeff.trans_lt outer0', rfl, rfl, rfl⟩

end PeelingSubdivision

/-! ## Section 2. `.auxiliary` `rGroupedPool` Clean-Word Split (`1 / 20 + 1 / 40 + 1 / 40 = 1 / 10`) -/

section AuxCleanWordSplit

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-- Mean-guarded grouped-pool fault predicate at budget `1 / 40`:
holds iff `(rGroupedPool column N).mean (indicator rawBadGs) ≤ 1 / 40` AND `rawBadGs gs`. -/
@[expose] def guardedGroupedPoolBad (column : Parameters) (N : ℕ) [NeZero N]
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) : Prop :=
  (rGroupedPool column N).mean (fun g => indicator (rawBadGs g)) ≤ (1 / 40 : ℝ) ∧ rawBadGs gs

theorem guardedGroupedPoolBad_mean_le (column : Parameters) (N : ℕ) [NeZero N]
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop) :
    (rGroupedPool column N).mean
      (fun gs => indicator (guardedGroupedPoolBad column N rawBadGs gs)) ≤ (1 / 40 : ℝ) := by
  by_cases hM : (rGroupedPool column N).mean (fun g => indicator (rawBadGs g)) ≤ (1 / 40 : ℝ)
  · have hEq : (fun gs => indicator (guardedGroupedPoolBad column N rawBadGs gs)) =
        (fun gs => indicator (rawBadGs gs)) := by
      funext gs
      by_cases hB : rawBadGs gs
      · have hBoth : guardedGroupedPoolBad column N rawBadGs gs := ⟨hM, hB⟩
        simp [indicator, hBoth, hB]
      · have hNot : ¬ guardedGroupedPoolBad column N rawBadGs gs := fun h => hB h.2
        simp [indicator, hNot, hB]
    rw [hEq]
    exact hM
  · have hZero : (fun gs => indicator (guardedGroupedPoolBad column N rawBadGs gs)) = fun _ => 0 := by
      funext gs
      have hNot : ¬ guardedGroupedPoolBad column N rawBadGs gs := fun h => hM h.1
      simp [indicator, hNot]
    rw [hZero, Reader.mean_const]
    norm_num

/-- Concrete grouped-pool clean-anchor-shell fault event mounted in its EXACT physical Stage-1
position (`pfxGroupedPool` + `rGroupedPool`, with ZERO reordering of `rGroupedPool`!). -/
@[expose] def groupedCleanShellBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxGroupedPool rh grh column)
    (fun _ _ => rGroupedPool column (u * v))
    (fun _ _ => True)
    (fun _ _ gs => guardedGroupedPoolBad column (u * v) rawBadGs gs)
    x

/-- Per-band Narrow `reportGap` miss threshold at `1 / 40` total Narrow budget:
`column.descending.length * narrowBandThreshold40 column ≤ 1 / 40` for EVERY band count! -/
@[expose] def narrowBandThreshold40 (column : Parameters) : ℝ :=
  1 / (40 * (column.descending.length + 1 : ℝ))

theorem narrowBandThreshold40_nonneg (column : Parameters) :
    0 ≤ narrowBandThreshold40 column := by
  unfold narrowBandThreshold40; positivity

theorem narrowBandThreshold40_sum_le (column : Parameters) :
    (column.descending.length : ℝ) * narrowBandThreshold40 column ≤ 1 / 40 := by
  unfold narrowBandThreshold40
  have hpos : (0 : ℝ) < 40 * (column.descending.length + 1 : ℝ) := by positivity
  rw [mul_one_div, div_le_iff₀ hpos]
  linarith

/-- Guarded per-band Narrow `reportGap` readers at threshold `narrowBandThreshold40 column`. -/
@[expose] def guardedNarrowBandReaders40
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ) {CN : Type}
    (rawRs : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN)
    (i : Fin column.descending.length) : Reader Bool :=
  guardBandReader (narrowBandBudget column fresh (u * v))
    (narrowBandThreshold40 column) (rawRs y a i)

/-- Multi-band Narrow `reportGap` fault event at `1 / 40` budget. -/
@[expose] def narrowReportGapBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Mask (u * v))
    {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader CN)
    (rawRsN : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)) :
    Prop :=
  goldenNarrowMiss rh grh column (B privateRates) (ζ privateRates)
    before fresh column.descending.length excl
    (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
    (guardedNarrowBandReaders40 column privateRates fresh rawRsN)
    x

/-- Upgraded `.auxiliary` phase fault predicate (`1 / 20 + 1 / 40 + 1 / 40 = 1 / 10`):
combines Wide short-erasure (`goldenWideShort`, `≤ 1 / 20`), GroupedAux clean-anchor-shell miss
(`groupedCleanShellBad`, `≤ 1 / 40`), and multi-band Narrow `reportGap` miss
(`narrowReportGapBad`, `≤ 1 / 40`), with ZERO reordering of `rGroupedPool`! -/
@[expose] def concreteAuxBadFull
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (before fresh : ℕ)
    (large : 64 ≤ (u * v).size)
    (env : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Mask (u * v))
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
    (rawMidStep : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (mainOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal : ℕ)
    (rawNextLeaf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (Outcome (u * v) Word) → Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader CN)
    (rawRsN : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)) :
    Prop :=
  goldenWideShort rh grh column (B privateRates) (ζ privateRates) before fresh excl
    (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
    (guardedWideMidStep column privateRates fresh rawMidStep)
    (fun y a mm => concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v)) (mainOf y a mm))
    mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
    (wideColumns privateRates (u * v))
    (guardedWideNextLeaf column privateRates fresh rawNextLeaf) x ∨
  groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates) before fresh rawBadGs x ∨
  narrowReportGapBad rh grh column privateRates before fresh excl dfltCN rawTailN rawRsN x

/-- Unconditional room-level `.auxiliary` phase bound for `concreteAuxBadFull`:
`prob (fun x => admit x ∧ concreteAuxBadFull ... x) ≤ Wave3GConstantBatch.phasePrice .auxiliary * prob admit`
(`1 / 20 + 1 / 40 + 1 / 40 = 1 / 10`), with ZERO reordering of `rGroupedPool` and ZERO
uninterpreted depth, mean, or band-count hypotheses! -/
theorem concreteAuxBadFull_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : ConcreteSetup rh grh column privateRates margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let excl := cleanExcl rh grh k odd s.hfit4 (B column) s.hgood
            ∃ (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v))),
            ∀ (rawBadGs :
                List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
              (rawMidStep : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → Reader WidePoolOut)
              (mainOf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → List (Record (u * v)))
              (occurrence ordinal : ℕ)
              (rawNextLeaf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
                List (Outcome (u * v) Word) → Reader CofinalWideFirstErasureCm.Leaf)
              {CN : Type} (dfltCN : CN)
              (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
                Reader CN)
              (rawRsN : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
                Fin column.descending.length → Reader Bool),
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              prob (fun x => admit x ∧
                  concreteAuxBadFull rh grh column privateRates margin
                    s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide excl
                    rawBadGs rawMidStep mainOf occurrence ordinal rawNextLeaf
                    dfltCN rawTailN rawRsN x) ≤
                Wave3GConstantBatch.phasePrice .auxiliary * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GAuxiliaryLossCm.wide_erasure_allowance,
    IntegerInputScales.geometry,
    wideEnvPos_eventual rh room column margin mp hm10000 colEq,
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux]
    with N hAllow hGeo hEnvWide hSc
  intro _valid _odd _rough u v _hu _hv hN _oddN pos s cg excl
  subst hN
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  refine ⟨hEnvWide, ?_⟩
  intro rawBadGs rawMidStep mainOf occurrence ordinal rawNextLeaf CN dfltCN rawTailN rawRsN admit
  have hmask : s.toAdmitted.mask = CofinalMainPoolAdmissionCm.onWord (N := u * v)
      (n := nMain (u * v)) (fields := 1) (B column) excl := s.mask_eq
  have hfieldFits : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]; exact le_max_right _ _
  have hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh := by
    have h1 := hSc.hbudgetFits
    have h2 : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]; exact le_max_left _ _
    exact h1.trans h2
  have hScrBound : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxScreens rh grh y).depth ≤ s.toAdmitted.before := by
    intro y
    rw [s.before_eq]
    exact (CofinalProductionWordDepthCm.prefixes rh cg
      (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))).1
  have hdWidePool : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).depth ≤
      20 * (u * v).size ^ 37 := by
    unfold goldenWidePool
    rw [fields_depth_eq]
    exact rWidePool_depth_le (B column) (u * v)
      hSc.hpos hSc.h64 (by have := hSc.hdeg2Wide; omega) hSc.hradAux
  -- Part 1 (`1 / 20`): Wide short-erasure bound
  have hWideBefore : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxWidePool rh grh column y).depth ≤ s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hp := pfxWidePool_depth_le rh grh column hSc y (hScrBound y)
    unfold setupCoinsCap at hcapFresh
    omega
  have hWideCombined : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      ((pfxWidePool rh grh column y).bind fun a =>
        (Wave3GConcreteWideCommutedStageCm.commutedWideStep
          (goldenWidePool (B column) (u * v)
            (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
          (fun mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
            (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
          (mainOf y a) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
          (wideColumns privateRates (u * v))
          (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a)).bind
          fun b => .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    let t := wideBudgetThird column s.toAdmitted.fresh (u * v)
    have ht3 : 3 * t ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) := by
      dsimp only [t, wideBudgetThird]; omega
    have hStepDepth : ∀ a : WidePoolOut,
        ((Wave3GConcreteWideCommutedStageCm.commutedWideStep
          (goldenWidePool (B column) (u * v)
            (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
          (fun mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
          (mainOf y a) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
          (wideColumns privateRates (u * v))
          (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a)).bind
          fun b => .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
          20 * (u * v).size ^ 37 + 3 * t := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      unfold Wave3GConcreteWideCommutedStageCm.commutedWideStep
      have hOuter := reader_depth_bind_reachable
        (goldenWidePool (B column) (u * v)
          (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
        (fun wOpt =>
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a).bind fun mm =>
            Wave3GConcreteWideCommutedStageCm.wideAfter
              (concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
              (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (32 * wideColumns privateRates (u * v))
              (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm) wOpt)
        (3 * t)
        (fun wOpt => wOpt = none ∨
          ∃ Q r xs, wideKeepConcrete column (u * v) Q r xs ∧
            wOpt = some (wideMountConcrete rh grh column margin (u * v) Q r xs))
        (fun wOpt hr => fields_reachable (wideKeepConcrete column (u * v))
          (wideMountConcrete rh grh column margin (u * v)) wOpt hr)
        (fun wOpt hwOpt => by
          have hMid := Wave3GConcretePhaseChronologyCm.reader_depth_bind
            (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
            (fun mm =>
              Wave3GConcreteWideCommutedStageCm.wideAfter
                (concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
                (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
                (FifthOwnRationalPopulation.rationalCutoff (u * v))
                (32 * wideColumns privateRates (u * v))
                (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm) wOpt)
            (2 * t)
            (fun mm => by
              unfold Wave3GConcreteWideCommutedStageCm.wideAfter
              split_ifs with hgood
              · rcases hwOpt with rfl | ⟨Q, r, xs, hk, rfl⟩
                · simp [Reader.depth]
                · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
                  unfold CofinalWideFirstErasureCm.charged
                  have hq := hgood.2 Q r xs hk
                  have hleaf : ∀ outs,
                      ((guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf
                        y a mm (wideMountConcrete rh grh column margin (u * v) Q r xs) outs).bind
                        fun leaf => .done (CofinalWideFirstErasureCm.admittedFailure
                          (mainOf y a mm)
                          (WideMainDemandCm.primes (wideTop (u * v))
                            (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf y a mm))
                          occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
                          (FifthOwnRationalPopulation.rationalCutoff (u * v))
                          (32 * wideColumns privateRates (u * v)) outs leaf)).depth ≤ t := by
                    intro outs
                    rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
                    exact guardDepth_depth_le t (⟨[], [], 0⟩ : CofinalWideFirstErasureCm.Leaf) _
                  have hch := Wave3GConcretePhaseChronologyCm.reader_depth_bind
                    (WideReachedQueueBookCm.reader
                      (wideMountConcrete rh grh column margin (u * v) Q r xs)
                      (WideMainDemandCm.primes (wideTop (u * v))
                        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf y a mm)))
                    _ t hleaf
                  omega
              · simp [Reader.depth])
          have hmD : (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a).depth ≤ t :=
            guardDepth_depth_le t a _
          omega)
      dsimp only at hOuter ⊢
      omega
    have hp := pfxWidePool_depth_le rh grh column hSc y (hScrBound y)
    have htot := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxWidePool rh grh column y) _ (20 * (u * v).size ^ 37 + 3 * t) hStepDepth
    dsimp only [t] at htot ht3
    unfold setupCoinsCap at hcapFresh ht3
    omega
  have hDnn : 0 ≤ (IntegerInputScales.D (u * v)) ^ (-IntegerInputScales.B (u * v) / 2 ^ 24) :=
    Real.rpow_nonneg (by linarith [hGeo.1]) _
  have hWideBound : prob (fun x => admit x ∧
      goldenWideShort rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl
        (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
        (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep)
        (fun y a mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
          (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
        mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
        (wideColumns privateRates (u * v))
        (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf) x) ≤
      (1 / 20 : ℝ) * prob admit := by
    refine Wave3GConcreteWideCommutedStageCm.commuted_wide_seeded_bound
      (pfxWidePool rh grh column)
      (goldenWidePool (B column) (u * v)
        (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
      (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep)
      (fun y a mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
        (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
      mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (wideColumns privateRates (u * v))
      (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf)
      (admitOnTail (B privateRates) (ζ privateRates) excl) admit
      hWideBefore hWideCombined
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
      ?_
    intro y a _
    refine Wave3GConcreteWideCommutedStageCm.commutedWideStep_mean_le _ _ _ _ _ _ _ _ _ _ ?_
    intro mm hg
    obtain ⟨⟨hcols, hinv, hsucc, hfits, hres, hlive, hbad⟩, _⟩ := hg
    exact Wave3GAuxiliaryLossCm.wide_stage_loss s.h64 hEnvWide
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
      (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (wideColumns privateRates (u * v))
      ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊
      (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm)
      hres hcols hinv hsucc hfits hlive hbad (hAllow le_rfl) hDnn
  -- Part 2 (`1 / 40`): GroupedAux clean-anchor-shell bound via `postMain_subStage_bound`
  have hdMainPool := rMainPool_depth_le (u * v) (B column)
    hSc.hpos hSc.h64 (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hdGrpPool := rGroupedPool_depth_le column (u * v)
    hSc.hpos hSc.h64 (by have := hSc.hdeg2Grp; omega) hSc.hradAux
  have hGrpBudget : (rMainPool (u * v) (B column)).depth + probeFuel (u * v) +
      160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) ≤ s.toAdmitted.fresh := by
    unfold setupCoinsCap at hcapFresh
    omega
  have hGrpBound : prob (fun x => admit x ∧
      groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh rawBadGs x) ≤
      (1 / 40 : ℝ) * prob admit :=
    postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      (tailGroupedPool (u * v))
      (fun _ => rGroupedPool column (u * v))
      (fun _ gs => guardedGroupedPoolBad column (u * v) rawBadGs gs)
      (1 / 40 : ℝ) (by norm_num)
      (probeFuel (u * v)) (160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1))
      hScrBound hfieldFits
      (fun p => rMainProbe_depth_le (u * v) p.2)
      (fun _ => hdGrpPool)
      hGrpBudget
      (fun _ => guardedGroupedPoolBad_mean_le column (u * v) rawBadGs)
  -- Part 3 (`1 / 40`): Narrow `reportGap` multi-band bound
  have hNBefore : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).depth ≤
        s.toAdmitted.before + (rMainPool (u * v) (B column)).depth +
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
    intro y
    unfold pfxOfTail
    have h2 : ∀ res, ((rMainPool (u * v) (B column)).bind fun outMain =>
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
          fun c => .done ((res, outMain), c)).depth ≤
        (rMainPool (u * v) (B column)).depth +
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
      intro res
      exact Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column))
        (fun outMain =>
          (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
            fun c => .done ((res, outMain), c))
        (narrowTailBudget column s.toAdmitted.fresh (u * v))
        (fun outMain => by
          rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
          exact guardDepth_depth_le _ dfltCN _)
    have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh y)
      (fun res => (rMainPool (u * v) (B column)).bind fun outMain =>
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
          fun c => .done ((res, outMain), c))
      ((rMainPool (u * v) (B column)).depth +
        narrowTailBudget column s.toAdmitted.fresh (u * v)) h2
    have hScr := hScrBound y
    omega
  have hNBeforeFits : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have h1 := hNBefore y
    unfold narrowTailBudget at h1
    unfold setupCoinsCap at hcapFresh
    omega
  have hNCombinedFits : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      ((pfxOfTail rh grh (B column)
          (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).bind fun a =>
        (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
          (guardedNarrowBandReaders40 column privateRates s.toAdmitted.fresh rawRsN y a)).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hBandCap : ∀ a,
        ((Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
          (guardedNarrowBandReaders40 column privateRates s.toAdmitted.fresh rawRsN y a)).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
          column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v) := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact Wave3GAuxiliaryLossCm.anyBandMiss_depth column.descending.length _ _
        (fun i => guardBandReader_depth_le _ _ _)
    have htot := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y) _ _ hBandCap
    have h1 := hNBefore y
    have hmul : column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v) ≤
        s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth -
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
      have hle1 : column.descending.length ≤ column.descending.length + 1 := Nat.le_succ _
      calc column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v)
          ≤ (column.descending.length + 1) * narrowBandBudget column s.toAdmitted.fresh (u * v) :=
            Nat.mul_le_mul_right _ hle1
        _ ≤ s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth -
              narrowTailBudget column s.toAdmitted.fresh (u * v) := by
            unfold narrowBandBudget
            exact Nat.mul_div_le _ _
    have htb : narrowTailBudget column s.toAdmitted.fresh (u * v) ≤
        s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth := by
      unfold narrowTailBudget
      omega
    omega
  have hNarrowBound : prob (fun x => admit x ∧
      narrowReportGapBad rh grh column privateRates
        s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN x) ≤
      (1 / 40 : ℝ) * prob admit := by
    refine Wave3GSetupLossCm.conditional_stage_seeded
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN))
      (fun y a => Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (guardedNarrowBandReaders40 column privateRates s.toAdmitted.fresh rawRsN y a))
      (admitOnTail (B privateRates) (ζ privateRates) excl)
      (fun _ _ b => b = true) admit
      (narrowReportGapBad rh grh column privateRates
        s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN)
      (1 / 40 : ℝ) (by norm_num)
      hNBeforeFits hNCombinedFits
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
      (fun x _ hN => hN)
      ?_
    intro y a _
    have hmean := Wave3GAuxiliaryLossCm.anyBandMiss_mean column.descending.length
      (guardedNarrowBandReaders40 column privateRates s.toAdmitted.fresh rawRsN y a)
      (narrowBandThreshold40 column) (narrowBandThreshold40_nonneg column)
      (fun i => guardBandReader_mean_le (narrowBandThreshold40_nonneg column) _)
    exact hmean.trans (narrowBandThreshold40_sum_le column)
  -- Union bound: `1 / 20 + (1 / 40 + 1 / 40) = 1 / 10 = phasePrice .auxiliary`
  have hGrpNarBound : prob (fun x => admit x ∧
      (groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh rawBadGs x ∨
       narrowReportGapBad rh grh column privateRates
        s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN x)) ≤
      (1 / 20 : ℝ) * prob admit := by
    have hEq : (fun x => admit x ∧
        (groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
          s.toAdmitted.before s.toAdmitted.fresh rawBadGs x ∨
         narrowReportGapBad rh grh column privateRates
          s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN x)) =
        (fun x =>
          (admit x ∧ groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
            s.toAdmitted.before s.toAdmitted.fresh rawBadGs x) ∨
          (admit x ∧ narrowReportGapBad rh grh column privateRates
            s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN x)) := by
      funext x; exact propext and_or_left
    rw [hEq]
    calc _ ≤ prob (fun x => admit x ∧ groupedCleanShellBad rh grh column
              (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh rawBadGs x) +
            prob (fun x => admit x ∧ narrowReportGapBad rh grh column privateRates
              s.toAdmitted.before s.toAdmitted.fresh excl dfltCN rawTailN rawRsN x) :=
          PrivateVirtualUniform.prob_or _ _
      _ ≤ (1 / 40 : ℝ) * prob admit + (1 / 40 : ℝ) * prob admit := add_le_add hGrpBound hNarrowBound
      _ = (1 / 20 : ℝ) * prob admit := by ring
  exact Wave3GAuxiliaryLossCm.auxiliary_relative admit _ _ _ (fun _ _ h => h)
    hWideBound hGrpNarBound

private theorem anyBandMiss_false_all_false :
    ∀ (m : ℕ) (rs : Fin m → Reader Bool) (bs rem : List Bool),
      (Wave3GAuxiliaryLossCm.anyBandMiss m rs).read bs = some (false, rem) →
      ∀ i : Fin m, ∃ b_i rem_i, b_i.Sublist bs ∧ (rs i).read b_i = some (false, rem_i)
  | 0, _, _, _, _, i => Fin.elim0 i
  | m + 1, rs, bs, rem, hRead, i => by
    unfold Wave3GAuxiliaryLossCm.anyBandMiss at hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨b0, mid, h0, hRest⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest
    obtain ⟨brest, rem', hSubRead, hDone⟩ := hRest
    cases b0 with
    | true => simp [Reader.read] at hDone
    | false =>
      simp only [Bool.false_or, Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
      obtain ⟨rfl, rfl⟩ := hDone
      refine Fin.cases ?_ ?_ i
      · exact ⟨bs, mid, List.Sublist.refl bs, h0⟩
      · intro j
        obtain ⟨c0, hSplit, _⟩ := Wave3GConcreteGoldenOddNarrowReachCm.reader_read_prefix_le
          (rs 0) bs false mid h0
        obtain ⟨bj, remj, hSub, hj⟩ :=
          anyBandMiss_false_all_false m (fun k => rs k.succ) mid rem' hSubRead j
        refine ⟨bj, remj, ?_, hj⟩
        rw [hSplit]
        exact hSub.trans (List.sublist_append_right c0 mid)

/-- Deterministic unpack of `¬ concreteAuxBadFull`:
when `¬ concreteAuxBadFull ... x`, `(rGroupedPool column (u * v)).mean (indicator rawBadGs) ≤ 1 / 40`,
and Stage 2–3 execution reaches `l : Ledger (u * v)` with matching Wide/Narrow readers, we obtain:
1. `¬ rawBadGs setupOut.groupedPool.gs` (the grouped-pool clean anchor-shell + unclipped census guarantee!),
2. `Wave3GAuxiliaryLossCm.anyBandMiss = some (false, remN)` AND every band `i` reads `false` on its
   `reportGap` reader `rawRsN (x.1, x.2.1) aN i`!
3. `out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag]`,
   `32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count`, and
   `LaterBandTargetLatchCm.missed report = false`! -/
theorem not_concreteAuxBadFull_unpack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v kFam before fresh : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ)
    (large : 64 ≤ (u * v).size)
    (env : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Mask (u * v))
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
    (hGrpMean : (rGroupedPool column (u * v)).mean (fun g => indicator (rawBadGs g)) ≤ (1 / 40 : ℝ))
    (rawMidStep : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (mainOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal : ℕ)
    (rawNextLeaf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (Outcome (u * v) Word) → Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader CN)
    (rawRsN : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hScrRead : (pfxScreens rh grh (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (.complete hA, afterA))
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hNotAuxFull : ¬ concreteAuxBadFull rh grh column privateRates margin before fresh
      large env excl rawBadGs rawMidStep mainOf occurrence ordinal rawNextLeaf
      dfltCN rawTailN rawRsN x)
    (a : WidePoolOut) (mid1 : List Bool)
    (hpfx : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount (u * v)) (mid2 : List Bool)
    (hwide : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).read mid1 =
      some (some c, mid2))
    (mm : WidePoolOut) (mid3 : List Bool)
    (hMidDepth : (rawMidStep (x.1, x.2.1) a).depth ≤ wideBudgetThird column fresh (u * v))
    (hmid : (rawMidStep (x.1, x.2.1) a).read mid2 = some (mm, mid3))
    (hgood : concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v)) (mainOf (x.1, x.2.1) a mm))
    (outs : List (Outcome (u * v) Word)) (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (mainOf (x.1, x.2.1) a mm))).read mid3 = some (outs, mid4))
    (F : NativeMixedLedger.Family (u * v) kFam) (f : T)
    (l : Ledger (u * v)) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod (u * v))
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hLeafDepth : (rawNextLeaf (x.1, x.2.1) a mm c outs).depth ≤ wideBudgetThird column fresh (u * v))
    (hnext : (rawNextLeaf (x.1, x.2.1) a mm c outs).read mid4 =
      some (⟨narrowCerts, report, l.count⟩, rem))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN)
    (midN : List Bool)
    (hTailDepth : ∀ p, (rawTailN p).depth ≤ narrowTailBudget column fresh (u * v))
    (hpfxN : (pfxOfTail rh grh (B column) rawTailN (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (aN, midN))
    (hadmitN : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aN)
    (hBandDepth : ∀ i : Fin column.descending.length,
      (rawRsN (x.1, x.2.1) aN i).depth ≤ narrowBandBudget column fresh (u * v))
    (hBandMean : ∀ i : Fin column.descending.length,
      (rawRsN (x.1, x.2.1) aN i).mean (fun b => indicator (b = true)) ≤ narrowBandThreshold40 column)
    (hNLen : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (rawRsN (x.1, x.2.1) aN)).depth ≤ midN.length)
    (hMissLatch : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (rawRsN (x.1, x.2.1) aN)).read midN = some (false, remMiss) →
        ¬ LaterBandTargetLatchCm.missed report)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen l caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * wideColumns privateRates (u * v))
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf (x.1, x.2.1) a mm)).flatten,
      p ≤ wideTop (u * v) → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {beforeMask model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec beforeMask l.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec beforeMask model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask (mainOf (x.1, x.2.1) a mm)
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf (x.1, x.2.1) a mm))
            occurrence ordinal outs)
          narrowCerts)
        (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))) :
    ¬ rawBadGs setupOut.groupedPool.gs ∧
    (∃ remN,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (rawRsN (x.1, x.2.1) aN)).read midN = some (false, remN)) ∧
    (∀ i : Fin column.descending.length,
      ∃ b_i rem_i, b_i.Sublist midN ∧
        (rawRsN (x.1, x.2.1) aN i).read b_i = some (false, rem_i)) ∧
    out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count ∧
    LaterBandTargetLatchCm.missed report = false := by
  rcases not_or.mp hNotAuxFull with ⟨hNotWide, hRest⟩
  rcases not_or.mp hRest with ⟨hNotGrp, hNotNar⟩
  -- 1. Unpack `¬ groupedCleanShellBad` -> `¬ rawBadGs setupOut.groupedPool.gs`
  have hRMainPr : (rMainProbe (u * v)
      (some (CofinalMainPoolLawCm.raw setupOut.main.leafMain))).read setupOut.main.afterMainPool =
      some (some setupOut.main.wordMain, setupOut.main.afterMainProbe) := by
    unfold rMainProbe; dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨setupOut.main.wordMain, setupOut.main.afterMainProbe, setupOut.main.hMainExact, rfl⟩
  have hPfxGrp : (pfxGroupedPool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
        some setupOut.main.wordMain), setupOut.main.afterMainProbe) := by
    unfold pfxGroupedPool pfxOfTail tailGroupedPool
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some (CofinalMainPoolLawCm.raw setupOut.main.leafMain),
      setupOut.main.afterMainPool, setupOut.main.hMainField, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨some setupOut.main.wordMain, setupOut.main.afterMainProbe, hRMainPr, rfl⟩
  have hNotBadGs : ¬ rawBadGs setupOut.groupedPool.gs := by
    intro hBad
    unfold groupedCleanShellBad Wave3GConcreteSetupPhaseClosedCm.subStageBad at hNotGrp
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hNotGrp
    exact hNotGrp ⟨_, setupOut.main.afterMainProbe, setupOut.groupedPool.gs,
      setupOut.groupedPool.afterGroupedPool, hPfxGrp, setupOut.groupedPool.hGroupedPool,
      trivial, ⟨hGrpMean, hBad⟩⟩
  -- 2. Align guarded Narrow readers with `rawTailN` and `rawRsN`
  have hTailEq : guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN = rawTailN := by
    funext p; unfold guardedNarrowTail; exact guardDepth_eq (hTailDepth p)
  have hRsEq : guardedNarrowBandReaders40 column privateRates fresh rawRsN (x.1, x.2.1) aN =
      rawRsN (x.1, x.2.1) aN := by
    funext i; unfold guardedNarrowBandReaders40
    exact guardBandReader_eq (hBandDepth i) (hBandMean i)
  have hpfxNG : (pfxOfTail rh grh (B column)
      (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
      (x.1, x.2.1)).read (List.ofFn x.2.2) = some (aN, midN) := by
    rw [hTailEq]; exact hpfxN
  obtain ⟨bOut, remN, hAnyReadRaw⟩ :=
    reader_read_exists_of_depth
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length (rawRsN (x.1, x.2.1) aN))
      midN hNLen
  have hAnyReadGuard : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (guardedNarrowBandReaders40 column privateRates fresh rawRsN (x.1, x.2.1) aN)).read midN =
      some (bOut, remN) := by
    rwa [hRsEq]
  have hbFalse : bOut = false := by
    cases hb : bOut with
    | false => rfl
    | true =>
      subst hb
      unfold narrowReportGapBad goldenNarrowMiss at hNotNar
      rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hNotNar
      exact False.elim (hNotNar ⟨aN, midN, true, remN, hpfxNG, hAnyReadGuard, hadmitN, rfl⟩)
  subst hbFalse
  have hAllBandsFalse := anyBandMiss_false_all_false column.descending.length
    (rawRsN (x.1, x.2.1) aN) midN remN hAnyReadRaw
  -- 3. Align guarded Wide readers and invoke `golden_stage3_quota_and_no_miss`
  have hmidG : (guardedWideMidStep column privateRates fresh rawMidStep (x.1, x.2.1) a).read mid2 =
      some (mm, mid3) := by
    unfold guardedWideMidStep; rw [guardDepth_eq hMidDepth]; exact hmid
  have hnextG : (guardedWideNextLeaf column privateRates fresh rawNextLeaf (x.1, x.2.1) a mm c outs).read
      mid4 = some (⟨narrowCerts, report, l.count⟩, rem) := by
    unfold guardedWideNextLeaf; rw [guardDepth_eq hLeafDepth]; exact hnext
  have hNLenG : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (guardedNarrowBandReaders40 column privateRates fresh rawRsN (x.1, x.2.1) aN)).depth ≤
      midN.length := by
    rw [hRsEq]; exact hNLen
  have hMissLatchG : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (guardedNarrowBandReaders40 column privateRates fresh rawRsN (x.1, x.2.1) aN)).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report := by
    rw [hRsEq]; exact hMissLatch
  have hNotAuxGuard : ¬ Wave3GConcreteGoldenStages23Cm.goldenAuxBad rh grh column
      (B privateRates) (ζ privateRates) before fresh column.descending.length excl
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
      (guardedWideMidStep column privateRates fresh rawMidStep)
      (fun y a' mm' => concreteWideGood rh grh column privateRates margin large env
        (wideBudgetThird column fresh (u * v)) (mainOf y a' mm'))
      mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (wideColumns privateRates (u * v))
      (guardedWideNextLeaf column privateRates fresh rawNextLeaf)
      (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
      (guardedNarrowBandReaders40 column privateRates fresh rawRsN) x := by
    rintro (hW | hN)
    · exact hNotWide hW
    · exact hNotNar hN
  obtain ⟨hNotShort, hCount32, hNoMiss⟩ :=
    golden_stage3_quota_and_no_miss rh grh column privateRates before fresh
      column.descending.length excl
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
      (guardedWideMidStep column privateRates fresh rawMidStep)
      (fun y a' mm' => concreteWideGood rh grh column privateRates margin large env
        (wideBudgetThird column fresh (u * v)) (mainOf y a' mm'))
      mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (guardedWideNextLeaf column privateRates fresh rawNextLeaf)
      (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
      (guardedNarrowBandReaders40 column privateRates fresh rawRsN)
      x hNotAuxGuard a mid1 hpfx hadmitA c mid2 hwide mm mid3 hmidG hgood outs mid4 hqueue
      F f l caps budget q positive seed slots fair cursor narrowCerts report rem hnextG
      aN midN hpfxNG hadmitN hNLenG hMissLatchG out tag price complete noFactor
      erased measured mask
  have hMissedFalse : LaterBandTargetLatchCm.missed report = false := by
    cases hm : LaterBandTargetLatchCm.missed report with
    | false => rfl
    | true => exact False.elim (hNoMiss (by simp [hm]))
  exact ⟨hNotBadGs, ⟨remN, hAnyReadRaw⟩, hAllBandsFalse, hNotShort, hCount32, hMissedFalse⟩

end AuxCleanWordSplit

/-! ## Section 3. Concrete Analytic Grouped-Pool All-Bands Clean-Shell Bound -/

section GroupedCleanShellAnalytic

open FifthIncoming FifthIncomingPublic FifthChildRationalGrid FifthChildAlgebra
open CompatibleFiniteRoots

/-- Monotonicity of `AuxiliaryPrintedScales.alphabet κ e N` in `e` for `0 < κ`. -/
private theorem alphabet_mono_exp {e f : ℝ} (hle : e ≤ f) (N : ℕ) :
    alphabet kappa_u e N ≤ alphabet kappa_u f N := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold AuxiliaryPrintedScales.bits
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) kappa_u_pos.le)

/-- Concrete per-`(step, pTag)` clean anchor-shell hit predicate on `gs` produced by
`rGroupedPool column N`: asserts that `gs` contains an **actual accepted installed grouped
auxiliary field** (`leaf ∈ groupedAcceptedFields N (nGrp N) gs`) at an address `(Q, r)`
unclipped by BOTH `NarrowScheduledCapsCm.sourceCap N` and `NarrowScheduledCapsCm.bulkCap N`,
whose coefficient word `w` has `0 < total points (cleanBit ...)` on the band's exact anchor shell
`NarrowNonemptyShellDebit.shell (alphabet kappa_u room.algebraic N) (alphabet kappa_u step.anchor N)`! -/
@[expose] def StepPrimeCleanHit
    (_rh : RiemannHypothesis) (_grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (N : ℕ) [NeZero N] (step : RationalPeelingPlanCm.Step) (pTag : ℕ)
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) : Prop :=
  let M := MGrp N
  let n := nGrp N
  let y := alphabet kappa_u step.lower N
  let V := alphabet kappa_u (((step.upper : ℝ) + room.narrow) / 2) N
  let Vb := alphabet kappa_u room.narrow N
  let j : ℕ := ShortDescent.angleBins N
  let e := AuxiliaryPrintedScales.bits kappa_u ((room.narrow : ℝ) - eta_copp) N
  let low := alphabet kappa_u room.algebraic N
  let cut := alphabet kappa_u step.anchor N
  let targets := NarrowNonemptyShellDebit.shell low cut
  ∃ (C : ℝ) (_ : 0 ≤ C) (Q r : ℕ) (xs : List GroupedAuxFairCm.Coefficients)
    (w : GroupedAuxFairCm.Coefficients) (leaf : RoughInitializedSetupPacket.Accepted n),
    some ((Q, r), xs) ∈ gs ∧
    w ∈ xs ∧
    SharedRootDrawCm.result (N := N) (baseForm N n) Q r w = .row leaf ∧
    Q ∈ fieldPrimes M ∧
    r ∈ offsets M ∧
    IsUnit (Q : ZMod N) ∧
    NarrowScheduledCapsCm.sourceCount (room.narrow : ℝ) step.lower step.upper N pTag (Q, r) ≤
      NarrowScheduledCapsCm.sourceCap N ∧
    NarrowScheduledCapsCm.bulkCount (room.narrow : ℝ) step.lower N (Q, r) ≤
      NarrowScheduledCapsCm.bulkCap N ∧
    let f := baseForm N n Q r
    let obs := Wave3GPhysicalSourceObs.observe (Q := Q) (r := r) f
    let tags := fun (_ : FieldIncidences.Point) z => Wave3GPhysicalSourceObs.tags targets z
    let m (q : ℕ) := childReference q y M Vb
    let bad (q : ℕ) (Q' r' : ℕ) (label : ZMod q) :=
      deficient q y M Vb Q' r' label ∨
      (m q) ^ 2 / (j : ℝ) ^ 4 < sumErrors C q y j M Vb Q' r' label ∨
      (m q) ^ 2 / ((N.size ^ 3 : ℕ) : ℝ) ^ 4 <
        sumErrors C q y (N.size ^ 3) M Vb Q' r' label
    let ready (v : FieldIncidences.Point) (z : Option ℤ) :=
      Wave3GPhysicalSourceObs.ordinary cut z ∧
      ((∀ q ∈ tags v z, ¬ bad q Q r (FieldIncidences.slope q v)) ∧
        ((tags v z).Nonempty ∧
          ∃ w' : List (Option ℤ), obs v w' = z ∧ Wave3GCentralFibreGuard.central N (n + 2) w'))
    let miss (v : FieldIncidences.Point) (q : ℕ) (w' : List (Option ℤ)) :=
      ∀ pt ∈ childBox q y M Vb Q r (FieldIncidences.slope q v),
        ¬ ScalarPopulations.hit (2 ^ e) q
          (Wave3GAncestorLaw.evaluation (Q := Q) (r := r) f pt
            (Wave3GPhysicalFibreTape.decode (n + 2) w')).natAbs
    0 < StrongConcentration.total (FifthOwnRationalPopulation.points y M V pTag Q r)
      (Wave3GAnchorRetention.cleanBit obs ready tags miss) w

/-- Every `StepPrimeCleanHit` witness automatically belongs to `groupedAcceptedFields N (nGrp N) gs`! -/
theorem stepPrimeCleanHit_mem_groupedAcceptedFields
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {N : ℕ} [NeZero N] {step : RationalPeelingPlanCm.Step} {pTag : ℕ}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hHit : StepPrimeCleanHit rh grh room N step pTag gs) :
    ∃ leaf ∈ groupedAcceptedFields N (nGrp N) gs,
      leaf.Q ∈ fieldPrimes (MGrp N) ∧
      leaf.r ∈ offsets (MGrp N) ∧
      IsUnit (leaf.Q : ZMod N) ∧
      NarrowScheduledCapsCm.sourceCount (room.narrow : ℝ) step.lower step.upper N pTag
        (leaf.Q, leaf.r) ≤ NarrowScheduledCapsCm.sourceCap N ∧
      NarrowScheduledCapsCm.bulkCount (room.narrow : ℝ) step.lower N (leaf.Q, leaf.r) ≤
        NarrowScheduledCapsCm.bulkCap N := by
  obtain ⟨_, _, Q, r, xs, w, leaf, hGs, hW, hRes, hQ, hr, hUnit, hSrc, hBlk, _⟩ := hHit
  have hMem : leaf ∈ groupedAcceptedFields N (nGrp N) gs :=
    Wave3GConcreteOpeningWiringCm.mem_groupedAcceptedFields_iff.mpr ⟨Q, r, xs, w, hGs, hW, hRes⟩
  have hQR : leaf.Q = Q ∧ leaf.r = r := by
    unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hRes
    dsimp only at hRes
    cases hRun : PhysicalFieldSetup.run (N := N) Q r (baseForm N (nGrp N) Q r) w with
    | failed => rw [hRun] at hRes; cases hRes
    | factor _ _ => rw [hRun] at hRes; cases hRes
    | row fld =>
      rw [hRun] at hRes
      have hEq : (⟨Q, r, w, fld⟩ : RoughInitializedSetupPacket.Accepted (nGrp N)) = leaf :=
        Outcome.row.inj hRes
      subst hEq
      exact ⟨rfl, rfl⟩
  rw [← hQR.1] at hQ hUnit hSrc hBlk
  rw [← hQR.2] at hr hSrc hBlk
  exact ⟨leaf, hMem, hQ, hr, hUnit, hSrc, hBlk⟩

/-- All-bands, all-primes grouped-pool fault predicate `rawBadGroupedCleanShell`:
holds iff SOME `step ∈ room.chain` and SOME rough prime
`pTag ∈ [alphabet kappa_u step.lower N, alphabet kappa_u step.upper N]` fails `StepPrimeCleanHit`! -/
@[expose] def rawBadGroupedCleanShell
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g) (N : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) : Prop :=
  ∃ step ∈ room.chain, ∃ pTag : ℕ,
    pTag.Prime ∧ ¬ pTag ∣ N ∧
    alphabet kappa_u step.lower N ≤ pTag ∧
    pTag ≤ alphabet kappa_u step.upper N ∧
    ¬ StepPrimeCleanHit rh grh room N step pTag gs

private theorem indicator_or_le (p q : Prop) :
    indicator (p ∨ q) ≤ indicator p + indicator q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

private theorem reader_mean_finset_union {α ι : Type*} (r : Reader α)
    (S : Finset ι) (P : ι → α → Prop) {c : ℝ}
    (hEach : ∀ i ∈ S, r.mean (fun a => indicator (P i a)) ≤ c) :
    r.mean (fun a => indicator (∃ i ∈ S, P i a)) ≤ (S.card : ℝ) * c := by
  induction S using Finset.cons_induction with
  | empty =>
    have hZero : (fun a => indicator (∃ i ∈ (∅ : Finset ι), P i a)) = fun _ => 0 := by
      funext a; simp [indicator]
    rw [hZero, Reader.mean_const]; simp
  | cons i₀ S₀ hi₀ ih =>
    have hPoint : ∀ a,
        indicator (∃ i ∈ Finset.cons i₀ S₀ hi₀, P i a) ≤
          indicator (P i₀ a) + indicator (∃ i ∈ S₀, P i a) := by
      intro a
      have hIff : (∃ i ∈ Finset.cons i₀ S₀ hi₀, P i a) ↔ (P i₀ a ∨ ∃ i ∈ S₀, P i a) := by
        simp [or_and_right, exists_or]
      rw [show indicator (∃ i ∈ Finset.cons i₀ S₀ hi₀, P i a) =
            indicator (P i₀ a ∨ ∃ i ∈ S₀, P i a) from congrArg indicator (propext hIff)]
      exact indicator_or_le _ _
    have hMono := PrintedDovetailRound.mean_mono r hPoint
    rw [Reader.mean_add] at hMono
    have hHead := hEach i₀ (Finset.mem_cons_self i₀ S₀)
    have hTail := ih (fun j hj => hEach j (Finset.mem_cons.mpr (Or.inr hj)))
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one]
    linarith

set_option maxHeartbeats 10000000 in
/-- Single-step eventual clean-shell exponential bound `≤ exp (-(2 * H N))` across ALL rough primes
`pTag ∈ [alphabet kappa_u step.lower N, alphabet kappa_u step.upper N]` simultaneously! -/
private theorem single_step_all_primes_clean_shell_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (step : RationalPeelingPlanCm.Step)
    (hStepIn : (room.narrow : ℝ) ≤ step.lower)
    (hStepTop : (step.upper : ℝ) ≤ 103 / 100)
    (hStepValid : PeelingStepValidAt (room.narrow : ℝ) kappa_u eta_copp room.margin step.real)
    (hStepWidth : (step.upper : ℝ) - step.lower ≤ room.margin / 8)
    (hStepGap : (step.upper : ℝ) - step.lower + eta_copp ≤ 3 / 10) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N],
        (rGroupedPool column N).mean
          (fun gs => indicator (∃ pTag : ℕ,
            pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u step.lower N ≤ pTag ∧
            pTag ≤ alphabet kappa_u step.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N step pTag gs)) ≤
          Real.exp (-(2 * H N)) := by
  have hClose : b_copp < (room.narrow : ℝ) := room.narrowLower
  have hBcap : (room.narrow : ℝ) ≤ 24 / 25 := room.wider.le.trans room.commonCap
  have hMp : 0 < room.margin := room.marginPos
  have hStepValidCopy := hStepValid
  obtain ⟨_, _, _, a1lo, a1hi, _, _, _, _, _, _, _⟩ := hStepValidCopy
  have hMarginHalfEta : 2 * room.margin ≤ eta_copp := by
    change ((room.narrow : ℝ) - eta_copp) + room.margin ≤ step.real.a1 at a1lo
    change step.real.a1 + room.margin ≤ (room.narrow : ℝ) at a1hi
    linarith only [a1lo, a1hi]
  have hRoomAlg : (room.algebraic : ℝ) ≤ step.real.a1 - room.margin / 2 := by
    change ((room.narrow : ℝ) - eta_copp) + room.margin ≤ step.real.a1 at a1lo
    linarith [room.countLow, room.algebraicHigh, a1lo, hMp]
  have hStepInReal : (room.narrow : ℝ) ≤ step.real.pLo := hStepIn
  have hStepWidthReal : step.real.pHi - step.real.pLo ≤ room.margin / 8 := hStepWidth
  have hStepGapReal : step.real.pHi - step.real.pLo + eta_copp ≤ 3 / 10 := hStepGap
  obtain ⟨C, hC0, hSelEv⟩ := NarrowNativeShellGroupedCm.selected rh grh
    hClose hBcap hMp hStepInReal hStepGapReal hStepValid hRoomAlg
  -- Effective margin `mEff < room.margin` absorbing the `3 * exp (- H N)` terminal-guard rejection
  let η : ℚ := room.auxiliaryCount
  have hηEq : value column.auxiliaryCount = η := by rw [auxEq, room.countValue]
  have hSlack : 0 < (η : ℝ) - (eta_copp - 3 * room.margin / 8) := sub_pos.mpr room.countLow
  let sDelta : ℝ := min (((η : ℝ) - (eta_copp - 3 * room.margin / 8)) / 2) (room.margin / 16)
  have hsPos : 0 < sDelta := lt_min (half_pos hSlack) (by positivity)
  have hsLe16 : sDelta ≤ room.margin / 16 := min_le_right _ _
  let mEff : ℝ := room.margin - (8 / 3 : ℝ) * sDelta
  have hmEffPos : 0 < mEff := by dsimp only [mEff]; linarith
  have hEta13 : eta_copp ≤ 13 / 100 := by
    linarith only [eta_add_a, a_copp_bounds.1, b_copp_bounds.2]
  have hEtaLow : (1 / 8 : ℝ) ≤ eta_copp := by
    linarith only [eta_add_a, a_copp_bounds.2, b_copp_bounds.1]
  have hηPos : 0 < (η : ℝ) := by
    change 0 < (room.auxiliaryCount : ℝ)
    linarith [room.countLow, hMarginHalfEta, hEtaLow]
  have hLiftEff : eta_copp - 3 * mEff / 8 ≤ (η : ℝ) := by
    have h1 : sDelta ≤ ((η : ℝ) - (eta_copp - 3 * room.margin / 8)) / 2 := min_le_left _ _
    dsimp only [mEff]
    linarith
  have hScaleTend : Tendsto (fun N => ((ActualFieldDegree.degree kappa_u N : ℕ) : ℝ) /
      FifthOwnRationalPopulation.rootScale N) atTop (𝓝 kappa_u) :=
    (ActualFieldDegree.scale kappa_u_pos).1
  have hScale2048 : ∀ᶠ N : ℕ in atTop,
      ((ActualFieldDegree.degree kappa_u N : ℕ) : ℝ) ≤
        2048 * FifthOwnRationalPopulation.rootScale N := by
    filter_upwards [hScaleTend.eventually (gt_mem_nhds (show kappa_u < 2048 by
        linarith [kappa_u_bounds.2])),
      IntegerInputScales.geometry] with N hLt geo
    have hRS : 0 < FifthOwnRationalPopulation.rootScale N :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
    exact ((div_lt_iff₀ hRS).mp hLt).le
  have hDegDim : ∀ᶠ N : ℕ in atTop, ActualFieldDegree.degree kappa_u N ≤ N.size :=
    (NativeProbeActualMetadata.degree_half_eventually kappa_u_pos.le).mono fun _ h => by omega
  have hBGe1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ IntegerInputScales.B N :=
    (IntegerInputScales.schedule 2).mono fun _ sched => sched.2.2.2.2.1
  filter_upwards [
    hSelEv,
    NarrowScheduledCapsCm.band_debt rh (s := step.real)
      hClose hBcap hStepInReal hStepWidthReal hStepValid,
    GroupedAuxTargetLossCm.eventual_groups hmEffPos hηPos hLiftEff 5,
    FreshAuxUnitDebitCm.eventual rh kappa_u_pos 1,
    slot_exponential_aux 1,
    (AuxiliaryFieldGeometry.heightTop kappa_u kappa_u_pos).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop kappa_u kappa_u_pos).eventually AuxiliaryFieldGeometry.priceSmall,
    Wave3GMainTerminalGuard.rejection 1 0 zero_lt_one le_rfl
      (fun N => SharedRootDrawCm.noise N) (Eventually.of_forall fun _ => le_rfl),
    AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    eventually_gt_atTop (0 : ℕ),
    FifthOwnRationalPopulation.mainRanges,
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 10,
    hScale2048,
    hDegDim,
    hBGe1,
    (AuxiliaryPrintedScales.alphabetScale kappa_u (103 / 100) kappa_u_pos (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (103 / 100 : ℝ) < 2)),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop
      (max (Real.log 6 * 2) (max (Real.log 8) (Real.log 2 / ((4 / 3 : ℝ) * sDelta))))]
    with N hSel hDebt hAmplify hUnit hSlotExp hM32 hPrice hGuard hWide1 h64 hNpos
      hMainRanges hSc10 hD2048 hDDim hB1 hAlph103 hHLarge
  intro oddN roughN nz
  have hH6 : Real.log 6 * 2 ≤ H N := (le_max_left _ _).trans hHLarge
  have hH8 : Real.log 8 ≤ H N := ((le_max_left _ _).trans (le_max_right _ _)).trans hHLarge
  have hHs : Real.log 2 / ((4 / 3 : ℝ) * sDelta) ≤ H N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hHLarge
  have hHPos : 0 < H N := lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 8)) hH8
  have hExp8 : Real.exp (-(1 * H N)) ≤ 1 / 8 := by
    rw [one_mul]
    exact (Real.exp_le_exp.mpr (neg_le_neg hH8)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; norm_num)
  obtain ⟨envM, hNonUnitExp⟩ := hUnit
  let M := MGrp N
  have hM4 : 4 ≤ M := (by decide : 4 ≤ 32).trans hM32
  have hMPos : 0 < M := (by decide : 0 < 32).trans_le hM32
  have hMLeN : M ≤ N := (Nat.le_mul_of_pos_right _ hMPos).trans
    (by simpa only [pow_two] using height_sq (κ := kappa_u) hNpos)
  have hLiveLoss : 1 - PhysicalRationalEpochTape.live M N.size ≤ 1 / 8 :=
    ((PhysicalRationalEpochRate.slot_loss rh hM32 hMLeN hPrice envM).trans hSlotExp).trans hExp8
  have hLiveHalf : (1 / 2 : ℝ) ≤ PhysicalRationalEpochTape.live M N.size := by linarith
  have hNonUnit8 : (PhysicalUnmarkedLaw.rational M envM).prob
      (fun a => ¬ IsUnit (a.1 : ZMod N)) ≤ 1 / 8 := hNonUnitExp.trans hExp8
  -- Degree `n0 + 1 = nGrp N`, `n0 + 3 = ActualFieldDegree.degree kappa_u N`
  have hDegGe3 : 3 ≤ ActualFieldDegree.degree kappa_u N := (ActualFieldDegree.rounding _).2.1
  have hExactGrp : Wave3GExactAuxDegree.degree N = ActualFieldDegree.degree kappa_u N :=
    Wave3GExactAuxDegree.exact N hNpos
  let n0 : ℕ := nGrp N - 1
  have hn01 : n0 + 1 = nGrp N := by
    dsimp only [n0]; unfold nGrp; rw [hExactGrp]; omega
  have hn03 : ActualFieldDegree.degree kappa_u N = n0 + 3 := by
    dsimp only [n0]; unfold nGrp; rw [hExactGrp]; omega
  have hjp : 0 < N.size := (by decide : 0 < 64).trans_le h64
  -- Per-address coefficient non-acceptance `≤ 3 * exp (- H N)`
  have hCoeffReject : ∀ (Q r : ℕ),
      Q ∈ fieldPrimes M → r ∈ offsets M → IsUnit (Q : ZMod N) →
      (SharedRootDrawCm.coefficientLaw N (nGrp N) hjp).prob
        (fun w => ¬ ∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) Q r w = .row leaf) ≤
        3 * Real.exp (- H N) := by
    intro Q r hQ hr hU
    let seed := BitOrderedBaseSeed.seed N (nGrp N) M oddN hM4
    let gSys := PhysicalAuxiliaryCountLaw.emptySystem (nGrp N + 2)
    let σ := SharedRootDrawCm.noise N
    have hsp : 0 < σ := SharedRootDrawCm.noise_pos N
    let Pvec := OriginalFiniteCoefficientLaw.vectors σ N.size hsp hjp (nGrp N + 2)
    let Sacc := PhysicalFiniteSampler.accepts id gSys.event
    let Aacc := PhysicalAcceptedMoments.accept (N := N) Q r (seed.base.form Q r)
    have hIdx0 : Real.log (gSys.index : ℝ) ≤ (0 : ℝ) * H N := by
      have hi : gSys.index = 1 := by simp [gSys, CompatibleFiniteRoots.System.index]
      rw [hi, Nat.cast_one, Real.log_one, zero_mul]
    have hDegN : nGrp N + 2 ≤ N.size := by rw [← hn01]; omega
    have hCond : 1 - (PhysicalAcceptedMoments.rootLaw gSys σ N.size hsp hjp).prob Aacc ≤
        Real.exp (-(1 * H N)) :=
      hGuard oddN roughN hDegN seed.base hQ hr hU gSys (fun i => Fin.elim0 i) hIdx0 le_rfl hjp
    have hRem := NativeEmptyCrtGuard.removeCondition Pvec Sacc Aacc
    change 1 - Pvec.prob Aacc ≤
      (1 - Pvec.prob Sacc) + (1 - (PhysicalAcceptedMoments.rootLaw gSys σ N.size hsp hjp).prob Aacc)
      at hRem
    have hMass : Pvec.prob Sacc = FifthOwnFieldCount.finiteMean σ N.size (nGrp N + 2) (fun _ => 1) := by
      dsimp only [Pvec, Sacc, gSys]
      rw [PhysicalAuxiliaryCountLaw.emptyEvent, PhysicalMarkedGuardMeasure.mass]
      simp only [OriginalSignedRootTape.finiteMass, Set.indicator_univ, FifthOwnFieldCount.finiteMean]
    have hExh := FifthOwnFieldCount.exhaustionBound σ N.size (nGrp N + 2) h64 hsp hDegN
    have hSz1 : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans h64)
    have hSqrt : Real.sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ hSz1 (by decide : (2 : ℕ) ≠ 0)⟩
    have hTail10 : Real.exp (-((N.size : ℝ) ^ 10)) ≤ Real.exp (-(1 * H N)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hWide1.trans
        (hSqrt.trans (le_self_pow₀ hSz1 (by decide : (10 : ℕ) ≠ 0)))))
    have hSmallS : 1 - Pvec.prob Sacc ≤ 2 * Real.exp (-(1 * H N)) := by
      rw [hMass]
      exact hExh.trans (mul_le_mul_of_nonneg_left hTail10 (by norm_num))
    have hComp := AcceptedCountTransfer.complement Pvec Aacc
    have hNotA : Pvec.prob (fun w => ¬ Aacc w) ≤ 3 * Real.exp (- H N) := by
      rw [one_mul] at hCond hSmallS
      linarith only [hRem, hCond, hSmallS, hComp]
    refine (FiniteExpectation.Law.mono Pvec ?_).trans hNotA
    intro w _
    by_cases hA : Aacc w
    · have got := hA
      change PhysicalFieldSetup.run (N := N) Q r (seed.base.form Q r) w =
        .row (MainParentChildIncidences.tapeForm Q r (seed.base.form Q r) w) at got
      have hForm : seed.base.form Q r = baseForm N (nGrp N) Q r := rfl
      rw [hForm] at got
      have hHas : ∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) Q r w = .row leaf :=
        ⟨⟨Q, r, w, MainParentChildIncidences.tapeForm Q r (baseForm N (nGrp N) Q r) w⟩,
          by simp [SharedRootDrawCm.result, RoughInitializedSetupPacket.finish, got]⟩
      simp [hHas, hA]
    · by_cases hHas : ∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) Q r w = .row leaf <;>
        simp [hHas, hA]
  -- Finite prime set `S_primes` in `[alphabet kappa_u step.lower N, alphabet kappa_u step.upper N]`
  let S_primes : Finset ℕ :=
    (Finset.Icc (alphabet kappa_u step.lower N) (alphabet kappa_u step.upper N)).filter
      (fun p => p.Prime ∧ ¬ p ∣ N)
  -- Per-prime miss bound `≤ exp (-(5 * H N))` on `rGroupedPool column N`
  have hPerPrime : ∀ pTag ∈ S_primes,
      (rGroupedPool column N).mean
        (fun gs => indicator (¬ StepPrimeCleanHit rh grh room N step pTag gs)) ≤
        Real.exp (-(5 * H N)) := by
    intro pTag hpMem
    have hpFilt := Finset.mem_filter.mp hpMem
    have hpIcc := Finset.mem_Icc.mp hpFilt.1
    have hpPrime : pTag.Prime := hpFilt.2.1
    have hpNoDvd : ¬ pTag ∣ N := hpFilt.2.2
    have hpLo : alphabet kappa_u step.real.pLo N ≤ pTag := hpIcc.1
    have hpHi : pTag ≤ alphabet kappa_u step.real.pHi N := hpIcc.2
    let seed0 := BitOrderedBaseSeed.seed N (n0 + 1) M oddN hM4
    have hDim0 : n0 + 3 ≤ N.size := hn03 ▸ hDDim
    have hD2048_0 : ((n0 + 3 : ℕ) : ℝ) ≤ 2048 * FifthOwnRationalPopulation.rootScale N :=
      hn03 ▸ hD2048
    have hAlphTopBits : alphabet kappa_u (103 / 100) N ≤ 2 ^ FifthWindowCase.topBits N := by
      have hLogA : Real.log ((alphabet kappa_u (103 / 100) N : ℕ) : ℝ) ≤ 2 * H N :=
        ((div_lt_iff₀ hHPos).mp hAlph103).le
      have hLogT : 3 / 5 * (FifthOwnRationalPopulation.rootScale N * H N) ≤
          Real.log (((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ)) := by
        have h2 : 3 / 5 * FifthOwnRationalPopulation.workScale N ≤
            (FifthWindowCase.topBits N : ℝ) * Real.log 2 := hMainRanges.1
        have hlog2 : Real.log (((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ)) =
            (FifthWindowCase.topBits N : ℝ) * Real.log 2 := by push_cast; rw [Real.log_pow]
        rwa [hlog2]
      have hPosA : (0 : ℝ) < ((alphabet kappa_u (103 / 100) N : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      have hPosT : (0 : ℝ) < (((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ)) :=
        Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      have h2Le6 : 2 * H N ≤ 3 / 5 * (FifthOwnRationalPopulation.rootScale N * H N) := by
        have h10H : 10 * H N ≤ FifthOwnRationalPopulation.rootScale N * H N :=
          mul_le_mul_of_nonneg_right hSc10 hHPos.le
        linarith only [h10H, hHPos]
      have hLeR : ((alphabet kappa_u (103 / 100) N : ℕ) : ℝ) ≤
          (((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ)) :=
        (Real.log_le_log_iff hPosA hPosT).mp ((hLogA.trans h2Le6).trans hLogT)
      exact_mod_cast hLeR
    have hRoughY : ∀ p : ℕ, p.Prime → p ≤ alphabet kappa_u step.real.pLo N → ¬ p ∣ N :=
      fun p hpp hple => roughN p hpp
        (hple.trans ((alphabet_mono_exp (hStepValid.2.1.le.trans hStepTop) N).trans hAlphTopBits))
    let lowCut := alphabet kappa_u (room.algebraic : ℝ) N
    let topCut := alphabet kappa_u step.real.a1 N
    let targets := NarrowNonemptyShellDebit.shell lowCut topCut
    have hTgtPrimes : ∀ q ∈ targets, q.Prime :=
      fun _ hq => (NarrowNonemptyShellDebit.shell_mem.mp hq).1
    have hTgtRanges : ∀ q ∈ targets,
        2 ^ AuxiliaryPrintedScales.bits kappa_u ((room.narrow : ℝ) - eta_copp) N ≤ q ∧
        q ≤ topCut := by
      intro q hq
      obtain ⟨_, hqLo, hqHi⟩ := NarrowNonemptyShellDebit.shell_mem.mp hq
      have h2e : 2 ^ AuxiliaryPrintedScales.bits kappa_u ((room.narrow : ℝ) - eta_copp) N ≤ lowCut :=
        alphabet_mono_exp room.algebraicLow.le N
      exact ⟨(h2e.trans_lt hqLo).le, hqHi⟩
    obtain ⟨envSel, goodSel, hGoodHalf, hCleanProb⟩ :=
      hSel pTag hpPrime hpLo hpHi seed0.base seed0.monic seed0.irreducible seed0.degree
        hn03 hDim0 hD2048_0 hRoughY hpNoDvd targets hTgtPrimes hTgtRanges
        Finset.Subset.rfl 1 hjp Nat.one_pos (by simpa using hB1)
    have hEnvEq : envSel = envM := Subsingleton.elim _ _
    subst hEnvEq
    let P := PhysicalUnmarkedLaw.rational M envSel
    let srcFn := fun a => NarrowScheduledCapsCm.sourceCount (room.narrow : ℝ)
      step.real.pLo step.real.pHi N pTag a
    let blkFn := fun a => NarrowScheduledCapsCm.bulkCount (room.narrow : ℝ) step.real.pLo N a
    have hDebtP := hDebt pTag envSel hpLo hpHi
    have hAddr := GroupedAuxCensoredMissCm.address (N := N) (M := M) (n := nGrp N)
      hjp (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh) envSel
      goodSel srcFn blkFn (NarrowScheduledCapsCm.sourceCap_pos N)
      (NarrowScheduledCapsCm.bulkCap_pos N) hGoodHalf hDebtP hNonUnit8 hLiveHalf
    let keeps : GroupedAuxFairCm.Address → Prop := fun a =>
      (a ∈ P.support ∧ NarrowCensusCensorCm.admitted goodSel srcFn blkFn
        (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N) a) ∧
      IsUnit (a.1 : ZMod N)
    have hAddrKeeps : (1 / 8 : ℝ) ≤
        (FreshAddressTapeCm.reader N M).mean (GroupedAuxFairCm.selected keeps) := by
      dsimp only [M, MGrp] at hAddr ⊢
      rw [GroupedAuxFairCm.address_mean (n := nGrp N) hjp
        (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh) envSel keeps]
      rw [GroupedAuxFairCm.address_mean (n := nGrp N) hjp
        (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh) envSel
        (fun a => a ∈ P.support ∧ NarrowCensusCensorCm.admitted goodSel srcFn blkFn
          (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N) a)] at hAddr
      have hSameProb : P.prob (fun a => keeps a ∧ IsUnit (a.1 : ZMod N)) =
          P.prob (fun a => (a ∈ P.support ∧ NarrowCensusCensorCm.admitted goodSel srcFn blkFn
            (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N) a) ∧
            IsUnit (a.1 : ZMod N)) := by
        unfold FiniteExpectation.Law.prob
        apply P.congr
        intro a _
        by_cases hu : IsUnit (a.1 : ZMod N) <;> simp [keeps, hu]
      rwa [hSameProb]
    let y := alphabet kappa_u step.lower N
    let V := alphabet kappa_u (((step.upper : ℝ) + room.narrow) / 2) N
    let Vb := alphabet kappa_u room.narrow N
    let j : ℕ := ShortDescent.angleBins N
    let e := AuxiliaryPrintedScales.bits kappa_u ((room.narrow : ℝ) - eta_copp) N
    let CleanPred (a : GroupedAuxFairCm.Address) (w : GroupedAuxFairCm.Coefficients) : Prop :=
      let f := baseForm N (nGrp N) a.1 a.2
      let obs := Wave3GPhysicalSourceObs.observe (Q := a.1) (r := a.2) f
      let tags := fun (_ : FieldIncidences.Point) z => Wave3GPhysicalSourceObs.tags targets z
      let m (q : ℕ) := childReference q y M Vb
      let bad (q : ℕ) (Q' r' : ℕ) (label : ZMod q) :=
        deficient q y M Vb Q' r' label ∨
        (m q) ^ 2 / (j : ℝ) ^ 4 < sumErrors C q y j M Vb Q' r' label ∨
        (m q) ^ 2 / ((N.size ^ 3 : ℕ) : ℝ) ^ 4 <
          sumErrors C q y (N.size ^ 3) M Vb Q' r' label
      let readySel (v : FieldIncidences.Point) (z : Option ℤ) :=
        Wave3GPhysicalSourceObs.ordinary topCut z ∧
        ((∀ q ∈ tags v z, ¬ bad q a.1 a.2 (FieldIncidences.slope q v)) ∧
          ((tags v z).Nonempty ∧
            ∃ w' : List (Option ℤ), obs v w' = z ∧ Wave3GCentralFibreGuard.central N (nGrp N + 2) w'))
      let missSel (v : FieldIncidences.Point) (q : ℕ) (w' : List (Option ℤ)) :=
        ∀ pt ∈ childBox q y M Vb a.1 a.2 (FieldIncidences.slope q v),
          ¬ ScalarPopulations.hit (2 ^ e) q
            (Wave3GAncestorLaw.evaluation (Q := a.1) (r := a.2) f pt
              (Wave3GPhysicalFibreTape.decode (nGrp N + 2) w')).natAbs
      0 < StrongConcentration.total (FifthOwnRationalPopulation.points y M V pTag a.1 a.2)
        (Wave3GAnchorRetention.cleanBit obs readySel tags missSel) w
    let test' : GroupedAuxFairCm.Address → GroupedAuxFairCm.Coefficients → Prop :=
      fun a w =>
        keeps a ∧
        (∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) a.1 a.2 w = .row leaf) ∧
        CleanPred a w
    have hSite : ∀ a, keeps a →
        Real.exp (-((eta_copp - mEff / 2) * H N)) ≤
          (SharedRootDrawCm.coefficientLaw N (nGrp N) hjp).prob (test' a) := by
      intro a ha
      have haCopy : keeps a := ha
      obtain ⟨⟨haSupp, haGood, _, _⟩, haUnit⟩ := ha
      obtain ⟨hQ, hr⟩ := Finset.mem_product.mp haSupp
      have hRejA := hCoeffReject a.1 a.2 hQ hr haUnit
      let Lc := SharedRootDrawCm.coefficientLaw N (nGrp N) hjp
      have hUnion : ∀ {Clean : GroupedAuxFairCm.Coefficients → Prop} {lo : ℝ},
          lo ≤ (SharedRootDrawCm.coefficientLaw N (n0 + 1) hjp).prob Clean →
          (∀ w, Clean w → CleanPred a w) →
          lo ≤ Lc.prob (test' a) +
            Lc.prob (fun w => ¬ ∃ leaf,
              SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) a.1 a.2 w = .row leaf) := by
        intro Clean lo hLo hImp
        have hLo' : lo ≤ Lc.prob Clean := by
          dsimp only [Lc]
          rwa [← hn01]
        refine hLo'.trans ?_
        unfold FiniteExpectation.Law.prob
        rw [← Lc.mean_add]
        apply Lc.mono
        intro w _
        by_cases hC : Clean w
        · have hCP : CleanPred a w := hImp w hC
          by_cases hH : ∃ leaf,
              SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) a.1 a.2 w = .row leaf <;>
            simp [test', haCopy, hC, hCP, hH]
        · rw [ite_eq_right hC]
          split_ifs <;> norm_num
      have hSub : Real.exp (-((eta_copp - room.margin / 2) * H N)) ≤ Lc.prob (test' a) +
          Lc.prob (fun w => ¬ ∃ leaf,
            SharedRootDrawCm.result (N := N) (baseForm N (nGrp N)) a.1 a.2 w = .row leaf) := by
        refine hUnion (hCleanProb a haSupp haGood) ?_
        intro w hPosClean0
        refine lt_of_lt_of_le hPosClean0 ?_
        unfold StrongConcentration.total
        apply Finset.sum_le_sum
        intro v _
        unfold Wave3GAnchorRetention.cleanBit
        split_ifs with hL hR
        · exact le_rfl
        · exfalso; apply hR
          obtain ⟨⟨hOrd, hNoBad, hNe, w', _, hObsW', hCentW'⟩, hNoMissV⟩ := hL
          have hObsFn : ∀ u, Wave3GPhysicalSourceObs.observe (Q := a.1) (r := a.2)
                (seed0.base.form a.1 a.2) v u =
              Wave3GPhysicalSourceObs.observe (Q := a.1) (r := a.2) (baseForm N (nGrp N) a.1 a.2) v u := by
            intro u
            dsimp only [seed0]
            cases hn01
            rfl
          have hObsEq : Wave3GPhysicalSourceObs.observe (Q := a.1) (r := a.2)
                (seed0.base.form a.1 a.2) v =
              Wave3GPhysicalSourceObs.observe (Q := a.1) (r := a.2) (baseForm N (nGrp N) a.1 a.2) v :=
            funext hObsFn
          rw [hObsEq] at hOrd hNoBad hNe hObsW'
          have hn32 : n0 + 3 = nGrp N + 2 := by omega
          rw [hn32] at hCentW'
          refine ⟨⟨hOrd, hNoBad, hNe, w', hObsW', hCentW'⟩, ?_⟩
          rintro ⟨q, hq, hAllMissPt⟩
          apply hNoMissV
          rw [hObsEq]
          refine ⟨q, hq, fun pt hpt hHitPt => hAllMissPt pt hpt ?_⟩
          dsimp only [seed0] at hHitPt
          cases hn01
          exact hHitPt
        · norm_num
        · norm_num
      have hExpHalf : 3 * Real.exp (- H N) ≤
          (1 / 2 : ℝ) * Real.exp (-((eta_copp - room.margin / 2) * H N)) := by
        have hRate12 : eta_copp - room.margin / 2 ≤ 1 / 2 := by linarith only [hEta13, hMp]
        have hDiff : Real.log 6 ≤ (1 - (eta_copp - room.margin / 2)) * H N := by
          have hHalfH : (1 / 2 : ℝ) * H N ≤ (1 - (eta_copp - room.margin / 2)) * H N :=
            mul_le_mul_of_nonneg_right (by linarith only [hRate12]) hHPos.le
          linarith only [hH6, hHalfH]
        have hE : Real.exp (- H N) ≤
            (1 / 6 : ℝ) * Real.exp (-((eta_copp - room.margin / 2) * H N)) := by
          have h1 : - H N ≤ - Real.log 6 + (-((eta_copp - room.margin / 2) * H N)) := by
            linarith only [hDiff]
          calc Real.exp (- H N)
            _ ≤ Real.exp (- Real.log 6 + (-((eta_copp - room.margin / 2) * H N))) :=
                Real.exp_le_exp.mpr h1
            _ = (1 / 6 : ℝ) * Real.exp (-((eta_copp - room.margin / 2) * H N)) := by
                rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
                ring
        linarith only [hE]
      have hHalfGeEff : Real.exp (-((eta_copp - mEff / 2) * H N)) ≤
          (1 / 2 : ℝ) * Real.exp (-((eta_copp - room.margin / 2) * H N)) := by
        have hsMul : Real.log 2 ≤ H N * ((4 / 3 : ℝ) * sDelta) :=
          (div_le_iff₀ (by positivity : 0 < (4 / 3 : ℝ) * sDelta)).mp hHs
        have hExpLe : -((eta_copp - mEff / 2) * H N) ≤
            - Real.log 2 + (-((eta_copp - room.margin / 2) * H N)) := by
          dsimp only [mEff]
          linarith only [hsMul]
        calc Real.exp (-((eta_copp - mEff / 2) * H N))
          _ ≤ Real.exp (- Real.log 2 + (-((eta_copp - room.margin / 2) * H N))) :=
              Real.exp_le_exp.mpr hExpLe
          _ = (1 / 2 : ℝ) * Real.exp (-((eta_copp - room.margin / 2) * H N)) := by
              rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              ring
      change _ ≤ Lc.prob (test' a)
      linarith only [hRejA, hSub, hExpHalf, hHalfGeEff]
    have hGroupsEq : auxGroups N = 8 * N.size := rfl
    have hEnough : N.size ≤ auxGroups N := by rw [hGroupsEq]; omega
    have hPoolEq : rGroupedPool column N =
        FreshAuxPaidPoolCm.pool
          (GroupedAuxFairCm.group N M (nGrp N) (LatePrivateCutoffs.units η N)) (auxGroups N) := by
      unfold rGroupedPool auxCount
      rw [hηEq]
    have hAmp := hAmplify M (nGrp N) (auxGroups N) hjp hEnough keeps test' hAddrKeeps hSite
    rw [← hPoolEq] at hAmp
    refine (PrintedDovetailRound.mean_mono (rGroupedPool column N) ?_).trans hAmp
    intro gs
    by_cases hAllMiss : ∀ g ∈ gs, ¬ GroupedAuxFairCm.hit test' g
    · rw [ite_eq_left hAllMiss]
      unfold indicator
      split_ifs <;> norm_num
    · have hNotAll := hAllMiss
      push Not at hAllMiss
      obtain ⟨gElem, hgMem, hHitG⟩ := hAllMiss
      obtain ⟨⟨Q, r⟩, xs, rfl, w, hwMem, hTestW⟩ := hHitG
      obtain ⟨⟨⟨haSupp, _, hSrcLe, hBlkLe⟩, hUnitQ⟩, ⟨leaf, hLeaf⟩, hPosClean⟩ := hTestW
      obtain ⟨hQ, hr⟩ := Finset.mem_product.mp haSupp
      have hHitStep : StepPrimeCleanHit rh grh room N step pTag gs :=
        ⟨C, hC0, Q, r, xs, w, leaf, hgMem, hwMem, hLeaf, hQ, hr, hUnitQ, hSrcLe, hBlkLe, hPosClean⟩
      rw [ite_eq_right hNotAll]
      unfold indicator
      rw [ite_eq_right (not_not.mpr hHitStep)]
  -- Union bound over `pTag ∈ S_primes`
  have hEqUnion : ∀ gs,
      indicator (∃ pTag : ℕ, pTag.Prime ∧ ¬ pTag ∣ N ∧
        alphabet kappa_u step.lower N ≤ pTag ∧ pTag ≤ alphabet kappa_u step.upper N ∧
        ¬ StepPrimeCleanHit rh grh room N step pTag gs) =
      indicator (∃ pTag ∈ S_primes, ¬ StepPrimeCleanHit rh grh room N step pTag gs) := by
    intro gs
    congr 1
    apply propext
    constructor
    · rintro ⟨pTag, hpP, hpN, hpL, hpU, hMiss⟩
      exact ⟨pTag, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpL, hpU⟩, hpP, hpN⟩, hMiss⟩
    · rintro ⟨pTag, hpMem, hMiss⟩
      obtain ⟨hpIcc, hpP, hpN⟩ := Finset.mem_filter.mp hpMem
      obtain ⟨hpL, hpU⟩ := Finset.mem_Icc.mp hpIcc
      exact ⟨pTag, hpP, hpN, hpL, hpU, hMiss⟩
  simp_rw [hEqUnion]
  have hFinUnion := reader_mean_finset_union (rGroupedPool column N) S_primes
    (fun pTag gs => ¬ StepPrimeCleanHit rh grh room N step pTag gs) hPerPrime
  have hSubRange : S_primes ⊆ Finset.range (alphabet kappa_u (103 / 100) N + 1) := by
    intro p hp
    have hpU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hpU.trans (alphabet_mono_exp hStepTop N)))
  have hCardNat : S_primes.card ≤ alphabet kappa_u (103 / 100) N + 1 :=
    (Finset.card_le_card hSubRange).trans_eq (Finset.card_range _)
  have hAlphExp : (alphabet kappa_u (103 / 100) N : ℝ) ≤ Real.exp (2 * H N) := by
    have hPosA : 0 < (alphabet kappa_u (103 / 100) N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact (Real.log_le_iff_le_exp hPosA).mp ((div_lt_iff₀ hHPos).mp hAlph103).le
  have hCardExp : (S_primes.card : ℝ) ≤ Real.exp (3 * H N) := by
    have h1 : (S_primes.card : ℝ) ≤ (alphabet kappa_u (103 / 100) N : ℝ) + 1 := by
      exact_mod_cast hCardNat
    have hOneLe : (1 : ℝ) ≤ Real.exp (2 * H N) :=
      Real.one_le_exp (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp (1 * H N) := by
      rw [one_mul]
      have hLog2 : Real.log 2 ≤ H N :=
        (Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 8)).trans hH8
      exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp hLog2
    calc (S_primes.card : ℝ)
      _ ≤ (alphabet kappa_u (103 / 100) N : ℝ) + 1 := h1
      _ ≤ 2 * Real.exp (2 * H N) := by linarith
      _ ≤ Real.exp (1 * H N) * Real.exp (2 * H N) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (3 * H N) := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ (S_primes.card : ℝ) * Real.exp (-(5 * H N)) := hFinUnion
    _ ≤ Real.exp (3 * H N) * Real.exp (-(5 * H N)) :=
        mul_le_mul_of_nonneg_right hCardExp (Real.exp_pos _).le
    _ = Real.exp (-(2 * H N)) := by rw [← Real.exp_add]; ring_nf

/-- Master analytic grouped-pool bound: for any subdivided `room : Room target g` and
`column.auxiliaryCount = room.parameters.auxiliaryCount`, eventually for all odd rough `N`,
`(rGroupedPool column N).mean (indicator (rawBadGroupedCleanShell rh grh room N)) ≤ 1 / 40`
simultaneously across ALL bands `step ∈ room.chain` and ALL rough primes `pTag` in every band! -/
theorem grouped_clean_shell_all_bands_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (hSubdiv : RoomSubdivided room) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N],
        (rGroupedPool column N).mean
          (fun gs => indicator (rawBadGroupedCleanShell rh grh room N gs)) ≤ (1 / 40 : ℝ) := by
  have hListEv : ∀ (xs : List RationalPeelingPlanCm.Step),
      (∀ step ∈ xs, step ∈ room.chain) →
      ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
        ∀ [NeZero N],
          (rGroupedPool column N).mean
            (fun gs => indicator (∃ step ∈ xs, ∃ pTag : ℕ,
              pTag.Prime ∧ ¬ pTag ∣ N ∧
              alphabet kappa_u step.lower N ≤ pTag ∧
              pTag ≤ alphabet kappa_u step.upper N ∧
              ¬ StepPrimeCleanHit rh grh room N step pTag gs)) ≤
            (xs.length : ℝ) * Real.exp (-(2 * H N)) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      refine Eventually.of_forall fun N _ _ _ => ?_
      have hZ : (fun gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) =>
          indicator (∃ step ∈ ([] : List RationalPeelingPlanCm.Step), ∃ pTag : ℕ,
            pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u step.lower N ≤ pTag ∧
            pTag ≤ alphabet kappa_u step.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N step pTag gs)) = fun _ => 0 := by
        funext gs; simp [indicator]
      rw [hZ, Reader.mean_const]; simp
    | cons hd tl ih =>
      intro hSub
      have hHdMem := hSub hd List.mem_cons_self
      obtain ⟨hIn, _, hTop, hVal⟩ := peelingChain_steps_valid room.chain room.valid hd hHdMem
      obtain ⟨hW, _, hG⟩ := hSubdiv hd hHdMem
      filter_upwards [
        single_step_all_primes_clean_shell_eventual rh grh room column auxEq hd
          hIn hTop hVal hW hG,
        ih (fun s hs => hSub s (List.mem_cons_of_mem _ hs))] with N hHead hTail
      intro oddN roughN nz
      have hPoint : ∀ gs,
          indicator (∃ step ∈ hd :: tl, ∃ pTag : ℕ,
            pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u step.lower N ≤ pTag ∧
            pTag ≤ alphabet kappa_u step.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N step pTag gs) ≤
          indicator (∃ pTag : ℕ,
            pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u hd.lower N ≤ pTag ∧
            pTag ≤ alphabet kappa_u hd.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N hd pTag gs) +
          indicator (∃ step ∈ tl, ∃ pTag : ℕ,
            pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u step.lower N ≤ pTag ∧
            pTag ≤ alphabet kappa_u step.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N step pTag gs) := by
        intro gs
        let P0 : Prop := ∃ pTag : ℕ, pTag.Prime ∧ ¬ pTag ∣ N ∧
          alphabet kappa_u hd.lower N ≤ pTag ∧ pTag ≤ alphabet kappa_u hd.upper N ∧
          ¬ StepPrimeCleanHit rh grh room N hd pTag gs
        let PT : Prop := ∃ step ∈ tl, ∃ pTag : ℕ, pTag.Prime ∧ ¬ pTag ∣ N ∧
          alphabet kappa_u step.lower N ≤ pTag ∧ pTag ≤ alphabet kappa_u step.upper N ∧
          ¬ StepPrimeCleanHit rh grh room N step pTag gs
        have hIff : (∃ step ∈ hd :: tl, ∃ pTag : ℕ, pTag.Prime ∧ ¬ pTag ∣ N ∧
            alphabet kappa_u step.lower N ≤ pTag ∧ pTag ≤ alphabet kappa_u step.upper N ∧
            ¬ StepPrimeCleanHit rh grh room N step pTag gs) ↔ (P0 ∨ PT) := by
          simp [P0, PT, List.mem_cons, or_and_right, exists_or]
        rw [show indicator (∃ step ∈ hd :: tl, ∃ pTag : ℕ, pTag.Prime ∧ ¬ pTag ∣ N ∧
              alphabet kappa_u step.lower N ≤ pTag ∧ pTag ≤ alphabet kappa_u step.upper N ∧
              ¬ StepPrimeCleanHit rh grh room N step pTag gs) = indicator (P0 ∨ PT) from
            congrArg indicator (propext hIff)]
        exact indicator_or_le P0 PT
      have hM := PrintedDovetailRound.mean_mono (rGroupedPool column N) hPoint
      rw [Reader.mean_add] at hM
      have h1 := hHead oddN roughN
      have h2 := hTail oddN roughN
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  filter_upwards [
    hListEv room.chain (fun _ h => h),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop
      (Real.log (40 * (room.chain.length + 1 : ℝ)) / 2)] with N hChain hHLarge
  intro oddN roughN nz
  have h1 := hChain oddN roughN
  have hMul : Real.log (40 * (room.chain.length + 1 : ℝ)) ≤ 2 * H N := by
    linarith
  have hPos40 : 0 < 40 * (room.chain.length + 1 : ℝ) := by positivity
  have hExpLe : Real.exp (-(2 * H N)) ≤ 1 / (40 * (room.chain.length + 1 : ℝ)) := by
    calc Real.exp (-(2 * H N))
      _ ≤ Real.exp (- Real.log (40 * (room.chain.length + 1 : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hMul)
      _ = 1 / (40 * (room.chain.length + 1 : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log hPos40, one_div]
  have hCap : (room.chain.length : ℝ) * Real.exp (-(2 * H N)) ≤ 1 / 40 := by
    calc (room.chain.length : ℝ) * Real.exp (-(2 * H N))
      _ ≤ (room.chain.length : ℝ) * (1 / (40 * (room.chain.length + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hExpLe (Nat.cast_nonneg _)
      _ ≤ 1 / 40 := by
          rw [mul_one_div, div_le_iff₀ hPos40]
          linarith
  exact h1.trans hCap

end GroupedCleanShellAnalytic

/-! ## Section 4. Stage 1 (`clearSourceD`) -> Stage 2 (`Stage2ReadyCm`) -> Stage 3/4 Wiring
    & Master `GoldenIdealFloorData` / `CoppersmithGoal` Closure -/

/-- Exact body of `Wave3GFloorDataCm.FloorData` (definitionally equal by `rfl`). -/
@[expose] def GoldenFloorData (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v) : Prop :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  letI : Nonempty (Reduced (u * v)) := KalaiClassLaw.nonempty_reduced pos
  ∃ (before fresh budget : ℕ) (mask : List Bool → Mask (u * v))
    (crt : CofinalGuardedIdealCRTCm.View u v
      (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) budget)
    (spill : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop)
    (fault : Phase → Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop),
    let finish := CofinalOversampleClosedReplayCm.finish
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      column privateRates margin (u * v) k pos
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask
    let nativeFault := failed column privateRates margin k pos rh cg (fuel := before + fresh)
    (∀ seed (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Reduced (u * v)),
      (ReachedPrivatePlanAgreement.fixed
        (CofinalGuardedIdealFloorCm.priced (u := u) (v := v)
          (B privateRates) (ζ privateRates) rh cg finish seed)
        draws).depth ≤ before + fresh) ∧
    (1 / 4 : ℝ) * Real.exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤ prob admit ∧
    (∀ x, (∃ p, nativeFault p x) → ∃ p, fault p x) ∧
    (∀ x, fault .reconstruction x → ∃ p, nativeFault p x) ∧
    (∀ p, p ≠ .reconstruction →
      prob (fun x => admit x ∧ fault p x) ≤ Wave3GConstantBatch.phasePrice p * prob admit) ∧
    (∀ x, crt.admitted x → admit x) ∧
    prob spill ≤ (3 / 50 : ℝ) * prob admit ∧
    (∀ x, admit x ∧ fault .reconstruction x → crt.admitted x ∨ spill x) ∧
    (∀ x, crt.returned x →
      earlyPrivateWinner privateRates rh cg x ∨
      returnedWinner column privateRates margin k pos rh cg x)

/-- Exact body of `Wave3GFloorDataCm.IdealFloorData` (definitionally equal by `rfl`). -/
@[expose] def GoldenIdealFloorData (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    Prop :=
  ∀ {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k padding : ℕ),
      0 < (z : ℝ) → (z : ℝ) ≤ 1 / 4000 → 0 < (margin : ℝ) → (margin : ℝ) ≤ room.reserve →
      (margin : ℝ) ≤ 1 / 10000 →
      15 ≤ k → k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding →
      gen k = g →
      value column.base = room.common → value column.slack = z → value privateRates.slack = z →
      (value column.base : ℝ) < value privateRates.base →
      column.descending = room.parameters.descending →
      column.auxiliaryCount = room.parameters.auxiliaryCount →
      column.algebraic = room.parameters.algebraic →
      2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k →
      ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          u.Coprime (3 * v) → ∀ pos : 0 < u * v,
          GoldenFloorData rh grh column privateRates margin k pos

/-- Subdivided `GoldenIdealFloorData`: assumes `RoomSubdivided room` (automatically supplied by
`selected_subdivided`) and directly closes `ChallengeShapeAudit.CoppersmithGoal`! -/
@[expose] def SubdividedGoldenIdealFloorData
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) : Prop :=
  ∀ {target : ℝ} {g : ℕ} (room : Room target g), RoomSubdivided room →
    ∀ (column privateRates : Parameters) (z margin : ℚ) (k padding : ℕ),
      0 < (z : ℝ) → (z : ℝ) ≤ 1 / 4000 → 0 < (margin : ℝ) → (margin : ℝ) ≤ room.reserve →
      (margin : ℝ) ≤ 1 / 10000 →
      15 ≤ k → k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding →
      gen k = g →
      value column.base = room.common → value column.slack = z → value privateRates.slack = z →
      (value column.base : ℝ) < value privateRates.base →
      column.descending = room.parameters.descending →
      column.auxiliaryCount = room.parameters.auxiliaryCount →
      column.algebraic = room.parameters.algebraic →
      2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k →
      ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          u.Coprime (3 * v) → ∀ pos : 0 < u * v,
          GoldenFloorData rh grh column privateRates margin k pos

/-- `SubdividedGoldenIdealFloorData rh grh` directly closes `ChallengeShapeAudit.CoppersmithGoal`
by pairing with `selected_subdivided` and `CofinalOversampleProductionObservedCm.floor`! -/
theorem coppersmithGoal_of_subdivided_floor_data
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (hFloor : SubdividedGoldenIdealFloorData rh grh) :
    ChallengeShapeAudit.CoppersmithGoal := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  let C := CofinalOversampledWideFirstCoreCm.checked
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
  apply CofinalScheduledWinsCm.challenge C rh grh
  intro ε ep
  let ε' := min ε (1 / 2500 : ℝ)
  have ep' : 0 < ε' := lt_min ep (by norm_num)
  obtain ⟨target, g, room, column, p, z, margin, k, padding, hSub, zp, small, fit', mp, mr, late,
    literal, generation, colEq, colSlack, privateSlack, marginBase, ratePlus, outer', specs,
    count, alg⟩ := selected_subdivided ε' ep'
  have fit : (z : ℝ) / 32 ≤ ε / 2 := by
    have hle : ε' ≤ ε := min_le_left _ _
    linarith only [fit', hle]
  have outer : coefficient k < C_m + ε / 4 := by
    have hle : ε' ≤ ε := min_le_left _ _
    linarith only [outer', hle]
  have m10000 : (margin : ℝ) ≤ 1 / 10000 := by
    have hcm : C_m = 2 * b_copp := by unfold b_copp; ring
    have hcoeff : (BitYCutoffCm.coefficient g : ℝ) = coefficient k := by
      unfold coefficient; rw [generation]
    have hroom := room.room
    have hle : ε' ≤ 1 / 2500 := min_le_right _ _
    linarith only [mr, hroom, hcoeff, outer', hle, hcm, room.narrowLower, room.wider]
  have base : (19 / 20 : ℝ) ≤ B p := by
    change (19 / 20 : ℝ) ≤ (value p.base : ℝ)
    rw [colEq] at marginBase
    linarith only [b_copp_bounds.1, room.narrowLower, room.wider, marginBase]
  have zp' : (0 : ℝ) < ζ p := by change (0 : ℝ) < (value p.slack : ℝ); rwa [privateSlack]
  have small' : (ζ p : ℝ) ≤ 1 / 4000 := by
    change (value p.slack : ℝ) ≤ 1 / 4000; rwa [privateSlack]
  have rate : 2 * (B p : ℝ) < (BitYCutoffCm.coefficient (gen k) : ℝ) := by
    change 2 * (value p.base : ℝ) < coefficient k
    linarith only [ratePlus, zp]
  have privatePaid := CofinalOversampleClosedReplayCm.replay
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    column p margin k padding literal base zp' small' rate rh cg
  have admittedFloor := hFloor room hSub column p z margin k padding zp small mp mr m10000 late
    literal generation colEq colSlack privateSlack marginBase specs count alg ratePlus
  refine ⟨k, by omega, outer, ?_⟩
  filter_upwards [CofinalAdmittedArithmeticCm.split rh grh, privatePaid, admittedFloor,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0, eventually_ge_atTop (4 : ℕ)]
    with N arithmetic paid flr H0 large
  intro composite admission
  obtain ⟨_, odd, rough, scale, _nonempty, u, v, same, u2, v2, cop⟩ := arithmetic composite admission
  letI : Fact (2 < u) := ⟨u2⟩
  letI : Fact (2 < v) := ⟨v2⟩
  subst same
  have pos : 0 < u * v := by omega
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  haveI : Nonempty (Reduced (u * v)) := KalaiClassLaw.nonempty_reduced pos
  obtain ⟨before, fresh, budget, mask, crt, spill, fault,
    fits, massA, priorityCover, reconSub, earlier, inside, spillPrice, ready, replay⟩ :=
    flr admission odd rough u v rfl cop pos
  have hz : (ζ p : ℝ) = (z : ℝ) := by
    change ((value p.slack : ℚ) : ℝ) = (z : ℝ); rw [privateSlack]
  have massWin := CofinalOversampleProductionObservedCm.floor column p margin k pos rh cg
    before fresh budget mask odd cop crt spill fault
    fits massA priorityCover reconSub earlier inside spillPrice ready replay
  rw [hz] at massWin
  let fuel := NumericPrivateExtractionCm.inputBits rh cg (u * v) (raw (u * v) (B p) (ζ p))
  apply CofinalSelectedNativePlanCm.admitted C rh cg ε (u * v) k _ fuel
    (CofinalOversampleClosedReplayCm.plan CofinalOddNarrowRunCm.block
      CofinalOversampleMainTrimCm.block column p margin k rh cg pos)
    scale H0 z fit massWin
  intro m adequate x won
  exact paid u v rfl pos odd large (List.ofFn x) (by simpa only [List.length_ofFn] using adequate) won

/-- Exact non-`.d` stack identity bridging Stage 1's `FreshSetupBootCm.configured` directly to
Stage 2's `compactIn_of_outPrelude_clearD` and `stage2_concrete_exec_from_prelude_clearD`! -/
theorem configured_nonD_eq_setup (N idx cut : ℕ) (payload : T) :
    ∀ p : Compact.Stack, p ≠ .d →
      FreshSetupBootCm.configured N idx cut payload false p =
        Compact.setup (Compact.bin N) (Compact.bin idx) (Compact.bin cut) [] [] [] p := by
  intro p hp
  have hFlag0 : Compact.bin 0 = [] := by
    have hs := Compact.bin_len 0
    rw [Nat.size_zero] at hs
    exact List.length_eq_zero_iff.mp hs
  cases p with
  | d => exact (hp rfl).elim
  | x => rfl
  | j => rfl
  | f => rfl
  | clock => rfl
  | flag =>
    change Compact.bin (Bool.toNat false) = []
    exact hFlag0

/-- Two `Setting k N` records represent the exact same underlying Main field and discriminant
when they share `(s.n, s.Q, s.r, s.f, s.xs, bad)`. `MainHybridFairReaderCm` only reads these
geometric fields (never `region.f`, `region.W`, `region.K`, `region.coeff`, `region.lim`, or `s.N`)! -/
structure SameMainField {N k : ℕ} (a₁ a₂ : Setting k N) : Prop where
  n_eq : a₁.s.n = a₂.s.n
  Q_eq : a₁.s.Q = a₂.s.Q
  r_eq : a₁.s.r = a₂.s.r
  f_eq : n_eq ▸ a₁.s.f = a₂.s.f
  xs_eq : a₁.s.xs = a₂.s.xs
  bad_eq : a₁.bad = a₂.bad

private theorem forms_form_heq_of_sameMainField {N k : ℕ} {a₁ a₂ : Setting k N}
    (h : SameMainField a₁ a₂) (inside : Bool) :
    (h.n_eq ▸ BitYSource.Forms.form inside a₁.s : FieldIncidences.Form (a₂.s.n + 2)) =
      BitYSource.Forms.form inside a₂.s := by
  rcases a₁ with ⟨rh₁, grh₁, ⟨N₁, n₁, Q₁, r₁, f₁, v₁, xs₁, w₁, p1₁, p2₁⟩, bad₁, key₁⟩
  rcases a₂ with ⟨rh₂, grh₂, ⟨N₂, n₂, Q₂, r₂, f₂, v₂, xs₂, w₂, p1₂, p2₂⟩, bad₂, key₂⟩
  rcases h with ⟨hn, hQ, hr, hf, hxs, _⟩
  dsimp only at hn hQ hr hf hxs
  subst hn hQ hr hf hxs
  rfl

private theorem frame_congr_of_geom {N : ℕ}
    (r₁ r₂ : BitYSource.Rank.Request N)
    (rh₁ rh₂ : RiemannHypothesis) (grh₁ grh₂ : CharacterAbel.GRH)
    (ch₁ ch₂ : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (marked : Bool) (rawC algC candC : ℕ)
    (hS : r₁.s = r₂.s)
    (hNorm : ∀ v, BitPrivateInternalInput.norm r₁.F v = BitPrivateInternalInput.norm r₂.F v)
    (hP : r₁.params.p = r₂.params.p ∧ r₁.params.y = r₂.params.y ∧
      r₁.params.Y = r₂.params.Y ∧ r₁.params.base = r₂.params.base ∧
      r₁.params.room = r₂.params.room ∧ r₁.params.fast = r₂.params.fast ∧
      r₁.params.live = r₂.params.live ∧ r₁.params.bad = r₂.params.bad)
    (hCh : ch₁ = ch₂) :
    MainHybridFairReaderCm.frame r₁ rh₁ grh₁ ch₁ marked rawC algC candC =
      MainHybridFairReaderCm.frame r₂ rh₂ grh₂ ch₂ marked rawC algC candC := by
  cases Subsingleton.elim rh₁ rh₂
  cases Subsingleton.elim grh₁ grh₂
  subst hCh
  have hOnce : MainHybridFairReaderCm.once r₁ rh₁ grh₁ ch₁ marked =
      MainHybridFairReaderCm.once r₂ rh₁ grh₁ ch₁ marked := by
    unfold MainHybridFairReaderCm.once MainHybridFairReaderCm.rank
    rw [hS]
    apply congrArg (Reader.bind _)
    funext i
    cases PhysicalStripRank.decode r₂.s.q r₂.s.M r₂.s.V r₂.s.Q r₂.s.r r₂.s.slope i with
    | none => rfl
    | some v =>
      unfold MainHybridFairReaderCm.point MainHybridFairReaderCm.report
        MainHybridFairReaderCm.children BitYSource.Rank.Request.task
      dsimp only
      rw [hS, hNorm v, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
        hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2]
  unfold MainHybridFairReaderCm.frame
  rw [hOnce]

private theorem completed_congr_of_sameMainField {N k : ℕ} (c : RetimedMainCallbackCm.Plan N)
    {a₁ a₂ : Setting k N} (h : SameMainField a₁ a₂) (q : ℕ) (s : ZMod q) (h' j : ℕ) :
    RetimedMainFloorOrdinaryCm.completed c a₁ s h' j =
      RetimedMainFloorOrdinaryCm.completed c a₂ s h' j := by
  rcases a₁ with ⟨rh₁, grh₁, ⟨N₁, n₁, Q₁, r₁, f₁, v₁, xs₁, w₁, p1₁, p2₁⟩, bad₁, key₁⟩
  rcases a₂ with ⟨rh₂, grh₂, ⟨N₂, n₂, Q₂, r₂, f₂, v₂, xs₂, w₂, p1₂, p2₂⟩, bad₂, key₂⟩
  rcases h with ⟨hn, hQ, hr, hf, hxs, hbad⟩
  dsimp only at hn hQ hr hf hxs hbad
  subst hn hQ hr hf hxs hbad
  cases Subsingleton.elim rh₁ rh₂
  cases Subsingleton.elim grh₁ grh₂
  unfold RetimedMainFloorOrdinaryCm.completed RetimedMainFloorOrdinaryCm.restored
    RetimedMainFloorOrdinaryCm.reader RetimedMainFloorOrdinaryCm.request
    RetimedMainFloorOverrideCm.widened RetimedMainCallbackCm.Plan.later
    BitYSource.Rank.Region.internal BitYSource.Forms.region
  rfl

private theorem inner_congr_of_field_eq {N k : ℕ} (c : RetimedMainCallbackCm.Plan N)
    {a₁ a₂ : Setting k N} (h : SameMainField a₁ a₂) :
    ∀ (h' j q : ℕ) (s : ZMod q),
      MainHybridFairReaderCm.inner c a₁ h' j q s = MainHybridFairReaderCm.inner c a₂ h' j q s := by
  have hNormT : ∀ v, BitPrivateInternalInput.norm (BitYSource.Forms.form true a₁.s) v =
      BitPrivateInternalInput.norm (BitYSource.Forms.form true a₂.s) v := by
    intro v
    rcases a₁ with ⟨_, _, ⟨_, n₁, Q₁, r₁, f₁, _, xs₁, _, _, _⟩, _, _⟩
    rcases a₂ with ⟨_, _, ⟨_, n₂, Q₂, r₂, f₂, _, xs₂, _, _, _⟩, _, _⟩
    rcases h with ⟨hn, hQ, hr, hf, hxs, _⟩
    dsimp only at hn hQ hr hf hxs ⊢
    subst hn hQ hr hf hxs
    rfl
  intro h'
  induction h' with
  | zero => intro _ _ _; rfl
  | succ h' ih =>
    intro j q s
    unfold MainHybridFairReaderCm.inner
    by_cases h1 : q ≤ 2 ^ (c.level (j + 1)).bits
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : q ≤ 2 ^ (c.level (j + 1)).frame.cut
      · rw [ite_eq_left h2, ite_eq_left h2]; exact ih (j + 1) q s
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : (c.cut (j + 1)).next = c.schedule.terminal
        · rw [ite_eq_left h3, ite_eq_left h3]
          exact completed_congr_of_sameMainField c h q s h' (j + 1)
        · rw [ite_eq_right h3, ite_eq_right h3]
          apply frame_congr_of_geom
          · unfold MainHybridReaderCm.withChild RetimedMainCallbackCm.Plan.later
              BitYSource.Rank.Region.internal BitYSource.Forms.region
            dsimp only
            rw [h.Q_eq, h.r_eq]
          · intro v
            exact hNormT v
          · unfold MainHybridReaderCm.withChild RetimedMainCallbackCm.Plan.later
              BitYSource.Rank.Region.internal BitYSource.Forms.region
            dsimp only
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.bad_eq⟩
          · funext p u
            simp only [ih (j + 1) p u]
    · rw [ite_eq_right h1, ite_eq_right h1]

theorem root_congr_of_field_eq {N k : ℕ} (c : RetimedMainCallbackCm.Plan N)
    {a₁ a₂ : Setting k N} (h : SameMainField a₁ a₂) (p : ℕ) :
    MainHybridFairReaderCm.root c a₁ p = MainHybridFairReaderCm.root c a₂ p := by
  have hNormF : ∀ v, BitPrivateInternalInput.norm (BitYSource.Forms.form false a₁.s) v =
      BitPrivateInternalInput.norm (BitYSource.Forms.form false a₂.s) v := by
    intro v
    rcases a₁ with ⟨_, _, ⟨_, n₁, Q₁, r₁, f₁, _, xs₁, _, _, _⟩, _, _⟩
    rcases a₂ with ⟨_, _, ⟨_, n₂, Q₂, r₂, f₂, _, xs₂, _, _, _⟩, _, _⟩
    rcases h with ⟨hn, hQ, hr, hf, hxs, _⟩
    dsimp only at hn hQ hr hf hxs ⊢
    subst hn hQ hr hf hxs
    rfl
  unfold MainHybridFairReaderCm.root
  apply frame_congr_of_geom
  · unfold MainHybridReaderCm.withChild RetimedMainCallbackCm.Plan.first
      BitYSource.Rank.Region.top BitYSource.Forms.region
    dsimp only
    rw [h.Q_eq, h.r_eq]
  · intro v; exact hNormF v
  · unfold MainHybridReaderCm.withChild RetimedMainCallbackCm.Plan.first
      BitYSource.Rank.Region.top BitYSource.Forms.region
    dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.bad_eq⟩
  · funext q s
    unfold MainHybridFairReaderCm.child
    simp only [inner_congr_of_field_eq c h]

theorem readRows_congr_of_field_eq {N k : ℕ} (c : RetimedMainCallbackCm.Plan N)
    {a₁ a₂ : Setting k N} (h : SameMainField a₁ a₂) (lo hi : ℕ) :
    ∀ (start : ℕ) (rows : List (Row N)),
      MainJoinedSignedDriverCm.readRows c a₁ lo hi start rows =
        MainJoinedSignedDriverCm.readRows c a₂ lo hi start rows
  | _, [] => rfl
  | start, hd :: rows => by
    unfold MainJoinedSignedDriverCm.readRows
    have hRoot : MainHybridFairReaderCm.root c a₁ = MainHybridFairReaderCm.root c a₂ :=
      funext (root_congr_of_field_eq c h)
    have hTail := readRows_congr_of_field_eq c h lo hi (start + 1) rows
    rw [hRoot, hTail, h.Q_eq, h.r_eq]

theorem installed_sameMainField_total
    {N k : ℕ} [NeZero N] (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {built : T} (good : BitYBaseCalls.Coefficients N (nMain N) built)
    (q : ProbePlanNumbersCm.Query) (hqN : q.N = N)
    (a b : ℕ) (positive : 0 < b) (lo : a ≤ b)
    (leaf : RoughInitializedSetupPacket.Accepted (nMain N))
    (hFieldEq : leaf.field =
      MainParentChildIncidences.tapeForm leaf.Q leaf.r
        (baseForm N (nMain N) leaf.Q leaf.r) leaf.coefficients)
    (field : Setting k q.N) (probes : T)
    (hn : field.s.n = nMain N)
    (hQ : field.s.Q = leaf.Q) (hr : field.s.r = leaf.r)
    (hf : (hn ▸ field.s.f : FieldIncidences.Form (nMain N + 2)) =
      baseForm N (nMain N) leaf.Q leaf.r)
    (hxs : field.s.xs = leaf.coefficients)
    (hbad : field.bad = MainSettledSettingCm.discriminant N leaf) :
    SameMainField
      (hqN ▸ CofinalMainCorrectedKeyCm.installed q a b positive lo field probes)
      (CofinalMainTotalSampleSettingCm.total (k := k) rh cg good .nil .nil
        ⟨(CofinalMainPoolLawCm.raw leaf).1, (CofinalMainPoolLawCm.raw leaf).2⟩) := by
  rcases q with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = N at hqN
  subst hqN
  have hLeafFor : CofinalMainTotalSampleSettingCm.leafFor qN (nMain qN) leaf.Q leaf.r
      leaf.coefficients = leaf := by
    cases leaf with
    | mk Q r xs fld =>
      dsimp only [CofinalMainTotalSampleSettingCm.leafFor] at hFieldEq ⊢
      rw [hFieldEq]
  refine ⟨hn, hQ, hr, hf, hxs, ?_⟩
  change field.bad = MainSettledSettingCm.discriminant qN
    (CofinalMainTotalSampleSettingCm.leafFor qN (nMain qN) leaf.Q leaf.r leaf.coefficients)
  rw [hLeafFor, hbad]

theorem stage2_installed_geometry
    {k : ℕ} (q : ProbePlanNumbersCm.Query) (a b : ℕ) (positive : 0 < b) (lo : a ≤ b)
    (field : Setting k q.N) (probes : T)
    (hQ : field.s.Q ∈ FifthIncoming.fieldPrimes (Wave3GPrivateTenMainInputs.fieldHeight q.N))
    (hr : field.s.r ∈ FifthIncoming.offsets (Wave3GPrivateTenMainInputs.fieldHeight q.N))
    (h16 : 16 ≤ Wave3GPrivateTenMainInputs.fieldHeight q.N) :
    MainHybridParityCm.Geometry (CofinalMainCorrectedKeyCm.installed q a b positive lo field probes) :=
  ⟨hQ, hr, h16⟩

/-- Concrete Stage-3 Wide resident context and `N.size ^ 3 + 1` discriminant eligibility. -/
@[expose] def concreteWideInput
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (pos : 0 < u * v) (hDegWide : nWide (B column) (u * v) + 2 ≤ (u * v).size)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ) (wideRaw : T)
    (hWideRaw : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
      (.row setupOut.wide.leafWide) wideRaw) :
    WideReachedContextCodecCm.Input :=
  WideContextFromSlotCm.input rh (Link1AcceptedClosure.production_character_grh grh)
    (MWide (B column) (u * v)) rowCount pos hDegWide
    setupOut.wide.hWideSlotRun wideRaw hWideRaw

theorem concreteWideEligible
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (pos : 0 < u * v) (h64 : 64 ≤ (u * v).size)
    (hDegWide : nWide (B column) (u * v) + 2 ≤ (u * v).size)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ) (wideRaw : T)
    (hWideRaw : OutcomeR (u * v) (Strong (nWide (B column) (u * v)))
      (.row setupOut.wide.leafWide) wideRaw) :
    (WideReachedResidentRowCm.bad
      (concreteWideInput pos hDegWide setupOut rowCount wideRaw hWideRaw).row).natAbs.size ≤
      (u * v).size ^ 3 + 1 :=
  WideContextFromSlotCm.eligible rh (Link1AcceptedClosure.production_character_grh grh)
    (MWide (B column) (u * v)) rowCount pos hDegWide
    setupOut.wide.hWideSlotRun wideRaw hWideRaw
    (setupOut.wide.PWide none) (setupOut.wide.hPWideForm none).symm h64
    (setupOut.wide.hPWideCoeff none)

/-- Align `(loMain, hiMain)` on `concreteStage34RawReaders` while keeping all `.auxiliary` and
`.sparse` raw reader fields definitionally equal (`rfl`)! -/
@[expose] def overrideRawReadersMainBounds
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (loMain hiMain : ℕ)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw) :
    Stage34RawReaders (u := u) (v := v) column privateRates :=
  { concreteStage34RawReaders column privateRates phys wideRawOf with
    loMain := loMain
    hiMain := hiMain }

/-- Full-rate Stage-4 `landingBill ≤ publicBudget` at combined Stages 1–4 rate
`max (2 * B column + margin / 2) (2 * B privateRates + z / 2)`. -/
theorem concrete_stage4_room_ready_eventual_at_bFull
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    {X : ℕ → Type}
    (lo hi M : Cost X) (rows : ∀ N, X N → List (Record N))
    (wFirst wGrouped wPrelude wMain wRec wPrep : Cost X)
    (wWide wScan1 wMir wInst wNar wScan2 : Cost X)
    (sourceStore : ∀ N, X N → Store Tape Cell)
    (firstWork mixWork : Cost X)
    (baseStore : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    (copyCap driverWork : Cost X)
    (hStage123Rate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      (fun N w =>
        wFirst N w + wGrouped N w + wPrelude N w + wMain N w + wRec N w +
          MainReachedFactorReturnCm.scanFee (lo N w) (hi N w) (M N w) (rows N w) +
          wPrep N w + wWide N w + wScan1 N w + wMir N w + wInst N w +
          wNar N w + wScan2 N w))
    (hFirstRate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      firstWork)
    (hWideLenRate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      (fun N w => ((sourceStore N w) CofinalPostNarrowRulesCm.wideSource).length))
    (hMixRate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      mixWork)
    (hCopyCapRate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      copyCap)
    (hDriverRate : Rate
      (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2))
      driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ copyCap N w) :
    ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
        (stage4TotalStagesWork (lo N w) (hi N w) (M N w) (rows N w)
          (wFirst N w) (wGrouped N w) (wPrelude N w) (wMain N w) (wRec N w) (wPrep N w)
          (wWide N w) (wScan1 N w) (wMir N w) (wInst N w) (wNar N w) (wScan2 N w)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (sourceStore N w) (firstWork N w) (mixWork N w))
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort (baseStore N w) + 1 + driverWork N w)) ≤
      publicBudget k N := by
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBcolEq : (B column : ℝ) = (value column.base : ℝ) := rfl
  have hBprivEq : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
  have hGapReal : (B column : ℝ) < (B privateRates : ℝ) := by
    rw [hBcolEq, hBprivEq]; exact marginBase
  have hBase1920 : (19 / 20 : ℝ) ≤ B privateRates := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  obtain ⟨hPrivClock, hPrivHalfClock, hColClock, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds
      room column privateRates z margin k zp mp mr genEq colEq hclock
  have hbStrict :
      max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) <
        coefficient k :=
    max_lt hColClock hPrivHalfClock
  exact golden_stage4_work_fits_publicBudget_at_rate column privateRates margin k
    lo hi M rows wFirst wGrouped wPrelude wMain wRec wPrep
    wWide wScan1 wMir wInst wNar wScan2 sourceStore firstWork mixWork
    baseStore copyCap driverWork hStage123Rate hbStrict hFirstRate hWideLenRate hMixRate
    hCopyCapRate hDriverRate hCopies hBase1920 hZetaPos hZetaSmall hPrivClock

/-- Upgraded 4-phase `Wave3GPhaseFaultsCm.PhasePredicates` using `concreteAuxBadFull`! -/
@[expose] def goldenPhasePredicatesFull
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (rawBadGs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)) → Prop)
    (rdr : letI : NeZero (u * v) := ⟨pos.ne'⟩
      Stage34RawReaders (u := u) (v := v) column privateRates) :
    Wave3GPhaseFaultsCm.PhasePredicates (u := u) (v := v)
      (raw := raw (u * v) (B privateRates) (ζ privateRates))
      (fuel := s.toAdmitted.before + s.toAdmitted.fresh) :=
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let excl := cleanExcl rh grh k odd s.hfit4 (B column) s.hgood
  { setupBad := setupBadStrict rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh
    cascadeBad := goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
      s.toAdmitted.before s.toAdmitted.fresh
      (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood rdr.loMain rdr.hiMain)
    auxBad := concreteAuxBadFull rh grh column privateRates margin
      s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide excl rawBadGs
      rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
      rdr.dfltCN rdr.rawTailN rdr.rawRsN
    sparseBad := concreteSparseBad rh grh column privateRates
      s.toAdmitted.before s.toAdmitted.fresh excl
      rdr.dfltCS rdr.rawTailS rdr.rawLedgerOf }

/-- Simultaneous room-level discharge of ALL FOUR phase bounds (`.setup`, `.cascade`,
`.auxiliary` with `concreteAuxBadFull`, and `.sparse`)! -/
theorem goldenPhasePredicatesFull_bounds_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      SetupScales rh grh column k N ∧
      (MainPrivateGenusLimit.Rough N →
        ∀ pr : ℕ, pr.Prime → pr ≤ FifthOwnRationalPopulation.rationalCutoff N → ¬ pr ∣ N) ∧
      (BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
            ∀ (s : ConcreteSetup rh grh column privateRates margin k odd pos),
              let cg := Link1AcceptedClosure.production_character_grh grh
              letI : NeZero (u * v) := ⟨pos.ne'⟩
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              ∃ (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v))),
                (∀ l : Ledger (u * v),
                  CofinalFormedSparseQuotaCm.Quota l.records l.count →
                  l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
                  Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
                    sparseTailBudget column s.toAdmitted.fresh (u * v)) ∧
                (∀ (lo hi : ℕ)
                  (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
                    (s.toAdmitted.before + s.toAdmitted.fresh))
                  (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
                  admit x →
                  (CofinalIdealPrivatePrefixCm.screens rh cg
                    (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
                    CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
                      some (.complete hA, afterA) →
                  ∀ (setupOut : SetupOpened rh grh column x hA afterA),
                    let outTuple : SetupOut :=
                      ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
                        ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
                          some setupOut.groupedProbe.wordGrp),
                          some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
                          some setupOut.wide.wordWide))
                    ∃ job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k,
                      concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood lo hi
                        (x.1, x.2.1) outTuple = some job ∧
                      Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
                      job.reader.depth ≤
                        s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) ∧
                      job.eligible = (fun row =>
                        CofinalPrivateOversampleEligibleCm.representedRow
                          (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) row.retained) ∧
                      job.rows.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows ∧
                      job.plan = MainRetimedMarkedReserveCm.plan (u * v) (B column) ∧
                      job.setting = CofinalMainTotalSampleSettingCm.total (k := k) rh cg
                        s.hgood .nil .nil
                        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
                         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩) ∧
                (∀ (rawBadGs : List (Option (GroupedAuxFairCm.Address ×
                      List GroupedAuxFairCm.Coefficients)) → Prop)
                   (rdr : Stage34RawReaders (u := u) (v := v) column privateRates),
                  let P := goldenPhasePredicatesFull rh grh odd pos s hEnvWide rawBadGs rdr
                  prob (fun x => admit x ∧ P.setupBad x) ≤
                      Wave3GConstantBatch.phasePrice .setup * prob admit ∧
                  prob (fun x => admit x ∧ P.cascadeBad x) ≤
                      Wave3GConstantBatch.phasePrice .cascade * prob admit ∧
                  prob (fun x => admit x ∧ P.auxBad x) ≤
                      Wave3GConstantBatch.phasePrice .auxiliary * prob admit ∧
                  prob (fun x => admit x ∧ P.sparseBad x) ≤
                      Wave3GConstantBatch.phasePrice .sparse * prob admit)) := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux,
    concrete_rough_below_rationalCutoff_eventual,
    setupBadStrict_room_eventual rh grh room column privateRates z margin k
      zp zSmall colEq privateSlack marginBase auxEq hclock,
    goldenCascadeBad_room_eventual rh grh room column privateRates z margin k
      zp zSmall colEq auxEq privateSlack marginBase hclock,
    concreteAuxBadFull_room_eventual rh grh room column privateRates z margin k
      zp mp hm10000 colEq auxEq privateSlack marginBase hclock,
    concreteSparseBad_room_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock,
    sparsePacketLen_fits_sparseTailBudget_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock,
    concreteMainJobOf_eventual rh grh room column privateRates z margin k
      zp zSmall colEq auxEq privateSlack marginBase hclock]
    with N hSc hRough hSetupB hCascB hAuxB hSparseB hPktB hJobEv
  refine ⟨hSc, hRough, ?_⟩
  intro valid oddN roughN u v _hu _hv hN odd pos s
  obtain ⟨hEnvWide, hAuxAll⟩ := hAuxB valid oddN roughN u v hN odd pos s
  refine ⟨hEnvWide, hPktB u v hN odd pos s, hJobEv valid oddN roughN u v hN odd pos s, ?_⟩
  intro rawBadGs rdr
  exact ⟨hSetupB valid oddN roughN u v hN odd pos s,
    hCascB valid oddN roughN u v hN odd pos s
      (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood rdr.loMain rdr.hiMain),
    hAuxAll rawBadGs rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
      rdr.dfltCN rdr.rawTailN rdr.rawRsN,
    hSparseB valid oddN roughN u v hN odd pos s
      rdr.dfltCS rdr.rawTailS rdr.rawLedgerOf⟩

private theorem physical_run_row_eq_tapeForm
    {N n Q r : ℕ} [NeZero N] {f : FieldIncidences.Form (n + 2)}
    {xs : List (Option ℤ)} {fld : FieldIncidences.Form (n + 2)}
    (hRun : PhysicalFieldSetup.run (N := N) Q r f xs = .row fld) :
    fld = MainParentChildIncidences.tapeForm Q r f xs := by
  unfold PhysicalFieldSetup.run at hRun
  cases h1 : GuardedPublicDependency.guardUnit (Q : ZMod N) with
  | error e => rw [h1] at hRun; cases e <;> simp [PhysicalFieldSetup.stopFailure] at hRun
  | ok _ =>
    rw [h1] at hRun; dsimp only at hRun
    split_ifs at hRun with hNone hCont
    cases h2 : GuardedPublicDependency.guardUnit
        (MainParentChildIncidences.tapeForm Q r f xs (Fin.last (n + 2)) : ZMod N) with
    | error e => rw [h2] at hRun; cases e <;> simp [PhysicalFieldSetup.stopFailure] at hRun
    | ok _ =>
      rw [h2] at hRun; dsimp only at hRun
      cases h3 : GuardedPublicDependency.guardUnit
          (Polynomial.aeval (PublicAnchorGuards.point N r Q)
            (Polynomial.derivative (PhysicalPublicPolynomial.polynomial
              (MainParentChildIncidences.tapeForm Q r f xs)))) with
      | error e => rw [h3] at hRun; cases e <;> simp [PhysicalFieldSetup.stopFailure] at hRun
      | ok _ =>
        rw [h3] at hRun
        exact (Outcome.row.inj hRun).symm

private theorem finish_row_form_eq
    {N n Q r : ℕ} [NeZero N] {xs : List (Option ℤ)}
    {leaf : RoughInitializedSetupPacket.Accepted n}
    (h : RoughInitializedSetupPacket.finish (N := N) (baseForm N n) (.row (Q, r)) xs = .row leaf) :
    leaf.Q = Q ∧ leaf.r = r ∧ leaf.coefficients = xs ∧
      leaf.field = MainParentChildIncidences.tapeForm leaf.Q leaf.r
        (baseForm N n leaf.Q leaf.r) leaf.coefficients := by
  unfold RoughInitializedSetupPacket.finish at h
  dsimp only at h
  cases hRun : PhysicalFieldSetup.run (N := N) Q r (baseForm N n Q r) xs with
  | failed => rw [hRun] at h; cases h
  | factor _ _ => rw [hRun] at h; cases h
  | row fld =>
    rw [hRun] at h
    have hEq : (⟨Q, r, xs, fld⟩ : RoughInitializedSetupPacket.Accepted n) = leaf :=
      Outcome.row.inj h
    subst hEq
    exact ⟨rfl, rfl, rfl, physical_run_row_eq_tapeForm hRun⟩

/-- Upgrade any `SetupOpened` witness (under `¬ setupBadStrict`) to canonical
`SetupProposalsMatched` while preserving `groupedPool.gs` and `wide.afterWideProbe`! -/
theorem setupOpened_canonical_matched
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v))
    (column : Parameters) (Bpriv ζpriv : ℚ) (k before fresh : ℕ)
    (hSc : SetupScales rh grh column k (u * v))
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hScrRead : (pfxScreens rh grh (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (.complete hA, afterA))
    (hnotBad : ¬ setupBadStrict rh grh column Bpriv ζpriv before fresh x)
    (s0 : SetupOpened rh grh column x hA afterA) :
    ∃ s1 : SetupOpened rh grh column x hA afterA,
      SetupProposalsMatched s1 ∧
      s1.groupedPool.gs = s0.groupedPool.gs ∧
      s1.wide.afterWideProbe = s0.wide.afterWideProbe := by
  let N := u * v
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  have hnotBase : ¬ Wave3GConcreteOpeningWiringCm.setupBad rh grh column Bpriv ζpriv before fresh x :=
    fun hb => hnotBad (setupBad_imp_strict rh grh column Bpriv ζpriv before fresh x hb)
  rcases not_or.mp hnotBase with ⟨_, hrest1⟩
  rcases not_or.mp hrest1 with ⟨hnotMainPr, hrest2⟩
  rcases not_or.mp hrest2 with ⟨_, hrest3⟩
  rcases not_or.mp hrest3 with ⟨hnotGrpPr, hrest4⟩
  rcases not_or.mp hrest4 with ⟨_, hnotWidePr⟩
  -- 1. Main
  have hLeafMainQ : s0.main.leafMain.Q ∈ FifthIncoming.fieldPrimes (MMain N) := by
    rw [s0.main.hleafMainQ]; exact s0.main.hQMain
  have hLeafMainR : s0.main.leafMain.r ∈ FifthIncoming.offsets (MMain N) := by
    rw [s0.main.hleafMainR]; exact s0.main.hrMain
  let PMainCan : FieldSlot 0 → Proposal N (nMain N) :=
    fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Main hLeafMainQ hLeafMainR
      s0.main.leafMain.coefficients
  have hMainAccForm : s0.main.leafMain.field =
      MainParentChildIncidences.tapeForm s0.main.leafMain.Q s0.main.leafMain.r
        (baseForm N (nMain N) s0.main.leafMain.Q s0.main.leafMain.r)
        s0.main.leafMain.coefficients := by
    have hSlot := s0.main.hMainSlot
    rw [RetimedMainNoiseSlotCm.reader_read] at hSlot
    obtain ⟨_, _, hRes⟩ := RetimedMainNoiseSlotCm.slot_reached hSlot
    exact (finish_row_form_eq hRes.symm).2.2.2
  have hMainFormEq : ∀ i : FieldSlot 0, (PMainCan i).form = s0.main.leafMain.field :=
    fun _ => hMainAccForm.symm
  have hPMainCanCoeff : ∀ (i : FieldSlot 0) t, ((PMainCan i).form t).natAbs ≤ N := by
    intro i t; rw [hMainFormEq i, ← s0.main.hPMainForm i]; exact s0.main.hPMainCoeff i t
  have hPfxMP : (pfxMainProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw s0.main.leafMain)), ()),
        s0.main.afterMainPool) := by
    unfold pfxMainProbe pfxOfTail
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨some (CofinalMainPoolLawCm.raw s0.main.leafMain), s0.main.afterMainPool,
      s0.main.hMainField, rfl⟩
  have hRMainPr : (rMainProbe N (some (CofinalMainPoolLawCm.raw s0.main.leafMain))).read
      s0.main.afterMainPool = some (some s0.main.wordMain, s0.main.afterMainProbe) := by
    unfold rMainProbe; dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨s0.main.wordMain, s0.main.afterMainProbe, s0.main.hMainExact, rfl⟩
  have hNotBadMain : ¬ badMainProbe rh grh N (some (CofinalMainPoolLawCm.raw s0.main.leafMain))
      (some s0.main.wordMain) := by
    intro hBad
    unfold Wave3GConcreteOpeningWiringCm.eMainProbe
      Wave3GConcreteSetupPhaseClosedCm.subStageBad at hnotMainPr
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hnotMainPr
    exact hnotMainPr ⟨_, s0.main.afterMainPool, some s0.main.wordMain, s0.main.afterMainProbe,
      hPfxMP, hRMainPr, trivial, hBad⟩
  have hNotReadBadMain : ¬ readEvent (FreshProbeTapeCm.reader PMainCan ok)
      (Bad (LateUniformProbeFamily.Good PMainCan)) s0.main.wordMain := fun hEv =>
    hNotBadMain ⟨odd, hSc.hM4Main, hLeafMainQ, hLeafMainR, hPMainCanCoeff, hEv⟩
  have hMainDepth : (FreshProbeTapeCm.reader PMainCan ok).depth ≤ s0.main.wordMain.length := by
    have hLen : s0.main.wordMain.length = probeFuel N :=
      exactBits_read_len _ _ _ _ s0.main.hMainExact
    rw [hLen]
    exact hSc.hMainDepth PMainCan hPMainCanCoeff
  obtain ⟨outMainOpt, tailProbeMain, hMainProbeOpt⟩ :=
    reader_read_exists_of_depth _ s0.main.wordMain hMainDepth
  have hMainNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PMainCan) outMainOpt :=
    fun hb => hNotReadBadMain ⟨outMainOpt, tailProbeMain, hMainProbeOpt, hb⟩
  obtain ⟨bookMainCan, hOutMainEq, hMainGoodCan⟩ := Classical.not_not.mp hMainNotBadOpt
  subst hOutMainEq
  -- 2. GroupedAux
  let m := s0.groupedPool.aTailGrp.length
  let recAt : FieldSlot m → RoughInitializedSetupPacket.Accepted (nGrp N) :=
    SharedProbeTablesCm.field (s0.groupedPool.a0Grp, s0.groupedPool.aTailGrp) rfl
  let PGrpCan : FieldSlot m → Proposal N (nGrp N) :=
    fun i => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Grp
      (s0.groupedProbe.hQGrp i) (s0.groupedProbe.hrGrp i) (recAt i).coefficients
  have hRecAtMem : ∀ i : FieldSlot m, recAt i ∈ s0.groupedPool.a0Grp :: s0.groupedPool.aTailGrp := by
    intro i; cases i with
    | none => exact List.mem_cons_self
    | some idx => exact List.mem_cons_of_mem _ (List.get_mem s0.groupedPool.aTailGrp idx)
  have hPGrpCanForm : ∀ i : FieldSlot m, (PGrpCan i).form = (recAt i).field := by
    intro i
    have hmemAcc : recAt i ∈ groupedAcceptedFields N (nGrp N) s0.groupedPool.gs := by
      rw [s0.groupedPool.hGroupedFields]; exact hRecAtMem i
    obtain ⟨Q, r, _, w, _, _, hRes⟩ :=
      Wave3GConcreteOpeningWiringCm.mem_groupedAcceptedFields_iff.mp hmemAcc
    exact (finish_row_form_eq hRes).2.2.2.symm
  have hPGrpCanCoeff : ∀ (i : FieldSlot m) t, ((PGrpCan i).form t).natAbs ≤ N := by
    intro i t
    rw [hPGrpCanForm i]
    change (SharedProbeTablesCm.forms (s0.groupedPool.a0Grp, s0.groupedPool.aTailGrp) rfl i t).natAbs ≤ N
    rw [s0.groupedProbe.hPGrpForm i]
    exact s0.groupedProbe.hPGrpCoeff i t
  have hPfxGP : (pfxGroupedProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw s0.main.leafMain)),
        (some s0.main.wordMain, s0.groupedPool.gs)), s0.groupedPool.afterGroupedPool) := by
    unfold pfxGroupedProbe pfxOfTail tailGroupedProbe
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some (CofinalMainPoolLawCm.raw s0.main.leafMain), s0.main.afterMainPool,
      s0.main.hMainField, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨(some s0.main.wordMain, s0.groupedPool.gs), s0.groupedPool.afterGroupedPool, ?_, rfl⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some s0.main.wordMain, s0.main.afterMainProbe, hRMainPr, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨s0.groupedPool.gs, s0.groupedPool.afterGroupedPool, s0.groupedPool.hGroupedPool, rfl⟩
  have hRGrpPr : (rGroupedProbe N s0.groupedPool.gs).read s0.groupedPool.afterGroupedPool =
      some (some s0.groupedProbe.wordGrp, s0.groupedProbe.afterGroupedProbe) := by
    unfold rGroupedProbe
    rw [s0.groupedPool.hGroupedFields]
    dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨s0.groupedProbe.wordGrp, s0.groupedProbe.afterGroupedProbe,
      s0.groupedProbe.hGroupedExact, rfl⟩
  have hNotBadGrp : ¬ badGroupedProbe rh grh column N s0.groupedPool.gs
      (some s0.groupedProbe.wordGrp) := by
    intro hBad
    unfold Wave3GConcreteOpeningWiringCm.eGroupedProbe
      Wave3GConcreteSetupPhaseClosedCm.subStageBad at hnotGrpPr
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hnotGrpPr
    exact hnotGrpPr ⟨_, s0.groupedPool.afterGroupedPool, some s0.groupedProbe.wordGrp,
      s0.groupedProbe.afterGroupedProbe, hPfxGP, hRGrpPr, trivial, hBad⟩
  have hNotReadBadGrp : ¬ readEvent (FreshProbeTapeCm.reader PGrpCan ok)
      (Bad (LateUniformProbeFamily.Good PGrpCan)) s0.groupedProbe.wordGrp := by
    intro hEv; apply hNotBadGrp; unfold badGroupedProbe
    cases hEqG : groupedAcceptedFields N (nGrp N) s0.groupedPool.gs with
    | nil => cases hEqG.symm.trans s0.groupedPool.hGroupedFields
    | cons b0 bTail =>
      obtain ⟨hb0, hbT⟩ := List.cons.inj (hEqG.symm.trans s0.groupedPool.hGroupedFields)
      subst hb0 hbT
      exact ⟨s0.groupedPool.hmGrpBound, odd, hSc.hM4Grp,
        s0.groupedProbe.hQGrp, s0.groupedProbe.hrGrp, hPGrpCanCoeff, hEv⟩
  have hGrpDepth : (FreshProbeTapeCm.reader PGrpCan ok).depth ≤ s0.groupedProbe.wordGrp.length := by
    have hLen : s0.groupedProbe.wordGrp.length = probeFuel N :=
      exactBits_read_len _ _ _ _ s0.groupedProbe.hGroupedExact
    rw [hLen]
    exact hSc.hGrpDepth PGrpCan s0.groupedPool.hmGrpBound hPGrpCanCoeff
  obtain ⟨outGrpOpt, tailProbeGrp, hGrpProbeOpt⟩ :=
    reader_read_exists_of_depth _ s0.groupedProbe.wordGrp hGrpDepth
  have hGrpNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PGrpCan) outGrpOpt :=
    fun hb => hNotReadBadGrp ⟨outGrpOpt, tailProbeGrp, hGrpProbeOpt, hb⟩
  obtain ⟨bookGrpCan, hOutGrpEq, hGrpGoodCan⟩ := Classical.not_not.mp hGrpNotBadOpt
  subst hOutGrpEq
  -- 3. Wide
  have hLeafWideQ : s0.wide.leafWide.Q ∈ FifthIncoming.fieldPrimes (MWide (B column) N) := by
    rw [s0.wide.hleafWideQ]; exact s0.wide.hQWide
  have hLeafWideR : s0.wide.leafWide.r ∈ FifthIncoming.offsets (MWide (B column) N) := by
    rw [s0.wide.hleafWideR]; exact s0.wide.hrWide
  let PWideCan : FieldSlot 0 → Proposal N (nWide (B column) N) :=
    fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Wide hLeafWideQ hLeafWideR
      s0.wide.leafWide.coefficients
  have hWideAccForm : s0.wide.leafWide.field =
      MainParentChildIncidences.tapeForm s0.wide.leafWide.Q s0.wide.leafWide.r
        (baseForm N (nWide (B column) N) s0.wide.leafWide.Q s0.wide.leafWide.r)
        s0.wide.leafWide.coefficients := by
    obtain ⟨_, _, hRes⟩ := SharedRootDrawCm.slot_reached s0.wide.hWideSlotRun
    exact (finish_row_form_eq hRes.symm).2.2.2
  have hPWideCanForm : ∀ i : FieldSlot 0, (PWideCan i).form = s0.wide.leafWide.field :=
    fun _ => hWideAccForm.symm
  have hPWideCanCoeff : ∀ (i : FieldSlot 0) t, ((PWideCan i).form t).natAbs ≤ N := by
    intro i t; rw [hPWideCanForm i, ← s0.wide.hPWideForm i]; exact s0.wide.hPWideCoeff i t
  have hPfxWP : (pfxWideProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw s0.main.leafMain)),
        (((some s0.main.wordMain, s0.groupedPool.gs), some s0.groupedProbe.wordGrp),
          some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide))), s0.wide.afterWidePool) := by
    unfold pfxWideProbe pfxOfTail tailWideProbe tailWidePool tailGroupedProbe
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some (CofinalMainPoolLawCm.raw s0.main.leafMain), s0.main.afterMainPool,
      s0.main.hMainField, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨(((some s0.main.wordMain, s0.groupedPool.gs), some s0.groupedProbe.wordGrp),
      some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide)), s0.wide.afterWidePool, ?_, rfl⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨((some s0.main.wordMain, s0.groupedPool.gs), some s0.groupedProbe.wordGrp),
      s0.groupedProbe.afterGroupedProbe, ?_, ?_⟩
    · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨(some s0.main.wordMain, s0.groupedPool.gs), s0.groupedPool.afterGroupedPool, ?_, ?_⟩
      · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨some s0.main.wordMain, s0.main.afterMainProbe, hRMainPr, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨s0.groupedPool.gs, s0.groupedPool.afterGroupedPool, s0.groupedPool.hGroupedPool, rfl⟩
      · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨some s0.groupedProbe.wordGrp, s0.groupedProbe.afterGroupedProbe, hRGrpPr, rfl⟩
    · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide), s0.wide.afterWidePool,
        s0.wide.hWidePool, rfl⟩
  have hRWidePr : (rWideProbe (B column) N
      (some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide))).read s0.wide.afterWidePool =
      some (some s0.wide.wordWide, s0.wide.afterWideProbe) := by
    unfold rWideProbe
    rw [s0.wide.hWideAccepted]
    dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨s0.wide.wordWide, s0.wide.afterWideProbe, s0.wide.hWideExact, rfl⟩
  have hNotBadWide : ¬ badWideProbe rh grh (B column) N
      (some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide)) (some s0.wide.wordWide) := by
    intro hBad
    unfold Wave3GConcreteOpeningWiringCm.eWideProbe
      Wave3GConcreteSetupPhaseClosedCm.subStageBad at hnotWidePr
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hnotWidePr
    exact hnotWidePr ⟨_, s0.wide.afterWidePool, some s0.wide.wordWide, s0.wide.afterWideProbe,
      hPfxWP, hRWidePr, trivial, hBad⟩
  have hNotReadBadWide : ¬ readEvent (FreshProbeTapeCm.reader PWideCan ok)
      (Bad (LateUniformProbeFamily.Good PWideCan)) s0.wide.wordWide := by
    intro hEv; apply hNotBadWide; unfold badWideProbe
    cases hEqW : wideAcceptedField N (nWide (B column) N)
        (some ((s0.wide.QWide, s0.wide.rWide), s0.wide.xsWide)) with
    | none => cases hEqW.symm.trans s0.wide.hWideAccepted
    | some lf =>
      have hLf := Option.some.inj (hEqW.symm.trans s0.wide.hWideAccepted)
      subst hLf
      exact ⟨odd, hSc.hM4Wide, hLeafWideQ, hLeafWideR, hPWideCanCoeff, hEv⟩
  have hWideDepth : (FreshProbeTapeCm.reader PWideCan ok).depth ≤ s0.wide.wordWide.length := by
    have hLen : s0.wide.wordWide.length = probeFuel N :=
      exactBits_read_len _ _ _ _ s0.wide.hWideExact
    rw [hLen]
    exact hSc.hWideDepth PWideCan hPWideCanCoeff
  obtain ⟨outWideOpt, tailProbeWide, hWideProbeOpt⟩ :=
    reader_read_exists_of_depth _ s0.wide.wordWide hWideDepth
  have hWideNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PWideCan) outWideOpt :=
    fun hb => hNotReadBadWide ⟨outWideOpt, tailProbeWide, hWideProbeOpt, hb⟩
  obtain ⟨bookWideCan, hOutWideEq, hWideGoodCan⟩ := Classical.not_not.mp hWideNotBadOpt
  subst hOutWideEq
  let sCan : SetupOpened rh grh column x hA afterA :=
    { main :=
      { s0.main with
        PMain := PMainCan
        hPMainBase := fun _ => by
          change baseForm N (nMain N) s0.main.leafMain.Q s0.main.leafMain.r = _
          rw [s0.main.hleafMainQ, s0.main.hleafMainR]
        hPMainForm := hMainFormEq
        hPMainCoeff := hPMainCanCoeff
        tailProbeMain := tailProbeMain
        bookMain := bookMainCan
        hMainProbeRead := hMainProbeOpt
        hMainProbeGood := hMainGoodCan
        hMainProbeNotBad := hMainNotBadOpt }
      groupedPool := s0.groupedPool
      groupedProbe :=
      { s0.groupedProbe with
        PGrp := PGrpCan
        hPGrpForm := fun i => (hPGrpCanForm i).symm
        hPGrpCoeff := hPGrpCanCoeff
        tailProbeGrp := tailProbeGrp
        bookGrp := bookGrpCan
        hGroupedProbeRead := hGrpProbeOpt
        hGroupedProbeGood := hGrpGoodCan
        hGroupedProbeNotBad := hGrpNotBadOpt }
      wide :=
      { s0.wide with
        PWide := PWideCan
        hPWideBase := fun _ => by
          change baseForm N (nWide (B column) N) s0.wide.leafWide.Q s0.wide.leafWide.r = _
          rw [s0.wide.hleafWideQ, s0.wide.hleafWideR]
        hPWideForm := hPWideCanForm
        hPWideCoeff := hPWideCanCoeff
        tailProbeWide := tailProbeWide
        bookWide := bookWideCan
        hWideProbeRead := hWideProbeOpt
        hWideProbeGood := hWideGoodCan
        hWideProbeNotBad := hWideNotBadOpt }
      hpfxWidePool := s0.hpfxWidePool
      hpfxAfterSetup := s0.hpfxAfterSetup }
  exact ⟨sCan,
    { main := ⟨rfl, rfl, rfl⟩, wide := ⟨rfl, rfl, rfl⟩, grp := fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl⟩ },
    rfl, rfl⟩

/-- Concrete Stage-1 post-`clearSourceD` execution bundle matching `stage1_golden_opening`
(on `CofinalMainResidentFeedCm.clearSourceD outPrelude`), ready to feed straight into
`Stage2ReadyCm.stage2_concrete_exec_from_prelude_clearD` and `stage2_fibre_replay_clearD`! -/
structure Stage1ClearDBundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA) where
  qSplit : ProbePlanNumbersCm.Query
  hqN : qSplit.N = u * v
  pStock : CofinalAuxInputCm.Plan
  firstJob : CorrectedRuntimeBandQueueCm.Job
  restJobs : List CorrectedRuntimeBandQueueCm.Job
  hJobs : ExactAuxJobListCm.jobs pStock.numeric pStock.bands = firstJob :: restJobs
  cFirst : List Bool
  cGrouped : List Bool
  cPrelude : List Bool
  wFirst : ℕ
  wGrouped : ℕ
  wPrelude : ℕ
  wFeed : ℕ
  hAfterSplit : letI : NeZero (u * v) := ⟨pos.ne'⟩
    afterA = (cFirst ++ cGrouped ++ cPrelude) ++ setupOut.wide.afterWideProbe
  cPlan : RetimedMainCallbackCm.Plan qSplit.N
  aKey : Setting k qSplit.N
  tag : T
  levels : T
  probes : T
  mounted : MainActualResidentDispatchCm.Bound cPlan aKey tag levels probes
  geom : MainHybridParityCm.Geometry aKey
  sameField : letI : NeZero (u * v) := ⟨pos.ne'⟩
    SameMainField (hqN ▸ aKey)
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩)
  hPlanEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ cPlan) = MainRetimedMarkedReserveCm.plan (u * v) (B column)
  outFirstOf : CofinalPrivateHistoryPlanCm.History → Store PrivateThenSetupCm.Tape Cell
  outGroupedOf : CofinalPrivateHistoryPlanCm.History → Store GroupedAuxAfterMainCm.Tape Cell
  outPreludeOf : CofinalPrivateHistoryPlanCm.History → Store CofinalGroupedAndWideCm.Tape Cell
  hWideSourcesIndep : ∀ h : CofinalPrivateHistoryPlanCm.History,
    let mA := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore
        (CofinalMainResidentFeedCm.clearSourceD (outPreludeOf hA))
        qSplit.N firstJob.lower firstJob.upper 0 aKey.key [])
      (tape aKey.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
    let mH := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore
        (CofinalMainResidentFeedCm.clearSourceD (outPreludeOf h))
        qSplit.N firstJob.lower firstJob.upper 0 aKey.key [])
      (tape aKey.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
    let sA := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) mA
    let sH := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) mH
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    sH CofinalWidePortsMountCm.savedAt = sA CofinalWidePortsMountCm.savedAt
  hExecH : ∀ h : CofinalPrivateHistoryPlanCm.History,
    let start := source privateRates k pos
    let outPriv := privateOut column privateRates margin k pos (classEquiv.symm x.1) h
    let outFirst := outFirstOf h
    let outGrouped := outGroupedOf h
    let outPrelude := outPreludeOf h
    firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst ∧
    groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped ∧
    preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude ∧
    CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start) outPrelude)) = true ∧
    CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        aKey.key firstJob.lower firstJob.upper []) wFeed ∧
    outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) ∧
    outPrelude (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pStock).left ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (h.rows.take (PrivateOversamplePortsCm.ceiling
          (privateQuery privateRates (u * v) pos)))).reverse ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inr .minimum)) =
      Compact.bin (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))) ∧
    (∀ p : Compact.Stack, p ≠ .d →
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)) =
        Compact.setup (Compact.bin (u * v))
          (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
          (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] [] [] p)

/-- Upgraded `Stage34ConcreteInstFullPackage`: takes `¬ goldenCascadeBad`,
`¬ concreteAuxBadFull`, AND `¬ rawBadGroupedCleanShell` (discharged analytically by
`grouped_clean_shell_all_bands_eventual`!) to build `Stage34ExecInstBundle` with
`32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true`! -/
@[expose] def Stage34ConcreteInstFullPackage
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) : Prop :=
  ∀ {target : ℝ} {g : ℕ} (room : Room target g), RoomSubdivided room →
    ∀ (column privateRates : Parameters) (z margin : ℚ) (k padding : ℕ),
      0 < (z : ℝ) → (z : ℝ) ≤ 1 / 4000 → 0 < (margin : ℝ) → (margin : ℝ) ≤ room.reserve →
      (margin : ℝ) ≤ 1 / 10000 →
      15 ≤ k → k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding →
      gen k = g →
      value column.base = room.common → value column.slack = z → value privateRates.slack = z →
      (value column.base : ℝ) < value privateRates.base →
      column.descending = room.parameters.descending →
      column.auxiliaryCount = room.parameters.auxiliaryCount →
      column.algebraic = room.parameters.algebraic →
      2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k →
      ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          u.Coprime (3 * v) → ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : ConcreteSetup rh grh column privateRates margin k odd pos)
            (_hSc : SetupScales rh grh column k (u * v))
            (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v))),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates)
              s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
            let nativeFault := failed column privateRates margin k pos rh cg
              (fuel := s.toAdmitted.before + s.toAdmitted.fresh)
            ∃ (loMain hiMain : ℕ)
              (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
              (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw),
              let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
              ∀ (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
                  (s.toAdmitted.before + s.toAdmitted.fresh))
                (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
                admit x → (∃ p, nativeFault p x) →
                (CofinalIdealPrivatePrefixCm.screens rh cg
                  (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
                  CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
                    some (.complete hA, afterA) →
                IsUnit ((canonical x.1).norm : A u v) →
                (∀ i, ∀ T : Classes u v, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 →
                  IsUnit ((canonical T).norm : A u v)) →
                ¬ goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
                    s.toAdmitted.before s.toAdmitted.fresh
                    (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
                      rdr.loMain rdr.hiMain) x →
                ¬ concreteAuxBadFull rh grh column privateRates margin
                    s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide
                    (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
                    (rawBadGroupedCleanShell rh grh room (u * v))
                    rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
                    rdr.dfltCN rdr.rawTailN rdr.rawRsN x →
                ∀ (setupOut : SetupOpened rh grh column x hA afterA)
                  (hMatch : SetupProposalsMatched setupOut)
                  (_hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) setupOut.groupedPool.gs)
                  (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k),
                  concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
                    rdr.loMain rdr.hiMain (x.1, x.2.1)
                    ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
                      ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
                        some setupOut.groupedProbe.wordGrp),
                        some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
                        some setupOut.wide.wordWide)) = some job →
                  Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job →
                  ∃ b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
                      x hA afterA setupOut hMatch,
                    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true

/-- Stage 1 (`Stage1ClearDBundle` on `clearSourceD outPrelude`) -> Stage 2 (`Stage2ReadyCm`) ->
Stage 3/4 (`Stage34ExecInstBundle`) bridge theorem:
executes Stage 2 deterministically from `Stage1ClearDBundle` via
`stage2_concrete_exec_from_prelude_clearD` (with `MainFactorPickCm.first numbered = none`,
trimmed `picked`, and `Stage2PrepPost`)! -/
theorem stage12_clearD_to_stage34_exec
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k S U W top : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (st1 : Stage1ClearDBundle rh grh column privateRates margin k odd pos s x hA afterA setupOut)
    {cost : ℕ → ℕ → ℕ}
    (ready : MainHybridRunCm.Ready st1.cPlan st1.aKey S U W)
    (paid : MainHybridRunCm.Paid st1.cPlan st1.aKey S U W cost top)
    (inputFits : st1.qSplit.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output st1.qSplit.N
      (MainHybridRunCm.desk st1.qSplit.N U) (MainHybridRunCm.fuel st1.qSplit.N) ≤ W)
    (hBudget : top + MainResidentFloorWorkCm.fixed W (MainHybridRunCm.fuel st1.qSplit.N) ≤
      BitReachedDescentCharge.perLaunchBudget st1.qSplit.N)
    {rows : List (Row st1.qSplit.N)} {receipts : List T} {tailMain : List Bool}
    (archW : ℕ)
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ st1.qSplit.N)
    (hRowArch : ∀ row ∈ rows, width row.archive ≤ archW)
    (hRowsTake : (rows.map fun row => FullPrivateParityCm.augmented row.retained) =
      hA.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)))
    (fair : Stream) (hCovPost : letI : NeZero (u * v) := ⟨pos.ne'⟩
      Draw.Covers fair 0 setupOut.wide.afterWideProbe)
    (observed : letI : NeZero (u * v) := ⟨pos.ne'⟩
      (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey st1.firstJob.lower st1.firstJob.upper
        0 rows).read setupOut.wide.afterWideProbe = some (receipts, tailMain))
    (hEarlyBillFits :
      let lo := st1.firstJob.lower
      let hi := st1.firstJob.upper
      let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v))
      let f := Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))
      ∀ (completed : List (ReachedRow st1.qSplit.N)) (numbered : List (Record st1.qSplit.N))
        (d : MainFactorPickCm.Proper (u * v)),
        completed.map ReachedRow.row = rows →
        completed.map (ReachedRow.receipt lo hi) = receipts →
        receipts = numbered.map (frame lo hi) →
        let M := stage2FrameCap st1.qSplit.N W archW rows.length lo hi
        let wMain := Wave3GConcreteStages23ExecCm.mainRestWork st1.wFeed
          (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
          (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum
        let wRec := CofinalPublicReceiptCostCm.receiptWork
          (batch (ReachedRow.output 0 lo hi) completed).length
          (batch (ReachedRow.receipt lo hi) completed).length completed.length M
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
          (Wave3GConcreteRunsFromLandingCm.privMaxLen
            (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
          (st1.wFirst + st1.wGrouped + st1.wPrelude + wMain +
            ((wRec + 1 +
              ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (st1.hqN ▸ numbered) + 1 +
                (ScheduledPrivateDivisorReturnCm.price (u * v) j f [] .nil d.val + 2))) + 1 +
                ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
          publicBudget k (u * v)) :
    let lo := st1.firstJob.lower
    let hi := st1.firstJob.upper
    let minRows := Wave3GPrivateTenRows32.target (u * v)
      (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))
    let M := stage2FrameCap st1.qSplit.N W archW rows.length lo hi
    let outPrelude' := CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hA)
    ∃ (completed : List (ReachedRow st1.qSplit.N)) (cMain : List Bool)
      (numbered : List (Record st1.qSplit.N))
      (mRec mPrep : Store Tape Cell) (wMain wRec wPrep : ℕ),
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude' st1.qSplit.N lo hi rows.length
          st1.aKey.key (batch (ReachedRow.output 0 lo hi) completed).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * minRows)
      let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
      let historyFirst := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state (initialSeedFirst newReceipt) (fun _ => [])
          (preludeSetupBank (st1.outPreludeOf hA)) [] st1.firstJob st1.restJobs
          [] [] [] [] [] false) [] []
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      mainRest.Exec (overlay link (mainStart (source privateRates k pos)) (st1.outPreludeOf hA))
        outMain cMain wMain ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain)) = true ∧
      (receipt.subcall CofinalMainReceiptMountCm.block).Exec
        (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain)
        mRec wRec ∧
      MainFactorPickCm.Fits lo hi M numbered ∧
      MainFactorPickCm.first numbered = Option.none ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRec mPrep [] wPrep ∧
      Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨hFirst, hGrouped, hPrelude, hLive, hKey, hPlan, hBands, hCapLedger, hMin, hCompNonD⟩ :=
    st1.hExecH hA
  have hSavedRows : st1.outPreludeOf hA
      (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse := by
    rw [hRowsTake]; exact hCapLedger
  obtain ⟨completed, cMain, numbered, mRec, mPrep, wMain, wRec, wPrep,
    hRows, hIdx, hRecs, hPrinted, _, _, _, _, _, _, _,
    hMainExec, hCont, hRecExec, hPickFits, hNoFactor, hTrimPrep, hPost⟩ :=
    stage2_concrete_exec_from_prelude_clearD odd pos s x hfault hA afterA hcomp setupOut
      st1.hAfterSplit hFirst hGrouped hPrelude st1.hqN st1.mounted ready paid inputFits outputFits
      hBudget hLive st1.firstJob.lower st1.firstJob.upper archW
      (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos)))
      hKey hPlan fit hRowArch hSavedRows fair hCovPost observed
      (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
      (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) []
      hMin hCompNonD st1.pStock st1.firstJob st1.restJobs st1.hJobs hBands hEarlyBillFits
  exact ⟨completed, cMain, numbered, mRec, mPrep, wMain, wRec, wPrep,
    hRows, hIdx, hRecs, hPrinted, hMainExec, hCont, hRecExec, hPickFits, hNoFactor, hTrimPrep, hPost⟩

/-- Deterministic Stage 1 -> Stage 2 -> Stage 3 -> Stage 4 fibre unpack under
`goldenPhasePredicatesFull` (delivering BOTH `¬ rawBadGroupedCleanShell ... setupOut.groupedPool.gs`
from `¬ P.auxBad x` AND `Nonempty (FibrePackage checked ...)` via `stage34_exec_inst_fibrePackage`)! -/
theorem golden_fibrePackage_of_stage34_inst_full
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (hSc : SetupScales rh grh column k (u * v))
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (hGrpShellMean : letI : NeZero (u * v) := ⟨pos.ne'⟩
      (rGroupedPool column (u * v)).mean
        (fun gs => indicator (rawBadGroupedCleanShell rh grh room (u * v) gs)) ≤ (1 / 40 : ℝ))
    (hPktFit : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ l : Ledger (u * v),
        CofinalFormedSparseQuotaCm.Quota l.records l.count →
        l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
        Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
          sparseTailBudget column s.toAdmitted.fresh (u * v))
    (hJobAll : let cg := Link1AcceptedClosure.production_character_grh grh
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
      ∀ (lo hi : ℕ)
        (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
        admit x →
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
            some (.complete hA, afterA) →
        ∀ (setupOut : SetupOpened rh grh column x hA afterA),
          let outTuple : SetupOut :=
            ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
              ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
                some setupOut.groupedProbe.wordGrp),
                some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
                some setupOut.wide.wordWide))
          ∃ job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k,
            concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood lo hi
              (x.1, x.2.1) outTuple = some job ∧
            Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
            job.reader.depth ≤
              s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) ∧
            job.eligible = (fun row =>
              CofinalPrivateOversampleEligibleCm.representedRow
                (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) row.retained) ∧
            job.rows.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows ∧
            job.plan = MainRetimedMarkedReserveCm.plan (u * v) (B column) ∧
            job.setting = CofinalMainTotalSampleSettingCm.total (k := k) rh cg
              s.hgood .nil .nil
              ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
               (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩)
    (loMain hiMain : ℕ)
    (phys : letI : NeZero (u * v) := ⟨pos.ne'⟩
      PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (hInst : let cg := Link1AcceptedClosure.production_character_grh grh
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
      let nativeFault := failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh)
      ∀ (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
        admit x → (∃ p, nativeFault p x) →
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
            some (.complete hA, afterA) →
        IsUnit ((canonical x.1).norm : A u v) →
        (∀ i, ∀ T : Classes u v, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 →
          IsUnit ((canonical T).norm : A u v)) →
        ¬ goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
            s.toAdmitted.before s.toAdmitted.fresh
            (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
              rdr.loMain rdr.hiMain) x →
        ¬ concreteAuxBadFull rh grh column privateRates margin
            s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide
            (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
            (rawBadGroupedCleanShell rh grh room (u * v))
            rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
            rdr.dfltCN rdr.rawTailN rdr.rawRsN x →
        ∀ (setupOut : SetupOpened rh grh column x hA afterA)
          (hMatch : SetupProposalsMatched setupOut)
          (_hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) setupOut.groupedPool.gs)
          (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k),
          concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
            rdr.loMain rdr.hiMain (x.1, x.2.1)
            ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
              ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
                some setupOut.groupedProbe.wordGrp),
                some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
                some setupOut.wide.wordWide)) = some job →
          Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job →
          ∃ b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
              x hA afterA setupOut hMatch,
            32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
    let nativeFault := failed column privateRates margin k pos rh cg
      (fuel := s.toAdmitted.before + s.toAdmitted.fresh)
    let P := goldenPhasePredicatesFull rh grh odd pos s hEnvWide
      (rawBadGroupedCleanShell rh grh room (u * v)) rdr
    ∀ x, admit x → (∃ p, nativeFault p x) →
      ¬ P.setupBad x → ¬ P.cascadeBad x → ¬ P.auxBad x → ¬ P.sparseBad x →
      IsUnit ((canonical x.1).norm : A u v) →
      (∀ i, ∀ T : Classes u v, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 →
        IsUnit ((canonical T).norm : A u v)) →
      Nonempty (FibrePackage checked privateRates (publicBudget k (u * v)) (u * v).size
        (actualStore column privateRates margin k pos rh cg)
        (admitOn rh cg (B privateRates) (ζ privateRates) s.toAdmitted.fresh s.toAdmitted.mask)
        x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)) := by
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  dsimp only
  intro x hadmit hfault hnotSetup hnotCasc hnotAux hnotSparse hunit hnoEarlySlot
  let cg := Link1AcceptedClosure.production_character_grh grh
  let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
  let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
    (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
  obtain ⟨⟨hA, afterA, hScrRead, hAfterLen⟩, _, _⟩ :=
    Wave3GConcretePublicBudgetRoomCm.nativeFault_unpack odd pos s x hfault
  have hCapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh := by
    have hpub : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]; exact le_max_left _ _
    exact hSc.hbudgetFits.trans hpub
  obtain ⟨setupOut0⟩ := not_setupBadStrict_concrete_unpack rh grh odd column
    (B privateRates) (ζ privateRates) k s.toAdmitted.before s.toAdmitted.fresh
    hSc x admit hadmit hA afterA hScrRead
    hnotSetup hCapFresh hAfterLen
  obtain ⟨setupOut, hMatch, _, _⟩ := setupOpened_canonical_matched rh grh odd column
    (B privateRates) (ζ privateRates) k s.toAdmitted.before s.toAdmitted.fresh
    hSc x hA afterA hScrRead hnotSetup setupOut0
  -- Extract `hCleanGs : ¬ rawBadGroupedCleanShell ... setupOut.groupedPool.gs` directly from `hnotAux`!
  have hNotGrpBad : ¬ groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh
      (rawBadGroupedCleanShell rh grh room (u * v)) x :=
    fun hg => hnotAux (Or.inr (Or.inl hg))
  have hRMainPr : (rMainProbe (u * v)
      (some (CofinalMainPoolLawCm.raw setupOut.main.leafMain))).read setupOut.main.afterMainPool =
      some (some setupOut.main.wordMain, setupOut.main.afterMainProbe) := by
    unfold rMainProbe; dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨setupOut.main.wordMain, setupOut.main.afterMainProbe, setupOut.main.hMainExact, rfl⟩
  have hPfxGrp : (pfxGroupedPool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
        some setupOut.main.wordMain), setupOut.main.afterMainProbe) := by
    unfold pfxGroupedPool pfxOfTail tailGroupedPool
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some (CofinalMainPoolLawCm.raw setupOut.main.leafMain),
      setupOut.main.afterMainPool, setupOut.main.hMainField, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨some setupOut.main.wordMain, setupOut.main.afterMainProbe, hRMainPr, rfl⟩
  have hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) setupOut.groupedPool.gs := by
    intro hBad
    unfold groupedCleanShellBad Wave3GConcreteSetupPhaseClosedCm.subStageBad at hNotGrpBad
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hNotGrpBad
    exact hNotGrpBad ⟨_, setupOut.main.afterMainProbe, setupOut.groupedPool.gs,
      setupOut.groupedPool.afterGroupedPool, hPfxGrp, setupOut.groupedPool.hGroupedPool,
      trivial, ⟨hGrpShellMean, hBad⟩⟩
  obtain ⟨job, hJobEq, hJobPaid, _, _, _, _, _⟩ :=
    hJobAll rdr.loMain rdr.hiMain x hA afterA hadmit hScrRead setupOut
  obtain ⟨b, hCount32⟩ := hInst x hA afterA hadmit hfault hScrRead
    hunit hnoEarlySlot hnotCasc hnotAux setupOut hMatch hCleanGs job hJobEq hJobPaid
  exact stage34_exec_inst_fibrePackage rh grh odd pos s hRoughCut hPktFit
    phys wideRawOf x hadmit hfault hunit hnoEarlySlot
    hnotSparse hA afterA setupOut hMatch b hCount32

/-- Master Closure Theorem (`Stage34ConcreteInstFullPackage` -> `SubdividedGoldenIdealFloorData`):
combines `goldenPhasePredicatesFull_bounds_eventual` + `grouped_clean_shell_all_bands_eventual`
+ `golden_fibrePackage_of_stage34_inst_full` + `idealFloorData_of_concrete_setup`! -/
theorem subdivided_ideal_floor_data_of_stage34_inst_full
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (hInstPkg : Stage34ConcreteInstFullPackage rh grh) :
    SubdividedGoldenIdealFloorData rh grh := by
  intro target g room hSubdiv column privateRates z margin k padding
    zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
    descEq auxColEq algColEq hclock
  refine idealFloorData_of_concrete_setup rh grh room column privateRates z margin k
    zp zSmall colEq privateSlack marginBase hclock checked ?_
  filter_upwards [
    goldenPhasePredicatesFull_bounds_eventual rh grh room column privateRates z margin k
      zp zSmall mp mSmall colEq auxColEq privateSlack marginBase hclock,
    grouped_clean_shell_all_bands_eventual rh grh room column auxColEq hSubdiv,
    hInstPkg room hSubdiv column privateRates z margin k padding
      zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock]
    with N hBounds hGrpShell hExN
  intro valid oddN roughN u v _hu _hv hN cop odd pos s
  obtain ⟨hScN, hRoughN, hPerFactor⟩ := hBounds
  have hSc : SetupScales rh grh column k (u * v) := hN ▸ hScN
  have hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v :=
    hN ▸ hRoughN roughN
  obtain ⟨hEnvWide, hPktFit, hJobAll, hPhaseBounds⟩ :=
    hPerFactor valid oddN roughN u v hN odd pos s
  obtain ⟨loMain, hiMain, phys, wideRawOf, hInst⟩ :=
    hExN valid oddN roughN u v hN cop odd pos s hSc hEnvWide
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  have hGrpMeanUV : (rGroupedPool column (u * v)).mean
      (fun gs => indicator (rawBadGroupedCleanShell rh grh room (u * v) gs)) ≤ (1 / 40 : ℝ) := by
    subst hN
    exact hGrpShell oddN roughN
  let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
  obtain ⟨hB1, hB2, hB3, hB4⟩ :=
    hPhaseBounds (rawBadGroupedCleanShell rh grh room (u * v)) rdr
  refine ⟨(u * v).size,
    goldenPhasePredicatesFull rh grh odd pos s hEnvWide
      (rawBadGroupedCleanShell rh grh room (u * v)) rdr,
    hB1, hB2, hB3, hB4, ?_⟩
  exact golden_fibrePackage_of_stage34_inst_full rh grh room odd pos s hSc hRoughCut
    hEnvWide hGrpMeanUV hPktFit hJobAll loMain hiMain phys wideRawOf hInst

/-- Direct `ChallengeShapeAudit.CoppersmithGoal` closure from `Stage34ConcreteInstFullPackage`! -/
theorem coppersmithGoal_of_stage34_inst_full
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (hInstPkg : Stage34ConcreteInstFullPackage rh grh) :
    ChallengeShapeAudit.CoppersmithGoal :=
  coppersmithGoal_of_subdivided_floor_data rh grh
    (subdivided_ideal_floor_data_of_stage34_inst_full rh grh hInstPkg)

/-- Clean post-Stage-2 Odd-Narrow concrete interface matching `Wave3GConcreteGoldenOddNarrowReachCm`
(`TwoPassOddNarrowData`, `narrowAfterWide`, `NarrowMultiCertFields`, `buildPostNarrowSnapshot`,
`buildPostNarrowSurveyFit`, and `buildPostNarrowFieldTrace`), feeding directly into
`stage34_concrete_inst_of_odd_narrow`! -/
structure OddNarrowConcretePackage
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) : Prop where
  instFull : Stage34ConcreteInstFullPackage rh grh
  instAllRooms : ∀ {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k padding : ℕ),
      0 < (z : ℝ) → (z : ℝ) ≤ 1 / 4000 → 0 < (margin : ℝ) → (margin : ℝ) ≤ room.reserve →
      (margin : ℝ) ≤ 1 / 10000 →
      15 ≤ k → k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding →
      gen k = g →
      value column.base = room.common → value column.slack = z → value privateRates.slack = z →
      (value column.base : ℝ) < value privateRates.base →
      column.descending = room.parameters.descending →
      column.auxiliaryCount = room.parameters.auxiliaryCount →
      column.algebraic = room.parameters.algebraic →
      2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k →
      ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          u.Coprime (3 * v) → ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : ConcreteSetup rh grh column privateRates margin k odd pos)
            (_hSc : SetupScales rh grh column k (u * v))
            (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v))),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates)
              s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
            let nativeFault := failed column privateRates margin k pos rh cg
              (fuel := s.toAdmitted.before + s.toAdmitted.fresh)
            ∃ (rawBadGs : List (Option (GroupedAuxFairCm.Address ×
                List GroupedAuxFairCm.Coefficients)) → Prop)
              (_ : (rGroupedPool column (u * v)).mean
                (fun gs => indicator (rawBadGs gs)) ≤ (1 / 40 : ℝ))
              (loMain hiMain : ℕ)
              (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
              (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw),
              let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
              ∀ (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
                  (s.toAdmitted.before + s.toAdmitted.fresh))
                (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
                admit x → (∃ p, nativeFault p x) →
                (CofinalIdealPrivatePrefixCm.screens rh cg
                  (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
                  CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
                    some (.complete hA, afterA) →
                IsUnit ((canonical x.1).norm : A u v) →
                (∀ i, ∀ T : Classes u v, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 →
                  IsUnit ((canonical T).norm : A u v)) →
                ¬ goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
                    s.toAdmitted.before s.toAdmitted.fresh
                    (concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
                      rdr.loMain rdr.hiMain) x →
                ¬ concreteAuxBadFull rh grh column privateRates margin
                    s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide
                    (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
                    rawBadGs
                    rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
                    rdr.dfltCN rdr.rawTailN rdr.rawRsN x →
                ∀ (setupOut : SetupOpened rh grh column x hA afterA)
                  (hMatch : SetupProposalsMatched setupOut)
                  (_ : ¬ rawBadGs setupOut.groupedPool.gs)
                  (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k),
                  concreteMainJobOf rh grh column privateRates k odd s.hfit4 s.hgood
                    rdr.loMain rdr.hiMain (x.1, x.2.1)
                    ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
                      ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
                        some setupOut.groupedProbe.wordGrp),
                        some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
                        some setupOut.wide.wordWide)) = some job →
                  Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job →
                  ∃ b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
                      x hA afterA setupOut hMatch,
                    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true

/-- Master `stage34_concrete_inst_of_odd_narrow` theorem closing BOTH `GoldenIdealFloorData rh grh`
AND `ChallengeShapeAudit.CoppersmithGoal` from `OddNarrowConcretePackage rh grh`! -/
theorem stage34_concrete_inst_of_odd_narrow
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (pkg : OddNarrowConcretePackage rh grh) :
    GoldenIdealFloorData rh grh ∧ ChallengeShapeAudit.CoppersmithGoal := by
  refine ⟨?_, coppersmithGoal_of_stage34_inst_full rh grh pkg.instFull⟩
  intro target g room column privateRates z margin k padding
    zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
    descEq auxColEq algColEq hclock
  refine idealFloorData_of_concrete_setup rh grh room column privateRates z margin k
    zp zSmall colEq privateSlack marginBase hclock checked ?_
  filter_upwards [
    goldenPhasePredicatesFull_bounds_eventual rh grh room column privateRates z margin k
      zp zSmall mp mSmall colEq auxColEq privateSlack marginBase hclock,
    pkg.instAllRooms room column privateRates z margin k padding
      zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock]
    with N hBounds hExN
  intro valid oddN roughN u v _hu _hv hN cop odd pos s
  obtain ⟨hScN, hRoughN, hPerFactor⟩ := hBounds
  have hSc : SetupScales rh grh column k (u * v) := hN ▸ hScN
  have hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v :=
    hN ▸ hRoughN roughN
  obtain ⟨hEnvWide, hPktFit, hJobAll, hPhaseBounds⟩ :=
    hPerFactor valid oddN roughN u v hN odd pos s
  obtain ⟨rawBadGs, hGrpMean, loMain, hiMain, phys, wideRawOf, hInst⟩ :=
    hExN valid oddN roughN u v hN cop odd pos s hSc hEnvWide
  haveI : NeZero (u * v) := ⟨pos.ne'⟩
  let rdr := overrideRawReadersMainBounds column privateRates loMain hiMain phys wideRawOf
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hPhaseBounds rawBadGs rdr
  refine ⟨(u * v).size,
    goldenPhasePredicatesFull rh grh odd pos s hEnvWide rawBadGs rdr,
    hB1, hB2, hB3, hB4, ?_⟩
  dsimp only
  intro x hadmit hfault hnotSetup hnotCasc hnotAux hnotSparse hunit hnoEarlySlot
  let cg := Link1AcceptedClosure.production_character_grh grh
  let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
    (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
  obtain ⟨⟨hA, afterA, hScrRead, hAfterLen⟩, _, _⟩ :=
    Wave3GConcretePublicBudgetRoomCm.nativeFault_unpack odd pos s x hfault
  have hCapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh := by
    have hpub : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]; exact le_max_left _ _
    exact hSc.hbudgetFits.trans hpub
  obtain ⟨setupOut0⟩ := not_setupBadStrict_concrete_unpack rh grh odd column
    (B privateRates) (ζ privateRates) k s.toAdmitted.before s.toAdmitted.fresh
    hSc x admit hadmit hA afterA hScrRead
    hnotSetup hCapFresh hAfterLen
  obtain ⟨setupOut, hMatch, _, _⟩ := setupOpened_canonical_matched rh grh odd column
    (B privateRates) (ζ privateRates) k s.toAdmitted.before s.toAdmitted.fresh
    hSc x hA afterA hScrRead hnotSetup setupOut0
  have hNotGrpBad : ¬ groupedCleanShellBad rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh rawBadGs x :=
    fun hg => hnotAux (Or.inr (Or.inl hg))
  have hRMainPr : (rMainProbe (u * v)
      (some (CofinalMainPoolLawCm.raw setupOut.main.leafMain))).read setupOut.main.afterMainPool =
      some (some setupOut.main.wordMain, setupOut.main.afterMainProbe) := by
    unfold rMainProbe; dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨setupOut.main.wordMain, setupOut.main.afterMainProbe, setupOut.main.hMainExact, rfl⟩
  have hPfxGrp : (pfxGroupedPool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
        some setupOut.main.wordMain), setupOut.main.afterMainProbe) := by
    unfold pfxGroupedPool pfxOfTail tailGroupedPool
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.complete hA, afterA, hScrRead, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨some (CofinalMainPoolLawCm.raw setupOut.main.leafMain),
      setupOut.main.afterMainPool, setupOut.main.hMainField, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨some setupOut.main.wordMain, setupOut.main.afterMainProbe, hRMainPr, rfl⟩
  have hCleanGs : ¬ rawBadGs setupOut.groupedPool.gs := by
    intro hBad
    unfold groupedCleanShellBad Wave3GConcreteSetupPhaseClosedCm.subStageBad at hNotGrpBad
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hNotGrpBad
    exact hNotGrpBad ⟨_, setupOut.main.afterMainProbe, setupOut.groupedPool.gs,
      setupOut.groupedPool.afterGroupedPool, hPfxGrp, setupOut.groupedPool.hGroupedPool,
      trivial, ⟨hGrpMean, hBad⟩⟩
  obtain ⟨job, hJobEq, hJobPaid, _, _, _, _, _⟩ :=
    hJobAll rdr.loMain rdr.hiMain x hA afterA hadmit hScrRead setupOut
  obtain ⟨b, hCount32⟩ := hInst x hA afterA hadmit hfault hScrRead
    hunit hnoEarlySlot hnotCasc hnotAux setupOut hMatch hCleanGs job hJobEq hJobPaid
  exact stage34_exec_inst_fibrePackage rh grh odd pos s hRoughCut hPktFit
    phys wideRawOf x hadmit hfault hunit hnoEarlySlot
    hnotSparse hA afterA setupOut hMatch b hCount32

end Wave3GConcreteGoldenStage34InstCloseCm

#print axioms Wave3GConcreteGoldenStage34InstCloseCm.peelingChain_steps_valid
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.subdivide_step_capped
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.refine_chain_capped
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.RoomSubdivided
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.refineRoom
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.selected_subdivided
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.guardedGroupedPoolBad
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.guardedGroupedPoolBad_mean_le
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.groupedCleanShellBad
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.narrowBandThreshold40
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.narrowBandThreshold40_nonneg
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.narrowBandThreshold40_sum_le
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.guardedNarrowBandReaders40
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.narrowReportGapBad
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.concreteAuxBadFull
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.concreteAuxBadFull_room_eventual
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.not_concreteAuxBadFull_unpack
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.StepPrimeCleanHit
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.stepPrimeCleanHit_mem_groupedAcceptedFields
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.rawBadGroupedCleanShell
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.grouped_clean_shell_all_bands_eventual
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.coppersmithGoal_of_subdivided_floor_data
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.configured_nonD_eq_setup
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.root_congr_of_field_eq
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.readRows_congr_of_field_eq
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.installed_sameMainField_total
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.stage2_installed_geometry
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.concreteWideInput
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.concreteWideEligible
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.overrideRawReadersMainBounds
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.concrete_stage4_room_ready_eventual_at_bFull
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.goldenPhasePredicatesFull
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.goldenPhasePredicatesFull_bounds_eventual
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.setupOpened_canonical_matched
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.Stage1ClearDBundle
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.Stage34ConcreteInstFullPackage
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.stage12_clearD_to_stage34_exec
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.golden_fibrePackage_of_stage34_inst_full
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.subdivided_ideal_floor_data_of_stage34_inst_full
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.coppersmithGoal_of_stage34_inst_full
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.OddNarrowConcretePackage
#print axioms Wave3GConcreteGoldenStage34InstCloseCm.stage34_concrete_inst_of_odd_narrow
