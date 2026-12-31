/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStages23Cm
public import Wave3GConcreteMainSetupBoundsCm
public import Wave3GConcreteMainSignedExecCm
public import MainMarkedPlanRateCm
public import MainTenSourceCountTailCm
public import CofinalReachedMainSourceCm
public import CofinalMainPaidRootCm
public import CofinalMainTotalSampleSettingCm
public import CofinalMainOversampleChargeCm
public import CofinalMainActualSelectedMaskCm
public import CofinalMainSourceCountMasksCm
public import CofinalMainRootRequestGeometryCm
public import Wave3GMainMaskGeometryCm
public import Wave3GClosedAnalyticWitnessesCm
public import Wave3GOversampleCleanAdmissionCm
public import Wave3GConcreteCascadeCleanBridgeCm
public import Wave3GConcretePublicBudgetRoomCm
public import Wave3GConcreteTrimmedAlignmentCm
public import CofinalPrivateFullQuotaOversampleCm
public import CofinalWidePortsMountCm
public import CofinalHistoryResidentMountCm
public import CofinalHistoryJobsMountCm
public import CofinalPrepareReceiptsCm
public import CofinalOversampleMainTrimCm
public import CofinalPublicReceiptCostCm
public import ScheduledPrivateDivisorReturnCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteMainSetupBoundsCm
import all ScheduledPrivateDivisorReturnCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import MainHybridLevelGapCm
import all MainHybridLevelGapCm
public import MainRetimedPlanRateCm
import all MainRetimedPlanRateCm
public import MainMarkedLevelGeometryCm
import all MainMarkedLevelGeometryCm
public import InstalledSetupCopyCm
import all InstalledSetupCopyCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import CofinalWinningSurveyHeadersCm
import all CofinalWinningSurveyHeadersCm
import all CofinalWidePortsMountCm
import all CofinalHistoryJobsMountCm
import all CofinalMainSignedSchedulerCm
import all CofinalOversampleMainTrimCm
import all CofinalPrepareReceiptsCm
import all PrivateThenSetupCm
import all CofinalGroupedAndWideCm
import all CofinalHistoryResidentMountCm

public section

/-! Concrete Stage-2 Instantiation plugging directly into `Wave3GConcreteGoldenStages23Cm`:
1. Main hybrid fair-reader depth bounds (`Rate (B column)` per prime, `readRows` fits
   `s.toAdmitted.fresh - setupCoinsCap`),
2. Reconstructing `List (CappedPrivateDescendantSlotCm.Row N)` from completed screen histories,
3. Concrete `concreteMainJobOf` for `goldenCascadeBad` and its eventual `EligiblePaidUnbounded`,
   depth, eligibility, and row-preservation proof under `IdealFloorData` room hypotheses,
4. Concrete Stage-2 execution (`mainRest` + `receipt` + `no_early_main_factor` + `trim` +
   `prepareReceipts`) exposing all `mPrep` postconditions needed to enter Stage 3,
5. Explicit Stage-2 work-rate bounds (`Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)` and
   unconditional oversampled room rate `< CofinalScheduledWinsCm.coefficient k`),
6. Stage-2 fibre replay corollary (identical `cMain`, identical `receipts`/`flags`, identical
   Wide/Narrow demand ports on `mPrep_t`, and trimmed `PreTrimSource` alignment). -/
noncomputable section
namespace Wave3GConcreteGoldenStage2InstCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open BitTape.Private.Entry (Setting)
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open CofinalIdealWinningFloorCm (Seeded)
open ProbePlanNumbersCm (Query saved)
open RetimedMainCallbackCm (Plan routes)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open MainSettledSettingCm (coordinates)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain auxCount probeFuel setupCoinsCap SetupScales SetupOpened)
open Wave3GConcreteGoldenStages23Cm (SetupOut cleanExcl)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open private time_large from MainHybridLevelGapCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open private tail_bounds from MainMarkedLevelGeometryCm
open private code readsCost from ScheduledPrivateDivisorReturnCm
open private feeList all from InstalledSetupCopyCm
open private pair_width_rate bill_rate pair_cost_rate timeBits_rate num_width_rate token_size_rate from Wave3GConcreteMainSetupBoundsCm
open private publicOrPrivate from CofinalWinningDriverCm
open private fast from CofinalWinningSurveyHeadersCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 180000

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 1. Main Hybrid Fair Reader Depth Bound -/

section MainReaderDepth

open SmallFactorFairBlocks (depth_bind depth_map depth_word)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report globalFactor accepts rawChecks reject)

private theorem digit_depth_le (k : ℕ) : (SmallFactorFairBlocks.digit k).depth ≤ k :=
  (depth_map _ _).trans (depth_word k)

private theorem fast_draw_depth_le (a b : ℕ) : ∀ s : ℕ,
    (ReachedFastScalarDraft.draw a b s).depth ≤ s * b
  | 0 => by simp [ReachedFastScalarDraft.draw, Reader.depth]
  | s + 1 => by
    rw [ReachedFastScalarDraft.draw]
    refine (depth_bind _ _ (s * b) (fun d => ?_)).trans ?_
    · by_cases h : d.val < a
      · simp [h, Reader.depth]
      · simp only [dite_eq_right_iff.mpr (fun hc => (h hc).elim)]
        exact fast_draw_depth_le a b s
    · have hd := digit_depth_le b
      rw [Nat.succ_mul]
      omega

private theorem fast_triple_depth_le (a b s : ℕ) :
    (ReachedFastTrialDraft.tripleReader a b s).depth ≤ 3 * (s * b) := by
  unfold ReachedFastTrialDraft.tripleReader
  have hd := fast_draw_depth_le a b s
  refine (depth_bind _ _ (2 * (s * b)) (fun u => ?_)).trans (by omega)
  cases u with
  | none => simp [ReachedFastTrialDraft.afterOne, Reader.depth]
  | some A =>
    unfold ReachedFastTrialDraft.afterOne
    refine (depth_bind _ _ (s * b) (fun x => ?_)).trans (by omega)
    cases x with
    | none => simp [ReachedFastTrialDraft.afterTwo, Reader.depth]
    | some v =>
      unfold ReachedFastTrialDraft.afterTwo
      exact (depth_bind _ _ 0 (fun _ => le_rfl)).trans (by omega)

private theorem fast_trial_depth_le (a : ℕ) [NeZero a] (test : ℕ → Bool) (y w s : ℕ) :
    (ReachedFastTrialDraft.trialReader a test y w s).depth ≤ 3 * (s * a.size) := by
  unfold ReachedFastTrialDraft.trialReader
  exact (depth_bind _ _ 0 (fun _ => le_rfl)).trans (by simpa using fast_triple_depth_le a a.size s)

private theorem fast_first_depth_le {α : Type*} (r : Reader (Option α)) : ∀ h : ℕ,
    (ReachedFastTrialDraft.firstReader r h).depth ≤ h * r.depth
  | 0 => by simp [ReachedFastTrialDraft.firstReader, Reader.depth]
  | h + 1 => by
    rw [ReachedFastTrialDraft.firstReader]
    refine (depth_bind r _ (h * r.depth) (fun t => ?_)).trans ?_
    · cases t with
      | none => exact fast_first_depth_le r h
      | some _ => simp [Reader.depth]
    · rw [Nat.succ_mul]
      omega

private def fastNodeBits (cap B y L : ℕ) : ℕ :=
  ((cap.size + y.size + 1) ^ 2 * L * LateInternalGatePrices.elliptic y) * (3 * (B ^ 4 * cap.size))

private theorem fast_node_depth_le (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (cap B y L a : ℕ) (p : 0 < a) (le : a ≤ cap) :
    (ReachedFastGateDraft.node rh grh test B y L a p).depth ≤ fastNodeBits cap B y L := by
  unfold ReachedFastGateDraft.node
  cases SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
      (NativeLiteralPrimeTest.correct rh grh) a 0 p with
  | one _ => exact Nat.zero_le _
  | prime _ => exact Nat.zero_le _
  | divide _ => exact Nat.zero_le _
  | compress _ => exact Nat.zero_le _
  | curves gt _ =>
    let : NeZero a := ⟨by omega⟩
    refine (depth_bind _ _ 0 (fun _ => le_rfl)).trans ?_
    rw [Nat.add_zero]
    refine (fast_first_depth_le _ _).trans ?_
    have htr : FastEllipticSchedule.trials a y L ≤
        (cap.size + y.size + 1) ^ 2 * L * LateInternalGatePrices.elliptic y := by
      have hw : 1 ≤ FastEllipticSchedule.width y := Nat.pow_pos (by decide)
      have h1 : FastEllipticSchedule.trials a y L ≤
          FastEllipticSchedule.width y * FastEllipticSchedule.trials a y L :=
        Nat.le_mul_of_pos_left _ hw
      rw [LateInternalGatePrices.ellipticExact] at h1
      have hsa : a.size ≤ cap.size := Nat.size_le_size le
      refine h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
      exact Nat.pow_le_pow_left (by omega) 2
    have ht := (fast_trial_depth_le a test y (FastEllipticSchedule.width y) (B ^ 4)).trans
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (B ^ 4) (Nat.size_le_size le)))
    exact Nat.mul_le_mul htr ht

private theorem fast_walk_depth_le (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (cap B y L : ℕ) : ∀ h a (p : 0 < a), a ≤ cap →
    (ReachedFastGateDraft.walk rh grh test B y L h a p).depth ≤
      SmallFactorTreePrice.charge a * fastNodeBits cap B y L := by
  intro h
  induction h with
  | zero => intro a _ _; exact Nat.zero_le _
  | succ h ih =>
    intro a p le
    rw [ReachedFastGateDraft.walk]
    let b := fastNodeBits cap B y L
    by_cases ha1 : a = 1
    · subst ha1
      unfold ReachedFastGateDraft.node
      have hprep : SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test
          (NativeLiteralPrimeTest.correct rh grh) 1 0 p = .one rfl := by
        rw [SmallFactorLiteralPrepare.prepare_eq]
        rfl
      rw [hprep]
      simp [Reader.bind, SmallFactorFairTree.after, Reader.depth]
    · have hgt : 1 < a := by omega
      have live := SmallFactorTreePrice.chargePositive hgt
      have first := fast_node_depth_le rh grh test cap B y L a p le
      have eq : b + (SmallFactorTreePrice.charge a - 1) * b = SmallFactorTreePrice.charge a * b := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact congrArg (fun i => i * b) (by omega)
      refine (depth_bind _ _ ((SmallFactorTreePrice.charge a - 1) * b) ?_).trans
        ((Nat.add_le_add_right first _).trans eq.le)
      intro o
      cases o with
      | one _ => exact Nat.zero_le _
      | prime _ => exact Nat.zero_le _
      | exhausted _ => exact Nat.zero_le _
      | divide d =>
        have f := SmallFactorDispatcher.divideFacts d
        have left := ih d.val (by have := d.property.1; omega) (d.property.2.1.le.trans le)
        have right := ih (a / d.val) (by omega) (f.2.1.le.trans le)
        have split := Nat.mul_le_mul_right b (SmallFactorTreeGuarantee.chargeOfSplit d)
        rw [Nat.add_mul] at split
        exact (depth_bind _ _ (SmallFactorTreePrice.charge (a / d.val) * b)
          (fun _ => (depth_map _ _).trans right)).trans
            ((Nat.add_le_add_right left _).trans split)
      | compress w =>
        have hs := ih w.base (by have := w.base_ge; omega) (w.base_lt.le.trans le)
        exact ((depth_map _ _).trans hs).trans
          (Nat.mul_le_mul_right b (SmallFactorTreeGuarantee.chargeOfPower w))

private def ratDepthBound (N y : ℕ) : ℕ :=
  16 * ((N ^ 3).size) ^ 2 * N.size * LateInternalGatePrices.genus y

private theorem rational_depth_le (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N y a : ℕ) :
    (ReachedFloorTrialDraft.rational rh grh N y a).depth ≤ ratDepthBound N y := by
  unfold ReachedFloorTrialDraft.rational
  by_cases h : 0 < a ∧ a ≤ N ^ 3
  · rw [dite_eq_left h]
    refine (depth_bind _ _ 0 (fun _ => le_rfl)).trans ?_
    rw [Nat.add_zero]
    refine (SmallFactorFairTree.depth rh grh y N.size (N ^ 3) (N ^ 3) a h.1 h.2).trans ?_
    have hch : SmallFactorTreePrice.charge a ≤ 2 * (N ^ 3).size :=
      (SmallFactorTreePrice.chargeBits h.1).trans (Nat.mul_le_mul_left 2 (Nat.size_le_size h.2))
    have htr : SmallPart.trials (GuardedCantorRecognition.cutoffBits y) N.size ≤
        LateInternalGatePrices.genus y * N.size := by
      have hc : 1 ≤ GuardedCantorRecognition.cutoff y := Nat.pow_pos (by decide)
      calc SmallPart.trials (GuardedCantorRecognition.cutoffBits y) N.size
          ≤ GuardedCantorRecognition.cutoff y *
              SmallPart.trials (GuardedCantorRecognition.cutoffBits y) N.size :=
            Nat.le_mul_of_pos_left _ hc
        _ = LateInternalGatePrices.genus y * N.size := LateInternalGatePrices.genusExact y N.size
    have hb : SmallFactorFairTree.bitsPerNode (N ^ 3) y N.size ≤
        LateInternalGatePrices.genus y * N.size * (8 * (N ^ 3).size) :=
      Nat.mul_le_mul_right _ htr
    calc SmallFactorTreePrice.charge a * SmallFactorFairTree.bitsPerNode (N ^ 3) y N.size
        ≤ (2 * (N ^ 3).size) * (LateInternalGatePrices.genus y * N.size * (8 * (N ^ 3).size)) :=
          Nat.mul_le_mul hch hb
      _ = ratDepthBound N y := by unfold ratDepthBound; ring
  · rw [dite_eq_right h]; exact Nat.zero_le _

private def fastDepthBound (N base target : ℕ) : ℕ :=
  ratDepthBound N base + 2 * (N ^ 3).size * fastNodeBits (N ^ 3) N.size target N.size

private theorem fastReport_depth_le (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N base target a : ℕ) :
    (MainHybridFairReaderCm.fastReport rh grh N base target a).depth ≤
      fastDepthBound N base target := by
  unfold MainHybridFairReaderCm.fastReport
  by_cases h : 0 < a ∧ a ≤ N ^ 3
  · rw [dite_eq_left h]
    refine (depth_bind _ _ 0 (fun _ => le_rfl)).trans ?_
    rw [Nat.add_zero]
    unfold ReachedFastGateDraft.combinedReader
    have h1 : (SmallFactorFairTree.walk rh grh base N.size (N ^ 3) a h.1).depth ≤
        ratDepthBound N base := by
      have hr := rational_depth_le rh grh N base a
      unfold ReachedFloorTrialDraft.rational at hr
      rw [dite_eq_left h] at hr
      have heq : ((SmallFactorFairTree.walk rh grh base N.size (N ^ 3) a h.1).bind
          fun t => Reader.done ((⟨some t, none⟩ : FifthPrintedGateWiring.TreeResult a).report base)).depth =
          (SmallFactorFairTree.walk rh grh base N.size (N ^ 3) a h.1).depth :=
        Wave3GConcretePhaseChronologyCm.reader_depth_bind_done _ _
      omega
    refine (depth_bind _ _ (2 * (N ^ 3).size * fastNodeBits (N ^ 3) N.size target N.size)
        (fun u => ?_)).trans (Nat.add_le_add_right h1 _)
    refine (depth_bind _ _ 0 (fun _ => le_rfl)).trans ?_
    rw [Nat.add_zero]
    have hrle : (SmallPart.extract base u).2 ≤ N ^ 3 :=
      (Nat.le_of_dvd h.1 (FastEllipticMergedReport.residualDvd base u)).trans h.2
    have hrpos := FastEllipticMergedReport.residualPositive base u
    refine (fast_walk_depth_le rh grh NativeLiteralPrimeTest.test (N ^ 3) N.size target N.size
        (N ^ 3) _ hrpos hrle).trans ?_
    exact Nat.mul_le_mul_right _
      ((SmallFactorTreePrice.chargeBits hrpos).trans (Nat.mul_le_mul_left 2 (Nat.size_le_size hrle)))
  · rw [dite_eq_right h]; exact Nat.zero_le _

private theorem childrenReader_depth_le {N : ℕ} (child : ℕ → Reader (Outcome N Word))
    (D : ℕ) (hD : ∀ q, (child q).depth ≤ D) :
    ∀ (room : ℕ) (qs : List ℕ),
      (ReachedFloorTrialDraft.childrenReader child room qs).depth ≤ room * D
  | _, [] => by simp [ReachedFloorTrialDraft.childrenReader, Reader.depth]
  | 0, _ :: _ => by simp [ReachedFloorTrialDraft.childrenReader, Reader.depth]
  | room + 1, q :: qs => by
    rw [ReachedFloorTrialDraft.childrenReader]
    refine (depth_bind (child q) _ (room * D) (fun out => ?_)).trans ?_
    · cases out with
      | failed => simp [Reader.depth]
      | factor _ _ => simp [Reader.depth]
      | row w =>
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact childrenReader_depth_le child D hD room qs
    · have hq := hD q
      rw [Nat.succ_mul]
      omega

private theorem drive_once_depth_le {N : ℕ}
    (once : Reader (Result N Unit)) (dRank dRat dAlg dKids : ℕ)
    (hstep : ∀ (f : Result N Unit → Reader (AuxiliaryExecutedCounters.Calls × Outcome N Word))
        (B0 B1 B2 : ℕ),
      (∀ z : Result N Unit, (f z).depth ≤
        if z.outcome.failedFlag then
          if (AuxiliaryExecutedCounters.charge z).candidates = 1 ∧
             (AuxiliaryExecutedCounters.charge z).algebraic = 1 then B2
          else if (AuxiliaryExecutedCounters.charge z).algebraic = 1 then B1
          else B0
        else 0) →
      B2 ≤ B1 → B1 ≤ B0 →
      (once.bind f).depth ≤ max (dRank + dRat + B0)
        (max (dRank + dRat + dAlg + B1) (dRank + dRat + dAlg + dKids + B2))) :
    ∀ raw alg cand : ℕ,
      (ReachedFloorCounterDraft.drive once raw alg cand).depth ≤
        raw * (dRank + dRat) + alg * dAlg + cand * dKids := by
  intro raw
  induction raw with
  | zero => intro alg cand; simp [ReachedFloorCounterDraft.drive, Reader.depth]
  | succ raw ih =>
    intro alg cand
    cases alg with
    | zero => simp [ReachedFloorCounterDraft.drive, Reader.depth]
    | succ alg =>
      cases cand with
      | zero => simp [ReachedFloorCounterDraft.drive, Reader.depth]
      | succ cand =>
        rw [ReachedFloorCounterDraft.drive]
        let B0 := raw * (dRank + dRat) + (alg + 1) * dAlg + (cand + 1) * dKids
        let B1 := raw * (dRank + dRat) + alg * dAlg + (cand + 1) * dKids
        let B2 := raw * (dRank + dRat) + alg * dAlg + cand * dKids
        have hB21 : B2 ≤ B1 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right dKids (Nat.le_succ cand)) _
        have hB10 : B1 ≤ B0 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right dAlg (Nat.le_succ alg)) _) _
        have hbound := hstep
          (fun z =>
            let c := AuxiliaryExecutedCounters.charge z
            if z.outcome.failedFlag then
              (ReachedFloorCounterDraft.drive once raw (alg + 1 - c.algebraic)
                (cand + 1 - c.candidates)).bind fun r => .done (c.add r.1, r.2)
            else .done (c, z.outcome))
          B0 B1 B2 (fun z => by
            by_cases hf : z.outcome.failedFlag = true
            · rw [ite_eq_left hf, ite_eq_left hf, Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
              have hih := ih (alg + 1 - (AuxiliaryExecutedCounters.charge z).algebraic)
                (cand + 1 - (AuxiliaryExecutedCounters.charge z).candidates)
              by_cases hc : (AuxiliaryExecutedCounters.charge z).candidates = 1 ∧
                  (AuxiliaryExecutedCounters.charge z).algebraic = 1
              · rw [ite_eq_left hc, hc.1, hc.2, Nat.add_sub_cancel, Nat.add_sub_cancel]
                rw [hc.1, hc.2, Nat.add_sub_cancel, Nat.add_sub_cancel] at hih
                exact hih
              · rw [ite_eq_right hc]
                by_cases ha : (AuxiliaryExecutedCounters.charge z).algebraic = 1
                · rw [ite_eq_left ha, ha, Nat.add_sub_cancel]
                  rw [ha, Nat.add_sub_cancel] at hih
                  have hsub : cand + 1 - (AuxiliaryExecutedCounters.charge z).candidates ≤ cand + 1 :=
                    Nat.sub_le _ _
                  exact hih.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _)
                · rw [ite_eq_right ha]
                  have hsub1 : alg + 1 - (AuxiliaryExecutedCounters.charge z).algebraic ≤ alg + 1 :=
                    Nat.sub_le _ _
                  have hsub2 : cand + 1 - (AuxiliaryExecutedCounters.charge z).candidates ≤ cand + 1 :=
                    Nat.sub_le _ _
                  exact hih.trans (Nat.add_le_add
                    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub1) _)
                    (Nat.mul_le_mul_right _ hsub2))
            · simp [hf, Reader.depth]) hB21 hB10
        refine hbound.trans ?_
        have e0 : dRank + dRat + B0 = (raw + 1) * (dRank + dRat) + (alg + 1) * dAlg + (cand + 1) * dKids := by
          dsimp [B0]; ring
        have e1 : dRank + dRat + dAlg + B1 = (raw + 1) * (dRank + dRat) + (alg + 1) * dAlg + (cand + 1) * dKids := by
          dsimp [B1]; ring
        have e2 : dRank + dRat + dAlg + dKids + B2 = (raw + 1) * (dRank + dRat) + (alg + 1) * dAlg + (cand + 1) * dKids := by
          dsimp [B2]; ring
        rw [e0, e1, e2, max_self, max_self]

private theorem bind_assoc_depth {α β γ : Type*} (r : Reader α) (f : α → Reader β) (g : β → Reader γ) :
    ((r.bind f).bind g).depth = (r.bind fun a => (f a).bind g).depth := by
  induction r with
  | done a => rfl
  | draw l r ihl ihr =>
    simp only [Reader.bind, Reader.depth, ihl, ihr]

private theorem pointReader_bind_depth_le {N : ℕ} (p y Y a b : ℕ) (v : ℕ × ℕ)
    (rat alg : Reader Report) (kids : Report → Reader (Outcome N (List Word)))
    (transform : Result N Unit → Result N Unit)
    (htrans_inv : ∀ z, (transform z).attempt.invoked = z.attempt.invoked)
    (htrans_ver : ∀ z, (transform z).attempt.verified = z.attempt.verified)
    (htrans_fail : ∀ z, (transform z).outcome.failedFlag = z.outcome.failedFlag)
    (dRat dAlg dKids : ℕ)
    (hRat : rat.depth ≤ dRat) (hAlg : alg.depth ≤ dAlg) (hKids : ∀ r, (kids r).depth ≤ dKids)
    {γ : Type*} (f : Result N Unit → Reader γ) (B0 B1 B2 : ℕ)
    (hf : ∀ z : Result N Unit, (f z).depth ≤
      if z.outcome.failedFlag then
        if (AuxiliaryExecutedCounters.charge z).candidates = 1 ∧
           (AuxiliaryExecutedCounters.charge z).algebraic = 1 then B2
        else if (AuxiliaryExecutedCounters.charge z).algebraic = 1 then B1
        else B0
      else 0)
    (hB21 : B2 ≤ B1) (hB10 : B1 ≤ B0) :
    ((mapped (ReachedFloorTrialDraft.pointReader N p y Y a b v rat alg kids) transform).bind f).depth ≤
      max (dRat + B0) (max (dRat + dAlg + B1) (dRat + dAlg + dKids + B2)) := by
  have hmap : ((mapped (ReachedFloorTrialDraft.pointReader N p y Y a b v rat alg kids) transform).bind f).depth =
      ((ReachedFloorTrialDraft.pointReader N p y Y a b v rat alg kids).bind (fun z => f (transform z))).depth := by
    unfold mapped
    rw [bind_assoc_depth]
    rfl
  rw [hmap]
  have hfz : ∀ z, (f (transform z)).depth ≤
      if z.outcome.failedFlag then
        if z.attempt.verified = true ∧ z.attempt.invoked = true then B2
        else if z.attempt.invoked = true then B1
        else B0
      else 0 := by
    intro z
    have h1 := hf (transform z)
    rw [htrans_fail] at h1
    by_cases hfl : z.outcome.failedFlag = true
    · rw [ite_eq_left hfl] at h1 ⊢
      have hca : z.attempt.invoked = true → (AuxiliaryExecutedCounters.charge (transform z)).algebraic = 1 := by
        intro hi
        simp [AuxiliaryExecutedCounters.charge, htrans_inv, hi, CommonField.flag]
      have hcc : z.attempt.verified = true → (AuxiliaryExecutedCounters.charge (transform z)).candidates = 1 := by
        intro hv
        simp [AuxiliaryExecutedCounters.charge, htrans_ver, hv, CommonField.flag]
      by_cases hvi : z.attempt.verified = true ∧ z.attempt.invoked = true
      · rw [ite_eq_left hvi]
        rw [ite_eq_left ⟨hcc hvi.1, hca hvi.2⟩] at h1
        exact h1
      · rw [ite_eq_right hvi]
        by_cases hi : z.attempt.invoked = true
        · rw [ite_eq_left hi]
          have ha1 := hca hi
          by_cases hc1 : (AuxiliaryExecutedCounters.charge (transform z)).candidates = 1
          · rw [ite_eq_left ⟨hc1, ha1⟩] at h1; exact h1.trans hB21
          · rw [ite_eq_right (fun h => hc1 h.1), ite_eq_left ha1] at h1; exact h1
        · rw [ite_eq_right hi]
          by_cases h2 : (AuxiliaryExecutedCounters.charge (transform z)).candidates = 1 ∧
              (AuxiliaryExecutedCounters.charge (transform z)).algebraic = 1
          · rw [ite_eq_left h2] at h1; exact h1.trans (hB21.trans hB10)
          · rw [ite_eq_right h2] at h1
            by_cases h3 : (AuxiliaryExecutedCounters.charge (transform z)).algebraic = 1
            · rw [ite_eq_left h3] at h1; exact h1.trans hB10
            · rw [ite_eq_right h3] at h1; exact h1
    · rw [ite_eq_right hfl] at h1 ⊢; exact h1
  unfold ReachedFloorTrialDraft.pointReader
  by_cases hraw : rawChecks v
  · rw [ite_eq_left hraw, bind_assoc_depth]
    refine (depth_bind rat _ (max B0 (max (dAlg + B1) (dAlg + dKids + B2))) (fun r => ?_)).trans ?_
    · unfold ReachedFloorTrialDraft.afterRat
      by_cases hrf : globalFactor N r ≠ none
      · rw [ite_eq_left hrf]
        simp only [Reader.bind]
        have hfail : (ReachedFloorTrialDraft.fixed N p y Y a b v r ReachedFloorTrialDraft.blank .failed).outcome.failedFlag = false := by
          simp only [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
            ite_eq_left hraw, dite_eq_left hrf]
          unfold FifthRecursiveSourceTransaction.factorAt
          split
          · rename_i hnone; exact (hrf hnone).elim
          · rfl
        have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v r ReachedFloorTrialDraft.blank .failed)
        rw [hfail] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        omega
      · rw [ite_eq_right hrf]
        by_cases hrp : accepts y a r.factors
        · rw [ite_eq_left hrp, bind_assoc_depth]
          refine (depth_bind alg _ (max B1 (dKids + B2)) (fun ag => ?_)).trans ?_
          · unfold ReachedFloorTrialDraft.afterAlg
            by_cases haf : globalFactor N ag ≠ none
            · rw [ite_eq_left haf]
              simp only [Reader.bind]
              have hfail : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed).outcome.failedFlag = false := by
                simp only [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
                  ite_eq_left hraw, dite_eq_right hrf, ite_eq_left hrp, dite_eq_left haf]
                unfold FifthRecursiveSourceTransaction.factorAt
                split
                · rename_i hnone; exact (haf hnone).elim
                · rfl
              have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed)
              rw [hfail] at h0
              simp only [Bool.false_eq_true, ↓reduceIte] at h0
              omega
            · rw [ite_eq_right haf]
              by_cases hap : accepts Y b ag.factors
              · rw [ite_eq_left hap, bind_assoc_depth]
                refine (depth_bind (kids ag) _ B2 (fun out => ?_)).trans ?_
                · simp only [Reader.bind]
                  have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v r ag out)
                  have hinv : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag out).attempt.invoked = true := by
                    simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
                      hraw, hrf, hrp, haf, hap]
                  have hver : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag out).attempt.verified = true := by
                    simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
                      hraw, hrf, hrp, haf, hap]
                  rw [hinv, hver] at h0
                  by_cases hfl : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag out).outcome.failedFlag = true
                  · simp only [hfl, ↓reduceIte] at h0; exact h0
                  · simp only [ite_eq_right hfl] at h0; omega
                · have hk := hKids ag
                  omega
              · rw [ite_eq_right hap]
                simp only [Reader.bind]
                have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed)
                have hinv : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed).attempt.invoked = true := by
                  simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
                    hraw, hrf, hrp, haf, hap]
                have hver : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed).attempt.verified = false := by
                  simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point,
                    hraw, hrf, hrp, haf, hap]
                rw [hinv, hver] at h0
                by_cases hfl : (ReachedFloorTrialDraft.fixed N p y Y a b v r ag .failed).outcome.failedFlag = true
                · simp only [hfl, Bool.false_eq_true, false_and, ↓reduceIte] at h0; omega
                · simp only [ite_eq_right hfl] at h0; omega
          · omega
        · rw [ite_eq_right hrp]
          simp only [Reader.bind]
          have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v r ReachedFloorTrialDraft.blank .failed)
          have hinv : (ReachedFloorTrialDraft.fixed N p y Y a b v r ReachedFloorTrialDraft.blank .failed).attempt.invoked = false := by
            simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point, hraw, hrf, hrp, reject]
          rw [hinv] at h0
          by_cases hfl : (ReachedFloorTrialDraft.fixed N p y Y a b v r ReachedFloorTrialDraft.blank .failed).outcome.failedFlag = true
          · simp only [hfl, Bool.false_eq_true, and_false, ↓reduceIte] at h0; omega
          · simp only [ite_eq_right hfl] at h0; omega
    · omega
  · rw [ite_eq_right hraw]
    simp only [Reader.bind]
    have h0 := hfz (ReachedFloorTrialDraft.fixed N p y Y a b v ReachedFloorTrialDraft.blank ReachedFloorTrialDraft.blank .failed)
    have hinv : (ReachedFloorTrialDraft.fixed N p y Y a b v ReachedFloorTrialDraft.blank ReachedFloorTrialDraft.blank .failed).attempt.invoked = false := by
      simp [ReachedFloorTrialDraft.fixed, FifthRecursiveSourceTransaction.point, hraw, reject]
    rw [hinv] at h0
    by_cases hfl : (ReachedFloorTrialDraft.fixed N p y Y a b v ReachedFloorTrialDraft.blank ReachedFloorTrialDraft.blank .failed).outcome.failedFlag = true
    · simp only [hfl, Bool.false_eq_true, and_false, ↓reduceIte] at h0; omega
    · simp only [ite_eq_right hfl] at h0; omega

private theorem frame_depth_le {N : ℕ} (r : BitYSource.Rank.Request N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool)
    (raw alg cand dRank dChild : ℕ)
    (hRank : (MainHybridFairReaderCm.rank r).depth ≤ dRank)
    (hChild : ∀ q s, (child q s).depth ≤ dChild) :
    let dRat := ratDepthBound N r.params.y
    let dAlg := if r.params.fast then fastDepthBound N r.params.base r.params.Y
      else ratDepthBound N r.params.Y
    (MainHybridFairReaderCm.frame r rh grh child marked raw alg cand).depth ≤
      raw * (dRank + dRat) + alg * dAlg + cand * (r.params.room * dChild) := by
  intro dRat dAlg
  unfold MainHybridFairReaderCm.frame
  refine (depth_map _ _).trans ?_
  refine drive_once_depth_le (MainHybridFairReaderCm.once r rh grh child marked)
    dRank dRat dAlg (r.params.room * dChild) ?_ raw alg cand
  intro f B0 B1 B2 hf hB21 hB10
  unfold MainHybridFairReaderCm.once
  rw [bind_assoc_depth]
  refine (depth_bind (MainHybridFairReaderCm.rank r) _
    (max (dRat + B0) (max (dRat + dAlg + B1) (dRat + dAlg + r.params.room * dChild + B2)))
    (fun i => ?_)).trans (by omega)
  cases PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i with
  | none =>
    simp only [Reader.bind]
    have h0 := hf ⟨reject, (), .failed⟩
    have hinv : (AuxiliaryExecutedCounters.charge (⟨reject, (), .failed⟩ : Result N Unit)).algebraic = 0 := by
      simp [AuxiliaryExecutedCounters.charge, reject, CommonField.flag]
    have hfl : (⟨reject, (), .failed⟩ : Result N Unit).outcome.failedFlag = true := rfl
    rw [hfl, hinv] at h0
    simp only [↓reduceIte, zero_ne_one, and_false] at h0
    omega
  | some v =>
    unfold MainHybridFairReaderCm.point
    have hAlgDepth : (MainHybridFairReaderCm.report (r.task marked v) rh grh).depth ≤ dAlg := by
      unfold MainHybridFairReaderCm.report
      by_cases hlive : (r.task marked v).live = true
      · rw [ite_eq_left hlive]
        change (if r.params.fast then
            MainHybridFairReaderCm.fastReport rh grh N r.params.base r.params.Y (r.task marked v).b
          else ReachedFloorTrialDraft.rational rh grh N r.params.Y (r.task marked v).b).depth ≤ dAlg
        by_cases hfast : r.params.fast = true
        · simp only [hfast, ↓reduceIte, dAlg]
          exact fastReport_depth_le rh grh N r.params.base r.params.Y _
        · simp only [hfast, Bool.false_eq_true, ↓reduceIte, dAlg]
          exact rational_depth_le rh grh N r.params.Y _
      · rw [ite_eq_right hlive]; exact Nat.zero_le _
    have hKidsDepth : ∀ rep, (MainHybridFairReaderCm.children (r.task marked v) child rep).depth ≤
        r.params.room * dChild := fun rep =>
      childrenReader_depth_le _ dChild (fun q => hChild q _) r.params.room _
    cases marked with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbindEq : ((ReachedFloorTrialDraft.pointReader N (r.task false v).p (r.task false v).y
          (r.task false v).Y (r.task false v).a (r.task false v).b (r.task false v).v
          (ReachedFloorTrialDraft.rational rh grh N (r.task false v).y (r.task false v).a)
          (MainHybridFairReaderCm.report (r.task false v) rh grh)
          (MainHybridFairReaderCm.children (r.task false v) child)).bind f).depth =
        ((mapped (ReachedFloorTrialDraft.pointReader N (r.task false v).p (r.task false v).y
          (r.task false v).Y (r.task false v).a (r.task false v).b (r.task false v).v
          (ReachedFloorTrialDraft.rational rh grh N (r.task false v).y (r.task false v).a)
          (MainHybridFairReaderCm.report (r.task false v) rh grh)
          (MainHybridFairReaderCm.children (r.task false v) child)) id).bind f).depth := by
        unfold mapped; rw [bind_assoc_depth]; rfl
      rw [hbindEq]
      exact pointReader_bind_depth_le _ _ _ _ _ _ _ _ _ id
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) dRat dAlg (r.params.room * dChild)
        (rational_depth_le rh grh N r.params.y _) hAlgDepth hKidsDepth f B0 B1 B2 hf hB21 hB10
    | true =>
      simp only [↓reduceIte]
      exact pointReader_bind_depth_le _ _ _ _ _ _ _ _ _ ReachedInternalLiveDraft.internalize
        (fun _ => rfl) (fun _ => rfl)
        (fun z => by
          simp only [ReachedInternalLiveDraft.internalize]
          cases z.outcome with
          | failed => rfl
          | factor _ _ => rfl
          | row ws => cases ws <;> rfl)
        dRat dAlg (r.params.room * dChild)
        (rational_depth_le rh grh N r.params.y _) hAlgDepth hKidsDepth f B0 B1 B2 hf hB21 hB10

private theorem rawBox_card_le (q M V Q r : ℕ) (s : ZMod q) :
    (FifthChildRationalPopulation.rawBox q M V Q r s).card ≤ V * V := by
  unfold FifthChildRationalPopulation.rawBox
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Ioc]
  exact Nat.mul_le_mul_left V (by omega)

private theorem rank_depth_of_geom {N : ℕ} (r : BitYSource.Rank.Request N)
    (qpos : 0 < r.s.q)
    (hQ : r.s.Q ∈ FifthIncoming.fieldPrimes r.s.M)
    (hr : r.s.r ∈ FifthIncoming.offsets r.s.M)
    (hBox : 16 ≤ r.s.M * r.s.V)
    (hSlope : ∃ s : ZMod r.s.q, r.s.slope = s.val) :
    (MainHybridFairReaderCm.rank r).depth ≤ 2 * r.s.V.size := by
  obtain ⟨s, hs⟩ := hSlope
  unfold MainHybridFairReaderCm.rank
  refine (depth_map _ _).trans ((digit_depth_le _).trans ?_)
  rw [hs]
  have hpop := PhysicalStripRank.fullCount s qpos hQ hr (PhysicalStripRank.stripFits hBox)
  change ReachedStripDigit.population r.s.q r.s.M r.s.V r.s.Q r.s.r s.val = _ at hpop
  rw [hpop]
  have hcard : (FifthChildRationalPopulation.rawBox r.s.q r.s.M r.s.V r.s.Q r.s.r s).card - 1 ≤
      r.s.V * r.s.V := (Nat.sub_le _ 1).trans (rawBox_card_le _ _ _ _ _ _)
  refine (Nat.size_le_size hcard).trans ?_
  apply Nat.size_le.mpr
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self r.s.V) (Nat.lt_size_self r.s.V)

private theorem completed_depth_le {N k q : ℕ} (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :
    let r := RetimedMainFloorOrdinaryCm.request c a s h j
    (RetimedMainFloorOrdinaryCm.completed c a s h j).depth ≤
      RetimedMainFloorOrdinaryCm.quota c.floor N *
        (2 * r.s.V.size + ratDepthBound N r.params.y + ratDepthBound N r.params.Y) := by
  intro r
  unfold RetimedMainFloorOrdinaryCm.completed
  refine (depth_map _ _).trans ?_
  let once := RetimedMainFloorOrdinaryCm.restored c a s h j
  have hOnce : once.depth ≤ 2 * r.s.V.size + ratDepthBound N r.params.y + ratDepthBound N r.params.Y := by
    unfold once RetimedMainFloorOrdinaryCm.restored RetimedMainFloorOrdinaryCm.reader
    refine (depth_map _ _).trans ?_
    unfold Wave3GTerminalTrial.trial
    dsimp only
    rw [ReachedStripDigit.exact_read]
    have hd1 : (SmallFactorFairBlocks.digit
        ((FifthChildRationalPopulation.rawBox q r.s.M r.s.V r.s.Q r.s.r s).card - 1).size).depth ≤
        2 * r.s.V.size := by
      refine (digit_depth_le _).trans ?_
      have hcard : (FifthChildRationalPopulation.rawBox q r.s.M r.s.V r.s.Q r.s.r s).card - 1 ≤
          r.s.V * r.s.V := (Nat.sub_le _ 1).trans (rawBox_card_le _ _ _ _ _ _)
      refine (Nat.size_le_size hcard).trans (Nat.size_le.mpr ?_)
      rw [two_mul, pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self r.s.V) (Nat.lt_size_self r.s.V)
    rw [Nat.add_assoc]
    refine (depth_bind _ _ (ratDepthBound N r.params.y + ratDepthBound N r.params.Y) (fun rank => ?_)).trans
      (Nat.add_le_add_right hd1 _)
    unfold Wave3GTerminalTrial.atPoint
    cases PhysicalStripRank.decode q r.s.M r.s.V r.s.Q r.s.r s.val rank.val with
    | none => simp [Reader.depth]
    | some v =>
      simp only [Option.elim_some]
      unfold Wave3GTerminalScreen.leaf ReachedFloorTrialDraft.pointReader
      by_cases hraw : rawChecks v
      · rw [ite_eq_left hraw]
        refine (depth_bind _ _ (ratDepthBound N r.params.Y) (fun rat => ?_)).trans
          (Nat.add_le_add_right (rational_depth_le a.rh a.grh N r.params.y _) _)
        unfold ReachedFloorTrialDraft.afterRat
        by_cases hrf : globalFactor N rat ≠ none
        · rw [ite_eq_left hrf]; simp [Reader.depth]
        · rw [ite_eq_right hrf]
          split_ifs with hrp
          · refine (depth_bind _ _ 0 (fun alg => ?_)).trans ?_
            · unfold ReachedFloorTrialDraft.afterAlg
              by_cases haf : globalFactor N alg ≠ none
              · rw [ite_eq_left haf]; simp [Reader.depth]
              · rw [ite_eq_right haf]
                split_ifs with hap
                · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
                  exact (childrenReader_depth_le _ 0 (fun _ => le_rfl) 0 _).trans (by simp)
                · simp [Reader.depth]
            · rw [Nat.add_zero]
              exact rational_depth_le a.rh a.grh N r.params.Y _
          · simp [Reader.depth]
      · rw [ite_eq_right hraw]; simp [Reader.depth]
  have hDrive : ∀ r1 a1 c1, (ReachedFloorCounterDraft.drive once r1 a1 c1).depth ≤ r1 * once.depth := by
    intro r1
    induction r1 with
    | zero => intro a1 c1; simp [ReachedFloorCounterDraft.drive, Reader.depth]
    | succ r1 ih =>
      intro a1 c1
      cases a1 with
      | zero => simp [ReachedFloorCounterDraft.drive, Reader.depth]
      | succ a1 =>
        cases c1 with
        | zero => simp [ReachedFloorCounterDraft.drive, Reader.depth]
        | succ c1 =>
          rw [ReachedFloorCounterDraft.drive]
          refine (depth_bind once _ (r1 * once.depth) (fun z => ?_)).trans ?_
          · by_cases hfl : z.outcome.failedFlag = true
            · rw [ite_eq_left hfl, Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
              exact ih _ _
            · simp [hfl, Reader.depth]
          · rw [Nat.succ_mul]; omega
  exact (hDrive _ _ _).trans (Nat.mul_le_mul_left _ hOnce)

private theorem levelBits_one_le_zero :
    ∀ᶠ N : ℕ in atTop, MainRoutedSchedule.levelBits N 1 ≤ MainRoutedSchedule.levelBits N 0 := by
  filter_upwards [MainRoutedSchedule.smallTime] with N shape
  have hstep := (MainRoutedSchedule.nextApprox (e := MainRoutedSchedule.levelBits N 0)
    shape.1 shape.2.1 shape.2.2.1).2
  change (MainRoutedSchedule.levelBits N 1 : ℝ) ≤
    MainRoutedSchedule.slope * (MainRoutedSchedule.levelBits N 0 : ℝ) +
      (FifthWindowCase.topBits N : ℝ) / 1000000 at hstep
  have h0 : MainRoutedSchedule.levelBits N 0 = FifthWindowCase.topBits N := rfl
  rw [h0] at hstep ⊢
  have ht : (0 : ℝ) ≤ (FifthWindowCase.topBits N : ℝ) := Nat.cast_nonneg _
  norm_num [MainRoutedSchedule.slope] at hstep
  exact_mod_cast (show (MainRoutedSchedule.levelBits N 1 : ℝ) ≤ (FifthWindowCase.topBits N : ℝ) by
    linarith)

/-- Polynomial depth multiplier for a single local Main frame trial. -/
@[expose] def mainLocalDepthPoly (B : ℚ) (N : ℕ) : ℕ :=
  2 * (2 ^ FifthWindowCase.boxBits (MainRoutedSchedule.levelBits N 0) (MainRetimedCutRecurrenceCm.base N B)).size +
  2 * (RetimedMainFloorOverrideCm.search N B).size +
  16 * ((N ^ 3).size) ^ 2 * N.size +
  2 * (N ^ 3).size * (((N ^ 3).size + (2 ^ MainRoutedSchedule.levelBits N 1).size + 1) ^ 2 *
    N.size * (3 * (N.size ^ 4 * (N ^ 3).size))) + 10

/-- Uniform depth cap for `(MainHybridFairReaderCm.root (MainRetimedMarkedReserveCm.plan N B) a p).depth`
across all `Geometry a` and all `0 < p`. -/
@[expose] def rootDepthCap (B : ℚ) (N : ℕ) : ℕ :=
  MainQuotaRecurrenceCm.expansion N ^ (N.size.size + 1) *
    (mainLocalDepthPoly B N *
      (MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N +
        RetimedMainFloorOrdinaryCm.quota B N *
          (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
           LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1) + 1))

private theorem mainLocalDepthPoly_rate {X : ℕ → Type} {B : ℚ}
    (_hb0 : (0 : ℝ) ≤ B) (hb1 : (B : ℝ) ≤ 1) :
    Rate (X := X) 0 (fun N _ => mainLocalDepthPoly B N) := by
  have hSzN3 : Rate (X := X) 0 (fun N _ => (N ^ 3).size) := by
    refine ((Rate.c 3).left Rate.bits).mono (Eventually.of_forall fun N _ => ?_)
    have h1 : N ^ 3 < 2 ^ (3 * N.size) := by
      have hlt := Nat.lt_size_self N
      calc N ^ 3 < (2 ^ N.size) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
        _ = 2 ^ (3 * N.size) := by rw [← pow_mul, Nat.mul_comm]
    exact Nat.size_le.mpr h1
  have hTopBits : Rate (X := X) 0 (fun N _ => FifthWindowCase.topBits N) := by
    refine Rate.bits.mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hpos _
    have h := LateInternalCutoffCost.topPlus hpos
    omega
  have hL0 : Rate (X := X) 0 (fun N _ => MainRoutedSchedule.levelBits N 0) :=
    hTopBits.mono (Eventually.of_forall fun N _ => le_rfl)
  have hL1 : Rate (X := X) 0 (fun N _ => MainRoutedSchedule.levelBits N 1) := by
    refine hL0.mono ?_
    filter_upwards [levelBits_one_le_zero] with N h10 _
    exact h10
  have hBaseBits : Rate (X := X) 0 (fun N _ => MainRetimedCutRecurrenceCm.base N B) := by
    have htb := timeBits_rate (X := X)
    refine (((Rate.c 2).left htb).add (Rate.c 2)).mono (Eventually.of_forall fun N _ => ?_)
    unfold MainRetimedCutRecurrenceCm.base
    have hB : B ≤ 1 := Rat.cast_le.mp (by simpa using hb1)
    have h1 : B * (FifthWindowCase.timeBits N : ℚ) / (83 / 100) ≤
        2 * (FifthWindowCase.timeBits N : ℚ) := by
      have ht : (0 : ℚ) ≤ FifthWindowCase.timeBits N := Nat.cast_nonneg _
      have hmul : B * (FifthWindowCase.timeBits N : ℚ) ≤ 1 * (FifthWindowCase.timeBits N : ℚ) :=
        mul_le_mul_of_nonneg_right hB ht
      linarith
    have hceil : ⌈B * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ ≤
        2 * FifthWindowCase.timeBits N + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith
    omega
  have hBox : Rate (X := X) 0 (fun N _ =>
      (2 ^ FifthWindowCase.boxBits (MainRoutedSchedule.levelBits N 0)
        (MainRetimedCutRecurrenceCm.base N B)).size) := by
    refine ((hL0.add hBaseBits).add (Rate.c 4)).mono (Eventually.of_forall fun N _ => ?_)
    rw [Nat.size_pow]
    unfold FifthWindowCase.boxBits
    omega
  have hSearch : Rate (X := X) 0 (fun N _ => (RetimedMainFloorOverrideCm.search N B).size) := by
    refine ((((Rate.c 20).left ((Rate.bits.add (Rate.c 5)).left Rate.bits.size))).add (Rate.c 10)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hpos _
    unfold RetimedMainFloorOverrideCm.search RetimedMainFloorOverrideCm.numericBits
    rw [Nat.size_pow]
    have hdeg : BitSeedSelection.IntegerSchedule.degree 409 500 N ≤ N.size + 5 := by
      have heq := BitSeedSelection.IntegerSchedule.degree_exact 409 500 N (by decide) (by decide) hpos
      have hr := (ActualFieldDegree.rounding (ActualFieldDegree.target (409 / 500 : ℝ) N)).2.2.2
      have htr : ActualFieldDegree.target (409 / 500 : ℝ) N ≤ (N.size : ℝ) := by
        apply (ActualFieldDegree.cubic (by norm_num) hpos N.size).mpr
        have hss : (1 : ℝ) ≤ (N.size.size : ℝ) :=
          Nat.one_le_cast.mpr (Nat.size_pos.mpr (Nat.size_pos.mpr hpos))
        have hsz : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr hpos)
        have hsq : (1 : ℝ) ≤ (N.size : ℝ) ^ 2 := by nlinarith
        have hpow : (N.size : ℝ) ≤ (N.size : ℝ) ^ 3 := by nlinarith
        have hc : ((409 / 500 : ℝ)) ^ 3 ≤ 1 := by norm_num
        nlinarith
      have hmax : max (3 : ℝ) (ActualFieldDegree.target (409 / 500 : ℝ) N) ≤ (N.size : ℝ) + 3 :=
        max_le (by linarith [show (0 : ℝ) ≤ N.size from Nat.cast_nonneg _]) (by linarith)
      have hleR : (ActualFieldDegree.degree (409 / 500 : ℝ) N : ℝ) ≤ ((N.size + 5 : ℕ) : ℝ) := by
        unfold ActualFieldDegree.degree; push_cast; linarith
      have hle : ActualFieldDegree.degree (409 / 500 : ℝ) N ≤ N.size + 5 := Nat.cast_le.mp hleR
      have hcast : ((409 : ℕ) : ℝ) / ((500 : ℕ) : ℝ) = (409 / 500 : ℝ) := by norm_num
      rw [hcast] at heq
      rw [heq]; exact hle
    have hB : B + 1 / 100 ≤ 2 := by
      have h1 : B ≤ 1 := Rat.cast_le.mp (by simpa using hb1)
      linarith
    have hq : (B + 1 / 100) * ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) /
        (409 / 500) ≤ (3 : ℚ) * ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) := by
      have hnn : (0 : ℚ) ≤ (BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) :=
        Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hB hnn
      linarith
    have hceil : ⌈(B + 1 / 100) * ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) /
        (409 / 500)⌉₊ ≤ 3 * (BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size) + 1 := by
      apply Nat.ceil_le.mpr
      push_cast at hq ⊢
      linarith
    have hmul2 : BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size ≤
        (N.size + 5) * N.size.size := Nat.mul_le_mul_right _ hdeg
    omega
  have hL1Pow : Rate (X := X) 0 (fun N _ => (2 ^ MainRoutedSchedule.levelBits N 1).size) := by
    refine (hL1.add (Rate.c 1)).mono (Eventually.of_forall fun N _ => by rw [Nat.size_pow])
  unfold mainLocalDepthPoly
  exact ((((((Rate.c 2).left hBox).add ((Rate.c 2).left hSearch)).add
    (((Rate.c 16).left (hSzN3.pow 2)).left Rate.bits)).add
    (((Rate.c 2).left hSzN3).left
      (((((hSzN3.add hL1Pow).add (Rate.c 1)).pow 2).left Rate.bits).left
        ((Rate.c 3).left ((Rate.bits.pow 4).left hSzN3))))).add (Rate.c 10))

/-- Eventual `Rate (B : ℝ)` bound on `rootDepthCap B N`. -/
theorem rootDepthCap_rate {X : ℕ → Type} {B : ℚ}
    (lo : (9508 / 10000 : ℝ) ≤ B) (hi : B ≤ 24 / 25) :
    Rate (X := X) (B : ℝ) (fun N _ => rootDepthCap B N) := by
  have hb0 : (0 : ℝ) ≤ B := by linarith
  have hb1 : (B : ℝ) ≤ 1 := by
    have h : (B : ℝ) ≤ ((24 / 25 : ℚ) : ℝ) := Rat.cast_le.mpr hi
    norm_num at h; linarith
  have hposSub : (0 : ℝ) < ((B - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hposB : (0 : ℝ) < (B : ℝ) := by linarith
  have hExp : Rate (X := X) 0 (fun N _ => MainQuotaRecurrenceCm.expansion N ^ (N.size.size + 1)) :=
    MainQuotaRecurrenceCm.expansion_rate
  have hPoly : Rate (X := X) 0 (fun N _ => mainLocalDepthPoly B N) :=
    mainLocalDepthPoly_rate hb0 hb1
  have hCut : Rate (X := X) (B : ℝ) (fun N _ =>
      MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N) :=
    MainTenQuotaNumeralsCm.cutoff_rate hposSub lo MainRetimedPlanRateCm.ordinary_subexp
  have hQuota : Rate (X := X) (B : ℝ) (fun N _ => RetimedMainFloorOrdinaryCm.quota B N) :=
    (RetimedMainFloorSharpRateCm.units_rate hposSub).widen (by push_cast; linarith)
  have hFloorRat : Rate (X := X) 0 (fun N _ =>
      LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N)) := by
    have h0 := RetimedMainFloorRateCm.rational_rate
    exact ⟨h0.sign, fun η hp => (h0.bound η hp).mono fun N hN _ => by
      simpa only [RetimedMainFloorOverrideCm.rational] using hN ()⟩
  have hFloorAlg : Rate (X := X) 0 (fun N _ =>
      LateInternalGatePrices.genus (LatePrivateCutoffs.units B N)) := by
    have h0 := RetimedMainFloorRateCm.algebraic_rate hposB
    exact ⟨h0.sign, fun η hp => (h0.bound η hp).mono fun N hN _ => hN ()⟩
  have hFloorTerm : Rate (X := X) (B : ℝ) (fun N _ =>
      RetimedMainFloorOrdinaryCm.quota B N *
        (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
         LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1)) :=
    hQuota.right ((hFloorRat.add hFloorAlg).add (Rate.c 1))
  have hInner := (hCut.add hFloorTerm).add ((Rate.c 1).widen hb0)
  exact hExp.left (hPoly.left hInner)

/-- Eventually over `N`, for every `a` with `MainHybridParityCm.Geometry a` and every `0 < p`,
the Main hybrid fair reader `(MainHybridFairReaderCm.root (MainRetimedMarkedReserveCm.plan N B) a p).depth`
is bounded uniformly by `rootDepthCap B N`. -/
theorem root_depth_le_cap {B : ℚ} (lo : (9508 / 10000 : ℝ) ≤ B) (hi : B ≤ 24 / 25) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} (a : Setting k N) (p : ℕ),
      MainHybridParityCm.Geometry a → 0 < p →
      (MainHybridFairReaderCm.root (MainRetimedMarkedReserveCm.plan N B) a p).depth ≤
        rootDepthCap B N := by
  have b0 : 0 ≤ B := Rat.cast_nonneg.mp (by linarith : (0 : ℝ) ≤ (B : ℝ))
  filter_upwards [MainMarkedPlanRateCm.bounds b0 hi, time_large, high_big, stock_geometry,
    levelBits_one_le_zero, eventually_gt_atTop (0 : ℕ)]
    with N hBounds hTimeLarge hFast hStock h10 hPos
  intro k a p hGeom hp
  let c := MainRetimedMarkedReserveCm.plan N B
  have htime100 : 100 ≤ FifthWindowCase.timeBits N := (by decide : 100 ≤ 10000).trans hTimeLarge
  have htail := tail_bounds b0 hi htime100 hFast hStock.2.1
  have hLevelLe0 : ∀ j : ℕ, MainRetimedMarkedReserveCm.level N B j ≤
      MainRoutedSchedule.levelBits N 0 := by
    intro j
    by_cases hj : j ≤ 6
    · rw [MainRetimedMarkedReserveCm.level, ite_eq_left hj]
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact ((hStock.2.2 j hj).2 (by omega)).trans h10
    · exact ((htail j (by omega)).2).trans (hStock.2.2 0 (by decide)).1
  have hPaid : MainQuotaRecurrenceCm.Paid c
      (MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N) := by
    have fits (i : Fin 10) : MainRoutedSchedule.levelBits N (routes i + 1) ≤
        MainRoutedSchedule.levelBits N 1 :=
      (hStock.2.2 (routes i + 1) (by fin_cases i <;> decide)).2 (by omega)
    exact MainTenQuotaNumeralsCm.paid _ MainRetimedPlanRateCm.ordinaryReport fits (fun j _ => hBounds j)
  let baseUnit := mainLocalDepthPoly B N *
    (MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N +
      RetimedMainFloorOrdinaryCm.quota B N *
        (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
         LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1) + 1)
  have hRankBound : ∀ e, e ≤ MainRoutedSchedule.levelBits N 0 →
      2 * (Wave3GPrivateTenMainInputs.width N B e).size ≤ mainLocalDepthPoly B N := by
    intro e he
    have hw : Wave3GPrivateTenMainInputs.width N B e ≤
        2 ^ FifthWindowCase.boxBits (MainRoutedSchedule.levelBits N 0)
          (MainRetimedCutRecurrenceCm.base N B) := by
      unfold Wave3GPrivateTenMainInputs.width
      apply Nat.pow_le_pow_right (by decide)
      unfold FifthWindowCase.boxBits
      have hfl : Wave3GPrivateTenMainInputs.base N B = MainRetimedCutRecurrenceCm.base N B := by
        unfold Wave3GPrivateTenMainInputs.base LatePrivateCutoffs.units MainRetimedCutRecurrenceCm.base
        rw [Nat.size_pow]; omega
      rw [hfl]
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5001 he) _) _)
    have hs := Nat.size_le_size hw
    unfold mainLocalDepthPoly
    omega
  have hRatBound : ∀ y, ratDepthBound N y ≤ mainLocalDepthPoly B N * LateInternalGatePrices.genus y := by
    intro y
    unfold ratDepthBound mainLocalDepthPoly
    have h1 : 16 * ((N ^ 3).size) ^ 2 * N.size ≤
        2 * (2 ^ FifthWindowCase.boxBits (MainRoutedSchedule.levelBits N 0)
          (MainRetimedCutRecurrenceCm.base N B)).size +
        2 * (RetimedMainFloorOverrideCm.search N B).size +
        16 * ((N ^ 3).size) ^ 2 * N.size +
        2 * (N ^ 3).size * (((N ^ 3).size + (2 ^ MainRoutedSchedule.levelBits N 1).size + 1) ^ 2 *
          N.size * (3 * (N.size ^ 4 * (N ^ 3).size))) + 10 := by omega
    exact Nat.mul_le_mul_right _ h1
  have hFastBound : ∀ eNext, eNext ≤ MainRoutedSchedule.levelBits N 1 →
      fastDepthBound N (LatePrivateCutoffs.units B N) (2 ^ eNext) ≤
        mainLocalDepthPoly B N *
          (LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
           MainTenQuotaNumeralsCm.scanner N) := by
    intro eNext heNext
    have h1 := hRatBound (LatePrivateCutoffs.units B N)
    have h2 : 2 * (N ^ 3).size * fastNodeBits (N ^ 3) N.size (2 ^ eNext) N.size ≤
        mainLocalDepthPoly B N * MainTenQuotaNumeralsCm.scanner N := by
      unfold fastNodeBits MainTenQuotaNumeralsCm.scanner
      have hpow : (2 : ℕ) ^ eNext ≤ 2 ^ MainRoutedSchedule.levelBits N 1 :=
        Nat.pow_le_pow_right (by decide) heNext
      have hsz : ((2 : ℕ) ^ eNext).size ≤ (2 ^ MainRoutedSchedule.levelBits N 1).size :=
        Nat.size_le_size hpow
      have hell : LateInternalGatePrices.elliptic (2 ^ eNext) ≤
          LateInternalGatePrices.elliptic (2 ^ MainRoutedSchedule.levelBits N 1) := by
        unfold LateInternalGatePrices.elliptic SmallPart.ceilDiv
        apply Nat.pow_le_pow_right (by decide)
        have hcb : GuardedCantorRecognition.cutoffBits (2 ^ eNext) ≤
            GuardedCantorRecognition.cutoffBits (2 ^ MainRoutedSchedule.levelBits N 1) := by
          rw [GuardedCantorRecognition.cutoffBitsExact, GuardedCantorRecognition.cutoffBitsExact]
          apply Nat.ceil_mono
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul hsz (Nat.size_le_size hsz))
        exact Nat.add_le_add
          (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcb) _) _))
          (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcb) _) _))
      have hcoeff : 2 * (N ^ 3).size * (((N ^ 3).size + (2 ^ eNext).size + 1) ^ 2 * N.size *
            (3 * (N.size ^ 4 * (N ^ 3).size))) ≤ mainLocalDepthPoly B N := by
        have hsq : ((N ^ 3).size + (2 ^ eNext).size + 1) ^ 2 ≤
            ((N ^ 3).size + (2 ^ MainRoutedSchedule.levelBits N 1).size + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hmul := Nat.mul_le_mul_left (2 * (N ^ 3).size)
          (Nat.mul_le_mul_right (3 * (N.size ^ 4 * (N ^ 3).size))
            (Nat.mul_le_mul_right N.size hsq))
        unfold mainLocalDepthPoly
        omega
      have hrearr : ∀ a b c d : ℕ, a * (b * c * d) = a * (b * d) * c :=
        fun a b c d => by rw [Nat.mul_right_comm b c d, ← Nat.mul_assoc]
      rw [hrearr]
      exact Nat.mul_le_mul hcoeff hell
    unfold fastDepthBound
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2
  have hStep : ∀ (raw alg cand dChild power aScale : ℕ),
      1 ≤ power →
      raw * LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N) +
        alg * aScale ≤ MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N →
      cand ≤ 1024 * (N.size + 1) →
      dChild ≤ power * baseUnit →
      raw * (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
          LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) +
        alg * (mainLocalDepthPoly B N * aScale) +
        cand * ((N.size + 1) * dChild) ≤
        MainQuotaRecurrenceCm.expansion N * (power * baseUnit) := by
    intro raw alg cand dChild power aScale hpow hfee hcand hdChild
    have hRatPos : 1 ≤ LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N) :=
      Nat.pow_pos (by decide)
    have hPart1 : raw * (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
          LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) +
        alg * (mainLocalDepthPoly B N * aScale) ≤ 2 * baseUnit := by
      have hr : raw * (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
            LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) ≤
          2 * mainLocalDepthPoly B N *
            (raw * LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) := by
        have h1 : mainLocalDepthPoly B N ≤ mainLocalDepthPoly B N *
            LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N) :=
          Nat.le_mul_of_pos_right _ hRatPos
        calc raw * (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
              LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N))
            ≤ raw * (2 * (mainLocalDepthPoly B N *
              LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N))) :=
              Nat.mul_le_mul_left raw (by omega)
          _ = 2 * mainLocalDepthPoly B N *
              (raw * LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) := by ring
      have ha : alg * (mainLocalDepthPoly B N * aScale) ≤
          2 * mainLocalDepthPoly B N * (alg * aScale) := by
        calc alg * (mainLocalDepthPoly B N * aScale)
            = mainLocalDepthPoly B N * (alg * aScale) := by ring
          _ ≤ 2 * mainLocalDepthPoly B N * (alg * aScale) := by
              rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
      have hsum := Nat.add_le_add hr ha
      rw [← Nat.mul_add] at hsum
      have hle := hsum.trans (Nat.mul_le_mul_left _ hfee)
      dsimp only [baseUnit]
      calc _ ≤ 2 * mainLocalDepthPoly B N *
            MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N := hle
        _ ≤ 2 * (mainLocalDepthPoly B N *
            (MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N +
              RetimedMainFloorOrdinaryCm.quota B N *
                (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
                 LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1) + 1)) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have hU : baseUnit ≤ power * baseUnit := Nat.le_mul_of_pos_left _ hpow
    have hPart2 : cand * ((N.size + 1) * dChild) ≤ 1024 * (N.size + 1) ^ 2 * (power * baseUnit) := by
      calc cand * ((N.size + 1) * dChild)
          = (cand * (N.size + 1)) * dChild := by ring
        _ ≤ (1024 * (N.size + 1) * (N.size + 1)) * (power * baseUnit) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hcand) hdChild
        _ = 1024 * (N.size + 1) ^ 2 * (power * baseUnit) := by ring
    unfold MainQuotaRecurrenceCm.expansion
    have hsq1 : 1 ≤ (N.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hExpPos : 0 < MainQuotaRecurrenceCm.expansion N := by
    unfold MainQuotaRecurrenceCm.expansion; positivity
  have hInner : ∀ h j q (s : ZMod q), h + j ≤ N.size.size + 5 → 0 < q →
      (MainHybridFairReaderCm.inner c a h j q s).depth ≤
        MainQuotaRecurrenceCm.expansion N ^ h * baseUnit := by
    intro h
    induction h with
    | zero => intro j q s _ _; simp [MainHybridFairReaderCm.inner, Reader.depth]
    | succ h ih =>
      intro j q s hhj hq
      rw [MainHybridFairReaderCm.inner]
      by_cases hrange : q ≤ 2 ^ (c.level (j + 1)).bits
      · rw [ite_eq_left hrange]
        by_cases hcarry : q ≤ 2 ^ (c.level (j + 1)).frame.cut
        · rw [ite_eq_left hcarry]
          refine (ih (j + 1) q s (by omega) hq).trans ?_
          rw [pow_succ', Nat.mul_assoc]
          exact Nat.le_mul_of_pos_left _ hExpPos
        · rw [ite_eq_right hcarry]
          by_cases hfloor : (c.cut (j + 1)).next = c.schedule.terminal
          · rw [ite_eq_left hfloor]
            refine (completed_depth_le c a s h (j + 1)).trans ?_
            have hflEq : (RetimedMainFloorOrdinaryCm.request c a s h (j + 1)).params.Y =
                LatePrivateCutoffs.units B N := c.floor_eq
            have hrEq : (RetimedMainFloorOrdinaryCm.request c a s h (j + 1)).params.y =
                RetimedMainFloorOverrideCm.rational N := rfl
            have hvEq : (RetimedMainFloorOrdinaryCm.request c a s h (j + 1)).s.V =
                RetimedMainFloorOverrideCm.search N B := rfl
            rw [hflEq, hrEq, hvEq]
            have h1 : 2 * (RetimedMainFloorOverrideCm.search N B).size ≤ mainLocalDepthPoly B N := by
              unfold mainLocalDepthPoly; omega
            have h2 := hRatBound (RetimedMainFloorOverrideCm.rational N)
            have h3 := hRatBound (LatePrivateCutoffs.units B N)
            have hsum : 2 * (RetimedMainFloorOverrideCm.search N B).size +
                ratDepthBound N (RetimedMainFloorOverrideCm.rational N) +
                ratDepthBound N (LatePrivateCutoffs.units B N) ≤
                mainLocalDepthPoly B N *
                  (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
                   LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
              omega
            have hbase : RetimedMainFloorOrdinaryCm.quota B N *
                (2 * (RetimedMainFloorOverrideCm.search N B).size +
                 ratDepthBound N (RetimedMainFloorOverrideCm.rational N) +
                 ratDepthBound N (LatePrivateCutoffs.units B N)) ≤ baseUnit := by
              calc _ ≤ RetimedMainFloorOrdinaryCm.quota B N *
                    (mainLocalDepthPoly B N *
                      (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
                       LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1)) :=
                    Nat.mul_le_mul_left _ hsum
                _ = mainLocalDepthPoly B N *
                    (RetimedMainFloorOrdinaryCm.quota B N *
                      (LateInternalGatePrices.genus (RetimedMainFloorOverrideCm.rational N) +
                       LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) + 1)) := by ring
                _ ≤ baseUnit := by
                    dsimp only [baseUnit]
                    exact Nat.mul_le_mul_left _ (by omega)
            exact hbase.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hExpPos))
          · rw [ite_eq_right hfloor]
            let r := MainHybridReaderCm.withChild (c.later a q s h (j + 1))
              (MainHybridReaderCm.branch c a true h (j + 1))
            have hBox : 16 ≤ r.s.M * r.s.V :=
              hGeom.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
            have hRk : (MainHybridFairReaderCm.rank r).depth ≤ mainLocalDepthPoly B N :=
              (rank_depth_of_geom r hq hGeom.Q hGeom.r hBox ⟨s, rfl⟩).trans
                (hRankBound _ (hLevelLe0 (j + 1)))
            have hCh : ∀ p' (u : ZMod p'),
                (if p' ≤ 2 ^ c.schedule.terminal then Reader.done (.failed : Outcome N Word)
                 else if p' ≤ 2 ^ c.schedule.maxLabel then MainHybridFairReaderCm.inner c a h (j + 1) p' u
                 else Reader.done .failed).depth ≤
                MainQuotaRecurrenceCm.expansion N ^ h * baseUnit := by
              intro p' u
              by_cases hlo : p' ≤ 2 ^ c.schedule.terminal
              · simp [hlo, Reader.depth]
              · rw [ite_eq_right hlo]
                by_cases hhi : p' ≤ 2 ^ c.schedule.maxLabel
                · rw [ite_eq_left hhi]
                  have hp' : 0 < p' := lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hlo)
                  exact ih (j + 1) p' u (by omega) hp'
                · simp [hhi, Reader.depth]
            have hFr := frame_depth_le r a.rh a.grh _ true
              (c.cut (j + 1)).limits.raw (c.cut (j + 1)).limits.alg (c.cut (j + 1)).limits.cand
              (mainLocalDepthPoly B N) (MainQuotaRecurrenceCm.expansion N ^ h * baseUnit) hRk hCh
            have hNext := hPaid.inner (j + 1) (by omega)
            have hBnd : if (c.cut (j + 1)).fast = true then
                (c.cut (j + 1)).next ≤ MainRoutedSchedule.levelBits N 1
              else LateInternalGatePrices.genus (2 ^ (c.cut (j + 1)).next) ≤
                MainRetimedPlanRateCm.ordinaryReport N := hBounds (j + 1)
            have hAlgLe : (if r.params.fast then fastDepthBound N r.params.base r.params.Y
                else ratDepthBound N r.params.Y) ≤
                mainLocalDepthPoly B N *
                  (if (c.cut (j + 1)).fast then
                    LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
                      MainTenQuotaNumeralsCm.scanner N
                  else MainRetimedPlanRateCm.ordinaryReport N) := by
              change (if (c.cut (j + 1)).fast then
                  fastDepthBound N (2 ^ c.schedule.terminal) (2 ^ (c.cut (j + 1)).next)
                else ratDepthBound N (2 ^ (c.cut (j + 1)).next)) ≤ _
              by_cases hf : (c.cut (j + 1)).fast = true
              · simp only [hf, ↓reduceIte] at hBnd ⊢
                rw [c.floor_eq]
                exact hFastBound _ hBnd
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBnd ⊢
                exact (hRatBound _).trans (Nat.mul_le_mul_left _ hBnd)
            have hFeeLe : (c.cut (j + 1)).limits.raw *
                LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N) +
                (c.cut (j + 1)).limits.alg *
                  (if (c.cut (j + 1)).fast then
                    LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
                      MainTenQuotaNumeralsCm.scanner N
                  else MainRetimedPlanRateCm.ordinaryReport N) ≤
                MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N := by
              by_cases hf : (c.cut (j + 1)).fast = true
              · simp only [hf, ↓reduceIte]
                have hfl : (c.cut (j + 1)).limits = MainTenQuotaNumeralsCm.fast N := by
                  unfold c MainRetimedMarkedReserveCm.plan MainTenQuotaNumeralsCm.numbered
                  dsimp only
                  have hf' : BitPrivateNumberSchedule.high N (MainRetimedMarkedReserveCm.level N B (j + 1)) = true := hf
                  rw [ite_eq_left hf']
                rw [hfl]
                exact le_trans (by unfold MainTenQuotaNumeralsCm.fastFee MainQuotaRecurrenceCm.localFee; exact le_rfl)
                  (Nat.le_add_right _ _)
              · simp only [hf, Bool.false_eq_true, ↓reduceIte]
                have hfl : (c.cut (j + 1)).limits = MainTenQuotaNumeralsCm.ordinary N B := by
                  unfold c MainRetimedMarkedReserveCm.plan MainTenQuotaNumeralsCm.numbered
                  dsimp only
                  have hf' : ¬ BitPrivateNumberSchedule.high N (MainRetimedMarkedReserveCm.level N B (j + 1)) = true := hf
                  rw [ite_eq_right hf']
                rw [hfl]
                exact le_trans (by unfold MainTenQuotaNumeralsCm.ordinaryFee MainQuotaRecurrenceCm.localFee; exact le_rfl)
                  (Nat.le_add_left _ _)
            have hFr2 : (MainHybridFairReaderCm.frame r a.rh a.grh _ true
                (c.cut (j + 1)).limits.raw (c.cut (j + 1)).limits.alg (c.cut (j + 1)).limits.cand).depth ≤
                (c.cut (j + 1)).limits.raw *
                  (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
                    LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) +
                (c.cut (j + 1)).limits.alg * (mainLocalDepthPoly B N *
                  (if (c.cut (j + 1)).fast then
                    LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
                      MainTenQuotaNumeralsCm.scanner N
                  else MainRetimedPlanRateCm.ordinaryReport N)) +
                (c.cut (j + 1)).limits.cand *
                  ((N.size + 1) * (MainQuotaRecurrenceCm.expansion N ^ h * baseUnit)) :=
              hFr.trans (Nat.add_le_add_right
                (Nat.add_le_add
                  (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hRatBound _) _))
                  (Nat.mul_le_mul_left _ hAlgLe)) _)
            rw [pow_succ', Nat.mul_assoc]
            exact hFr2.trans (hStep _ _ _ _ _ _ (Nat.pow_pos hExpPos) hFeeLe hNext.2 le_rfl)
      · rw [ite_eq_right hrange]; simp [Reader.depth]
  unfold MainHybridFairReaderCm.root
  let i := c.tag p
  let r := MainHybridReaderCm.withChild (c.first a p)
    (MainHybridReaderCm.branch c a false N.size.size (routes i))
  have hBox : 16 ≤ r.s.M * r.s.V :=
    hGeom.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hRouted := RetimedMainWidthCm.route_bound i
  have hRk : (MainHybridFairReaderCm.rank r).depth ≤ mainLocalDepthPoly B N :=
    (rank_depth_of_geom r hp hGeom.Q hGeom.r hBox
      ⟨BitPrivateTopInput.slope p a.s.Q a.s.r, rfl⟩).trans
      (hRankBound _ (by
        have := hLevelLe0 (routes i)
        simpa only [MainRetimedMarkedReserveCm.level, ite_eq_left (show routes i ≤ 6 by omega)] using this))
  have hCh : ∀ q (u : ZMod q),
      (MainHybridFairReaderCm.child c a false N.size.size (routes i) q u).depth ≤
        MainQuotaRecurrenceCm.expansion N ^ N.size.size * baseUnit := by
    intro q u
    unfold MainHybridFairReaderCm.child
    by_cases hlo : q ≤ 2 ^ c.schedule.terminal
    · simp [hlo, Reader.depth]
    · rw [ite_eq_right hlo]
      by_cases hhi : q ≤ 2 ^ c.schedule.maxLabel
      · rw [ite_eq_left hhi]
        have hqp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hlo)
        exact hInner N.size.size (routes i) q u (by omega) hqp
      · simp [hhi, Reader.depth]
  have hFr := frame_depth_le r a.rh a.grh _ false (c.root i).raw (c.root i).alg (c.root i).cand
    (mainLocalDepthPoly B N) (MainQuotaRecurrenceCm.expansion N ^ N.size.size * baseUnit) hRk hCh
  have hRootPaid := hPaid.root i
  have hRouteLe5 : ∀ j : Fin 10, routes j + 1 ≤ 6 := fun j => by fin_cases j <;> decide
  have hFit : MainRoutedSchedule.levelBits N (routes i + 1) ≤ MainRoutedSchedule.levelBits N 1 :=
    (hStock.2.2 (routes i + 1) (hRouteLe5 i)).2 (by omega)
  have hAlgLe : fastDepthBound N (2 ^ Wave3GPrivateTenMainInputs.base N B)
      (2 ^ MainRoutedSchedule.levelBits N (routes i + 1)) ≤
      mainLocalDepthPoly B N *
        (LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
         MainTenQuotaNumeralsCm.scanner N) := by
    rw [show (2 : ℕ) ^ Wave3GPrivateTenMainInputs.base N B = LatePrivateCutoffs.units B N from c.floor_eq]
    exact hFastBound _ hFit
  have hFeeLe : (c.root i).raw *
      LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N) +
      (c.root i).alg *
        (LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
         MainTenQuotaNumeralsCm.scanner N) ≤
      MainTenQuotaNumeralsCm.cutoffFee B MainRetimedPlanRateCm.ordinaryReport N := by
    have hfl : c.root i = MainTenQuotaNumeralsCm.fast N := rfl
    rw [hfl]
    exact le_trans (by unfold MainTenQuotaNumeralsCm.fastFee MainQuotaRecurrenceCm.localFee; exact le_rfl)
      (Nat.le_add_right _ _)
  have hFr2 : (MainHybridFairReaderCm.frame r a.rh a.grh
      (MainHybridFairReaderCm.child c a false N.size.size (routes i)) false
      (c.root i).raw (c.root i).alg (c.root i).cand).depth ≤
      (c.root i).raw * (mainLocalDepthPoly B N + mainLocalDepthPoly B N *
        LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) +
      (c.root i).alg * (mainLocalDepthPoly B N *
        (LateInternalGatePrices.genus (LatePrivateCutoffs.units B N) +
         MainTenQuotaNumeralsCm.scanner N)) +
      (c.root i).cand * ((N.size + 1) * (MainQuotaRecurrenceCm.expansion N ^ N.size.size * baseUnit)) := by
    refine hFr.trans (Nat.add_le_add_right ?_ _)
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hRatBound _) _))
      (Nat.mul_le_mul_left _ (by
        change fastDepthBound N (2 ^ Wave3GPrivateTenMainInputs.base N B)
          (2 ^ MainRoutedSchedule.levelBits N (routes i + 1)) ≤ _
        exact hAlgLe))
  unfold rootDepthCap
  rw [pow_succ', Nat.mul_assoc]
  exact hFr2.trans (hStep _ _ _ _ _ _ (Nat.pow_pos hExpPos) hFeeLe hRootPaid.2 le_rfl)

private theorem parse_depth_le {N : ℕ} (src : ℕ → Reader (Outcome N Word)) (D : ℕ)
    (hD : ∀ p, p.Prime → (src p).depth ≤ D) :
    ∀ (fs : SmallPart.Factors), (∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2) →
      (MainStreamedDebitCm.parse src fs).depth ≤ fs.length * D
  | [], _ => by simp [MainStreamedDebitCm.parse, Reader.depth]
  | pe :: fs, hleg => by
    rw [MainStreamedDebitCm.parse]
    refine (depth_bind (src pe.1) _ (fs.length * D) (fun o => ?_)).trans ?_
    · cases o with
      | failed => simp [Reader.depth]
      | factor _ _ => simp [Reader.depth]
      | row w =>
        exact (depth_map _ _).trans
          (parse_depth_le src D hD fs (fun q hq => hleg q (List.mem_cons_of_mem _ hq)))
    · have hp := hD pe.1 (hleg pe List.mem_cons_self).1
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Depth bound for `MainJoinedSignedDriverCm.readRows` in terms of per-root depth `D`. -/
theorem readRows_depth_le {N k : ℕ} (c : Plan N) (a : Setting k N) (lo hi : ℕ) (D : ℕ)
    (hD : ∀ p, p.Prime → (MainHybridFairReaderCm.root c a p).depth ≤ D) :
    ∀ (start : ℕ) (rows : List (Row N)),
      (∀ row ∈ rows, row.original.endpoint.a ≤ N) →
      (MainJoinedSignedDriverCm.readRows c a lo hi start rows).depth ≤
        rows.length * (N.size * D)
  | _, [], _ => by simp [MainJoinedSignedDriverCm.readRows, Reader.depth]
  | start, row :: rows, hfit => by
    rw [MainJoinedSignedDriverCm.readRows]
    have hrowFit : row.original.endpoint.a ≤ N := hfit row List.mem_cons_self
    have hlen : row.factors.length ≤ N.size := by
      have hprod := PrivateFactorSearchLoop.lengthPrice row.factors row.legal
      rw [row.norm] at hprod
      have hlt : 2 ^ row.factors.length < 2 ^ N.size :=
        (hprod.trans hrowFit).trans_lt (Nat.lt_size_self N)
      exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt).le
    have hp : (MainStreamedDebitCm.parse (MainHybridFairReaderCm.root c a) row.factors).depth ≤
        N.size * D :=
      (parse_depth_le _ D hD row.factors row.legal).trans (Nat.mul_le_mul_right D hlen)
    have hrest := readRows_depth_le c a lo hi D hD (start + 1) rows
      (fun r hr => hfit r (List.mem_cons_of_mem _ hr))
    refine (depth_bind _ _ (rows.length * (N.size * D)) (fun o => ?_)).trans ?_
    · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact hrest
    · rw [List.length_cons, Nat.succ_mul]
      omega

/-- Eventually under `IdealFloorData` room hypotheses, any `readRows` on at most
`ceiling N (B privateRates) (ζ privateRates)` rows fits inside
`publicBudget k N - setupCoinsCap (auxCount column N) N` (hence inside
`s.toAdmitted.fresh - setupCoinsCap (auxCount column N) N`). -/
theorem readRows_depth_fits_publicBudget_eventual
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      setupCoinsCap (auxCount column N) N +
        CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
          (N.size * rootDepthCap (B column) N) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k N := by
  obtain ⟨hlow, _, hhigh, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hSetupRate : Rate (X := fun _ => Unit) (5 / 8 : ℝ)
      (fun N _ => setupCoinsCap (auxCount column N) N) := by
    have hauxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
      (Rat.cast_le (K := ℝ)).mp (by norm_num; exact haux)
    have hauxR : Rate (X := fun _ => Unit) (5 / 8 : ℝ) (fun N _ => auxCount column N) := by
      have h13 : Rate (X := fun _ => Unit) (((13 / 100 : ℚ) : ℝ))
          (fun N _ => LatePrivateCutoffs.units (13 / 100) N) :=
        RetimedMainFloorSharpRateCm.units_rate (by norm_num)
      refine (h13.widen (by norm_num)).mono (Eventually.of_forall fun N _ => ?_)
      unfold auxCount LatePrivateCutoffs.units
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hauxQ (Nat.cast_nonneg _)) (by norm_num)
    have hprobeR : Rate (X := fun _ => Unit) (5 / 8 : ℝ) (fun N _ => probeFuel N) :=
      FixedCompactProbeBudgetCm.fuel_rate
    have hpoly37 : Rate (X := fun _ => Unit) (5 / 8 : ℝ) (fun N _ => 20 * N.size ^ 37) :=
      ((Rate.c 20).left (Rate.bits.pow 37)).widen (by norm_num)
    have hgrp : Rate (X := fun _ => Unit) (5 / 8 : ℝ)
        (fun N _ => 160 * N.size ^ 38 * (auxCount column N + 1)) :=
      ((Rate.c 160).left (Rate.bits.pow 38)).left (hauxR.add ((Rate.c 1).widen (by norm_num)))
    unfold setupCoinsCap
    exact ((((hpoly37.add hprobeR).add hgrp).add hprobeR).add hpoly37).add hprobeR
  have hSetupLt : (5 / 8 : ℝ) < CofinalScheduledWinsCm.coefficient k := by
    have h1 : (9508 / 10000 : ℝ) < (B privateRates : ℝ) := lt_of_le_of_lt hlow marginBase
    have hBpriv : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
    linarith
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCeilR : Rate (X := fun _ => Unit) (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ))
      (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
    RetimedMainFloorSharpRateCm.units_rate hCeilPos
  have hRootR : Rate (X := fun _ => Unit) (B column : ℝ) (fun N _ => rootDepthCap (B column) N) :=
    rootDepthCap_rate hlow hhigh
  have hMainDepthR : Rate (X := fun _ => Unit)
      ((((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)) + (B column : ℝ))
      (fun N _ =>
        CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
          (N.size * rootDepthCap (B column) N)) :=
    hCeilR.mul (Rate.bits.left hRootR)
  have hMainLt : (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)) + (B column : ℝ) <
      CofinalScheduledWinsCm.coefficient k := by
    push_cast
    have hZ : (ζ privateRates : ℝ) = (z : ℝ) := by
      change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
    have hBpriv : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
    have hBcol : (B column : ℝ) = (value column.base : ℝ) := rfl
    linarith
  filter_upwards [
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k _ hSetupRate hSetupLt,
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k _ hMainDepthR hMainLt]
    with N hS hM
  have h1 := hS ()
  have h2 := hM ()
  omega

end MainReaderDepth

/-! ### Section 2. Reconstructing `List (Row N)` from Completed Screen Histories -/

section ScreenRowReconstruction

/-- Witness that a `CofinalPrivateHistoryPlanCm.History` was produced by valid ten-screen
accepted private rows, giving an exact `List (CappedPrivateDescendantSlotCm.Row N)` whose
augmented projection equals `hA.rows`, with each row satisfying `a ≤ N`,
`PrivateChronological.guard N a = none`, and `Row.fromScreen`. -/
@[expose] def ScreenRowWitness (rh : RiemannHypothesis) (cg : CharacterAbel.GRH) (N : ℕ)
    (rows : List (Row N)) (hA : CofinalPrivateHistoryPlanCm.History) : Prop :=
  rows.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows ∧
  ∀ row ∈ rows,
    row.original.endpoint.a ≤ N ∧
    PrivateChronological.guard N row.original.endpoint.a = none ∧
    ∃ (positive : 0 < row.original.endpoint.a)
      (out : MainPrivateScreenReports.State row.original.endpoint.a)
      (coins tail : List Bool)
      (read : ConfigurablePrivateScreensCm.scan rh cg N
        (List.ofFn (TenScreenNumericCm.window N))
        (MainPrivateScreenReports.initial row.original.endpoint.a positive) coins =
          some (some out, tail)),
      row = Row.fromScreen rh cg row.original read

private theorem endpoint_accepted_guard_and_bound {N : ℕ} (h4 : 4 ≤ N)
    (I J : KalaiClassLaw.Reduced N) {r : PrivateChronological.Row N}
    (hit : BitTape.Private.Endpoint.result I J = .accepted r) :
    r.endpoint.a ≤ N ∧ PrivateChronological.guard N r.endpoint.a = none := by
  have hpos : 0 < N := by omega
  obtain ⟨K, hK⟩ := BitTape.Private.Endpoint.endpoint I J hpos hit
  have hbound : r.endpoint.a ≤ N := by
    rw [hK]
    change K.a ≤ N
    have hKcap : K.a ≤ KalaiClassLaw.cap N :=
      Nat.le_sqrt.mpr (by simpa only [pow_two] using K.leading_square_bound)
    unfold KalaiClassLaw.cap at hKcap
    have h4N : 4 * N ≤ N * N := Nat.mul_le_mul_right N h4
    exact hKcap.trans ((Nat.sqrt_le_sqrt h4N).trans (Nat.sqrt_eq N).le)
  have hguard : PrivateChronological.guard N r.endpoint.a = none := by
    unfold BitTape.Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at hit
    dsimp only at hit
    cases ha : PrivateChronological.guard N (PrivateCanonicalProduct.PairCode.ofAccepted J).a with
    | some d => simp [ha] at hit
    | none =>
      cases hb : PrivateChronological.guard N
          (PrivateCanonicalProduct.PairCode.reduce (KalaiClassLaw.disc N)
            (PrivateCanonicalProduct.PairCode.ofAccepted I)
            (PrivateCanonicalProduct.PairCode.ofAccepted J)).1.a with
      | some d => simp [ha, hb] at hit
      | none =>
        simp only [ha, hb, PrivateChronological.Slot.accepted.injEq] at hit
        rw [← hit]
        exact hb
  exact ⟨hbound, hguard⟩

private theorem screens_witness_aux (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (h4 : 4 ≤ N) (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced N)
      (hist : CofinalPrivateHistoryPlanCm.History)
      (rows0 : List (Row N)),
      ScreenRowWitness rh cg N rows0 hist →
      ∀ (bits after : List Bool) (hA : CofinalPrivateHistoryPlanCm.History),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed draws hist).read bits =
        some (.complete hA, after) →
      ∃ rows : List (Row N), ScreenRowWitness rh cg N rows hA
  | 0, _, hist, rows0, hw0, bits, after, hA, hread => by
    simp only [CofinalIdealPrivatePrefixCm.screens, Reader.read, Option.some.injEq,
      Prod.mk.injEq, CofinalIdealPrivatePrefixCm.Result.complete.injEq] at hread
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨rows0, hw0⟩
  | n + 1, draws, hist, rows0, hw0, bits, after, hA, hread => by
    unfold CofinalIdealPrivatePrefixCm.screens at hread
    cases hend : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d =>
      rw [hend] at hread
      simp [Reader.read] at hread
    | accepted r0 =>
      rw [hend] at hread
      dsimp only at hread
      by_cases hpos : 0 < r0.endpoint.a
      · rw [dite_eq_left hpos, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
        obtain ⟨reply, mid, hscr, hnext⟩ := hread
        obtain ⟨hfit0, hguard0⟩ := endpoint_accepted_guard_and_bound h4 seed (draws 0) hend
        cases reply with
        | none =>
          have hw1 : ScreenRowWitness rh cg N rows0 (hist.record r0 none) := by
            refine ⟨?_, hw0.2⟩
            simpa [CofinalPrivateHistoryPlanCm.History.record] using hw0.1
          exact screens_witness_aux rh cg h4 seed (fun i => draws i.succ)
            (hist.record r0 none) rows0 hw1 mid after hA hnext
        | some st =>
          have hscan : ConfigurablePrivateScreensCm.scan rh cg N
              (List.ofFn (TenScreenNumericCm.window N))
              (MainPrivateScreenReports.initial r0.endpoint.a hpos) bits =
              some (some st, mid) := by
            simpa only [NumericPrivatePlanLawCm.screen,
              ConfigurablePrivateScreenReaderCm.scan_eq] using hscr
          let newRow : Row N := Row.fromScreen rh cg r0 hscan
          have haug : FullPrivateParityCm.augmented newRow.retained =
              ScheduledFullPrivateSlotCm.row r0 st := rfl
          have hw1 : ScreenRowWitness rh cg N (rows0 ++ [newRow]) (hist.record r0 (some st)) := by
            refine ⟨?_, ?_⟩
            · simp only [List.map_append, List.map_cons, List.map_nil, hw0.1, haug,
                CofinalPrivateHistoryPlanCm.History.record, Option.map_some, Option.toList_some]
            · intro r hr
              rcases List.mem_append.mp hr with hr0 | hnew
              · exact hw0.2 r hr0
              · simp only [List.mem_singleton] at hnew
                subst hnew
                exact ⟨hfit0, hguard0, hpos, st, bits, mid, hscan, rfl⟩
          exact screens_witness_aux rh cg h4 seed (fun i => draws i.succ)
            (hist.record r0 (some st)) (rows0 ++ [newRow]) hw1 mid after hA hnext
      · rw [dite_eq_right hpos] at hread
        simp [Reader.read] at hread

/-- Every completed `CofinalIdealPrivatePrefixCm.screens` history admits a `ScreenRowWitness`. -/
theorem screens_complete_has_witness (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N n : ℕ} (h4 : 4 ≤ N) (seed : KalaiClassLaw.Reduced N) (draws : Fin n → KalaiClassLaw.Reduced N)
    (bits after : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hread : (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
      CofinalPrivateHistoryPlanCm.empty).read bits = some (.complete hA, after)) :
    ∃ rows : List (Row N), ScreenRowWitness rh cg N rows hA :=
  screens_witness_aux rh cg h4 seed draws CofinalPrivateHistoryPlanCm.empty []
    ⟨rfl, fun _ h => by cases h⟩ bits after hA hread

end ScreenRowReconstruction

/-! ### Section 3. Concrete `concreteMainJobOf` & Eventual `EligiblePaidUnbounded` Proof -/

section ConcreteMainJob

/-- Concrete `rawJobOf` for `Wave3GConcreteGoldenStages23Cm.goldenCascadeBad`:
on a completed screen history `hA` whose length fits `ceiling` and admits a `ScreenRowWitness`,
together with a recovered Main field sample `rawAcc`, builds the exact Main `EligibleJob (u * v) k`
for `MainJoinedSignedDriverCm.readRows`; returns `none` outside the valid support. -/
@[expose] def concreteMainJobOf
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (k : ℕ)
    (odd : Odd (u * v)) (fieldFit : 4 ≤ MMain (u * v))
    {built : T} (good : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built)
    (lo hi : ℕ)
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : SetupOut) :
    Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k) :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  match a.1.1, a.1.2 with
  | .complete hA, some rawAcc =>
      if _hcard : hA.rows.length ≤
          CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) then
        if hw : ∃ rows : List (Row (u * v)), ScreenRowWitness rh cg (u * v) rows hA then
          match CofinalMainTotalSampleSettingCm.recover (k := k) rh cg good .nil .nil
              rawAcc.1.1 rawAcc.1.2 rawAcc.2 with
          | none => none
          | some aSet =>
              let excl := cleanExcl rh grh k odd fieldFit (B column) good
              some {
                plan := MainRetimedMarkedReserveCm.plan (u * v) (B column)
                setting := aSet
                lo := lo
                hi := hi
                start := 0
                rows := Classical.choose hw
                eligible := fun row =>
                  CofinalPrivateOversampleEligibleCm.representedRow
                    (excl ⟨rawAcc.1, rawAcc.2⟩) row.retained
              }
        else none
      else none
  | _, _ => none

private theorem setupOut_tuple_recover
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v k : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    {built : T} (good : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let rawAcc := CofinalMainPoolLawCm.raw setupOut.main.leafMain
    CofinalMainTotalSampleSettingCm.recover (k := k) rh cg good .nil .nil
        rawAcc.1.1 rawAcc.1.2 rawAcc.2 =
      some (CofinalMainTotalSampleSettingCm.total (k := k) rh cg good .nil .nil
        ⟨rawAcc.1, rawAcc.2⟩) := by
  intro cg rawAcc
  have hslot := setupOut.main.hMainSlot
  unfold RetimedMainNoiseSlotCm.reader at hslot
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hslot
  obtain ⟨xs, rem, _, hdone⟩ := hslot
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨hres, _⟩ := hdone
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hres
  cases hrun : PhysicalFieldSetup.run (N := u * v) setupOut.main.QMain setupOut.main.rMain
      (BitYSetup.Field.baseForm (u * v) (nMain (u * v)) setupOut.main.QMain setupOut.main.rMain) xs with
  | failed => simp [hrun] at hres
  | factor d prop => simp [hrun] at hres
  | row F =>
    simp only [hrun, MainInternalChildLoop.Outcome.row.injEq] at hres
    have hQ : rawAcc.1.1 = setupOut.main.QMain := by dsimp only [rawAcc]; rw [← hres]; rfl
    have hr : rawAcc.1.2 = setupOut.main.rMain := by dsimp only [rawAcc]; rw [← hres]; rfl
    have hxs : rawAcc.2 = xs := by dsimp only [rawAcc]; rw [← hres]; rfl
    unfold CofinalMainTotalSampleSettingCm.recover
    rw [hQ, hr, hxs, hrun]
    dsimp only [CofinalMainChildSampleAgreementCm.sample]
    congr 2
    rw [← hQ, ← hr]

private theorem vector_run_mem_vectors_support {σ j : ℕ} (sp : 0 < σ) (jp : 0 < j) :
    ∀ {d : ℕ} {w rem : List Bool} {xs : List (Option ℤ)},
      RoughDyadicCoefficientCursor.run σ j d w = some (xs, rem) →
      xs ∈ (OriginalFiniteCoefficientLaw.vectors σ j sp jp d).support
  | 0, w, rem, xs, h => by
    simp only [RoughDyadicCoefficientCursor.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [OriginalFiniteCoefficientLaw.vectors, OriginalFiniteCoefficientLaw.empty]
  | d + 1, w, rem, xs, h => by
    rw [RoughDyadicCoefficientCursor.run] at h
    cases hc : RoughDyadicCoefficientCursor.scalarCursor σ j (j ^ 24) w with
    | none => simp [hc] at h
    | some p1 =>
      obtain ⟨c, w1⟩ := p1
      rw [hc] at h
      dsimp only [Option.bind] at h
      cases hrest : RoughDyadicCoefficientCursor.run σ j d w1 with
      | none => simp [hrest] at h
      | some p2 =>
        obtain ⟨ys, w2⟩ := p2
        rw [hrest] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hys := vector_run_mem_vectors_support sp jp hrest
        have hcMem : c ∈ OriginalFiniteCoefficientLaw.choices σ j := by
          cases c with
          | none => simp [OriginalFiniteCoefficientLaw.choices]
          | some a =>
            have hbound : a.natAbs ≤ FiniteGaussianCost.radius σ j :=
              (BitYGaussian.scalar_out hc).2
            have hpt : a ∈ FiniteGaussianCost.points σ j := by
              unfold FiniteGaussianCost.points
              rw [Finset.mem_Icc]
              omega
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hpt)
        simp only [OriginalFiniteCoefficientLaw.vectors, OriginalFiniteCoefficientLaw.push,
          OriginalFieldLaw.joint, Finset.mem_image]
        exact ⟨⟨c, ys⟩, Finset.mem_sigma.mpr ⟨hcMem, hys⟩, rfl⟩

private theorem main_raw_mem_law_support
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (large : 64 ≤ (u * v).size)
    (hdn : nMain (u * v) + 2 = Wave3GPrivateTenMainInputs.degree (u * v))
    (env : 0 < FifthIncoming.envSize (MMain (u * v))) :
    let rawAcc := CofinalMainPoolLawCm.raw setupOut.main.leafMain
    (⟨rawAcc.1, rawAcc.2⟩ : PhysicalRootedLaw.Tape) ∈
      (Wave3GPrivateTenMainInputs.law (u * v) (B column) large env).support := by
  intro rawAcc
  have hslot := setupOut.main.hMainSlot
  unfold RetimedMainNoiseSlotCm.reader at hslot
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hslot
  obtain ⟨xs, rem, hvec, hdone⟩ := hslot
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨hres, _⟩ := hdone
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hres
  cases hrun : PhysicalFieldSetup.run (N := u * v) setupOut.main.QMain setupOut.main.rMain
      (BitYSetup.Field.baseForm (u * v) (nMain (u * v)) setupOut.main.QMain setupOut.main.rMain) xs with
  | failed => simp [hrun] at hres
  | factor _ _ => simp [hrun] at hres
  | row F =>
    simp only [hrun, MainInternalChildLoop.Outcome.row.injEq] at hres
    have hQ : rawAcc.1.1 = setupOut.main.QMain := by dsimp only [rawAcc]; rw [← hres]; rfl
    have hr : rawAcc.1.2 = setupOut.main.rMain := by dsimp only [rawAcc]; rw [← hres]; rfl
    have hxs : rawAcc.2 = xs := by dsimp only [rawAcc]; rw [← hres]; rfl
    change (⟨rawAcc.1, rawAcc.2⟩ : PhysicalRootedLaw.Tape) ∈
      (PhysicalUnmarkedLaw.rational (MMain (u * v)) env).support.sigma (fun _ =>
        (OriginalFiniteCoefficientLaw.vectors
          (Wave3GPrivateTenMainInputs.sigma (u * v) (B column)) (u * v).size
          (Wave3GPrivateTenMainInputs.sigma_pos (B column) large)
          ((by decide : 0 < 64).trans_le large)
          (Wave3GPrivateTenMainInputs.degree (u * v))).support)
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · change rawAcc.1 ∈ (FifthIncoming.fieldPrimes (MMain (u * v)) ×ˢ
          FifthIncoming.offsets (MMain (u * v)))
      rw [Finset.mem_product, hQ, hr]
      exact ⟨setupOut.main.hQMain, setupOut.main.hrMain⟩
    · rw [← hdn, hxs]
      rw [RoughDyadicCoefficientCursor.read_eq] at hvec
      exact vector_run_mem_vectors_support
        (Wave3GPrivateTenMainInputs.sigma_pos (B column) large)
        ((by decide : 0 < 64).trans_le large) hvec

/-- Eventual instantiation theorem for `concreteMainJobOf` under `IdealFloorData` room hypotheses:
on every `SetupOpened` with `admit x` and completed `screens`, `concreteMainJobOf` returns `some job`
satisfying `EligiblePaidUnbounded job`, `job.reader.depth ≤ s.toAdmitted.fresh - setupCoinsCap`,
the exact `job.eligible` mask on `afterA.take s.toAdmitted.fresh`, and exact `job.rows` projection
`= hA.rows`. -/
theorem concreteMainJobOf_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            ∀ (lo hi : ℕ)
              (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
                (s.toAdmitted.before + s.toAdmitted.fresh))
              (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool),
              CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh
                s.toAdmitted.mask x →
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
                  job.setting = CofinalMainTotalSampleSettingCm.total (k := k) rh cg s.hgood .nil .nil
                    ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
                     (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩ := by
  obtain ⟨hlow, _, hhigh, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hloQ : (9508 / 10000 : ℚ) ≤ B column :=
    (Rat.cast_le (K := ℝ)).mp (by push_cast; linarith)
  have hPrivLt1 : (B privateRates : ℝ) < 1 :=
    Wave3GConcretePrivCapCm.privCap_lt_one privateRates z k zp hclock
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCeilFits : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) ≤ 3 := by
    push_cast
    have hZ : (ζ privateRates : ℝ) = (z : ℝ) := by
      change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
    linarith
  have dp : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  filter_upwards [
    CofinalMainOversampleChargeCm.cap_below_rational hCeilPos hCeilFits,
    CofinalReachedMainSourceCm.sound_actual,
    CofinalMainOversampleChargeCm.tagged,
    CofinalMainRootRequestGeometryCm.measured_tag hhigh,
    CofinalMainPaidRootCm.reached rh grh
      (Wave3GClosedAnalyticWitnessesCm.lpp rh grh)
      Wave3GClosedAnalyticWitnessesCm.triplePrice_pos
      (Wave3GClosedAnalyticWitnessesCm.models grh) hloQ hhigh,
    MainTenSourceCountTailCm.with_reference rh grh hlow hhigh,
    Wave3GMainMaskGeometryCm.bands_and_units rh hlow hhigh,
    CofinalReachedMainSourceCm.field_above_top,
    Wave3GMainRoutedPoint.level_top,
    FifthOwnSource.prices,
    MainTenSourcePoolGeometryCm.ranges hhigh,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ dp).eventually_ge_atTop 16,
    root_depth_le_cap hlow hhigh,
    readRows_depth_fits_publicBudget_eventual room column privateRates z k zp
      colEq auxEq privateSlack marginBase hclock,
    eventually_ge_atTop (4 : ℕ)]
    with N hCapRat hSoundAct hTagged hMeasTag hPaidRoot hWithRef hBandsUnits hFieldAbove
      hLevelTop hOwnPrices hPoolRanges hHeight16 hRootDepth hBudgetDepth h4
  intro valid odd rough u v hu hv hN oddN pos s cg lo hi x hA afterA hadmit hcomp setupOut outTuple
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
  -- Step 1: unpack `hadmit` to get `hA.rows.length ≤ ceiling`
  obtain ⟨res', afterA', hscr', hhit⟩ := hadmit
  have hsame : (CofinalIdealPrivatePrefixCm.Result.complete hA, afterA) = (res', afterA') :=
    Option.some.inj (hcomp.symm.trans hscr')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
  have hupper : CofinalPrivateFullQuotaOversampleCm.predicted
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
    rw [CofinalPrivateFullQuotaOversampleCm.charged_count]
    exact hhit.2
  have hLenLe : hA.rows.length ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
    have hcompLen := CofinalPrivateFullQuotaOversampleCm.completed_count rh cg pos
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty hA hcomp
    simp only [CofinalPrivateHistoryPlanCm.empty, List.length_nil, Nat.zero_add] at hcompLen
    exact hcompLen.trans hupper
  -- Step 2: obtain `ScreenRowWitness` and `recover`
  have hw : ∃ rows : List (Row (u * v)), ScreenRowWitness rh cg (u * v) rows hA :=
    screens_complete_has_witness rh cg h4 (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i)) (List.ofFn x.2.2) afterA hA hcomp
  let rawAcc := CofinalMainPoolLawCm.raw setupOut.main.leafMain
  let zTape : PhysicalRootedLaw.Tape := ⟨rawAcc.1, rawAcc.2⟩
  let aSet : Setting k (u * v) :=
    CofinalMainTotalSampleSettingCm.total (k := k) rh cg s.hgood .nil .nil zTape
  have hRec : CofinalMainTotalSampleSettingCm.recover (k := k) rh cg s.hgood .nil .nil
      rawAcc.1.1 rawAcc.1.2 rawAcc.2 = some aSet :=
    setupOut_tuple_recover rh grh setupOut s.hgood
  -- Step 3: evaluate `concreteMainJobOf`
  let excl := cleanExcl rh grh k oddN s.hfit4 (B column) s.hgood
  let rows : List (Row (u * v)) := Classical.choose hw
  have hW : ScreenRowWitness rh cg (u * v) rows hA := Classical.choose_spec hw
  let job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k := {
    plan := MainRetimedMarkedReserveCm.plan (u * v) (B column)
    setting := aSet
    lo := lo
    hi := hi
    start := 0
    rows := rows
    eligible := fun row => CofinalPrivateOversampleEligibleCm.representedRow (excl zTape) row.retained
  }
  have hJobEq : concreteMainJobOf rh grh column privateRates k oddN s.hfit4 s.hgood lo hi
      (x.1, x.2.1) outTuple = some job := by
    unfold concreteMainJobOf
    dsimp only [outTuple]
    rw [dite_eq_left hLenLe, dite_eq_left hw]
    dsimp only [rawAcc] at hRec
    rw [hRec]
  -- Step 4: prove `job.eligible` matches `s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)`
  have hMaskEq : s.toAdmitted.mask (afterA.take s.toAdmitted.fresh) = excl zTape := by
    rw [s.mask_eq]
    unfold Wave3GOversampleCleanAdmissionCm.cleanMask CofinalMainPoolAdmissionCm.onWord
    obtain ⟨remT, hFieldT⟩ := setupOut.main.hMainFieldTake
    change (match (Wave3GConcreteOpeningWiringCm.rMainPool (u * v) (B column)).read
        (afterA.take s.toAdmitted.fresh) with
      | some (some sample, _) => excl ⟨sample.1, sample.2⟩
      | _ => fun _ _ => False) = excl zTape
    rw [hFieldT]
  have hEligEq : job.eligible = (fun row =>
      CofinalPrivateOversampleEligibleCm.representedRow
        (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) row.retained) := by
    rw [hMaskEq]
  -- Step 5: `MainHybridParityCm.Geometry aSet` and `IsUnit (aSet.s.Q : ZMod (u * v))`
  have hQEq : aSet.s.Q = setupOut.main.QMain := by
    change setupOut.main.leafMain.Q = setupOut.main.QMain
    exact setupOut.main.hleafMainQ
  have hREq : aSet.s.r = setupOut.main.rMain := by
    change setupOut.main.leafMain.r = setupOut.main.rMain
    exact setupOut.main.hleafMainR
  have hGeom : MainHybridParityCm.Geometry aSet :=
    ⟨hQEq ▸ setupOut.main.hQMain, hREq ▸ setupOut.main.hrMain, hHeight16⟩
  have hQUnit : IsUnit (aSet.s.Q : ZMod (u * v)) := hQEq ▸ setupOut.main.hQMainUnit
  -- Step 6: prove `EligiblePaidUnbounded job`
  have hRowsLen : rows.length = hA.rows.length := by
    have h := congrArg List.length hW.1
    simpa only [List.length_map] using h
  have hCard : job.rows.length ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
    change rows.length ≤ _
    rw [hRowsLen]
    exact hLenLe.trans hCapRat
  have hFit : ∀ row ∈ job.rows, row.original.endpoint.a ≤ u * v :=
    fun row hrow => (hW.2 row hrow).1
  have hSound : ∀ row ∈ job.rows, MainStreamedDebitCm.SoundSource job.setting.s.Q job.setting.s.r
      (MainHybridReaderCm.source job.plan job.setting) row.factors := by
    intro row hrow
    obtain ⟨_, hguard, hposRow, outRow, coinsRow, tailRow, hscanRow, hrowEq⟩ := hW.2 row hrow
    rw [hrowEq]
    exact hSoundAct (B column) aSet hGeom rough hQUnit row.original hguard rh cg hposRow outRow
      coinsRow tailRow hscanRow
  have hGood : ∀ row ∈ job.rows, job.eligible row → ∀ pe ∈ row.factors,
      (MainHybridFairReaderCm.root job.plan job.setting pe.1).mean MainStreamedDebitCm.failed ≤
        1 / (MainInternalDepthFirst.budgetScale (u * v) : ℝ) := by
    intro row hrow helig pe hpe
    have hzMem : zTape ∈ (Wave3GPrivateTenMainInputs.law (u * v) (B column) s.h64 s.henv).support :=
      main_raw_mem_law_support rh grh setupOut s.h64 s.hdn s.henv
    let seed := CofinalMainChildSampleAgreementCm.nativeSeed (u * v) (nMain (u * v)) oddN s.hfit4
    have hSame : CofinalMainChildDeletionMomentCm.SampleAgreement aSet seed.base.form zTape :=
      CofinalMainTotalSampleSettingCm.supported rh cg s.hgood oddN s.hfit4 .nil .nil (B column)
        s.hdn s.h64 s.henv zTape hzMem hRec
    obtain ⟨hbaseFit, habove, _, hunits⟩ := hBandsUnits rough
    obtain ⟨iBin, hSlot, hBand, hNotExcl, _⟩ := hTagged (excl zTape) row helig pe hpe
    have hPrime : pe.1.Prime := (row.legal pe hpe).1
    have hTagEq : CofinalMainRootRequestGeometryCm.tag (u * v) (B column) pe.1 = iBin.1 := by
      change RetimedMainTagCm.tag (u * v) pe.1 = iBin.1
      rw [RetimedMainTagAgreementCm.tag_eq pos hPrime, ← hSlot]
    have hRange := hPoolRanges iBin.1 iBin.2.val iBin.2.property
    have hAboveP : LatePrivateCutoffs.units (B column) (u * v) < pe.1 := habove iBin pe.1 hBand
    have hCapP : pe.1 ≤ 2 ^ MainRoutedSchedule.levelBits (u * v) (Wave3GMainRoute10.route10 iBin.1) :=
      (hRange.2.1 pe.1 hBand).1
    have hCapPTag : pe.1 ≤ 2 ^ MainRoutedSchedule.levelBits (u * v)
        (Wave3GMainRoute10.route10 (CofinalMainRootRequestGeometryCm.tag (u * v) (B column) pe.1)) := by
      rw [hTagEq]; exact hCapP
    have hNotAddr : ¬ CofinalMainSourceCountMasksCm.address (B column) zTape iBin pe.1 := by
      intro h; exact hNotExcl (Or.inl h)
    have hNotTail : ¬ CofinalMainSourceCountMasksCm.countTail (B column) seed.base zTape iBin pe.1 := by
      intro h; exact hNotExcl (Or.inr (Or.inl h))
    have hNotErase : ¬ CofinalMainActualSelectedMaskCm.erase (B column) (nMain (u * v))
        Wave3GOversampleCleanAdmissionCm.threshold
        (CofinalMainTotalSampleSettingCm.recover (k := k) rh cg s.hgood .nil .nil) zTape iBin pe.1 := by
      intro h; exact hNotExcl (Or.inr (Or.inr h))
    have hBadAddr : ¬ FifthOwnRationalPopulation.bad (FifthOwnRationalPopulation.mesh (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (MMain (u * v))
        (CofinalMainRootRequestGeometryCm.rootWidth (u * v) (B column) pe.1) pe.1 aSet.s.Q aSet.s.r := by
      unfold CofinalMainRootRequestGeometryCm.rootWidth
      rw [hTagEq, hSame.address, hSame.offset]
      exact hNotAddr
    have hRefComp : (7 / (16 * AuxiliaryOuterBand.factor 1) : ℝ) *
        CofinalMainActualSelectedMaskCm.referenceAt (B column) (nMain (u * v)) iBin pe.1 ≤
        CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1 := by
      have hr := hWithRef iBin.1 s.hdn (hbaseFit iBin) hAboveP hCapP hBand
        (hSame.address ▸ hGeom.Q) (hSame.offset ▸ hGeom.r) hNotAddr seed.base
        (fun v hv => hunits iBin pe.1 hBand seed.base seed.irreducible seed.monic seed.degree
          zTape.1.1 (hSame.address ▸ hGeom.Q) zTape.1.2 (hSame.offset ▸ hGeom.r) v hv)
      have hFormEq : aSet.s.f = seed.base.form zTape.1.1 zTape.1.2 := hSame.form
      have hCentreEq : CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1 =
          Wave3GMainRetimedSmoothTail.centre (u * v) (nMain (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v))
            (2 ^ MainRoutedSchedule.levelBits (u * v) (Wave3GMainRoute10.route10 iBin.1 + 1))
            (MMain (u * v))
            (Wave3GPrivateTenMainInputs.width (u * v) (B column)
              (MainRoutedSchedule.levelBits (u * v) (Wave3GMainRoute10.route10 iBin.1)))
            pe.1 zTape.1.1 zTape.1.2 (B column) (seed.base.form zTape.1.1 zTape.1.2) := by
        unfold CofinalMainRootRequestGeometryCm.centre
          CofinalMainRootRequestGeometryCm.rootCutoff CofinalMainRootRequestGeometryCm.rootWidth
        rw [hTagEq, hSame.address, hSame.offset, hFormEq]
        rfl
      rw [hCentreEq]
      exact hr.2.1
    have h4Thresh : 4 * Wave3GOversampleCleanAdmissionCm.threshold *
        CofinalMainActualSelectedMaskCm.referenceAt (B column) (nMain (u * v)) iBin pe.1 ≤
        CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1 := by
      have h4eq : 4 * Wave3GOversampleCleanAdmissionCm.threshold =
          7 / (16 * AuxiliaryOuterBand.factor 1) := by
        unfold Wave3GOversampleCleanAdmissionCm.threshold; ring
      rw [h4eq]; exact hRefComp
    have hOrdGood : |((Wave3GMainRetimedIncidence.ordinaryPoints aSet.s.n
        (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (CofinalMainRootRequestGeometryCm.rootCutoff (u * v) (B column) pe.1)
        (MMain (u * v))
        (CofinalMainRootRequestGeometryCm.rootWidth (u * v) (B column) pe.1)
        pe.1 aSet.s.Q aSet.s.r aSet.s.f aSet.s.xs).card : ℝ) -
        CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1| ≤
        CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1 / 2 := by
      unfold CofinalMainSourceCountMasksCm.countTail at hNotTail
      have hle := not_lt.mp (fun hlt => hNotTail ⟨hNotAddr, hlt⟩)
      have hFormEq : aSet.s.f = seed.base.form zTape.1.1 zTape.1.2 := hSame.form
      unfold CofinalMainRootRequestGeometryCm.centre
        CofinalMainRootRequestGeometryCm.rootCutoff CofinalMainRootRequestGeometryCm.rootWidth
      rw [hTagEq, hSame.address, hSame.offset, hFormEq, hSame.coefficients]
      exact hle
    have hDelGood : ((CofinalMainReachedCountsCm.lost
        (CofinalMainRootRequestGeometryCm.request (B column) aSet pe.1)
        (CofinalMainChildDeletionMomentCm.childBad (B column)
          (CofinalMainRootRequestGeometryCm.tag (u * v) (B column) pe.1) aSet)).card : ℝ) ≤
        CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1 / 4 := by
      rw [hTagEq]
      exact CofinalMainActualSelectedMaskCm.clean_count (B column) (nMain (u * v))
        (CofinalMainTotalSampleSettingCm.recover (k := k) rh cg s.hgood .nil .nil)
        zTape iBin pe.1 aSet hRec Wave3GOversampleCleanAdmissionCm.threshold
        (CofinalMainRootRequestGeometryCm.centre (B column) aSet pe.1) h4Thresh hNotErase
    have hRoute5 : Wave3GMainRoute10.route10 iBin.1 ≤ 5 := by
      have : ∀ j : Fin 10, Wave3GMainRoute10.route10 j ≤ 5 := fun j => by fin_cases j <;> decide
      exact this iBin.1
    have hpS : pe.1 ≤ 2 ^ FifthWindowCase.topBits (u * v) :=
      hCapP.trans (Nat.pow_le_pow_right (by decide) (hLevelTop (Wave3GMainRoute10.route10 iBin.1) hRoute5))
    have hyS : FifthOwnRationalPopulation.rationalCutoff (u * v) ≤ 2 ^ FifthWindowCase.topBits (u * v) :=
      hOwnPrices.2.1
    have hLargeQ : 2 ^ FifthWindowCase.topBits (u * v) < aSet.s.Q := hFieldAbove aSet.s.Q hGeom.Q
    have hPaid := hPaidRoot (P := 2 ^ (iBin.2.val - 1)) (S := 2 ^ FifthWindowCase.topBits (u * v))
      aSet pe.1 s.hdn hAboveP hCapPTag hBand hGeom hBadAddr hRange.1 hpS hyS hLargeQ rough
      s.h64 s.henv seed.base zTape seed.irreducible seed.monic seed.degree hzMem hSame
      hOrdGood hDelGood
    -- `MainHybridFrameDebitCm.failed` and `MainStreamedDebitCm.failed` are definitionally equal
    exact hPaid
  -- Step 7: prove `job.reader.depth ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)`
  have hDepth : job.reader.depth ≤
      s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) := by
    have h1 := readRows_depth_le job.plan job.setting job.lo job.hi (rootDepthCap (B column) (u * v))
      (fun p hp => hRootDepth aSet p hGeom hp.pos) 0 job.rows hFit
    have h2 : job.rows.length * ((u * v).size * rootDepthCap (B column) (u * v)) ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
          ((u * v).size * rootDepthCap (B column) (u * v)) :=
      Nat.mul_le_mul_right _ (by change rows.length ≤ _; rw [hRowsLen]; exact hLenLe)
    have h3 : CofinalScheduleBudgetSplitCm.publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]; exact le_max_left _ _
    have h4' : setupCoinsCap (auxCount column (u * v)) (u * v) + job.reader.depth ≤
        s.toAdmitted.fresh :=
      (Nat.add_le_add_left (h1.trans h2) _).trans (hBudgetDepth.trans h3)
    omega
  exact ⟨job, hJobEq, ⟨hCard, hFit, hSound, hGood⟩, hDepth, hEligEq, hW.1, rfl, rfl⟩

/-- Packet-irrelevance corollary: `MainJoinedSignedDriverCm.readRows` is unchanged when
replacing `job.setting` (with `numeric = .nil, probes = .nil`) by any `Setting` sharing
the same field data (such as `CofinalMainCorrectedKeyCm.installed`). -/
theorem readRows_key_irrelevant {N k : ℕ} (c : Plan N) (a : Setting k N) (key : T) (lo hi : ℕ) :
    ∀ (start : ℕ) (rows : List (Row N)),
      MainJoinedSignedDriverCm.readRows c ({ a with key := key } : Setting k N) lo hi start rows =
        MainJoinedSignedDriverCm.readRows c a lo hi start rows
  | _, [] => rfl
  | start, row :: rows => by
    unfold MainJoinedSignedDriverCm.readRows
    have hroot : MainHybridFairReaderCm.root c ({ a with key := key } : Setting k N) =
        MainHybridFairReaderCm.root c a :=
      funext (Wave3GConcreteCascadeCleanBridgeCm.root_key_irrelevant c a key)
    have hQ : ({ a with key := key } : Setting k N).s.Q = a.s.Q := rfl
    have hr : ({ a with key := key } : Setting k N).s.r = a.s.r := rfl
    rw [hroot, hQ, hr]
    congr 1
    funext o
    rw [readRows_key_irrelevant c a key lo hi (start + 1) rows]

end ConcreteMainJob

/-! ### Section 4. Concrete Stage-2 Execution & Exact `mPrep` Postconditions for Stage 3 -/

section Stage2ConcreteExec

/-- Explicit work expression for `CofinalWidePortsMountCm.block`. -/
@[expose] def widePortsMountWork (m : Store Tape Cell) (N lo hi count : ℕ) (key : T) : ℕ :=
  ((3 * (m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)).length + 4) + 1 +
   (3 * (m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)).length + 4)) + 1 +
   (3 * (m CofinalWidePortsMountCm.savedAt).length + 4) + 1 +
   CofinalWidePortsMountCm.stampFee (CappedPrivateDescendantWalkCm.context N lo hi key count)
     (WideDirectStampCm.stamps count N) count N

/-- Explicit work-tracked execution of `CofinalWidePortsMountCm.block`. -/
theorem wide_ports_mount_exec (m : Store Tape Cell) (N lo hi count : ℕ) (key : T)
    (cursor : m CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key count))
    (geoFree : m (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = [])
    (rowFree : m (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = [])
    (planFree : m CofinalWidePortsMountCm.planAt = [])
    (stampFree : m CofinalWidePortsMountCm.stampAt = []) :
    CofinalWidePortsMountCm.block.Exec m (CofinalWidePortsMountCm.installed m N count)
      (widePortsMountWork m N lo hi count key) := by
  let g := CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt
  let row := CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt
  let vg := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)
  let vr := m (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)
  let a := CofinalWidePortsMountCm.write m g vg
  let b := CofinalWidePortsMountCm.write a row vr
  let c := CofinalWidePortsMountCm.write b CofinalWidePortsMountCm.planAt (m CofinalWidePortsMountCm.savedAt)
  have srcNeCtx (p : CofinalDriverLayoutCm.Main) (q : CofinalWidePortsMountCm.Context) :
      (Sum.inr (.inl p) : Tape) ≠ CofinalWidePortsMountCm.contextAt q := fun h => nomatch h
  have rowNeGeo : row ≠ g := by
    intro h
    dsimp only [row, g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      WideDirectContextWireCm.rowsAt, WideDirectContextWireCm.geometryAt,
      CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h
    cases h
  have planNeGeo : CofinalWidePortsMountCm.planAt ≠ g := by
    intro h
    dsimp only [g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.planAt, WideEnumeratedContextWireCm.planAt] at h
    cases h
  have planNeRow : CofinalWidePortsMountCm.planAt ≠ row := by
    intro h
    dsimp only [row, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.planAt, WideEnumeratedContextWireCm.planAt] at h
    cases h
  have stampNeGeo : CofinalWidePortsMountCm.stampAt ≠ g := by
    intro h
    dsimp only [g, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, WideDirectContextWireCm.stampAt] at h
    cases h
  have stampNeRow : CofinalWidePortsMountCm.stampAt ≠ row := by
    intro h
    dsimp only [row, CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
      CofinalWidePortsMountCm.stampAt, WideDirectContextWireCm.stampAt] at h
    cases h
  have stampNePlan : CofinalWidePortsMountCm.stampAt ≠ CofinalWidePortsMountCm.planAt := fun h => nomatch h
  have gRun : CofinalWidePortsMountCm.geometry.Exec m a (3 * vg.length + 4) :=
    Block.copy_exec _ _ _ rfl geoFree (ite_eq_left rfl) (fun _ h => (ite_eq_right h).symm)
  have rRun : CofinalWidePortsMountCm.rows.Exec a b (3 * vr.length + 4) :=
    Block.copy_exec _ _ _ (ite_eq_right (srcNeCtx _ _))
      ((ite_eq_right rowNeGeo).trans rowFree) (ite_eq_left rfl) (fun _ h => (ite_eq_right h).symm)
  have pRun : CofinalWidePortsMountCm.plan.Exec b c (3 * (m CofinalWidePortsMountCm.savedAt).length + 4) :=
    Block.copy_exec _ _ _
      ((ite_eq_right (srcNeCtx _ _)).trans (ite_eq_right (srcNeCtx _ _)))
      ((ite_eq_right planNeRow).trans ((ite_eq_right planNeGeo).trans planFree))
      (ite_eq_left rfl) (fun _ h => (ite_eq_right h).symm)
  have sRun := CofinalWidePortsMountCm.stamped c N lo hi count key
    ((ite_eq_right (srcNeCtx _ _)).trans
      ((ite_eq_right (srcNeCtx _ _)).trans ((ite_eq_right (srcNeCtx _ _)).trans cursor)))
    ((ite_eq_right stampNePlan).trans
      ((ite_eq_right stampNeRow).trans ((ite_eq_right stampNeGeo).trans stampFree)))
  exact ((gRun.seq rRun).seq pRun).seq sRun

private theorem word_prefix_inj : ∀ (a b : T) (s t : List Bool),
    TreeIO.word a ++ s = TreeIO.word b ++ t → a = b ∧ s = t
  | .nil, .nil, s, t, h => by simp [TreeIO.word] at h; exact ⟨rfl, h⟩
  | .nil, .pair _ _, _, _, h => by simp [TreeIO.word] at h
  | .pair _ _, .nil, _, _, h => by simp [TreeIO.word] at h
  | .pair a1 a2, .pair b1 b2, s, t, h => by
    simp only [TreeIO.word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h2⟩ := word_prefix_inj a1 b1 (TreeIO.word a2 ++ s) (TreeIO.word b2 ++ t) h
    obtain ⟨rfl, h3⟩ := word_prefix_inj a2 b2 s t h2
    exact ⟨rfl, h3⟩

theorem treeIO_tape_inj {a b : T} (h : tape a = tape b) : a = b := by
  have hbits : TreeIO.word a = TreeIO.word b := by
    have hinj : Function.Injective (fun c : Bool => Cell.bit c) := fun _ _ hc => by cases hc; rfl
    exact List.map_injective_iff.mpr hinj h
  exact (word_prefix_inj a b [] [] (by simpa using hbits)).1

theorem saved_query_fields_eq {q1 q2 : ProbePlanNumbersCm.Query}
    (h : ProbePlanNumbersCm.saved q1 = ProbePlanNumbersCm.saved q2) :
    q1.N = q2.N ∧ q1.a = q2.a ∧ q1.b = q2.b := by
  unfold ProbePlanNumbersCm.saved EnumeratedScheduleCm.packet EnumeratedFreshNumericCm.plan
    ProbePlanNumbersCm.rest at h
  have h1 := T.pair.inj h
  have h2 := T.pair.inj h1.2
  have h3 := T.pair.inj h2.2
  have h4 := T.pair.inj h3.1
  exact ⟨BitYLocal.num_inj h1.1, BitYLocal.num_inj h4.1, BitYLocal.num_inj h4.2⟩

theorem survey_headers_eq_of_saved_eq {q1 q2 : ProbePlanNumbersCm.Query} (lo hi : ℕ)
    (h : ProbePlanNumbersCm.saved q1 = ProbePlanNumbersCm.saved q2) :
    CofinalWinningSurveyHeadersCm.wide ⟨q1, lo, hi⟩ =
      CofinalWinningSurveyHeadersCm.wide ⟨q2, lo, hi⟩ ∧
    CofinalWinningSurveyHeadersCm.mask ⟨q1, lo, hi⟩ =
      CofinalWinningSurveyHeadersCm.mask ⟨q2, lo, hi⟩ := by
  obtain ⟨hN, ha, hb⟩ := saved_query_fields_eq h
  refine ⟨?_, ?_⟩
  · unfold CofinalWinningSurveyHeadersCm.wide CofinalWinningSurveyHeadersCm.stock
    rw [hN]
  · unfold CofinalWinningSurveyHeadersCm.mask CofinalWinningSurveyHeadersCm.stock
      ProbePlanNumbersCm.cutoff
    rw [hN, ha, hb]

/-- Exact postcondition package on `mPrep` after Stage 2 (`trim` + `prepareReceipts`)
required to enter Stage 3 (`wideRun` and `installDemand`) and Stage 4 (`stockHeader`). -/
structure Stage2PrepPost {N : ℕ} (mRec mPrep : Store Tape Cell)
    (lo hi minRows rowCount : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (historyFirst : Store CofinalHistoryJobsMountCm.History Cell) : Prop where
  picked_eq : let picked := ((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take (2 * minRows)
    mPrep CofinalPrepareReceiptsCm.solverSigned =
      (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse ∧
    mPrep CofinalPrepareReceiptsCm.stockReceipt =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse ∧
    mPrep CofinalPrepareReceiptsCm.solverQuota = Compact.bin minRows
  driver_receipts_eq : let picked := ((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take (2 * minRows)
    mPrep CofinalOversampleMainTrimCm.driverSignedAt =
      (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse ∧
    mPrep CofinalOversampleMainTrimCm.driverHistoryAt =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse ∧
    mPrep CofinalOversampleMainTrimCm.driverWideAt =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  wide_ports_eq :
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
      mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
      mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    mPrep CofinalWidePortsMountCm.planAt = mRec CofinalWidePortsMountCm.savedAt ∧
    mPrep CofinalWidePortsMountCm.stampAt = tape (WideDirectStampCm.stamps rowCount N)
  history_eq : ∀ i, mPrep (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i
  compact_eq : ∀ p : Compact.Stack, mPrep (.inl p) = mRec (.inl p)
  hWideSurveyAt : ∀ (q : ProbePlanNumbersCm.Query),
    mRec CofinalWidePortsMountCm.savedAt = tape (ProbePlanNumbersCm.saved q) →
    mPrep CofinalWinningSurveyMountCm.wideAt =
      tape (CofinalWinningSurveyHeadersCm.wide ⟨q, lo, hi⟩)
  hMaskSurveyAt : ∀ (q : ProbePlanNumbersCm.Query),
    mRec CofinalWidePortsMountCm.savedAt = tape (ProbePlanNumbersCm.saved q) →
    mPrep CofinalWinningSurveyMountCm.maskAt =
      tape (CofinalWinningSurveyHeadersCm.mask ⟨q, lo, hi⟩)
  hRuleCtxAt : mPrep CofinalPrepareReceiptsCm.ruleCtxAt = tape T.nil
  hCertCtxAt : mPrep CofinalPrepareReceiptsCm.certCtxAt = tape T.nil
  hScanCtxAt : mPrep CofinalPrepareReceiptsCm.scanCtxAt = tape T.nil
  hMaskWalkCtxAt : mPrep CofinalPrepareReceiptsCm.maskWalkCtxAt = tape T.nil

private theorem prepared_preserve_other (m : Store Tape Cell)
    (x : CofinalWinningSurveyHeadersCm.Input) {p : Tape}
    (h1 : p ≠ CofinalPrepareReceiptsCm.solverSigned)
    (h2 : p ≠ CofinalPrepareReceiptsCm.stockReceipt)
    (h3 : p ≠ CofinalPrepareReceiptsCm.solverQuota)
    (h4 : p ≠ CofinalWinningSurveyMountCm.wideAt)
    (h5 : p ≠ CofinalWinningSurveyMountCm.maskAt)
    (h6 : p ≠ CofinalPrepareReceiptsCm.ruleCtxAt)
    (h7 : p ≠ CofinalPrepareReceiptsCm.certCtxAt)
    (h8 : p ≠ CofinalPrepareReceiptsCm.scanCtxAt)
    (h9 : p ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt) :
    CofinalPrepareReceiptsCm.prepared m x p = m p :=
  CofinalPrepareReceiptsCm.prepared_other m x h1 h2 h3 h4 h5 h6 h7 h8 h9

private theorem ready_preserve_other (m : Store Tape Cell) {p : Tape}
    (h1 : p ≠ CofinalPrepareReceiptsCm.solverSigned)
    (h2 : p ≠ CofinalPrepareReceiptsCm.stockReceipt)
    (h3 : p ≠ CofinalPrepareReceiptsCm.solverQuota) :
    CofinalPrepareReceiptsCm.ready m p = m p := by
  unfold CofinalPrepareReceiptsCm.ready CofinalPrepareReceiptsCm.placed CofinalWidePortsMountCm.write
  rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

private theorem wide_installed_preserve_other (m : Store Tape Cell) (N count : ℕ) {p : Tape}
    (h1 : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)
    (h2 : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt)
    (h3 : p ≠ CofinalWidePortsMountCm.planAt)
    (h4 : p ≠ CofinalWidePortsMountCm.stampAt) :
    CofinalWidePortsMountCm.installed m N count p = m p := by
  unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
  rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

private theorem historyOut_preserve_nonHistory (m : Store Tape Cell)
    (h : Store CofinalHistoryJobsMountCm.History Cell) {p : Tape}
    (hneq : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p) :
    CofinalHistoryJobsMountCm.historyOut m h p = m p := by
  unfold CofinalHistoryJobsMountCm.historyOut
  exact overlay_off _ _ _ (ExpandedRadixRecoveryCm.injection_off _ _ hneq)

private theorem loadedWith_preserve_nonRuntime (m : Store Tape Cell)
    (r : Store CofinalHistoryJobsMountCm.Runtime Cell) {p : Tape}
    (hneq : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p) :
    CofinalHistoryJobsMountCm.loadedWith m r p = m p := by
  unfold CofinalHistoryJobsMountCm.loadedWith
  exact overlay_off _ _ _ (ExpandedRadixRecoveryCm.injection_off _ _ hneq)

/-- Concrete Stage-2 execution witness bundling `mainRest` (with `Draw.Covers`), `canContinue = true`,
`receipt.subcall`, `MainFactorPickCm.first = none` (via `stage2_no_early_main_factor`),
`CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw`, and the complete
`Stage2PrepPost` postcondition package entering Stage 3. -/
theorem stage2_concrete_exec
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k S U W top : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (setupOut : SetupOpened rh grh column x hA afterA)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {cFirst cGrouped cPrelude : List Bool}
    {wFirst wGrouped wPrelude : ℕ}
    (hSetupSplit : afterA = (cFirst ++ cGrouped ++ cPrelude) ++ setupOut.wide.afterWideProbe)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    {keyWork : ℕ}
    (live : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart (source privateRates k pos)) outPrelude)) = true)
    (lo hi M minRows : ℕ)
    (key : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart (source privateRates k pos)) outPrelude)
      (CofinalMainSignedContextCm.start outPrelude a.key lo hi []) keyWork)
    (plan : outPrelude savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {tailMain : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (savedRows : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (fair : Stream) (hCovPost : Draw.Covers fair 0 setupOut.wide.afterWideProbe)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read setupOut.wide.afterWideProbe =
      some (receipts, tailMain))
    (hRecFits : ∀ (completed : List (ReachedRow q.N)),
      completed.map ReachedRow.row = rows →
      completed.map ReachedRow.index = List.range' 0 rows.length →
      completed.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completed)
    (hPickFits : ∀ (numbered : List (Record q.N)),
      receipts = numbered.map (frame lo hi) →
      MainFactorPickCm.Fits lo hi M numbered)
    (hTime30 : 30 ≤ M)
    (hFrameWidth : ∀ (numbered : List (Record q.N)),
      receipts = numbered.map (frame lo hi) →
      ∀ r ∈ numbered, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M)
    (j f clock : List Cell)
    (hCompactIn : ∀ (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell),
      let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
      mS (.inr CofinalMainReceiptMountCm.historyAt) = [] ∧
      mS (.inr CofinalMainReceiptMountCm.wideAt) = [] ∧
      mS CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows ∧
      CofinalWideFirstMainFactorMountCm.compactProjection mS =
        Compact.setup (Compact.bin (u * v)) j f clock [] [])
    (hEarlyBillFits : ∀ (completed : List (ReachedRow q.N)) (numbered : List (Record q.N))
        (d : MainFactorPickCm.Proper (u * v)),
      completed.map ReachedRow.row = rows →
      completed.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numbered.map (frame lo hi) →
      let wMain := Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum
      let wRec := CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hqN ▸ numbered) + 1 +
              (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (pAux : CofinalAuxInputCm.Plan) (cBand : Store AnchorBandBody.Tape Cell)
    (sSetup : Store FreshSetupEntryCm.Tape Cell) (isBand : List ℕ)
    (priorBand pastBand provBand : List Cell)
    (jJob : CorrectedRuntimeBandQueueCm.Job) (jsJob : List CorrectedRuntimeBandQueueCm.Job)
    (seedFirst : Store CappedPrivateFirstBandCm.Port Cell)
    (olderPub frontPub : List CorrectedPrivateSurveyCm.Public)
    (hJobsSched : ExactAuxJobListCm.jobs pAux.numeric pAux.bands = jJob :: jsJob)
    (hPrepReady : ∀ (mTrim : Store Tape Cell),
      (∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
        p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
        p ≠ CofinalOversampleMainTrimCm.driverWideAt →
        mTrim p = (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
          (CofinalMainSignedContextCm.bank
            (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
              (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
            (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p) →
      let mRes := CofinalHistoryResidentMountCm.installed
        (CofinalHistoryResidentMountCm.installed mTrim false) true
      let rQueue := CorrectedRuntimeBandQueueCm.input cBand sSetup isBand (jJob :: jsJob)
        priorBand pastBand provBand
      let historyFirst := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seedFirst cBand sSetup isBand jJob jsJob olderPub frontPub
          [] [] provBand false) [] []
      let mHist := CofinalHistoryJobsMountCm.historyOut
        (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
      let mWide := CofinalWidePortsMountCm.installed mHist q.N rows.length
      (∀ i, mTrim (CofinalHistoryResidentMountCm.target false i) = []) ∧
      (∀ i, mTrim (CofinalHistoryResidentMountCm.target true i) = []) ∧
      mRes CofinalHistoryJobsMountCm.bandsAt = tape (CofinalAuxInputCm.output pAux).left ∧
      CofinalHistoryJobsMountCm.runtimeView mRes =
        CorrectedRuntimeBandQueueCm.input cBand sSetup isBand [] priorBand pastBand provBand ∧
      CofinalHistoryJobsMountCm.historyView (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) =
        NarrowHistoryRollCm.state seedFirst cBand sSetup isBand (jJob :: jsJob)
          olderPub frontPub [] [] provBand false ∧
      mHist CofinalWidePortsMountCm.mainCursor =
        tape (CappedPrivateDescendantWalkCm.context q.N lo hi a.key rows.length) ∧
      mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = [] ∧
      mHist (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = [] ∧
      mHist CofinalWidePortsMountCm.planAt = [] ∧
      mHist CofinalWidePortsMountCm.stampAt = [] ∧
      mWide CofinalPrepareReceiptsCm.solverSigned = [] ∧
      mWide CofinalPrepareReceiptsCm.stockReceipt = [] ∧
      mWide CofinalPrepareReceiptsCm.solverQuota = [] ∧
      mWide CofinalWinningSurveyMountCm.wideAt = [] ∧
      mWide CofinalWinningSurveyMountCm.maskAt = [] ∧
      mWide CofinalPrepareReceiptsCm.ruleCtxAt = [] ∧
      mWide CofinalPrepareReceiptsCm.certCtxAt = [] ∧
      mWide CofinalPrepareReceiptsCm.scanCtxAt = [] ∧
      mWide CofinalPrepareReceiptsCm.maskWalkCtxAt = []) :
    ∃ (completed : List (ReachedRow q.N)) (cMain : List Bool) (numbered : List (Record q.N))
      (mRec mPrep : Store Tape Cell) (wMain wRec wPrep : ℕ),
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
          (batch (ReachedRow.output 0 lo hi) completed).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let historyFirst := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seedFirst cBand sSetup isBand jJob jsJob olderPub frontPub
          [] [] provBand false) [] []
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      setupOut.wide.afterWideProbe = cMain ++ tailMain ∧
      Draw.Covers fair 0 cMain ∧
      wMain = Wave3GConcreteStages23ExecCm.mainRestWork keyWork
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum ∧
      wRec = CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completed).length
        (batch (ReachedRow.receipt lo hi) completed).length completed.length M ∧
      mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude) outMain cMain wMain ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain)) = true ∧
      (receipt.subcall CofinalMainReceiptMountCm.block).Exec
        (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec ∧
      MainFactorPickCm.Fits lo hi M numbered ∧
      MainFactorPickCm.first numbered = Option.none ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRec mPrep [] wPrep ∧
      Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
  -- Step 1: Execute `mainRest`
  obtain ⟨completed, cMain, numbered, hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow,
    hSplit, hMainExec, hCont⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec mounted ready paid inputFits outputFits
      (source privateRates k pos) outPrelude live lo hi [] key plan fit savedRows observed
  simp only [List.append_nil] at hMainExec hCont
  let outMain := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
      (batch (ReachedRow.output 0 lo hi) completed).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mS := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
  have hCovMain : Draw.Covers fair 0 cMain :=
    (Draw.covers_append.mp (hSplit ▸ hCovPost)).1
  -- Step 2: Execute `receipt.subcall`
  obtain ⟨hEmptyH, hEmptyW, hMinS, hCompS⟩ := hCompactIn outMain
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt := by
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    exact dite_eq_right (by rintro ⟨i, h⟩; cases h)
  have hSavedS : mS (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completed).reverse := by
    have h1 := overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
      outMain (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
    exact h1
  have hRecFits' := hRecFits completed hRows hIdx hRecs
  obtain ⟨hRecExec, hHistRec, hSignedRec, hCompRec⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mS lo hi M completed
      hSavedS hEmptyH hEmptyW hRecFits'
  let mRec := overlay receipt mS
    (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
      (batch (ReachedRow.receipt lo hi) completed).reverse)
  -- Step 3: Rule out early Main factor via `stage2_no_early_main_factor`
  have hHistRecNum : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numbered).reverse := by
    dsimp only [mRec]
    rw [hHistRec]
    congr 1
    have hmap : completed.map (ReachedRow.receipt lo hi) =
        numbered.map (HistoryDemandSurveyCm.mainFrame lo hi) := hRecs.trans hPrinted
    have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
        batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
      unfold batch; rw [List.flatMap_map]
    rw [hbf, hbf, hmap]
  have hCompProjRec : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin (u * v)) j f clock [] [] := by
    have heq : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
        CofinalWideFirstMainFactorMountCm.compactProjection mS := by
      funext p; exact hCompRec p
    rw [heq]; exact hCompS
  have hCutMain : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain) ++ tailMain := by
    simp only [hSetupSplit, hSplit, List.append_assoc]
  have hNoFactor : MainFactorPickCm.first numbered = Option.none := by
    have hgo : ∀ (N : ℕ) (hN : N = u * v) (nums : List (Record N)),
        MainFactorPickCm.Fits lo hi M nums →
        mRec CofinalWideFirstMainFactorMountCm.historyAt =
          (batch (HistoryDemandSurveyCm.mainFrame lo hi) nums).reverse →
        (∀ d : MainFactorPickCm.Proper (u * v),
          Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
            (wFirst + wGrouped + wPrelude +
              Wave3GConcreteStages23ExecCm.mainRestWork keyWork
                (CofinalMainSignedContextCm.fare q a.key lo hi)
                (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum +
              (CofinalPublicReceiptCostCm.receiptWork
                (batch (ReachedRow.output 0 lo hi) completed).length
                (batch (ReachedRow.receipt lo hi) completed).length completed.length M + 1 +
                (1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M (hN ▸ nums) + 1 +
                  (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2)) + 1 +
                  (1 + 2 + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2))) + 2)) ≤
            CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) →
        MainFactorPickCm.first nums = Option.none := by
      rintro _ rfl nums hF hH hB
      exact Wave3GConcreteGoldenStages23Cm.stage2_no_early_main_factor odd pos s x hfault hA
        afterA tailMain hcomp hCutMain hFirst hGrouped hPrelude hMainExec hCont hRecExec
        j f clock lo hi M nums hF hH hCompProjRec hB
    exact hgo q.N hqN numbered (hPickFits numbered hPrinted) hHistRecNum
      (fun d => hEarlyBillFits completed numbered d hRows hRecs hPrinted)
  -- Step 4: Execute `trim` + `prepareReceipts`
  have hMinRec : mRec CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows := by
    have h1 := overlay_at receipt mS
      (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse)
      (i := .inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum))))) rfl
    have hne1 : (Sum.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.historyAt := by nofun
    have hne2 : (Sum.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum)))) :
        CofinalMainReceiptMountCm.Tape) ≠ CofinalMainReceiptMountCm.wideAt := by nofun
    have h2 : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
        (batch (ReachedRow.receipt lo hi) completed).reverse
        (.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inr .minimum))))) =
        mS CofinalMainSuccessTallyCm.minimumAt := by
      rw [CofinalMainReceiptMountCm.installed, ite_eq_right (fun h => h.elim hne1 hne2)]
      rfl
    exact h1.trans (h2.trans hMinS)
  let picked := ((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
  let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
  let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  let mTrim := CofinalOversampleMainTrimCm.installed mRec newSigned newReceipt
  have hTrimSigned : mTrim CofinalOversampleMainTrimCm.driverSignedAt = newSigned := by
    simp [mTrim, CofinalOversampleMainTrimCm.installed]
  have hTrimAway : ∀ p, p ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      p ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      p ≠ CofinalOversampleMainTrimCm.driverWideAt →
      mTrim p = (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
            (mTrim CofinalOversampleMainTrimCm.driverSignedAt))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) p := by
    rw [hTrimSigned]
    intro p hS' hH' hW'
    have h1 : mTrim p = mRec p := by
      have hneHW : ¬(p = CofinalOversampleMainTrimCm.driverHistoryAt ∨
          p = CofinalOversampleMainTrimCm.driverWideAt) := fun h => h.elim hH' hW'
      simp only [mTrim, CofinalOversampleMainTrimCm.installed, ite_eq_right hS',
        ite_eq_right hneHW]
    rw [h1]
    rcases p with pC | pR
    · have h2 := hCompRec pC
      have h3 : mS (.inl pC) =
          (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
            (CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key newSigned)
              (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) := by
        -- Compact ports on `overlay main (searchStart start) outMain` do not depend on `signedPort`
        have hcompEq : ∀ (z1 z2 : List Cell),
            (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
              (CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key z1)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) =
            (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos))
              (CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key z2)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))) (.inl pC) := by
          intro z1 z2
          cases hf : CofinalWinningDriverCm.main.fromSlot (.inl pC) with
          | none =>
            rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
          | some qM =>
            have hto := CofinalWinningDriverCm.main.backward _ _ hf
            rw [overlay_at _ _ _ hto, overlay_at _ _ _ hto]
            -- `qM` is a compact port of `Main`, never `signedPort`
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
        exact hcompEq _ _
      exact h2.trans h3
    · have h2 : mRec (.inr pR) = mS (.inr pR) := by
        have ha := overlay_at receipt mS
          (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse) (i := pR) rfl
        have hneH : pR ≠ CofinalMainReceiptMountCm.historyAt := fun e => hH' (congrArg Sum.inr e)
        have hneW : pR ≠ CofinalMainReceiptMountCm.wideAt := fun e => hW' (congrArg Sum.inr e)
        have hb : CofinalMainReceiptMountCm.installed (fun p => mS (.inr p))
            (batch (ReachedRow.receipt lo hi) completed).reverse pR = mS (.inr pR) := by
          simp [CofinalMainReceiptMountCm.installed, hneH, hneW]
        exact ha.trans hb
      rw [h2]
      dsimp only [mS, outMain]
      cases hf : CofinalWinningDriverCm.main.fromSlot (.inr pR) with
      | none =>
        rw [overlay_off _ _ _ hf, overlay_off _ _ _ hf]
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
  obtain ⟨hResF1, hResF2, hBandsRes, hRtRes, hHistView, hCurHist, hGeoF, hRowF, hPlanF, hStampF,
    hSgnF, hStkF, hQtaF, hNoWide, hNoMask, hNoRuleCtx, hNoCertCtx, hNoScanCtx, hNoMaskWalkCtx⟩ :=
    hPrepReady mTrim hTrimAway
  let mRes := CofinalHistoryResidentMountCm.installed
    (CofinalHistoryResidentMountCm.installed mTrim false) true
  let rQueue := CorrectedRuntimeBandQueueCm.input cBand sSetup isBand (jJob :: jsJob)
    priorBand pastBand provBand
  let historyFirst := HistoryDemandEmitCm.surveyState
    (HistoryOpenedBandCm.state seedFirst cBand sSetup isBand jJob jsJob olderPub frontPub
      [] [] provBand false) [] []
  let mHist := CofinalHistoryJobsMountCm.historyOut
    (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirst
  let mWide := CofinalWidePortsMountCm.installed mHist q.N rows.length
  let xSurv : CofinalWinningSurveyHeadersCm.Input := ⟨q, lo, hi⟩
  let mPrep := CofinalPrepareReceiptsCm.prepared mWide xSurv
  have hResExec := (CofinalHistoryResidentMountCm.reached mTrim hResF1 hResF2).1
  have hLoadExec := CofinalHistoryJobsMountCm.loaded mRes pAux cBand sSetup isBand
    priorBand pastBand provBand hBandsRes hRtRes
  dsimp only at hLoadExec
  rw [hJobsSched] at hLoadExec
  have hOpenExec := CofinalHistoryJobsMountCm.opened (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
    (HistoryBandRollCm.opened seedFirst cBand sSetup isBand jJob jsJob olderPub frontPub
      [] [] provBand false) hHistView
  have hJobsExec : CofinalHistoryJobsMountCm.block.Exec mRes mHist _ := hLoadExec.seq hOpenExec
  have hWidePortsExec := wide_ports_mount_exec mHist q.N lo hi rows.length a.key
    hCurHist hGeoF hRowF hPlanF hStampF
  -- Step 5: Verify port preservation and `Stage2PrepPost` on `mPrep`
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
  have hRtNeHistRec : ∀ (i : CofinalHistoryJobsMountCm.Runtime),
      CofinalHistoryJobsMountCm.runtimeAt i ≠ CofinalOversampleMainTrimCm.driverHistoryAt := by
    intro i h; cases h
  have hPresToWide : ∀ p,
      (p = CofinalOversampleMainTrimCm.driverSignedAt ∨
       p = CofinalOversampleMainTrimCm.driverWideAt ∨
       p = CofinalPrepareReceiptsCm.quotaSource ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
       p = CofinalWidePortsMountCm.savedAt ∨
       p = CofinalWinningSurveyMountCm.firstBoundsAt) →
      mWide p = mTrim p := by
    intro p hp
    have hnotCtx : p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        p ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        p ≠ CofinalWidePortsMountCm.planAt ∧ p ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by nofun, by nofun, by nofun, by nofun⟩
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
      intro i
      have := hHistNeNonHist i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
      intro b i
      have := hTargetNeOther b i
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    dsimp only [mWide]
    rw [wide_installed_preserve_other mHist q.N rows.length hnotCtx.1 hnotCtx.2.1 hnotCtx.2.2.1 hnotCtx.2.2.2]
    dsimp only [mHist]
    rw [historyOut_preserve_nonHistory _ _ hnotH]
    dsimp only [mRes]
    rw [loadedWith_preserve_nonRuntime _ _ hnotR,
      CofinalHistoryResidentMountCm.aside _ true (hnotT true),
      CofinalHistoryResidentMountCm.aside _ false (hnotT false)]
  have hMainPlanPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.planPort =
      CofinalWidePortsMountCm.savedAt := by
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    exact dite_eq_right (by rintro ⟨i, h⟩; cases h)
  have hMainBoundsPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
      CofinalWinningSurveyMountCm.firstBoundsAt := by
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    exact dite_eq_right (by rintro ⟨i, h⟩; cases h)
  have hRecSaved : mRec CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    have h1 : mRec CofinalWidePortsMountCm.savedAt = mS CofinalWidePortsMountCm.savedAt := by
      change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.planPort)) = _
      rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.planPort) rfl]
      dsimp only [CofinalMainReceiptMountCm.installed]
      rw [ite_eq_right (by rintro (h | h) <;> cases h)]
      rfl
    have h2 : mS CofinalWidePortsMountCm.savedAt = outMain CofinalMainSignedContextCm.planPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.planPort) (congrArg some hMainPlanPort)
    exact h1.trans (h2.trans plan)
  have hWideSaved : mWide CofinalWidePortsMountCm.savedAt = tape (saved q) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    have h1 : mTrim CofinalWidePortsMountCm.savedAt = mRec CofinalWidePortsMountCm.savedAt := by
      dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
      rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
    exact h1.trans hRecSaved
  have hWideBounds : mWide CofinalWinningSurveyMountCm.firstBoundsAt =
      tape (BandLowerDependenciesCm.bounds lo hi) := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
    have h1 : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
        mS CofinalWinningSurveyMountCm.firstBoundsAt := by
      have h1a : mTrim CofinalWinningSurveyMountCm.firstBoundsAt =
          mRec CofinalWinningSurveyMountCm.firstBoundsAt := by
        dsimp only [mTrim, CofinalOversampleMainTrimCm.installed]
        rw [ite_eq_right (by nofun), ite_eq_right (by rintro (h | h) <;> cases h)]
      have h1b : mRec CofinalWinningSurveyMountCm.firstBoundsAt =
          mS CofinalWinningSurveyMountCm.firstBoundsAt := by
        change overlay receipt mS _ (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
        rw [overlay_at receipt mS _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
        dsimp only [CofinalMainReceiptMountCm.installed]
        rw [ite_eq_right (by rintro (h | h) <;> cases h)]
        rfl
      exact h1a.trans h1b
    have h2 : mS CofinalWinningSurveyMountCm.firstBoundsAt =
        outMain CofinalMainSignedContextCm.boundsPort :=
      overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain
        (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hMainBoundsPort)
    exact h1.trans h2
  have hTrimAndPrep := Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
    mRec lo hi M minRows numbered completed hMinRec hHistRecNum hSignedRec (hRecs.trans hPrinted)
    hTime30 (hFrameWidth numbered hPrinted) xSurv hResExec hJobsExec hWidePortsExec
    hSgnF hStkF hQtaF hWideSaved hWideBounds hNoWide hNoMask hNoRuleCtx hNoCertCtx hNoScanCtx hNoMaskWalkCtx
  have hWideSigned : mWide CofinalPrepareReceiptsCm.signedSource = newSigned := by
    change mWide CofinalOversampleMainTrimCm.driverSignedAt = newSigned
    rw [hPresToWide _ (Or.inl rfl)]
    simp [mTrim, CofinalOversampleMainTrimCm.installed]
  have hWideStock : mWide CofinalPrepareReceiptsCm.stockSource = newReceipt := by
    change mWide CofinalOversampleMainTrimCm.driverWideAt = newReceipt
    rw [hPresToWide _ (Or.inr (Or.inl rfl))]
    have hne : CofinalOversampleMainTrimCm.driverWideAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hWideQuota : mWide CofinalPrepareReceiptsCm.quotaSource = Compact.bin minRows := by
    rw [hPresToWide _ (Or.inr (Or.inr (Or.inl rfl)))]
    have hne1 : CofinalPrepareReceiptsCm.quotaSource ≠ CofinalOversampleMainTrimCm.driverSignedAt := by nofun
    have hne2 : CofinalPrepareReceiptsCm.quotaSource ≠ CofinalOversampleMainTrimCm.driverHistoryAt := by nofun
    have hne3 : CofinalPrepareReceiptsCm.quotaSource ≠ CofinalOversampleMainTrimCm.driverWideAt := by nofun
    have h1 : mTrim CofinalPrepareReceiptsCm.quotaSource = mRec CofinalPrepareReceiptsCm.quotaSource := by
      simp [mTrim, CofinalOversampleMainTrimCm.installed, hne1, hne2, hne3]
    exact h1.trans hMinRec
  have hHistAtPrep : ∀ i, mPrep (CofinalHistoryJobsMountCm.historyAt i) = historyFirst i := by
    intro i
    have hneR : CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.solverSigned ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.stockReceipt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.solverQuota ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWinningSurveyMountCm.wideAt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalWinningSurveyMountCm.maskAt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.ruleCtxAt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.certCtxAt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.scanCtxAt ∧
        CofinalHistoryJobsMountCm.historyAt i ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt :=
      ⟨by nofun, by nofun, by nofun, by nofun, by nofun, by nofun, by nofun, by nofun, by nofun⟩
    have hneW := hHistNeNonHist i
    dsimp only [mPrep]
    rw [prepared_preserve_other mWide xSurv hneR.1 hneR.2.1 hneR.2.2.1 hneR.2.2.2.1
      hneR.2.2.2.2.1 hneR.2.2.2.2.2.1 hneR.2.2.2.2.2.2.1 hneR.2.2.2.2.2.2.2.1 hneR.2.2.2.2.2.2.2.2]
    dsimp only [mWide]
    rw [wide_installed_preserve_other mHist q.N rows.length hneW.2.2.2.2.2.2.2.1
        hneW.2.2.2.2.2.2.2.2.1 hneW.2.2.2.2.2.2.2.2.2.1 hneW.2.2.2.2.2.2.2.2.2.2]
    dsimp only [mHist]
    exact overlay_at _ _ _ (i := i) rfl
  -- Note: `driverHistoryAt = historyAt (.inl mainLedger)`; verify `mPrep driverHistoryAt = newReceipt`
  -- Wait: `historyFirst (.inl mainLedger) = mTrim driverHistoryAt = newReceipt` from `hHistView`!
  have hHistMainEq : historyFirst (.inl HistoryDemandLiveInputCm.mainLedger) = newReceipt := by
    have h1 : historyFirst (.inl HistoryDemandLiveInputCm.mainLedger) =
        NarrowHistoryRollCm.state seedFirst cBand sSetup isBand (jJob :: jsJob)
          olderPub frontPub [] [] provBand false (.inl HistoryDemandLiveInputCm.mainLedger) := rfl
    rw [h1, ← hHistView]
    change (CofinalHistoryJobsMountCm.loadedWith mRes rQueue)
      CofinalOversampleMainTrimCm.driverHistoryAt = newReceipt
    dsimp only [mRes]
    rw [loadedWith_preserve_nonRuntime _ _ hRtNeHistRec,
      CofinalHistoryResidentMountCm.aside _ true (fun i => (hTargetNeOther true i).2.1),
      CofinalHistoryResidentMountCm.aside _ false (fun i => (hTargetNeOther false i).2.1)]
    have hne : CofinalOversampleMainTrimCm.driverHistoryAt ≠ CofinalOversampleMainTrimCm.driverSignedAt := by nofun
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hne]
  have hTrimSrc : ∀ p,
      (p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
       p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
       p = CofinalWidePortsMountCm.savedAt) →
      mHist p = mRec p := by
    intro p hp
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
      intro i; have := hHistNeNonHist i; rcases hp with rfl | rfl | rfl <;> tauto
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
      intro b i; have := hTargetNeOther b i; rcases hp with rfl | rfl | rfl <;> tauto
    have hnotD : p ≠ CofinalOversampleMainTrimCm.driverSignedAt ∧
        p ≠ CofinalOversampleMainTrimCm.driverHistoryAt ∧
        p ≠ CofinalOversampleMainTrimCm.driverWideAt := by
      rcases hp with rfl | rfl | rfl <;> exact ⟨by nofun, by nofun, by nofun⟩
    dsimp only [mHist, mRes]
    rw [historyOut_preserve_nonHistory _ _ hnotH, loadedWith_preserve_nonRuntime _ _ hnotR,
      CofinalHistoryResidentMountCm.aside _ true (hnotT true),
      CofinalHistoryResidentMountCm.aside _ false (hnotT false)]
    simp [mTrim, CofinalOversampleMainTrimCm.installed, hnotD.1, hnotD.2.1, hnotD.2.2]
  have hPrepPorts := CofinalPrepareReceiptsCm.prepared_ports mWide xSurv
  have hPost : Stage2PrepPost mRec mPrep lo hi minRows rows.length numbered completed historyFirst := by
    refine ⟨?_, ?_, ?_, hHistAtPrep, ?_, ?_, ?_, hPrepPorts.2.2.2.2.2.1,
      hPrepPorts.2.2.2.2.2.2.1, hPrepPorts.2.2.2.2.2.2.2.1, hPrepPorts.2.2.2.2.2.2.2.2⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact hPrepPorts.1.trans hWideSigned
      · exact hPrepPorts.2.1.trans hWideStock
      · exact hPrepPorts.2.2.1.trans hWideQuota
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        exact hWideSigned
      · exact (hHistAtPrep (.inl HistoryDemandLiveInputCm.mainLedger)).trans hHistMainEq
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        exact hWideStock
    · refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        unfold mWide CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
        have hne1 : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ≠
            CofinalWidePortsMountCm.stampAt := by
          intro h; dsimp [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.stampAt,
            CofinalWidePortsMountCm.contextAt, WideDirectContextWireCm.stampAt] at h; cases h
        have hne2 : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ≠
            CofinalWidePortsMountCm.planAt := by
          intro h; dsimp [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.planAt,
            CofinalWidePortsMountCm.contextAt, WideEnumeratedContextWireCm.planAt] at h; cases h
        have hne3 : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ≠
            CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt := by
          intro h; dsimp [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.contextAt,
            WideDirectContextWireCm.geometryAt, WideDirectContextWireCm.rowsAt,
            CofinalFreshAuxCm.port, FreshAuxSetupFromGeometryCm.auxPort] at h; cases h
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_left rfl]
        exact hTrimSrc _ (Or.inl rfl)
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        unfold mWide CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
        have hne1 : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ≠
            CofinalWidePortsMountCm.stampAt := by
          intro h; dsimp [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.stampAt,
            CofinalWidePortsMountCm.contextAt, WideDirectContextWireCm.stampAt] at h; cases h
        have hne2 : CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ≠
            CofinalWidePortsMountCm.planAt := by
          intro h; dsimp [CofinalWidePortsMountCm.fieldAt, CofinalWidePortsMountCm.planAt,
            CofinalWidePortsMountCm.contextAt, WideEnumeratedContextWireCm.planAt] at h; cases h
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl]
        exact hTrimSrc _ (Or.inr (Or.inl rfl))
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        unfold mWide CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
        have hne1 : CofinalWidePortsMountCm.planAt ≠ CofinalWidePortsMountCm.stampAt := by nofun
        rw [ite_eq_right hne1, ite_eq_left rfl]
        exact hTrimSrc _ (Or.inr (Or.inr rfl))
      · dsimp only [mPrep]
        rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
        unfold mWide CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
        rw [ite_eq_left rfl]
    · intro pC
      dsimp only [mPrep]
      rw [prepared_preserve_other mWide xSurv (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
      dsimp only [mWide]
      rw [wide_installed_preserve_other mHist q.N rows.length (by nofun) (by nofun) (by nofun) (by nofun)]
      dsimp only [mHist]
      rw [historyOut_preserve_nonHistory _ _ (fun _ => by nofun)]
      dsimp only [mRes]
      rw [loadedWith_preserve_nonRuntime _ _ (fun _ => by nofun),
        CofinalHistoryResidentMountCm.aside _ true (fun _ => by nofun),
        CofinalHistoryResidentMountCm.aside _ false (fun _ => by nofun)]
      simp [mTrim, CofinalOversampleMainTrimCm.installed,
        CofinalOversampleMainTrimCm.driverSignedAt,
        CofinalOversampleMainTrimCm.driverHistoryAt,
        CofinalOversampleMainTrimCm.driverWideAt]
    · intro q' hq'
      have hqEq : saved q = saved q' := treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.1.trans (congrArg tape (survey_headers_eq_of_saved_eq lo hi hqEq).1)
    · intro q' hq'
      have hqEq : saved q = saved q' := treeIO_tape_inj (hRecSaved.symm.trans hq')
      exact hPrepPorts.2.2.2.2.1.trans (congrArg tape (survey_headers_eq_of_saved_eq lo hi hqEq).2)
  exact ⟨completed, cMain, numbered, mRec, mPrep, _, _, _,
    hRows, hIdx, hRecs, hPrinted, hNumOrd, hCert, hPaidRow, hSplit, hCovMain,
    rfl, rfl, hMainExec, hCont, hRecExec, hPickFits numbered hPrinted, hNoFactor,
    hTrimAndPrep, hPost⟩

end Stage2ConcreteExec

/-! ### Section 5. Explicit Stage-2 Work-Rate Bounds -/

section Stage2Rates

/-- `Rate 0` for `CofinalMainSignedContextCm.fare`. -/
theorem signedContext_fare_rate {X : ℕ → Type}
    (q : ∀ N, X N → Query) (key : ∀ N, X N → T) (lo hi : Cost X)
    (qN : ∀ N x, (q N x).N = N)
    (savedRate : Rate 0 (fun N x => width (saved (q N x))))
    (keyRate : Rate 0 (fun N x => width (key N x)))
    (loRate : Rate 0 (fun N x => (lo N x).size))
    (hiRate : Rate 0 (fun N x => (hi N x).size)) :
    Rate 0 (fun N x => CofinalMainSignedContextCm.fare (q N x) (key N x) (lo N x) (hi N x)) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [qN] using (Rate.bits (X := X))
  have boundsW : Rate 0 (fun N x => width (BandLowerDependenciesCm.bounds (lo N x) (hi N x))) :=
    pair_width_rate (num_width_rate loRate) (num_width_rate hiRate)
  have inW : Rate 0 (fun N x =>
      width (CofinalMainSignedContextCm.input (key N x)
        (BandLowerDependenciesCm.bounds (lo N x) (hi N x)) (saved (q N x)))) :=
    pair_width_rate keyRate (pair_width_rate boundsW savedRate)
  have outW : Rate 0 (fun N x =>
      width (CappedPrivateDescendantWalkCm.context (q N x).N (lo N x) (hi N x) (key N x) 0)) :=
    pair_width_rate (num_width_rate nBits)
      (pair_width_rate (pair_width_rate (Rate.c (width (num 0))) keyRate) boundsW)
  have hBill := bill_rate CofinalMainSignedContextCm.program
    (fun N x => CofinalMainSignedContextCm.input (key N x)
      (BandLowerDependenciesCm.bounds (lo N x) (hi N x)) (saved (q N x)))
    (fun N x => CappedPrivateDescendantWalkCm.context (q N x).N (lo N x) (hi N x) (key N x) 0)
    (fun _ _ => false) (fun _ _ => 45) inW outW (Rate.c 45)
  unfold CofinalMainSignedContextCm.fare
  simp only [TreeIO.tape_len]
  exact (((((((((Rate.c 3).left savedRate).add (Rate.c 4)).add (Rate.c 1)).add
    (((Rate.c 5).left boundsW).add (Rate.c 9))).add (Rate.c 1)).add
    (((Rate.c 5).left keyRate).add (Rate.c 9))).add (Rate.c 3)).add hBill)

/-- `Rate a` for `CappedPrivateDescendantBatchCm.loadPrice`. -/
theorem loadPrice_rate {X : ℕ → Type} {a : ℝ}
    (rows : ∀ N, X N → List (Row N))
    (srcRate : Rate a (fun N x => (CappedPrivateDescendantWalkCm.source (rows N x)).length)) :
    Rate a (fun N x => CappedPrivateDescendantBatchCm.loadPrice (rows N x)) := by
  refine (((Rate.c 4).left srcRate).add ((Rate.c 6).widen srcRate.sign)).mono
    (Eventually.of_forall fun N x => ?_)
  unfold CappedPrivateDescendantBatchCm.loadPrice
  omega

/-- `Rate 0` for `ScheduledPrivateDivisorReturnCm.price N j f clock .nil d` for any `d < N`. -/
theorem divisorReturn_price_rate {X : ℕ → Type}
    (j f clock : ∀ N, X N → List Cell) (d : Cost X)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ x : X N, d N x < N)
    (jRate : Rate 0 (fun N x => (j N x).length))
    (fRate : Rate 0 (fun N x => (f N x).length))
    (cRate : Rate 0 (fun N x => (clock N x).length)) :
    Rate 0 (fun N x =>
      ScheduledPrivateDivisorReturnCm.price N (j N x) (f N x) (clock N x) .nil (d N x)) := by
  have dBits : Rate 0 (fun N x => (d N x).size) :=
    Rate.bits.mono (hd.mono fun N hN x => Nat.size_le_size (hN x).le)
  have foundW : Rate 0 (fun N x => width (BitTape.Private.Capture.Slot.discovered .nil (d N x))) := by
    unfold BitTape.Private.Capture.Slot.discovered
    exact pair_width_rate (Rate.c (width (T.tag 2)))
      (pair_width_rate (num_width_rate dBits) (Rate.c (width (T.bit false))))
  have readC : Rate 0 (fun N x =>
      40 * width (BitTape.Private.Capture.Slot.discovered .nil (d N x)) + 30) :=
    ((Rate.c 40).left foundW).add (Rate.c 30)
  -- `Pair.cost` on `code`
  have hPair : Rate 0 (fun N x =>
      let found := BitTape.Private.Capture.Slot.discovered .nil (d N x)
      let token := TreeIO.token found
      Pair.cost token 0 (BitZGate.fuel code token 0 (readsCost found)) (d N x) 1) :=
    pair_cost_rate code
      (fun N x => TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil (d N x)))
      (fun _ _ => 0)
      (fun N x => readsCost (BitTape.Private.Capture.Slot.discovered .nil (d N x)))
      d (fun _ _ => 1)
      (token_size_rate foundW) (Rate.c (0 : ℕ).size)
      readC dBits (Rate.c (1 : ℕ).size)
  have hRet : Rate 0 (fun N x =>
      CompactFactorReturnCm.price N (j N x) (f N x) (clock N x) (some (d N x))) := by
    refine (((((Rate.c 20).left Rate.bits).add ((Rate.c 10).left jRate)).add
      ((Rate.c 10).left fRate)).add ((Rate.c 10).left cRate)).add (Rate.c 200) |>.mono ?_
    exact Eventually.of_forall fun N x => by
      unfold CompactFactorReturnCm.price
      have hpay : (Arena.payload N.size (some (d N x))).length = N.size := by
        rw [← CompactFactorReturnCm.payload_eq]
        simp [BitTape.Pick.Scalar.num, BitTape.Mod.Update.low_eq, BitTape.bits]
      simp only [hpay]
      omega
  unfold ScheduledPrivateDivisorReturnCm.price
  exact (((((hPair.add (Rate.c 1)).add (((Rate.c 3).left Rate.bits).add (Rate.c 4))).add
    (Rate.c 1)).add (((Rate.c 5).left Rate.bits).add (Rate.c 10))).add (Rate.c 1)).add hRet

/-- `Rate 0` for `CofinalHistoryResidentMountCm.block` work (`2 * InstalledSetupCopyCm.fee + 1`). -/
theorem history_resident_mount_work_rate {X : ℕ → Type}
    (m : ∀ N, X N → Store Tape Cell)
    (hLen : ∀ i : CofinalHistoryResidentMountCm.Setup,
      Rate 0 (fun N x => (m N x (CofinalHistoryResidentMountCm.source i)).length)) :
    Rate 0 (fun N x =>
      InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view (m N x)) + 1 +
      InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view (m N x))) := by
  have hList : ∀ l : List CofinalHistoryResidentMountCm.Setup,
      Rate 0 (fun N x => feeList (CofinalHistoryResidentMountCm.view (m N x)) l) := by
    intro l
    induction l with
    | nil => exact Rate.c 1
    | cons i rest ih =>
      exact ((((Rate.c 3).left (hLen i)).add (Rate.c 4)).add (Rate.c 1)).add ih
  have hFee : Rate 0 (fun N x => InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view (m N x))) :=
    hList all
  exact (hFee.add (Rate.c 1)).add hFee

/-- `Rate 0` for `widePortsMountWork` (`CofinalWidePortsMountCm.block` work). -/
theorem wide_ports_mount_work_rate {X : ℕ → Type}
    (m : ∀ N, X N → Store Tape Cell)
    (lo hi count : Cost X) (key : ∀ N, X N → T)
    (geoR : Rate 0 (fun N x => (m N x (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)).length))
    (rowR : Rate 0 (fun N x => (m N x (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)).length))
    (savR : Rate 0 (fun N x => (m N x CofinalWidePortsMountCm.savedAt).length))
    (loR : Rate 0 (fun N x => (lo N x).size))
    (hiR : Rate 0 (fun N x => (hi N x).size))
    (cntR : Rate 0 (fun N x => (count N x).size))
    (keyR : Rate 0 (fun N x => width (key N x))) :
    Rate 0 (fun N x => widePortsMountWork (m N x) N (lo N x) (hi N x) (count N x) (key N x)) := by
  have boundsW : Rate 0 (fun N x => width (BandLowerDependenciesCm.bounds (lo N x) (hi N x))) :=
    pair_width_rate (num_width_rate loR) (num_width_rate hiR)
  have entryW : Rate 0 (fun N x =>
      width (CappedPrivateDescendantWalkCm.context N (lo N x) (hi N x) (key N x) (count N x))) :=
    pair_width_rate (num_width_rate Rate.bits)
      (pair_width_rate (pair_width_rate (num_width_rate cntR) keyR) boundsW)
  have outW : Rate 0 (fun N x => width (WideDirectStampCm.stamps (count N x) N)) := by
    unfold WideDirectStampCm.stamps
    exact pair_width_rate (Rate.c (width (num 1)))
      (num_width_rate
        ((cntR.add Rate.bits).add (Rate.c 4) |>.mono (Eventually.of_forall fun N x => by
          unfold WideAuxJobInputCm.origin
          exact Nat.size_le.mpr (by
            have h1 := Nat.lt_size_self (count N x)
            have h2 := Nat.lt_size_self N
            have hpow1 : 2 ^ (count N x).size ≤ 2 ^ ((count N x).size + N.size + 2) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hpow2 : 2 ^ N.size ≤ 2 ^ ((count N x).size + N.size + 2) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hpow3 : 2 ^ ((count N x).size + N.size + 2) * 4 =
                2 ^ ((count N x).size + N.size + 4) := by
              rw [show (count N x).size + N.size + 4 = ((count N x).size + N.size + 2) + 2 by omega,
                pow_add]; ring
            omega))))
  have feeR : Rate 0 (fun N x => WideDirectStampCm.fee (count N x) N + 12) := by
    unfold WideDirectStampCm.fee
    exact ((((Rate.c 20).left cntR).add ((Rate.c 180).left Rate.bits)).add (Rate.c 262)).mono
      (Eventually.of_forall fun N x => by omega)
  have hBill := bill_rate WideDirectStampCm.fromPrivateProgram
    (fun N x => CappedPrivateDescendantWalkCm.context N (lo N x) (hi N x) (key N x) (count N x))
    (fun N x => WideDirectStampCm.stamps (count N x) N)
    (fun _ _ => true) (fun N x => WideDirectStampCm.fee (count N x) N + 12)
    entryW outW feeR
  have hStampR : Rate 0 (fun N x =>
      CofinalWidePortsMountCm.stampFee
        (CappedPrivateDescendantWalkCm.context N (lo N x) (hi N x) (key N x) (count N x))
        (WideDirectStampCm.stamps (count N x) N) (count N x) N) := by
    refine ((((Rate.c 3).left entryW).add (Rate.c 11)).add hBill).mono
      (Eventually.of_forall fun N x => by
        unfold CofinalWidePortsMountCm.stampFee
        simp only [TreeIO.tape_len]
        omega)
  unfold widePortsMountWork
  exact (((((((((Rate.c 3).left geoR).add (Rate.c 4)).add (Rate.c 1)).add
    (((Rate.c 3).left rowR).add (Rate.c 4))).add (Rate.c 1)).add
    (((Rate.c 3).left savR).add (Rate.c 4))).add (Rate.c 1)).add hStampR)

/-- `Rate 0` for `CofinalPublicReceiptCostCm.surveyWork`. -/
theorem survey_work_rate {X : ℕ → Type}
    (xSurv : ∀ N, X N → CofinalWinningSurveyHeadersCm.Input)
    (qN : ∀ N x, (xSurv N x).plan.N = N)
    (savR : Rate 0 (fun N x => width (ProbePlanNumbersCm.saved (xSurv N x).plan)))
    (loR : Rate 0 (fun N x => (xSurv N x).firstLo.size))
    (hiR : Rate 0 (fun N x => (xSurv N x).firstHi.size)) :
    Rate 0 (fun N x => CofinalPublicReceiptCostCm.surveyWork (xSurv N x)) := by
  have hTime : Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
    apply (Rate.bits.pow 2).mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 83 / 100) (by norm_num)] with N deg
    intro _
    unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hStockBits : Rate 0 (fun N x => (CofinalWinningSurveyHeadersCm.stock (xSurv N x)).size) := by
    apply (((Rate.c 2000).left hTime).add (Rate.c 4)).mono
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ x
    unfold CofinalWinningSurveyHeadersCm.stock
    rw [qN N x, FifthOwnRationalPopulation.rationalCutoff]
    have hsize : (2 ^ FifthOwnRationalPopulation.rationalBits N).size ≤
        FifthOwnRationalPopulation.rationalBits N + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hceil : FifthOwnRationalPopulation.rationalBits N ≤
        2000 * FifthWindowCase.timeBits N + 2 := by
      unfold FifthOwnRationalPopulation.rationalBits
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 83 / 100)]
      have hnn : (0 : ℝ) ≤ FifthWindowCase.timeBits N := Nat.cast_nonneg _
      push_cast; linarith
    omega
  have hCutBits : Rate 0 (fun N x => (ProbePlanNumbersCm.cutoff (xSurv N x).plan).size) := by
    apply (((Rate.c 4).left hTime).add (Rate.c 2)).mono
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ x
    unfold ProbePlanNumbersCm.cutoff ScheduledThresholdCm.cutoff
    have hle := ScheduledThresholdCm.exponent_le (xSurv N x).plan.N (xSurv N x).plan.a
      (xSurv N x).plan.b (xSurv N x).plan.denominator (xSurv N x).plan.bounded
    rw [qN N x] at hle ⊢
    have hsize : (2 ^ ScheduledThresholdCm.exponent N (xSurv N x).plan.a
        (xSurv N x).plan.b).size ≤
        ScheduledThresholdCm.exponent N (xSurv N x).plan.a (xSurv N x).plan.b + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega
  have bndW : Rate 0 (fun N x =>
      width (BandLowerDependenciesCm.bounds (xSurv N x).firstLo (xSurv N x).firstHi)) :=
    pair_width_rate (num_width_rate loR) (num_width_rate hiR)
  have inW : Rate 0 (fun N x => width (CofinalWinningSurveyHeadersCm.input (xSurv N x))) :=
    pair_width_rate savR bndW
  have wideW : Rate 0 (fun N x => width (CofinalWinningSurveyHeadersCm.wide (xSurv N x))) := by
    unfold CofinalWinningSurveyHeadersCm.wide BitTape.Packing.Survey.state
    exact pair_width_rate (Rate.c (width (num 0)))
      (pair_width_rate (Rate.c (width (num 0)))
        (pair_width_rate (num_width_rate hiR) (num_width_rate hStockBits)))
  have maskW : Rate 0 (fun N x => width (CofinalWinningSurveyHeadersCm.mask (xSurv N x))) := by
    unfold CofinalWinningSurveyHeadersCm.mask BitTape.Packing.Survey.state
    exact pair_width_rate (Rate.c (width (num 0)))
      (pair_width_rate (Rate.c (width (num 0)))
        (pair_width_rate (num_width_rate hCutBits) (num_width_rate hStockBits)))
  have outW : Rate 0 (fun N x => width (CofinalWinningSurveyHeadersCm.output (xSurv N x))) :=
    pair_width_rate wideW maskW
  have hSteps : Rate 0 (fun N x =>
      (CofinalWinningSurveyHeadersCm.room (xSurv N x) + 2) ^
        BitYSeed.exp fast + 2) :=
    ((inW.add (Rate.c 2)).pow (BitYSeed.exp fast)).add (Rate.c 2)
  have hBill : Rate 0 (fun N x => CofinalWinningSurveyHeadersCm.bill (xSurv N x)) :=
    bill_rate CofinalWinningSurveyHeadersCm.program
      (fun N x => CofinalWinningSurveyHeadersCm.input (xSurv N x))
      (fun N x => CofinalWinningSurveyHeadersCm.output (xSurv N x))
      (fun _ _ => false)
      (fun N x => (CofinalWinningSurveyHeadersCm.room (xSurv N x) + 2) ^ BitYSeed.exp fast + 2)
      inW outW hSteps
  have hProjF : Rate 0 (fun N x =>
      ResidentTreeProjectionCm.fee [false] (CofinalWinningSurveyHeadersCm.output (xSurv N x))) := by
    have hSubW : Rate 0 (fun N x =>
        width (RunBandPlanCm.follow [false] (CofinalWinningSurveyHeadersCm.output (xSurv N x)))) := by
      simpa [RunBandPlanCm.follow, CofinalWinningSurveyHeadersCm.output, T.left] using wideW
    have hProjBill := bill_rate (RunBandPlanCm.select [false])
      (fun N x => CofinalWinningSurveyHeadersCm.output (xSurv N x))
      (fun N x => RunBandPlanCm.follow [false] (CofinalWinningSurveyHeadersCm.output (xSurv N x)))
      (fun _ _ => false) (fun _ _ => RunBandPlanCm.selectFee [false])
      outW hSubW (Rate.c _)
    unfold ResidentTreeProjectionCm.fee
    exact (((((((((Rate.c 3).left outW).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add
      (Rate.c 1)).add hProjBill).add (Rate.c 1)).add (((Rate.c 4).left hSubW).add (Rate.c 7)))
  have hProjT : Rate 0 (fun N x =>
      ResidentTreeProjectionCm.fee [true] (CofinalWinningSurveyHeadersCm.output (xSurv N x))) := by
    have hSubW : Rate 0 (fun N x =>
        width (RunBandPlanCm.follow [true] (CofinalWinningSurveyHeadersCm.output (xSurv N x)))) := by
      simpa [RunBandPlanCm.follow, CofinalWinningSurveyHeadersCm.output, T.right] using maskW
    have hProjBill := bill_rate (RunBandPlanCm.select [true])
      (fun N x => CofinalWinningSurveyHeadersCm.output (xSurv N x))
      (fun N x => RunBandPlanCm.follow [true] (CofinalWinningSurveyHeadersCm.output (xSurv N x)))
      (fun _ _ => false) (fun _ _ => RunBandPlanCm.selectFee [true])
      outW hSubW (Rate.c _)
    unfold ResidentTreeProjectionCm.fee
    exact (((((((((Rate.c 3).left outW).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add
      (Rate.c 1)).add hProjBill).add (Rate.c 1)).add (((Rate.c 4).left hSubW).add (Rate.c 7)))
  have hPairFee : Rate 0 (fun N x => TreeTapePairCm.fee (ProbePlanNumbersCm.saved (xSurv N x).plan)) := by
    unfold TreeTapePairCm.fee
    exact (((((Rate.c 2).left savR).add (Rate.c 2)).add (Rate.c 1)).add (Rate.c 1))
  unfold CofinalPublicReceiptCostCm.surveyWork
  exact (((((((((((((((Rate.c 3).left savR).add (Rate.c 4)).add (Rate.c 1)).add
    (((Rate.c 3).left bndW).add (Rate.c 4))).add (Rate.c 1)).add hPairFee).add
    (Rate.c 1)).add (Rate.c 1)).add (Rate.c 1)).add hBill).add (Rate.c 1)).add hProjF).add
    (Rate.c 1)).add hProjT).add (Rate.c 1) |>.add (outW.add (Rate.c 2))

/-- Combined Stage-2 work-rate bound at `Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)`
for `wMain + wRec + scanFee + divisorReturnPrice + wPrep` (using `CofinalPaidMainSchedulerCm`,
`CofinalPublicReceiptCostCm`, and `Wave3GConcreteStages23ExecCm`), ready to plug directly
into `Wave3GConcreteGoldenStages23Cm.golden_stages23_rates_fit_publicBudget`. -/
theorem stage2_total_work_rate_col {X : ℕ → Type} (column : Parameters) (margin : ℚ)
    (hBpos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ))
    (hmp : 0 < (margin : ℝ))
    (jobs : ∀ N, X N → MainResidentFloorHybridRateCm.Job N)
    (sameFloor : ∀ N x, (jobs N x).plan.floor = B column)
    {span stack height : Cost X}
    (U : Rate 0 span) (W : Rate 0 stack) (H : Rate 0 height)
    (setup : Rate 0 (fun N x => MainResidentFloorHybridRateCm.prep (jobs N x)))
    {resident context load rowCount rowSum : Cost X}
    (residentRate : Rate 0 resident)
    (contextRate : Rate 0 context)
    (loadRate : Rate ((B column : ℝ) + (margin : ℝ) / 2) load)
    (countRate : Rate ((B column : ℝ) + (margin : ℝ) / 2) rowCount)
    (sumBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowSum N x ≤ rowCount N x *
        (MainResidentFloorWorkCm.fare (jobs N x).plan (jobs N x).field (jobs N x).slope
          (jobs N x).budget (jobs N x).level (span N x) (stack N x) (height N x) +
          fixed (stack N x) (height N x)))
    (mRec : ∀ N, X N → Store Tape Cell)
    (lo hi M minRows : Cost X)
    (rs : ∀ N, X N → List (Record N))
    (ss : ∀ N, X N → List (ReachedRow N))
    (minRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) minRows)
    (rawRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (rs N x)).length))
    (signedRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      (batch (ReachedRow.output 0 (lo N x) (hi N x)) (ss N x)).length))
    (receiptRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      (batch (ReachedRow.receipt (lo N x) (hi N x)) (ss N x)).length))
    (rsLenRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (rs N x).length))
    (ssLenRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x => (ss N x).length))
    (oldSignedRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (mRec N x CofinalOversampleMainTrimCm.driverSignedAt).length))
    (oldHistRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (mRec N x CofinalOversampleMainTrimCm.driverHistoryAt).length))
    (oldWideRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => (mRec N x CofinalOversampleMainTrimCm.driverWideAt).length))
    (widthRate : Rate 0 M)
    (feeA feeB feeC signedLen stockLen quotaLen : Cost X)
    (feeARate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) feeA)
    (feeBRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) feeB)
    (feeCRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) feeC)
    (prepSignedRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) signedLen)
    (prepStockRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) stockLen)
    (prepQuotaRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) quotaLen)
    (jCell fCell cCell : ∀ N, X N → List Cell) (d : Cost X)
    (hd : ∀ᶠ N : ℕ in atTop, ∀ x : X N, d N x < N)
    (jRate : Rate 0 (fun N x => (jCell N x).length))
    (fRate : Rate 0 (fun N x => (fCell N x).length))
    (cRate : Rate 0 (fun N x => (cCell N x).length)) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x) +
      CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 (lo N x) (hi N x)) (ss N x)).length
        (batch (ReachedRow.receipt (lo N x) (hi N x)) (ss N x)).length (ss N x).length (M N x) +
      MainReachedFactorReturnCm.scanFee (lo N x) (hi N x) (M N x) (rs N x) +
      ScheduledPrivateDivisorReturnCm.price N (jCell N x) (fCell N x) (cCell N x) .nil (d N x) +
      (CofinalOversampleMainTrimCm.work (mRec N x) (lo N x) (hi N x) (M N x) (minRows N x)
        (rs N x) (ss N x) + 1 +
       CofinalPublicReceiptCostCm.preparedWork (feeA N x) (feeB N x) (feeC N x)
        (signedLen N x) (stockLen N x) (quotaLen N x))) := by
  have hB0 : (0 : ℝ) ≤ (B column : ℝ) := by push_cast at hBpos; linarith
  have hTar0 : (0 : ℝ) ≤ 2 * (B column : ℝ) + (margin : ℝ) / 2 := by linarith
  have hRowExact := MainResidentFloorHybridRateCm.exact_rate (jobs := jobs)
    hBpos sameFloor U W H setup
  have hRowB : Rate (B column : ℝ) (fun N x =>
      let job := jobs N x
      MainResidentFloorWorkCm.fare job.plan job.field job.slope job.budget job.level
        (span N x) (stack N x) (height N x) + fixed (stack N x) (height N x)) :=
    hRowExact.widen (by push_cast; linarith)
  have hRowSum : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) rowSum := by
    have hmul := (countRate.mul hRowB).mono sumBound
    have heq : (B column : ℝ) + (margin : ℝ) / 2 + (B column : ℝ) =
        2 * (B column : ℝ) + (margin : ℝ) / 2 := by ring
    rwa [heq] at hmul
  have hMain : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x)) := by
    have hSched := CofinalPaidMainSchedulerCm.rate
      (opening := fun _ _ => 0)
      ((Rate.c 0).widen hTar0) (residentRate.widen hTar0) (contextRate.widen hTar0)
      (loadRate.widen (by linarith)) hRowSum
    exact hSched.mono (Eventually.of_forall fun N x => by
      unfold Wave3GConcreteStages23ExecCm.mainRestWork CofinalPaidMainSchedulerCm.price; omega)
  obtain ⟨hRec, hPrep⟩ := Wave3GConcreteStages23ExecCm.stage2_postMain_rates
    signedRate receiptRate ssLenRate widthRate
    feeARate feeBRate feeCRate prepSignedRate prepStockRate prepQuotaRate
  have hScan := Wave3GConcreteStages23ExecCm.stage2_scanFee_rate lo hi M rs rawRate rsLenRate widthRate
  have hDiv := (divisorReturn_price_rate jCell fCell cCell d hd jRate fRate cRate).widen hTar0
  have hTrim := Wave3GConcreteStages23ExecCm.stage2_trim_work_rate mRec lo hi M minRows rs ss
    minRate rawRate signedRate receiptRate rsLenRate ssLenRate
    oldSignedRate oldHistRate oldWideRate widthRate
  exact (((hMain.add hRec).add hScan).add hDiv).add
    ((hTrim.add ((Rate.c 1).widen hTar0)).add hPrep)

/-- Unconditional oversampled room-rate bound for Stage 2 under `IdealFloorData` hypotheses
(no gap assumption between `B privateRates` and `B column`): proves
`Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)` with strict inequality
`2 * (B privateRates : ℝ) + (z : ℝ) / 2 < CofinalScheduledWinsCm.coefficient k`. -/
theorem stage2_total_work_rate_oversampled {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : Room target g) (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    (jobs : ∀ N, X N → MainResidentFloorHybridRateCm.Job N)
    (sameFloor : ∀ N x, (jobs N x).plan.floor = B column)
    {span stack height : Cost X}
    (U : Rate 0 span) (W : Rate 0 stack) (H : Rate 0 height)
    (setup : Rate 0 (fun N x => MainResidentFloorHybridRateCm.prep (jobs N x)))
    {resident context load rowCount rowSum : Cost X}
    (residentRate : Rate 0 resident)
    (contextRate : Rate 0 context)
    (loadRate : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) load)
    (countBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowCount N x ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
    (sumBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowSum N x ≤ rowCount N x *
        (MainResidentFloorWorkCm.fare (jobs N x).plan (jobs N x).field (jobs N x).slope
          (jobs N x).budget (jobs N x).level (span N x) (stack N x) (height N x) +
          fixed (stack N x) (height N x)))
    (wRec wScan wDiv wPrep : Cost X)
    (rRec : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wRec)
    (rScan : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wScan)
    (rDiv : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wDiv)
    (rPrep : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wPrep) :
    2 * (B privateRates : ℝ) + (z : ℝ) / 2 < CofinalScheduledWinsCm.coefficient k ∧
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x) + wRec N x + wScan N x + wDiv N x + wPrep N x) := by
  obtain ⟨_, hPrivHalfLt, _, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock
  obtain ⟨hlow, _, _, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBpos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hTar0 : (0 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hZ : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCountR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) rowCount := by
    have h1 : Rate (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)) rowCount :=
      (RetimedMainFloorSharpRateCm.units_rate hCeilPos).mono countBound
    refine h1.widen ?_
    push_cast; rw [hZ]
  have hRowExact := MainResidentFloorHybridRateCm.exact_rate (jobs := jobs)
    hBpos sameFloor U W H setup
  have hRowB : Rate (B privateRates : ℝ) (fun N x =>
      let job := jobs N x
      MainResidentFloorWorkCm.fare job.plan job.field job.slope job.budget job.level
        (span N x) (stack N x) (height N x) + fixed (stack N x) (height N x)) :=
    hRowExact.widen (by
      push_cast
      change (value column.base : ℝ) - 1 / 100000 ≤ (value privateRates.base : ℝ)
      linarith [marginBase])
  have hRowSum : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) rowSum := by
    have hmul := (hCountR.mul hRowB).mono sumBound
    have heq : (B privateRates : ℝ) + (z : ℝ) / 2 + (B privateRates : ℝ) =
        2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by ring
    rwa [heq] at hmul
  have hMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x)) := by
    have hSched := CofinalPaidMainSchedulerCm.rate
      (opening := fun _ _ => 0)
      ((Rate.c 0).widen hTar0) (residentRate.widen hTar0) (contextRate.widen hTar0)
      (loadRate.widen (by linarith)) hRowSum
    exact hSched.mono (Eventually.of_forall fun N x => by
      unfold Wave3GConcreteStages23ExecCm.mainRestWork CofinalPaidMainSchedulerCm.price; omega)
  exact ⟨hPrivHalfLt, (((hMain.add rRec).add rScan).add rDiv).add rPrep⟩

end Stage2Rates

/-! ### Section 6. Stage-2 Fibre Replay Corollary -/

section Stage2FibreReplay

private theorem frame_tag_of_outcome {N : ℕ} (lo hi i : ℕ) (o : MainInternalChildLoop.Outcome N PrivateWordProduct.Records) :
    (frame lo hi (i, o)).left.right.left =
      match o with
      | .failed => T.tag 0
      | .row _ => T.tag 1
      | .factor _ _ => T.tag 2 := by
  unfold frame PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output
  cases o <;> rfl

/-- If two lists of `Record N` project to the same `frame lo hi` receipts, they have
identical `MainOutcomeBitsCm.flags` and identical `MainFactorPickCm.first = none` status. -/
theorem flags_and_no_factor_of_map_frame_eq {N : ℕ} (lo hi : ℕ) :
    ∀ (rsA rsT : List (Record N)),
      rsA.map (frame lo hi) = rsT.map (frame lo hi) →
      MainOutcomeBitsCm.flags rsA = MainOutcomeBitsCm.flags rsT ∧
      (MainFactorPickCm.first rsA = none → MainFactorPickCm.first rsT = none)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (iA, oA) :: rsA, (iT, oT) :: rsT, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨hflTail, hnfTail⟩ := flags_and_no_factor_of_map_frame_eq lo hi rsA rsT htail
    have htag : (frame lo hi (iA, oA)).left.right.left = (frame lo hi (iT, oT)).left.right.left :=
      congrArg (fun t => t.left.right.left) hhead
    rw [frame_tag_of_outcome, frame_tag_of_outcome] at htag
    have hEqBool : MainOutcomeBitsCm.successful oA = MainOutcomeBitsCm.successful oT := by
      cases oA <;> cases oT <;> simp [MainOutcomeBitsCm.successful, T.tag] at htag ⊢
    refine ⟨?_, ?_⟩
    · simp only [MainOutcomeBitsCm.flags, List.map_cons]
      rw [hEqBool]
      exact congrArg (MainOutcomeBitsCm.successful oT :: ·) hflTail
    · intro hnfA
      cases oA with
      | factor _ _ => simp [MainFactorPickCm.first, MainFactorPickCm.pick] at hnfA
      | failed =>
        cases oT with
        | factor _ _ => simp [T.tag] at htag
        | failed =>
          simp only [MainFactorPickCm.first] at hnfA ⊢
          exact hnfTail hnfA
        | row _ => simp [T.tag] at htag
      | row _ =>
        cases oT with
        | factor _ _ => simp [T.tag] at htag
        | failed => simp [T.tag] at htag
        | row _ =>
          simp only [MainFactorPickCm.first] at hnfA ⊢
          exact hnfTail hnfA

private theorem batch_picked_receipt_eq {N : ℕ} (lo hi cap : ℕ)
    (ssA ssT : List (ReachedRow N)) (fl : List Bool)
    (hrec : ssA.map (ReachedRow.receipt lo hi) = ssT.map (ReachedRow.receipt lo hi)) :
    batch (ReachedRow.receipt lo hi ∘ Prod.fst) (((ssA.zip fl).filter Prod.snd).take cap) =
    batch (ReachedRow.receipt lo hi ∘ Prod.fst) (((ssT.zip fl).filter Prod.snd).take cap) := by
  have haux : ∀ (xs ys : List (ReachedRow N)) (bs : List Bool) (c : ℕ),
      xs.map (ReachedRow.receipt lo hi) = ys.map (ReachedRow.receipt lo hi) →
      (((xs.zip bs).filter Prod.snd).take c).map (ReachedRow.receipt lo hi ∘ Prod.fst) =
      (((ys.zip bs).filter Prod.snd).take c).map (ReachedRow.receipt lo hi ∘ Prod.fst) := by
    intro xs
    induction xs with
    | nil =>
      intro ys bs c h
      cases ys with
      | nil => rfl
      | cons _ _ => cases h
    | cons x xs ih =>
      intro ys bs c h
      cases ys with
      | nil => cases h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        cases bs with
        | nil => simp
        | cons b bs =>
          cases b with
          | false =>
            simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
            exact ih ys bs c h.2
          | true =>
            simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte]
            cases c with
            | zero => simp
            | succ c' =>
              simp only [List.take_succ_cons, List.map_cons, Function.comp_apply, h.1]
              exact congrArg (ReachedRow.receipt lo hi y :: ·) (ih ys bs c' h.2)
  have hbf : ∀ {α : Type} (g : α → T) (xs : List α),
      batch g xs = (xs.map g).flatMap Packing.segment := fun g xs => by
    unfold batch; rw [List.flatMap_map]
  rw [hbf, hbf, haux ssA ssT fl cap hrec]

/-- Stage-2 fibre replay corollary: for any fibre member `t : Fibre start (endpointClasses start draws)`,
replaying `mainRest` + `receipt` + `trim` + `prepareReceipts` on `outPreludeT` with the exact same
post-setup coin stream `afterWideProbe`:
1. consumes the **exact same coins** `cMain`,
2. produces identical `receipts`, identical `MainOutcomeBitsCm.flags`, and `MainFactorPickCm.first = none`,
3. yields identical Wide/Narrow demand ports (`driverHistoryAt`, `driverWideAt`, `stockReceipt`,
   `solverQuota`, `fieldAt`, `planAt`, `stampAt`) on `mPrepT` as on `mPrepA`, and
4. aligns the trimmed signed rows (`(((completedT.zip flags).filter Prod.snd).take (2 * minRows)).map Prod.fst`)
   as a `Sublist` of `completedT` compatible with `Wave3GConcreteTrimmedAlignmentCm.PreTrimSource`. -/
theorem stage2_fibre_replay
    {u v rawLen k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v) (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
      (classEquiv.symm startClass) (fun i => classEquiv.symm (draws i))
      CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : RamifiedTranslation.A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ)
    (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (t : Fibre startClass (endpointClasses startClass draws)) :
    ∃ hT,
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm startClass) (fun i => classEquiv.symm (t i).val)
        CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hT, afterA) ∧
      ReachedNarrowCRTPrivatePrefixCm.observed hT = ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
      ∀ (rowsT : List (Row q.N)),
        (hqN ▸ rowsT : List (Row (u * v))).map
          (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
        (∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N) →
        ∀ (startStore : Store Compact.Stack Cell)
          (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
          (keyWorkT : ℕ),
          CofinalMainSignedSchedulerCm.admitted
            (peek (overlay link (mainStart startStore) outPreludeT)) = true →
          CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart startStore) outPreludeT)
            (CofinalMainSignedContextCm.start outPreludeT a.key lo hi []) keyWorkT →
          outPreludeT savedPlanPort = tape (saved q) →
          outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
            (PrivateArchiveCapCm.stream (rowsT.map fun row =>
              FullPrivateParityCm.augmented row.retained)).reverse →
          (∀ completedT : List (ReachedRow q.N),
              completedT.map ReachedRow.row = rowsT →
              completedT.map ReachedRow.index = List.range' 0 rowsT.length →
              completedT.map (ReachedRow.receipt lo hi) = receipts →
              MainReceiptProjectionCm.fits lo hi M completedT) →
          (∀ outMainT : Store CofinalMainSignedSchedulerCm.Tape Cell,
              let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
              mST (.inr CofinalMainReceiptMountCm.historyAt) = [] ∧
              mST (.inr CofinalMainReceiptMountCm.wideAt) = [] ∧
              mST CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows) →
          ∀ (mPrepT : Store Tape Cell)
            (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell),
            (∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
              completedT.map ReachedRow.row = rowsT →
              completedT.map (ReachedRow.receipt lo hi) = receipts →
              receipts = numberedT.map (frame lo hi) →
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
              let mRecT := overlay receipt mST
                (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
                  (batch (ReachedRow.receipt lo hi) completedT).reverse)
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
              mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
              (∃ wPrepT,
                (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                  mRecT mPrepT [] wPrepT ∧
                Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)) →
            ∃ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N))
              (mRecT : Store Tape Cell) (wMainT wRecT wPrepT : ℕ),
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              mainRest.Exec (overlay link (mainStart startStore) outPreludeT) outMainT cMain wMainT ∧
              canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT)) = true ∧
              (receipt.subcall CofinalMainReceiptMountCm.block).Exec
                (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT) mRecT wRecT ∧
              (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                mRecT mPrepT [] wPrepT ∧
              completedT.map (ReachedRow.receipt lo hi) = receipts ∧
              MainOutcomeBitsCm.flags numberedT = MainOutcomeBitsCm.flags numberedA ∧
              MainFactorPickCm.first numberedT = none ∧
              mPrepT CofinalOversampleMainTrimCm.driverHistoryAt =
                mPrepA CofinalOversampleMainTrimCm.driverHistoryAt ∧
              mPrepT CofinalOversampleMainTrimCm.driverWideAt =
                mPrepA CofinalOversampleMainTrimCm.driverWideAt ∧
              mPrepT CofinalPrepareReceiptsCm.stockReceipt =
                mPrepA CofinalPrepareReceiptsCm.stockReceipt ∧
              mPrepT CofinalPrepareReceiptsCm.solverQuota =
                mPrepA CofinalPrepareReceiptsCm.solverQuota ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) ∧
              mPrepT CofinalWidePortsMountCm.planAt = mPrepA CofinalWidePortsMountCm.planAt ∧
              mPrepT CofinalWidePortsMountCm.stampAt = mPrepA CofinalWidePortsMountCm.stampAt ∧
              ((((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take
                (2 * minRows)).map Prod.fst).Sublist completedT ∧
              (∀ (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap (hqN ▸ completedT))
                  (l : PrivateMixedDriverTailCm.Ledger (u * v)),
                l.original.Sublist
                  ((((((hqN ▸ completedT : List (ReachedRow (u * v))).zip
                    (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows)).map Prod.fst)) →
                Nonempty (ReachedNarrowCRTSelectionCm.Aligned startClass t
                  (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap src.flags) l)) := by
  rcases q with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  revert hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hCapA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA
  revert qN
  rintro _ rfl hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA hCapA
  obtain ⟨hT, hreadT, hobsT, _, hAgree⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
      rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot cap lo hi c a rowsA hCapA t
  refine ⟨hT, hreadT, hobsT, ?_⟩
  intro rowsT hCapT hFitT startStore outPreludeT keyWorkT hLiveT hKeyT hPlanT hSavedRowsT
    hRecFitsT hEmptyRecT mPrepT historyFirstT hPrepStepT
  obtain ⟨hPubRows, hReaderEq⟩ := hAgree rowsT hCapT
  have hLenRows : rowsT.length = rowsA.length := hPubRows.length_eq.symm
  have hObsT : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsT).read afterWideProbe =
      some (receipts, tailMain) := by
    rw [← hReaderEq]; exact hObsA
  obtain ⟨completedT, cMainT, numberedT, hRowsT, hIdxT, hRecsT, hPrintedT, _, _, _,
    hSplitT, hMainExecT, hContT⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec mounted ready paid inputFits outputFits
      startStore outPreludeT hLiveT lo hi [] hKeyT hPlanT hFitT hSavedRowsT hObsT
  simp only [List.append_nil] at hMainExecT hContT
  -- Exact same consumed coins `cMainT = cMain`
  have hcMainEq : cMainT = cMain := by
    have h := hSplitT.symm.trans hSplitA
    simpa using h
  subst hcMainEq
  -- Identical flags and no-factor status
  obtain ⟨hFlagsEq, hNoFacImpl⟩ := flags_and_no_factor_of_map_frame_eq lo hi numberedA numberedT
    (hPrintedA.symm.trans hPrintedT)
  have hNoFacT : MainFactorPickCm.first numberedT = none := hNoFacImpl hNoFactorA
  -- Receipt mount on `outMainT`
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeT (u * v) lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
  obtain ⟨hEmptyHT, hEmptyWT, _⟩ := hEmptyRecT outMainT
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt := by
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    exact dite_eq_right (by rintro ⟨i, h⟩; cases h)
  have hSavedST : mST (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completedT).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart startStore)
      outMainT (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  obtain ⟨hRecExecT, _, _, _⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mST lo hi M completedT
      hSavedST hEmptyHT hEmptyWT (hRecFitsT completedT hRowsT hIdxT hRecsT)
  let mRecT := overlay receipt mST
    (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
      (batch (ReachedRow.receipt lo hi) completedT).reverse)
  obtain ⟨hGeoEq, hRowEq, hSavEq, wPrepT, hPrepExecT, hPostT⟩ :=
    hPrepStepT completedT numberedT hRowsT hRecsT hPrintedT
  -- Compare demand ports on `mPrepT` vs `mPrepA`
  have hRecPairEq : completedA.map (ReachedRow.receipt lo hi) =
      completedT.map (ReachedRow.receipt lo hi) := hRecsA.trans hRecsT.symm
  have hBatchRecEq :
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows))).reverse =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows))).reverse := by
    rw [← hFlagsEq]
    exact congrArg List.reverse
      (batch_picked_receipt_eq lo hi (2 * minRows) completedT completedA
        (MainOutcomeBitsCm.flags numberedA) hRecPairEq.symm)
  refine ⟨completedT, numberedT, mRecT, _, _, wPrepT,
    hMainExecT, hContT, hRecExecT, hPrepExecT, hRecsT, hFlagsEq.symm, hNoFacT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows),
    ?_⟩
  · rw [hPostT.driver_receipts_eq.2.1, hPostA.driver_receipts_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.driver_receipts_eq.2.2, hPostA.driver_receipts_eq.2.2]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.1, hPostA.picked_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.2, hPostA.picked_eq.2.2]
  · rw [hPostT.wide_ports_eq.1, hPostA.wide_ports_eq.1]; exact hGeoEq
  · rw [hPostT.wide_ports_eq.2.1, hPostA.wide_ports_eq.2.1]; exact hRowEq
  · rw [hPostT.wide_ports_eq.2.2.1, hPostA.wide_ports_eq.2.2.1]; exact hSavEq
  · rw [hPostT.wide_ports_eq.2.2.2, hPostA.wide_ports_eq.2.2.2, hLenRows]
  · intro src l hlsub
    have hsub := hlsub.trans
      (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows))
    exact ⟨Wave3GConcreteTrimmedAlignmentCm.aligned_of_sublist src src.flags rfl l hsub⟩

end Stage2FibreReplay

end Wave3GConcreteGoldenStage2InstCm

#print axioms Wave3GConcreteGoldenStage2InstCm.rootDepthCap_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.root_depth_le_cap
#print axioms Wave3GConcreteGoldenStage2InstCm.readRows_depth_le
#print axioms Wave3GConcreteGoldenStage2InstCm.readRows_depth_fits_publicBudget_eventual
#print axioms Wave3GConcreteGoldenStage2InstCm.screens_complete_has_witness
#print axioms Wave3GConcreteGoldenStage2InstCm.concreteMainJobOf
#print axioms Wave3GConcreteGoldenStage2InstCm.concreteMainJobOf_eventual
#print axioms Wave3GConcreteGoldenStage2InstCm.readRows_key_irrelevant
#print axioms Wave3GConcreteGoldenStage2InstCm.wide_ports_mount_exec
#print axioms Wave3GConcreteGoldenStage2InstCm.stage2_concrete_exec
#print axioms Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.loadPrice_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.divisorReturn_price_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.history_resident_mount_work_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.wide_ports_mount_work_rate
#print axioms Wave3GConcreteGoldenStage2InstCm.stage2_total_work_rate_col
#print axioms Wave3GConcreteGoldenStage2InstCm.stage2_total_work_rate_oversampled
#print axioms Wave3GConcreteGoldenStage2InstCm.flags_and_no_factor_of_map_frame_eq
#print axioms Wave3GConcreteGoldenStage2InstCm.stage2_fibre_replay
