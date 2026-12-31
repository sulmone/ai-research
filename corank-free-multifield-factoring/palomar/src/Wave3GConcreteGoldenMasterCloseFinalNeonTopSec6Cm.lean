/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm
public import Batteries.Tactic.OpenPrivate
import all CappedPrivateDescendantWalkCm
import all Wave3GConcreteGoldenStage2ReadyCm
import all Wave3GConcreteGoldenStage2ReadyBaseCm
import all PrivateThenSetupCm
import all RelaxedTerminalReaderCm
import all NarrowOddHistoryCallbackCm
import all MainTerminalSurveyFormatCm
import all CompactSourceTemplateCm
import all FullPrivateParityCm
import all NarrowOddHitSelectCm
import all CompactFactorReturnCm
import all Wave3GConcreteGoldenMasterCloseCm
import all RetimedMainSigmaNumbersCm
import all NarrowBandWindowRequestsCm
import all RetimedMainFloorOrdinaryCm

@[expose] public section

/-! Section 6 helpers for `Wave3GConcreteGoldenMasterCloseFinalNeonTopCm`:
1. `elementary_stage34_scales_eventual`: all elementary `atTop` scale inequalities needed to
   assemble `FibreAnchorData` and `Stage34ExecInstBundle`.
2. `stage2_early_bill_fits_concrete_eventual`: concrete `Stage1Point` wrapper around
   `stage2_earlyBillFits_eventual` for `stage12_clearD_to_stage34_exec`.
3. `Scan1BillWitness` + `scan1_early_bill_fits_concrete_eventual`: concrete wrapper around
   `scan1_earlyBillFits_eventual` for `scan1_first_eq_none_of_nativeFault`.
4. `not_narrow_bad_gives_no_miss`: breaks any Stage-3 circularity by unpacking `¬ narrowReportGapBad`
   from `¬ concreteAuxBadFull` directly to `missed narSum.report = false`.
5. `wide_items_word_props`: discharges all `FibreAnchorData.hWideWordCap` inequalities from
   `WideReachedQueueBookCm.reader` + `RelaxedReturnedColumnsCm.root_verified` + `wide_box_of_top_hit`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm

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
open Wave3GPrivateTenCenteredVisit (raw)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source privateOut failed)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed)
open MainHybridRunCm (fuel)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupScales SetupOpened
   probeFuel pfxOfTail)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan Stage1Point)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage2ReadyCm (stage2FrameCap stage2_frameCap_ge_30 stage2_SUW_rates)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   wideBudgetThird narrowTailBudget narrowBandBudget
   guardedNarrowTail guardDepth_eq guardBandReader_eq)
open Wave3GConcreteGoldenWideExecBridgeCm (receiptOfWideItem widePickCap wideDemandCap)
open Wave3GConcreteGoldenOddNarrowReachCm (NarrowAfterWideOut)
open Wave3GConcreteGoldenFibreMemberCm (stage2ScanFeeCap)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut admitOnTail cleanExcl goldenNarrowMiss)
open Wave3GPrivateTenMask (Mask)
open Wave3GConcreteGoldenStage3ExecPackCm (NarrowTailOut)
open Wave3GConcreteGoldenStage34InstCloseCm
  (RoomSubdivided concreteAuxBadFull narrowReportGapBad
   guardedNarrowBandReaders40 narrowBandThreshold40)
open Wave3GConcreteGoldenPhysReadersCm
  (tailAfterSetupCap wideQueueCap mainCascadeCap)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (AdaptiveBandSpecFn adaptiveNarrowReader adaptiveBandReaders
   anyBandMiss_adaptiveBandReaders_eq not_missed_of_anyBandMiss_false_adaptive)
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
open Wave3GConcreteGoldenStage24EventualCm (stage2_earlyBillFits_eventual)
open private tick from CappedPrivateDescendantWalkCm

open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

/-! ### Section 6.1. Elementary `atTop` Scale Inequalities -/

private theorem height_le_self (δ : ℝ) (N : ℕ) (hN1 : 1 ≤ N) :
    AuxiliaryPrintedScales.height δ N ≤ N := by
  unfold AuxiliaryPrintedScales.height
  apply Nat.floor_le_of_le
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree δ N : ℝ) := by
    unfold ActualFieldDegree.degree ActualFieldDegree.rounded
    exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target δ N - 1) / 2⌉₊ + 1)
  exact (Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one (by linarith)).mpr hdeg1)).trans (by rw [Real.rpow_one])

private theorem alphabet_rate_local {X : ℕ → Type} (δ E : ℝ) (hδ : 0 < δ) (hE : 0 < E) :
    Rate (X := X) E (fun N _ => AuxiliaryPrintedScales.alphabet δ E N) := by
  refine ⟨hE.le, fun η hη => ?_⟩
  filter_upwards [
    (AuxiliaryPrintedScales.alphabetScale δ E hδ hE).eventually (gt_mem_nhds (by linarith : E < E + η)),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hSc hHPos _
  have hLog := (div_lt_iff₀ hHPos).mp hSc
  have hPos : (0 : ℝ) < (AuxiliaryPrintedScales.alphabet δ E N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [← Real.exp_log hPos]
  exact Real.exp_le_exp.mpr hLog.le

theorem elementary_stage34_scales_eventual
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (_zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (_hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (wideWordCap : ℕ → ℕ)
    (hWideWRate : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N)) :
    ∀ᶠ N : ℕ in atTop,
      1 < N ∧
      64 ≤ N.size ∧
      MMain N ≤ N ∧
      MWide (B column) N ≤ N ∧
      MGrp N ≤ N ∧
      1 ≤ nMain N ∧
      1 ≤ nWide (B column) N ∧
      1 ≤ nGrp N ∧
      2 * (nMain N + 2) ≤ N.size ∧
      2 * (nWide (B column) N + 2) ≤ N.size ∧
      2 * (nGrp N + 2) ≤ N.size ∧
      1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      1 ≤ 32 * LatePrivateCutoffs.units (B privateRates) N ∧
      64 * LatePrivateCutoffs.units (B privateRates) N ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) ∧
      WideAuxNumericScheduleCm.rationalCutoff (wideRates column margin) N (nWide (B column) N + 2) ≤
        wideTop N ∧
      wideTop N ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      (∀ R ∈ (WideAuxNumericScheduleCm.schedule (wideRates column margin) N
          (nWide (B column) N + 2) (MWide (B column) N)).first ::
          (WideAuxNumericScheduleCm.schedule (wideRates column margin) N
            (nWide (B column) N + 2) (MWide (B column) N)).tail,
        R.width ≤ LateUniformProbeFamily.width N) ∧
      bandItemsCap privateRates (stage2MCap column privateRates margin k) wideWordCap N
        column.descending.length ≤ 2 * N ∧
      3 * N.size ^ 2 ≤ stage2FrameCap N
        (if h : 0 < N then stage2ConcreteW column privateRates margin k N h else 0)
        (stage2ArchWCap N) 0 0 0 ∧
      8 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)).size + 20 ≤
        stage2FrameCap N
          (if h : 0 < N then stage2ConcreteW column privateRates margin k N h else 0)
          (stage2ArchWCap N) 0 0 0 := by
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  obtain ⟨rad, lower, upper, eps, small⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hBcolPos : (0 : ℝ) < (B column : ℝ) := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lower
  have hBprivPos : (0 : ℝ) < (B privateRates : ℝ) := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hDMainPos : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num
  have hDWidePos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hDGrpPos : (0 : ℝ) < Coppersmith.kappa_u := Coppersmith.kappa_u_pos
  -- 1. `64 * units priv ≤ ceiling priv` (since `B priv < B priv + ζ priv / 2`)
  have hCeil64 : ∀ᶠ N : ℕ in atTop,
      64 * LatePrivateCutoffs.units (B privateRates) N ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) := by
    have hCeilRatePos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
      push_cast; linarith
    have hMid1 : (B privateRates : ℝ) < (B privateRates : ℝ) + (ζ privateRates : ℝ) / 8 := by linarith
    have hMid2 : (B privateRates : ℝ) + 3 * (ζ privateRates : ℝ) / 8 <
        ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
    have h1 := (LatePrivateCutoffs.units_limit hBprivPos).eventually (Iio_mem_nhds hMid1)
    have h2 := (LatePrivateCutoffs.units_limit hCeilRatePos).eventually (Ioi_mem_nhds hMid2)
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log 64 / IntegerInputScales.H N < (ζ privateRates : ℝ) / 8 := by
      have hT : Tendsto (fun N => Real.log 64 / IntegerInputScales.H N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop FifthOwnRationalPopulation.timeTop
      exact hT.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hU1 hU2 hL64 hHpos
    have hU1' := (div_lt_iff₀ hHpos).mp hU1
    have hU2' := (lt_div_iff₀ hHpos).mp hU2
    have hL64' := (div_lt_iff₀ hHpos).mp hL64
    have hPos1 : (0 : ℝ) < (64 * LatePrivateCutoffs.units (B privateRates) N : ℕ) := by
      exact_mod_cast Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
    have hPos2 : (0 : ℝ) < (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) : ℝ) := by
      unfold CofinalPrivateFullQuotaOversampleCm.ceiling LatePrivateCutoffs.units
      exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
    have hLogLt : Real.log ((64 * LatePrivateCutoffs.units (B privateRates) N : ℕ) : ℝ) <
        Real.log (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) : ℝ) := by
      have hMul : Real.log ((64 * LatePrivateCutoffs.units (B privateRates) N : ℕ) : ℝ) =
          Real.log 64 + Real.log (LatePrivateCutoffs.units (B privateRates) N : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by norm_num) (by
          unfold LatePrivateCutoffs.units; exact_mod_cast (Nat.pow_pos (by decide : 0 < 2)).ne')]
        norm_num
      rw [hMul]
      change _ < Real.log (LatePrivateCutoffs.units (B privateRates + ζ privateRates / 2) N : ℝ)
      nlinarith
    exact Nat.cast_le.mp ((Real.log_lt_log_iff hPos1 hPos2).mp hLogLt).le
  -- 2. `WideAuxNumericScheduleCm.rationalCutoff ≤ wideTop ≤ rationalCutoff`
  have hWideRatLeTop : ∀ᶠ N : ℕ in atTop,
      WideAuxNumericScheduleCm.rationalCutoff (wideRates column margin) N (nWide (B column) N + 2) ≤
        wideTop N := by
    have h1 := (AuxiliaryPrintedScales.alphabetScale (RetimedWideGeometryCm.degreeRate (B column))
      RetimedWideGeometryCm.rationalCap hDWidePos (by unfold RetimedWideGeometryCm.rationalCap; norm_num)).eventually
      (Iio_mem_nhds (by unfold RetimedWideGeometryCm.rationalCap; norm_num : RetimedWideGeometryCm.rationalCap < 10295 / 10000))
    have h2 := (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u (103 / 100) hDGrpPos (by norm_num)).eventually
      (Ioi_mem_nhds (by norm_num : (10295 / 10000 : ℝ) < 103 / 100))
    filter_upwards [h1, h2, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hA1 hA2 hHpos
    have hDeg : nWide (B column) N + 2 = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N :=
      Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin N
    have hCutEq : WideAuxNumericScheduleCm.rationalCutoff (wideRates column margin) N (nWide (B column) N + 2) =
        AuxiliaryPrintedScales.alphabet (RetimedWideGeometryCm.degreeRate (B column))
          RetimedWideGeometryCm.rationalCap N :=
      WideAuxHandoffCm.cutoff (wideRates column margin) hDeg rad
    rw [hCutEq]
    have hLogs := (div_lt_div_iff_of_pos_right hHpos).mp (hA1.trans hA2)
    have hP1 : (0 : ℝ) < (AuxiliaryPrintedScales.alphabet (RetimedWideGeometryCm.degreeRate (B column))
        RetimedWideGeometryCm.rationalCap N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have hP2 : (0 : ℝ) < (wideTop N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((Real.log_lt_log_iff hP1 hP2).mp hLogs).le
  have hTopLeRatCut : ∀ᶠ N : ℕ in atTop, wideTop N ≤ FifthOwnRationalPopulation.rationalCutoff N := by
    have hAlpha103 : Rate (X := fun _ => Unit) (103 / 100) (fun N _ => wideTop N) :=
      alphabet_rate_local Coppersmith.kappa_u (103 / 100) hDGrpPos (by norm_num)
    have h1 := (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u (103 / 100) hDGrpPos (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (103 / 100 : ℝ) < 2))
    have h2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) < Real.log (FifthOwnRationalPopulation.rationalCutoff N : ℝ) / IntegerInputScales.H N := by
      have hRat : ∀ᶠ N : ℕ in atTop, (2 : ℝ) * IntegerInputScales.H N <
          (FifthOwnRationalPopulation.rationalBits N : ℝ) * Real.log 2 := by
        have hLog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hTScale : Tendsto (fun N : ℕ => (FifthWindowCase.timeBits N : ℝ) * Real.log 2 / IntegerInputScales.H N)
            atTop (𝓝 (83 / 100 : ℝ)) := by
          have hSc := (ActualFieldDegree.scale (δ := (83 / 100 : ℝ)) (by norm_num)).2
          refine hSc.congr fun N => ?_
          unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree; push_cast; rfl
        filter_upwards [hTScale.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 83 / 100)),
            FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hT hHpos
        have hT' := (lt_div_iff₀ hHpos).mp hT
        have hRB : (1024 : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100 : ℝ) ≤
            (FifthOwnRationalPopulation.rationalBits N : ℝ) := by
          unfold FifthOwnRationalPopulation.rationalBits
          exact Nat.le_ceil ((1024 : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100 : ℝ))
        nlinarith
      filter_upwards [hRat, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hR hHpos
      rw [lt_div_iff₀ hHpos]
      have hCast : Real.log (FifthOwnRationalPopulation.rationalCutoff N : ℝ) =
          (FifthOwnRationalPopulation.rationalBits N : ℝ) * Real.log 2 := by
        unfold FifthOwnRationalPopulation.rationalCutoff
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [hCast]; exact hR
    filter_upwards [h1, h2, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N hA1 hA2 hHpos
    have hLogs := (div_lt_div_iff_of_pos_right hHpos).mp (hA1.trans hA2)
    have hP1 : (0 : ℝ) < (wideTop N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have hP2 : (0 : ℝ) < (FifthOwnRationalPopulation.rationalCutoff N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((Real.log_lt_log_iff hP1 hP2).mp hLogs).le
  -- 3. Active Wide frame widths ≤ `LateUniformProbeFamily.width N = 2 ^ (2 * N.size)`
  have hWideFrameWidths : ∀ᶠ N : ℕ in atTop,
      ∀ R ∈ (WideAuxNumericScheduleCm.schedule (wideRates column margin) N
          (nWide (B column) N + 2) (MWide (B column) N)).first ::
          (WideAuxNumericScheduleCm.schedule (wideRates column margin) N
            (nWide (B column) N + 2) (MWide (B column) N)).tail,
        R.width ≤ LateUniformProbeFamily.width N := by
    let rW := wideRates column margin
    have hMaxW : ∀ (x : ℚ), (0 : ℝ) < (x : ℝ) →
        ∀ᶠ N : ℕ in atTop,
          WideAuxNumericScheduleCm.auxiliary rW N (nWide (B column) N + 2) x ≤ LateUniformProbeFamily.width N := by
      intro x hx
      have hR := alphabet_rate_local (X := fun _ => Unit) (RetimedWideGeometryCm.degreeRate (B column))
        (x : ℝ) hDWidePos hx
      filter_upwards [rate_eventually_lt_two_pow_size hR] with N hLt
      have hDeg : nWide (B column) N + 2 = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate rW.base) N :=
        Wave3GConcreteGoldenStage3InstCm.wideDegEq column margin N
      have hEq : WideAuxNumericScheduleCm.auxiliary rW N (nWide (B column) N + 2) x =
          AuxiliaryPrintedScales.alphabet (RetimedWideGeometryCm.degreeRate (B column)) (x : ℝ) N :=
        WideAuxHandoffCm.alphabet rW hDeg x
      rw [hEq]
      exact (hLt ()).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hSrcWPos : (0 : ℝ) < (rW.sourceWidth : ℝ) := by
      rw [rW.sourceWidth_real rad]
      unfold RetimedWideGeometryCm.sourceWidth
      have hSC : 0 < RetimedWideGeometryCm.sourceChild rW.base rW.reserve := by
        unfold RetimedWideGeometryCm.sourceChild
        have hD : 0 < RetimedWideGeometryCm.degreeRate rW.base := hDWidePos
        have hDen : 0 < RetimedWideGeometryCm.denominator rW.base rW.reserve -
            RetimedWideGeometryCm.degreeRate rW.base / 2 := by
          unfold RetimedWideGeometryCm.denominator RetimedWideGeometryCm.rationalLoss
            RetimedWideGeometryCm.degreeRate RetimedWideGeometryCm.rationalCap
          have hBase : (95 / 100 : ℝ) ≤ rW.base := lower
          have hRes : (rW.reserve : ℝ) ≤ 1 / 10000 := small
          have h1 : 1 / (3 * (3 * (rW.base : ℝ) / 2) * (1029 / 1000)) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          nlinarith
        exact div_pos (by unfold RetimedWideGeometryCm.sourceCap; positivity) hDen
      unfold RetimedWideGeometryCm.sourceCap; linarith
    have hIterWPos : ∀ i : Fin 25, (0 : ℝ) < (rW.width (rW.iter i.val) : ℝ) := by
      intro i
      rw [rW.width_real, rW.iter_real rad]
      unfold RetimedWideGeometryCm.innerWidth
      have hIterGe : (rW.base : ℝ) ≤ RetimedWideGeometryCm.iter rW.base rW.reserve i.val
          (max (rW.base : ℝ) (RetimedWideGeometryCm.sourceChild rW.base rW.reserve)) := by
        induction i.val with
        | zero => exact le_max_left _ _
        | succ m _ => exact le_max_left _ _
      linarith
    have hAll25 : ∀ᶠ N : ℕ in atTop, ∀ i : Fin 25,
        WideAuxNumericScheduleCm.auxiliary rW N (nWide (B column) N + 2) (rW.width (rW.iter i.val)) ≤
          LateUniformProbeFamily.width N :=
      Filter.eventually_all.mpr fun i => hMaxW (rW.width (rW.iter i.val)) (hIterWPos i)
    filter_upwards [hMaxW rW.sourceWidth hSrcWPos, hAll25] with N h0 h25
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hTl
    · exact h0
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hTl
      exact h25 i
  -- 4. `bandItemsCap ≤ 2 * N` (since `bandItemsCap` has rate `B privateRates < 1`, whereas `2 * N` has `N ≥ 2^(N.size - 1)`)
  have hBandItemsLe2N : ∀ᶠ N : ℕ in atTop,
      bandItemsCap privateRates (stage2MCap column privateRates margin k) wideWordCap N
        column.descending.length ≤ 2 * N := by
    have hStage2M := stage2MCap_rate0 (X := fun _ => Unit) room column privateRates z margin k
      zp colEq privateSlack marginBase
    have hCapR := bandItemsCap_rate (X := fun _ => Unit) privateRates hBprivPos
      (stage2MCap column privateRates margin k) wideWordCap hStage2M hWideWRate column.descending.length
    filter_upwards [rate_eventually_lt_two_pow_size hCapR, eventually_gt_atTop 0] with N hLt hPos
    have hPow : 2 ^ N.size ≤ 2 * N := by
      have h1 : 2 ^ (N.size - 1) ≤ N :=
        Nat.lt_size.mp (Nat.sub_lt (Nat.size_pos.mpr hPos) Nat.one_pos)
      have h2 : 2 ^ N.size = 2 * 2 ^ (N.size - 1) := by
        have hP : 1 ≤ N.size := Nat.size_pos.mpr hPos
        conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ, mul_comm]
      omega
    exact (hLt ()).le.trans hPow
  -- 5. `3 * N.size ^ 2` and `8 * ceiling.size + 20` ≤ `stage2FrameCap ... 0 0 0`
  have hStage2MExp : ∀ᶠ N : ℕ in atTop,
      3 * N.size ^ 2 ≤ stage2FrameCap N
        (if h : 0 < N then stage2ConcreteW column privateRates margin k N h else 0)
        (stage2ArchWCap N) 0 0 0 ∧
      8 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)).size + 20 ≤
        stage2FrameCap N
          (if h : 0 < N then stage2ConcreteW column privateRates margin k N h else 0)
          (stage2ArchWCap N) 0 0 0 := by
    have hCeilSz : ∀ᶠ N : ℕ in atTop,
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)).size ≤ N.size := by
      have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
      have hCeilR : Rate (X := fun _ => Unit) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
          (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
        RetimedMainFloorSharpRateCm.units_rate hCeilPos
      filter_upwards [rate_eventually_lt_two_pow_size hCeilR] with N hLt
      exact Nat.size_le.mpr (hLt ())
    filter_upwards [hCeilSz, InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N hCSz h64
    have hArch : 64 * (N.size + 2) ^ 2 + 200 ≤
        stage2FrameCap N
          (if h : 0 < N then stage2ConcreteW column privateRates margin k N h else 0)
          (stage2ArchWCap N) 0 0 0 := by
      unfold stage2FrameCap stage2ArchWCap
      omega
    constructor <;> nlinarith
  -- Combine all elementary `atTop` bounds!
  filter_upwards [
    eventually_gt_atTop 1,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ) hDMainPos.le,
    NativeProbeActualMetadata.degree_half_eventually (δ := RetimedWideGeometryCm.degreeRate (B column)) hDWidePos.le,
    NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u) hDGrpPos.le,
    hCeil64, hWideRatLeTop, hTopLeRatCut, hWideFrameWidths, hBandItemsLe2N, hStage2MExp]
    with N hN1 h64 hDegM hDegW hDegG hC64 hWRT hTRC hWFW hBI hS2M
  have hPos : 0 < N := by omega
  have hnM1 : 1 ≤ nMain N := by
    unfold nMain Wave3GPrivateTenMainInputs.degree ActualFieldDegree.degree ActualFieldDegree.rounded
    omega
  have hnW1 : 1 ≤ nWide (B column) N := by
    unfold nWide ActualFieldDegree.degree ActualFieldDegree.rounded
    omega
  have hnG1 : 1 ≤ nGrp N := by
    unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]
    unfold ActualFieldDegree.degree ActualFieldDegree.rounded; omega
  have hDM2 : 2 * (nMain N + 2) ≤ N.size := by
    unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega
  have hDW2 : 2 * (nWide (B column) N + 2) ≤ N.size := by
    unfold nWide at *; omega
  have hDG2 : 2 * (nGrp N + 2) ≤ N.size := by
    unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; omega
  refine ⟨hN1, h64, height_le_self _ N hN1.le, height_le_self _ N hN1.le, height_le_self _ N hN1.le,
    hnM1, hnW1, hnG1, hDM2, hDW2, hDG2,
    Nat.pow_pos (by decide : 0 < 2),
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2)),
    hC64, hWRT, hTRC, hWFW, hBI, hS2M.1, hS2M.2⟩

private theorem lapOverheadCap_rate_of_sizes {X : ℕ → Type} (field : T)
    {W ctxW archW lo hi maxIdx Q r : Cost X}
    (hW : Rate 0 W) (hCtx : Rate 0 ctxW) (hArch : Rate 0 archW)
    (hLoS : Rate 0 (fun N x => (lo N x).size)) (hHiS : Rate 0 (fun N x => (hi N x).size))
    (hIdxS : Rate 0 (fun N x => (maxIdx N x).size))
    (hQS : Rate 0 (fun N x => (Q N x).size)) (hrS : Rate 0 (fun N x => (r N x).size)) :
    Rate 0 (fun N x => Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap field N (W N x) (ctxW N x)
      (archW N x) (lo N x) (hi N x) (maxIdx N x) (Q N x) (r N x) 20) := by
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hR : Rate 0 (fun N x => BitTape.Private.FactorScan.bound N (W N x)) :=
    BitTape.Private.FactorScan.bound_rate (X := X) hW
  have hLim : Rate 0 (fun N x => (lo N x).size + (hi N x).size) := hLoS.add hHiS
  have hCtxB : Rate 0 (fun N x =>
      4 * N.size + 4 * (maxIdx N x).size + ctxW N x + 4 * ((lo N x).size + (hi N x).size) + 40) :=
    (((((c 4).left bits).add ((c 4).left hIdxS)).add hCtx).add ((c 4).left hLim)).add (c 40)
  have hInB : Rate 0 (fun N x =>
      4 * N.size + 4 * (maxIdx N x).size + ctxW N x + archW N x + 4 * ((lo N x).size + (hi N x).size) + 60) :=
    ((((((c 4).left bits).add ((c 4).left hIdxS)).add hCtx).add hArch).add ((c 4).left hLim)).add (c 60)
  have hTagW : Rate 0 (fun N x =>
      2 * BitTape.Private.FactorScan.bound N (W N x) + 4 * (maxIdx N x).size + 20) :=
    (((c 2).left hR).add ((c 4).left hIdxS)).add (c 20)
  have hSgnW : Rate 0 (fun N x =>
      Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
        (BitTape.Private.FactorScan.bound N (W N x)) (maxIdx N x).size) := by
    unfold Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
    exact ((hR.left ((((c 16).left hR).add ((c 4).left hIdxS)).add (c 260))).add ((c 8).left hIdxS)).add (c 20)
  have hOutW : Rate 0 (fun N x =>
      archW N x + (2 * BitTape.Private.FactorScan.bound N (W N x) + 4 * (maxIdx N x).size + 20) +
      Wave3GConcreteGoldenStage2ReadyCm.signedWidthCap
        (BitTape.Private.FactorScan.bound N (W N x)) (maxIdx N x).size + 10) :=
    ((hArch.add hTagW).add hSgnW).add (c 10)
  have hTest : Rate 0 (fun N x =>
      BitTape.Private.FactorScan.testPrice N (Q N x) (r N x) N
        (BitTape.Private.FactorScan.bound N (W N x))) := by
    unfold BitTape.Private.FactorScan.testPrice
    exact ((((((bits.add hQS).add hrS).add bits).add hR).add (c 2)).pow _).add (c 50)
  have hVerB : Rate 0 (fun N x =>
      20 + BitTape.Private.FactorScan.testPrice N (Q N x) (r N x) N
        (BitTape.Private.FactorScan.bound N (W N x)) + 160) :=
    ((c 20).add hTest).add (c 160)
  have hTraf : Rate 0 (fun N x => CofinalMainSurveyWidthCm.traffic (lo N x) (hi N x)) := by
    unfold CofinalMainSurveyWidthCm.traffic; exact ((c 38).left hLim).add (c 335)
  have hArith : Rate 0 (fun N x =>
      BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N (W N x))) := by
    unfold BitYReconstructEncounter.arith
    exact ((((hR.add (c 2)).left (((c 64).left (hR.add (c 2))).add (c 60))).add ((c 500).left hR)).add (c 1000))
  have hComB : Rate 0 (fun N x =>
      BitTape.Private.FactorScan.bound N (W N x) * CofinalMainSurveyWidthCm.traffic (lo N x) (hi N x) + 80 +
      (BitTape.Private.FactorScan.bound N (W N x) *
        (2 * BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N (W N x)) + 2600) + 120) + 75) :=
    (((hR.left hTraf).add (c 80)).add ((hR.left (((c 2).left hArith).add (c 2600))).add (c 120))).add (c 75)
  have hMSlot := (((((hInB.add hCtx).add hArch).add hR).add ((c 4).left hIdxS)).add hVerB).add (c 50)
  have hMRow := ((((hInB.add hOutW).add hR).add ((c 4).left hIdxS)).add hComB).add (c 50)
  have hPrepFee := BitTape.Public.fee_rate (X := X) (Wave3GConcreteGoldenStage2ReadyCm.LapPriv.ledgerPrepare 0)
    ((((hCtxB.add hArch).add (c 1)).add hInB).add (c 45))
  have hRowSusp := BitTape.Public.susp_rate (X := X) Wave3GConcreteGoldenStage2ReadyCm.RowPriv.rowPrepare
    Wave3GConcreteGoldenStage2ReadyCm.RowPriv.rowCommit hMRow
  have hSlotSusp := BitTape.Public.susp_rate (X := X) Wave3GConcreteGoldenStage2ReadyCm.SlotPriv.slotPrepare
    (Wave3GConcreteGoldenStage2ReadyCm.SlotPriv.slotCommit field) hMSlot
  have hScanExp : Rate 0 (fun N x =>
      (N.size + W N x + ctxW N x + 2) ^ BitTape.Private.FactorScan.exponent) :=
    (((bits.add hW).add hCtx).add (c 2)).pow _
  have hTickFee := (c 2).add (BitTape.Public.fee_rate (X := X) tick
    ((((c 2).left hCtxB).add ((c 15).left hIdxS)).add (c 50)))
  unfold Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
  exact (((((((((((((c 2).left hArch).add ((c 2).left hCtxB)).add (c 4)).add
    (c 1)).add hPrepFee).add (c 1)).add hRowSusp).add hSlotSusp).add hScanExp).add
    (c 1)).add (hOutW.add (c 1))).add (c 1)).add hTickFee |>.add (c 2)

/-! ### Section 6.2. Concrete Stage-2 Early-Factor Bill Fit Wrapper -/

/-- Direct concrete `stage2_earlyBillFits_eventual` specialization parameterized by an arbitrary
witness type `X` carrying `(wFirst, wGrouped, wPrelude, wFeed)` plus `Stage1` / `Stage2` parameters! -/
structure Stage2EarlyWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (N : ℕ) where
  pt : Stage1Point rh grh column privateRates k N
  huv : pt.u * pt.v = N
  lo : ℕ
  hi : ℕ
  keyW : ℕ
  rowsLen : ℕ
  Q : ℕ
  r : ℕ
  loadCost : ℕ
  ctxFare : ℕ
  hLoCut : lo ≤ FifthOwnRationalPopulation.rationalCutoff N
  hHiCut : hi ≤ FifthOwnRationalPopulation.rationalCutoff N
  hKeyWLe : keyW ≤ stage2KeyW column k N
  hRowsLenLe : rowsLen ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)
  hQLe : Q ≤ N
  hRLe : r ≤ N
  hLoadLe : loadCost ≤ rowsLen * (stage2ArchWCap N + 4 * N.size + 40) + 100
  hCtxLe : ctxFare ≤
    CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (pt.u * pt.v) pt.pos)
      .nil lo hi + 30 * (keyW + 4 * lo.size + 4 * hi.size + 20) + 200

theorem stage2_early_bill_on_witness_eventual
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
    let X := Stage2EarlyWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed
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
        MainSettledSettingCm.coordinates (w.pt.u * w.pt.v) W w.keyW (stage2ArchWCap (w.pt.u * w.pt.v))
        w.lo w.hi w.rowsLen w.Q w.r 20
      completed.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) →
      numbered.length = completed.length →
      (completed.map ReachedRow.work).sum ≤ completed.length * (ov + N.size * top) →
      MainReceiptProjectionCm.fits w.lo w.hi M completed →
      MainFactorPickCm.Fits w.lo w.hi M numbered →
      let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.pt.u * w.pt.v))
      let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.pt.u * w.pt.v))
      let wMain := Wave3GConcreteStages23ExecCm.mainRestWork (wFeed N w.pt) w.ctxFare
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
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    push_cast; change 0 < (value column.base : ℝ) - 1 / 100000
    linarith [Coppersmith.b_copp_bounds.1, room.narrowLower, room.wider, h1]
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
  have hSN : ∀ N (w : X N), (sOfX N w).N = N := fun N w => w.huv
  have hSB : ∀ N (w : X N), MainLevelTapeNumbersCm.B (sOfX N w) = B column := fun _ _ => rfl
  have hFM_X : Rate (X := X) 0 (fun N _ => stage2FieldM column N) := hFieldMR0.pull (fun _ _ => ())
  have hKW_X : Rate (X := X) 0 (fun N _ => stage2KeyW column k N) := hKeyWR0.pull (fun _ _ => ())
  obtain ⟨_, _, hW_X⟩ := stage2_SUW_rates hBcolSubPos sOfX hSN hSB
    (Rate.c column.base.numerator.size) (Rate.c column.base.denominator.size) hFM_X hKW_X
  have hW_exact : Rate (X := X) 0 (fun N w => stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos) :=
    hW_X.mono (Eventually.of_forall fun N w => by
      dsimp only [stage2ConcreteW, sOfX]
      have hF : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg _ w.huv
      have hK : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg _ w.huv
      rw [hF, hK])
  have hTop_X : Rate (X := X) (B column : ℝ) (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v))) := by
    have h0 := Wave3GConcreteGoldenStage2ReadyCm.stage2Top_rate hlow hBcol2425Q sOfX hSN hSB
      (Rate.c column.base.numerator.size) (Rate.c column.base.denominator.size) hFM_X hKW_X
    exact h0.mono (Eventually.of_forall fun N w => by
      have hF : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg _ w.huv
      have hK : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg _ w.huv
      rw [hF, hK]; exact Nat.le_add_right _ _)
  have hRowsLenR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.rowsLen) :=
    hCeilR.mono (Eventually.of_forall fun _ w => w.hRowsLenLe)
  have hM_X : Rate (X := X) 0 (fun N w =>
      stage2FrameCap (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi) := by
    have hDom := Wave3GConcreteGoldenStage2ReadyCm.stage2FrameCap_rate (X := X)
      hW_exact stage2ArchWCap_rate0 hRowsLenR
      (rationalCutoff_rate_1100.mono (Eventually.of_forall fun _ w => w.hLoCut))
      (rationalCutoff_rate_1100.mono (Eventually.of_forall fun _ w => w.hHiCut))
    exact hDom.mono (Eventually.of_forall fun N w => by
      have hA : stage2ArchWCap (w.pt.u * w.pt.v) = stage2ArchWCap N := congrArg _ w.huv
      rw [hA]
      conv_lhs => arg 1; rw [w.huv])
  have hLoadR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.loadCost) := by
    have hDom : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2)
        (fun N w => w.rowsLen * (stage2ArchWCap N + 4 * N.size + 40) + 100) :=
      (hRowsLenR.right ((stage2ArchWCap_rate0.add ((Rate.c 4).left Rate.bits)).add (Rate.c 40))).add
        ((Rate.c 100).widen (by linarith))
    exact hDom.mono (Eventually.of_forall fun _ w => w.hLoadLe)
  have hCtxR : Rate (X := X) 0 (fun N w => w.ctxFare) := by
    have hSavedW : Rate (X := X) 0 (fun N w =>
        width (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos))) := by
      have hDom : Rate (X := X) 0 (fun N _ =>
          4 * N.size + width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) + 4) :=
        (((Rate.c 4).left Rate.bits).add
          (Rate.c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)))).add (Rate.c 4)
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      change width (EnumeratedScheduleCm.packet (w.pt.u * w.pt.v)
        (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)) ≤ _
      unfold EnumeratedScheduleCm.packet
      rw [TreeIO.pair_width, w.huv]
      have hNum := BitTape.Genus.width_num N
      omega
    have hFare0 : Rate (X := X) 0 (fun N w =>
        CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
          .nil w.lo w.hi) :=
      Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate (X := X)
        (fun N w => splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
        (fun _ _ => .nil) (fun N w => w.lo) (fun N w => w.hi)
        (fun N w => w.huv) hSavedW (Rate.c (width T.nil))
        (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
        (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
    have hDom : Rate (X := X) 0 (fun N w =>
        CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
          .nil w.lo w.hi + 30 * (stage2KeyW column k N + 4 * (FifthOwnRationalPopulation.rationalCutoff N).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 20) + 200) :=
      (hFare0.add ((Rate.c 30).left (((hKW_X.add ((Rate.c 4).left rationalCutoff_rate_1100.size)).add
        ((Rate.c 4).left rationalCutoff_rate_1100.size)).add (Rate.c 20)))).add (Rate.c 200)
    exact hDom.mono (Eventually.of_forall fun _ w => w.hCtxLe.trans (by
      have := w.hKeyWLe; have := Nat.size_le_size w.hLoCut; have := Nat.size_le_size w.hHiCut; omega))
  have hOvR : Rate (X := X) 0 (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
        (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
        w.keyW (stage2ArchWCap (w.pt.u * w.pt.v)) w.lo w.hi w.rowsLen w.Q w.r 20) := by
    have h0 := lapOverheadCap_rate_of_sizes (X := X) MainSettledSettingCm.coordinates
      hW_exact (hKW_X.mono (Eventually.of_forall fun _ w => w.hKeyWLe)) stage2ArchWCap_rate0
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hLoCut))
      (rationalCutoff_rate_1100.size.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hHiCut))
      hRowsLenR.size
      (Rate.bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hQLe))
      (Rate.bits.mono (Eventually.of_forall fun _ w => Nat.size_le_size w.hRLe))
    exact h0.mono (Eventually.of_forall fun N w => by
      have hA : stage2ArchWCap (w.pt.u * w.pt.v) = stage2ArchWCap N := congrArg _ w.huv
      rw [hA]
      conv_lhs => arg 2; rw [w.huv])
  have hEv := stage2_earlyBillFits_eventual rh grh room column privateRates z margin k
    zp zSmall mp mr genEq colEq privateSlack marginBase hclock (X := X)
    (fun N (w : X N) => wFirst N w.pt) (fun N (w : X N) => wGrouped N w.pt)
    (fun N (w : X N) => wPrelude N w.pt) (fun N (w : X N) => wFeed N w.pt)
    (fun N (w : X N) => w.ctxFare) (fun N (w : X N) => w.loadCost)
    (fun N (w : X N) => stage2FrameCap (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
      (stage2ArchWCap (w.pt.u * w.pt.v)) w.rowsLen w.lo w.hi)
    (fun N (w : X N) => Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates
      (w.pt.u * w.pt.v) (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
      w.keyW (stage2ArchWCap (w.pt.u * w.pt.v)) w.lo w.hi w.rowsLen w.Q w.r 20)
    (fun N (w : X N) => Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
      (stage2FieldM column (w.pt.u * w.pt.v)) (stage2KeyW column k (w.pt.u * w.pt.v)))
    (rFirst.pull fun _ (w : X _) => w.pt) (rGrouped.pull fun _ (w : X _) => w.pt)
    (rPrelude.pull fun _ (w : X _) => w.pt) (rFeed.pull fun _ (w : X _) => w.pt)
    hCtxR hLoadR hM_X hOvR hTop_X
  filter_upwards [hEv] with N hE
  intro w
  letI := w.pt.hu
  letI := w.pt.hv
  intro hcomp completed numbered d
  dsimp only
  intro hCLen hNLen hSum hFitsR hFitsF
  exact hE w w.pt.u w.pt.v w.huv w.pt.pos w.pt.x.1 w.pt.x.2.1 (List.ofFn w.pt.x.2.2) w.pt.afterA
    w.pt.hA hcomp w.lo w.hi completed numbered d hCLen hNLen hSum hFitsR hFitsF

/-! ### Section 6.3. Concrete `scan1` Early-Factor Bill Fit Wrapper -/

structure Scan1BillWitness
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (wideWordCap : ℕ → ℕ)
    (N : ℕ) where
  pt : Stage1Point rh grh column privateRates k N
  huv : pt.u * pt.v = N
  wMain : ℕ
  wRec : ℕ
  wScanMain : ℕ
  wPrep : ℕ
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
  hMainCap : wMain ≤
    Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := N)
      (wFeed N pt) (CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (pt.u * pt.v) pt.pos) .nil 0 0 +
        30 * (stage2KeyW column k N + 8 * (FifthOwnRationalPopulation.rationalCutoff N).size + 20) + 200)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
        (stage2ArchWCap N + 4 * N.size + 40) + 100)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
      (Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates N
        (stage2ConcreteW column privateRates margin k (pt.u * pt.v) pt.pos)
        (stage2KeyW column k N) (stage2ArchWCap N)
        (FifthOwnRationalPopulation.rationalCutoff N) (FifthOwnRationalPopulation.rationalCutoff N)
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) N N 20)
      (Wave3GConcreteGoldenStage2ReadyCm.stage2Top
        (MainCofinalLevelMountCm.query (splitQuery column privateRates margin (pt.u * pt.v) pt.pos)
          column.base.numerator column.base.denominator column.base.positive column.baseBound)
        (stage2FieldM column N) (stage2KeyW column k N))
      (stage2ConcreteW column privateRates margin k (pt.u * pt.v) pt.pos) (fuel N)
  hRecCap : wRec ≤
    Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
      (stage2MCap column privateRates margin k N)
  hScanMainCap : wScanMain ≤
    stage2ScanFeeCap (stage2MCap column privateRates margin k N)
      (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
  hPrepCap : wPrep ≤
    3 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
        (stage2MCap column privateRates margin k N + 1)) * 10 +
      (stage2MCap column privateRates margin k N + N.size +
        (FifthOwnRationalPopulation.rationalCutoff N).size + 500) ^ 20 +
      (auxGroups N * auxCount column N + 10) *
        (stage2MCap column privateRates margin k N + N.size +
          (FifthOwnRationalPopulation.rationalCutoff N).size +
          (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 500) ^ 10 +
      wFirst N pt + wGrouped N pt + wPrelude N pt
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
    qWide = qWideBase column privateRates margin (pt.u * pt.v) pt.pos ∧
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
  hScan1Cap : wScan1 ≤
    (64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N + 1) *
      ((wideWordCap N + 4 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N +
          64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N).size +
        4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 4 * N.size + 100) + 50) ^ 6

theorem scan1_early_bill_on_witness_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (genEq : gen k = g)
    (colEq : value column.base = room.common)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (wFirst wGrouped wPrelude wFeed : Cost (Stage1Point rh grh column privateRates k))
    (rFirst : Rate (15 / 8) wFirst)
    (rGrouped : Rate (15 / 8) wGrouped)
    (rPrelude : Rate (15 / 8) wPrelude)
    (rFeed : Rate 0 wFeed)
    (wideWordCap : ℕ → ℕ)
    (hWideWRate : Rate (X := fun _ => Unit) 0 (fun N _ => wideWordCap N)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ w : Scan1BillWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap N,
        letI := w.pt.hu
        letI := w.pt.hv
        (CofinalIdealPrivatePrefixCm.screens rh (Link1AcceptedClosure.production_character_grh grh)
          (classEquiv.symm w.pt.x.1) (fun i => classEquiv.symm (w.pt.x.2.1 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w.pt.x.2.2) =
            some (.complete w.pt.hA, w.pt.afterA) →
        ∀ (d : MainFactorPickCm.Proper (w.pt.u * w.pt.v)),
          let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (w.pt.u * w.pt.v))
          let f := Compact.bin (ScheduledNativeClockCm.cutoff k (w.pt.u * w.pt.v))
          let wScan1Total := w.wScan1 + 1 +
            (ScheduledPrivateDivisorReturnCm.price (w.pt.u * w.pt.v) j f [] .nil d.val + 2)
          Wave3GConcreteRunsFromLandingCm.landingBill (w.pt.u * w.pt.v)
            (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k w.pt.pos))
            (Wave3GConcreteRunsFromLandingCm.privMaxLen
              (privateOut column privateRates margin k w.pt.pos (classEquiv.symm w.pt.x.1) w.pt.hA))
            (wFirst N w.pt + wGrouped N w.pt + wPrelude N w.pt + w.wMain +
              ((w.wRec + 1 +
                ((1 + 1 + (w.wScanMain + 1 + 3)) + 1 +
                  (((w.wPrep + 1 + ((w.wWide + 1 + wScan1Total) + 1 + (1 + 2))) + 2) + 1 +
                    ((tape T.nil).length + 2)))) + 2)) ≤
            publicBudget k (w.pt.u * w.pt.v) := by
  let X := Scan1BillWitness rh grh column privateRates margin k wFirst wGrouped wPrelude wFeed wideWordCap
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  obtain ⟨hlow, _, hBcol2425Q, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcolSubPos : (0 : ℝ) < ((B column - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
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
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by push_cast; linarith
  have hCeilR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2)
      (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) := by
    have h0 : Rate (X := X) ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)
        (fun N _ => CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    have hEq : ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) = (B privateRates : ℝ) + (z : ℝ) / 2 := by
      push_cast; linarith
    rwa [hEq] at h0
  have hUPrivR : Rate (X := X) (B privateRates : ℝ) (fun N _ => LatePrivateCutoffs.units (B privateRates) N) :=
    RetimedMainFloorSharpRateCm.units_rate hBprivPos
  have hTargetGe : (B privateRates : ℝ) + (z : ℝ) / 2 ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have h158Le : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    linarith
  obtain ⟨_, _, _, hFieldMR0, hKeyWR0, _, _⟩ :=
    stage2_poly_caps_and_DB_eventual room column privateRates margin k colEq
  let sOfX : ∀ N, X N → MainLevelTapeNumbersCm.Input := fun N w =>
    MainCofinalLevelMountCm.query (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
  have hFM_X : Rate (X := X) 0 (fun N _ => stage2FieldM column N) := hFieldMR0.pull (fun _ _ => ())
  have hKW_X : Rate (X := X) 0 (fun N _ => stage2KeyW column k N) := hKeyWR0.pull (fun _ _ => ())
  obtain ⟨_, _, hW_X⟩ := stage2_SUW_rates hBcolSubPos sOfX (fun _ w => w.huv) (fun _ _ => rfl)
    (c column.base.numerator.size) (c column.base.denominator.size) hFM_X hKW_X
  have hW_exact : Rate (X := X) 0 (fun N w => stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos) :=
    hW_X.mono (Eventually.of_forall fun N w => by
      dsimp only [stage2ConcreteW, sOfX]
      have hF : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg _ w.huv
      have hK : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg _ w.huv
      rw [hF, hK])
  have hTopFixed_X : Rate (X := X) (B column : ℝ) (fun N w =>
      Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column N) (stage2KeyW column k N) +
      MainResidentFloorWorkCm.fixed (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos) (fuel N)) := by
    have h0 := Wave3GConcreteGoldenStage2ReadyCm.stage2Top_rate hlow hBcol2425Q sOfX (fun _ w => w.huv) (fun _ _ => rfl)
      (c column.base.numerator.size) (c column.base.denominator.size) hFM_X hKW_X
    exact h0.mono (Eventually.of_forall fun N w => by
      dsimp only [stage2ConcreteW, sOfX]
      have hF : stage2FieldM column (w.pt.u * w.pt.v) = stage2FieldM column N := congrArg _ w.huv
      have hK : stage2KeyW column k (w.pt.u * w.pt.v) = stage2KeyW column k N := congrArg _ w.huv
      rw [hF, hK])
  have hMCapR : Rate (X := X) 0 (fun N _ => stage2MCap column privateRates margin k N) :=
    stage2MCap_rate0 room column privateRates z margin k zp colEq privateSlack marginBase
  have hCutSz : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    rationalCutoff_rate_1100.size
  have hWWCap : Rate (X := X) 0 (fun N _ => wideWordCap N) := hWideWRate.pull (fun _ _ => ())
  have hMainR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wMain) := by
    have hSavedW : Rate (X := X) 0 (fun N w =>
        width (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos))) := by
      have hDom : Rate (X := X) 0 (fun N _ =>
          4 * N.size + width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) + 4) :=
        (((c 4).left bits).add (c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)))).add (c 4)
      refine hDom.mono (Eventually.of_forall fun N w => ?_)
      change width (EnumeratedScheduleCm.packet (w.pt.u * w.pt.v)
        (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)) ≤ _
      unfold EnumeratedScheduleCm.packet
      rw [TreeIO.pair_width, w.huv]
      have := BitTape.Genus.width_num N; omega
    have hFare0 : Rate (X := X) 0 (fun N w =>
        CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos) .nil 0 0) :=
      Wave3GConcreteGoldenStage2InstCm.signedContext_fare_rate (X := X)
        (fun N w => splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
        (fun _ _ => .nil) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ w => w.huv) hSavedW (c (width T.nil)) (c (0 : ℕ).size) (c (0 : ℕ).size)
    have hCtxR : Rate (X := X) 0 (fun N w =>
        CofinalMainSignedContextCm.fare (splitQuery column privateRates margin (w.pt.u * w.pt.v) w.pt.pos) .nil 0 0 +
          30 * (stage2KeyW column k N + 8 * (FifthOwnRationalPopulation.rationalCutoff N).size + 20) + 200) :=
      (hFare0.add ((c 30).left ((hKW_X.add ((c 8).left hCutSz)).add (c 20)))).add (c 200)
    have hLoadR : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N _ =>
        CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
          (stage2ArchWCap N + 4 * N.size + 40) + 100) :=
      (hCeilR.right ((stage2ArchWCap_rate0.add ((c 4).left bits)).add (c 40))).add
        ((c 100).widen (by linarith))
    have hOvR : Rate (X := X) 0 (fun N w =>
        Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap MainSettledSettingCm.coordinates N
          (stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
          (stage2KeyW column k N) (stage2ArchWCap N)
          (FifthOwnRationalPopulation.rationalCutoff N) (FifthOwnRationalPopulation.rationalCutoff N)
          (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) N N 20) :=
      lapOverheadCap_rate_of_sizes (X := X) MainSettledSettingCm.coordinates
        hW_exact hKW_X stage2ArchWCap_rate0 hCutSz hCutSz hCeilR.size bits bits
    have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
      change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
    have hCap := stage2MainWorkCap_rate (X := X)
      (a := 2 * (B privateRates : ℝ) + (z : ℝ) / 2)
      (b := (B privateRates : ℝ) + (z : ℝ) / 2)
      (b_top := (B column : ℝ))
      (top := fun N w => Wave3GConcreteGoldenStage2ReadyCm.stage2Top (sOfX N w)
        (stage2FieldM column N) (stage2KeyW column k N))
      (W := fun _ w => stage2ConcreteW column privateRates margin k (w.pt.u * w.pt.v) w.pt.pos)
      (fuelC := fun N _ => fuel N)
      (by linarith) (by linarith)
      (rFeed.pull fun _ (w : X _) => w.pt) hCtxR hLoadR hCeilR hOvR hTopFixed_X
    exact hCap.mono (Eventually.of_forall fun _ w => w.hMainCap)
  have hRecR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wRec) :=
    ((stage2RecWorkCap_rate (X := X) hCeilR hMCapR).widen hTargetGe).mono
      (Eventually.of_forall fun _ w => w.hRecCap)
  have hScanMainR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wScanMain) := by
    have hCap : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N _ =>
        stage2ScanFeeCap (stage2MCap column privateRates margin k N)
          (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))) := by
      unfold stage2ScanFeeCap
      have hW := Walk.price_rate MainFactorPickCm.program hMCapR hCeilR
      exact ((hW.add ((c 4).left (hCeilR.right (hMCapR.add (c 1))))).add ((c 20).widen (by linarith))).mono
        (Eventually.of_forall fun _ _ => by dsimp only; omega)
    exact (hCap.widen hTargetGe).mono (Eventually.of_forall fun _ w => w.hScanMainCap)
  have hPrepR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wPrep) := by
    have hAuxR : Rate (X := X) (13 / 100 : ℝ) (fun N _ => auxGroups N * auxCount column N + 10) := by
      have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
        rw [auxColEq, room.countValue]
        linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
      have hAuxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
        (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hAuxLe)
      have hU : Rate (X := X) (13 / 100 : ℝ) (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using
          RetimedMainFloorSharpRateCm.units_rate (X := X) (b := (13 / 100 : ℚ)) (by norm_num)
      have hC : Rate (X := X) (13 / 100 : ℝ) (fun N _ => auxCount column N) :=
        hU.mono (Eventually.of_forall fun N _ => by
          unfold auxCount LatePrivateCutoffs.units
          apply Nat.pow_le_pow_right (by decide)
          apply Nat.ceil_mono
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAuxQ (Nat.cast_nonneg _)) (by norm_num))
      exact ((((c 8).left bits).left hC).add ((c 10).widen (by norm_num))).mono
        (Eventually.of_forall fun _ _ => by unfold auxGroups GroupedAuxNumeralsCm.groups; exact le_rfl)
    have hNoiseSz : Rate (X := X) 0 (fun N _ =>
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
    have hP1 : Rate (X := X) ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N _ =>
        3 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) *
          (stage2MCap column privateRates margin k N + 1)) * 10) :=
      (((c 3).left (hCeilR.right (hMCapR.add (c 1)))).right (c 10))
    have hP2 : Rate (X := X) 0 (fun N _ =>
        (stage2MCap column privateRates margin k N + N.size +
          (FifthOwnRationalPopulation.rationalCutoff N).size + 500) ^ 20) :=
      (((hMCapR.add bits).add hCutSz).add (c 500)).pow 20
    have hP3 : Rate (X := X) (13 / 100 : ℝ) (fun N _ =>
        (auxGroups N * auxCount column N + 10) *
          (stage2MCap column privateRates margin k N + N.size +
            (FifthOwnRationalPopulation.rationalCutoff N).size +
            (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 500) ^ 10) :=
      hAuxR.right (((((hMCapR.add bits).add hCutSz).add hNoiseSz).add (c 500)).pow 10)
    have hSum := (((((hP1.widen hTargetGe).add (hP2.widen (by linarith))).add
      (hP3.widen (by linarith))).add ((rFirst.pull fun _ (w : X _) => w.pt).widen h158Le)).add
      ((rGrouped.pull fun _ (w : X _) => w.pt).widen h158Le)).add
      ((rPrelude.pull fun _ (w : X _) => w.pt).widen h158Le)
    exact hSum.mono (Eventually.of_forall fun _ w => w.hPrepCap)
  have hWideR : Rate (X := X) (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N w => w.wWide) := by
    have hDWidePos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
      unfold RetimedWideGeometryCm.degreeRate; linarith
    have hNMainR : Rate (X := X) 0 (fun N _ => nMain N) :=
      bits.mono (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
          (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N h _
        unfold nMain Wave3GPrivateTenMainInputs.degree at *; omega)
    have hNWideR : Rate (X := X) 0 (fun N _ => nWide (B column) N) :=
      bits.mono (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually
          (δ := RetimedWideGeometryCm.degreeRate (B column)) hDWidePos.le] with N h _
        unfold nWide at *; omega)
    have hNGrpR : Rate (X := X) 0 (fun N _ => nGrp N) :=
      bits.mono (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
          Coppersmith.kappa_u_pos.le, eventually_gt_atTop (0 : ℕ)] with N h hPos _
        unfold nGrp; rw [Wave3GExactAuxDegree.exact N hPos]; omega)
    have hMWideSz : Rate (X := X) 0 (fun N _ => (MWide (B column) N).size) :=
      (Rate.bits (X := X)).mono (by
        filter_upwards [eventually_gt_atTop 0] with N hPos _
        exact Nat.size_le_size (height_le_self _ N hPos))
    have hRowWCapR : Rate (X := X) 0 (fun N _ =>
        32 * N.size + (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 6) *
          (16 * (max (FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N (B column)) N.size).size
            (FiniteGaussianCost.radius (AuxiliaryPrintedScales.noise N) N.size).size + 10) +
            16 * N.size + 60) + 200 + width BitYSetup.Field.fetch) := by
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
      exact ((((c 32).left bits).add ((hNMaxR.add (c 6)).left ((((c 16).left hTBits).add
        ((c 16).left bits)).add (c 60)))).add (c 200)).add (c (width BitYSetup.Field.fetch))
    have hMainLenR : Rate (X := X) (B privateRates : ℝ) (fun N w => w.mainWide.length) :=
      ((c 64).left hUPrivR).mono (Eventually.of_forall fun _ w => w.hWideProps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hKWideR : Rate (X := X) 0 (fun N w => w.KWide) := by
      have hWT : Rate (X := X) 0 (fun N _ => (wideTop N).size) :=
        (alphabet_rate_local Coppersmith.kappa_u (103 / 100) Coppersmith.kappa_u_pos (by norm_num)).size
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
      have h1 := nat_size_add_le (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) (2 * N)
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
        exact Wave3GConcreteGoldenStage1Cm.splitQuery_mainFixed column privateRates margin (w.pt.u * w.pt.v) w.pt.pos)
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
        have hF := Wave3GConcreteGoldenWideExecBridgeCm.wideDemandCap_fits
          w.firstLoWide w.firstHiWide w.loWide w.hiWide w.mainWide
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
      have h1 := nat_size_add_le
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N)
        (64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N)
      have h2 := nat_size_add_le
        (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)) (2 * N)
      have h3 : (2 * N).size ≤ N.size + 2 := by
        have h := BitYArithmetic.size_mul 2 N
        have : (2 : ℕ).size = 2 := by decide
        omega
      omega
    have hCap : Rate (X := X) (B privateRates : ℝ) (fun N _ =>
        (64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N + 1) *
          ((wideWordCap N + 4 * (CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) + 2 * N +
              64 * LatePrivateCutoffs.units (B privateRates) N * stage2MCap column privateRates margin k N).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff N).size + 4 * N.size + 100) + 50) ^ 6) :=
      (hItems.add ((c 1).widen hBprivPos.le)).right
        ((((((hWWCap.add ((c 4).left hOrdSz)).add ((c 4).left hCutSz)).add ((c 4).left bits)).add (c 100)).add (c 50)).pow 6)
    exact (hCap.widen (by linarith)).mono (Eventually.of_forall fun _ w => w.hScan1Cap)
  have hEv := scan1_earlyBillFits_eventual rh grh room column privateRates z margin k
    zp zSmall mp mr genEq colEq privateSlack marginBase hclock (X := X)
    (fun N (w : X N) => wFirst N w.pt) (fun N (w : X N) => wGrouped N w.pt)
    (fun N (w : X N) => wPrelude N w.pt)
    (fun _ w => w.wMain) (fun _ w => w.wRec) (fun _ w => w.wScanMain)
    (fun _ w => w.wPrep) (fun _ w => w.wWide) (fun _ w => w.wScan1)
    (rFirst.pull fun _ (w : X _) => w.pt) (rGrouped.pull fun _ (w : X _) => w.pt)
    (rPrelude.pull fun _ (w : X _) => w.pt)
    hMainR hRecR hScanMainR hPrepR hWideR hScan1R
  filter_upwards [hEv] with N hE w
  letI := w.pt.hu
  letI := w.pt.hv
  intro hcomp d
  exact hE w w.pt.u w.pt.v w.huv w.pt.pos w.pt.x.1 w.pt.x.2.1 (List.ofFn w.pt.x.2.2) w.pt.afterA
    w.pt.hA hcomp d

/-! ### Section 6.4. Non-Circular `¬ narrowReportGapBad` -> `missed narSum.report = false` -/

theorem not_narrow_bad_gives_no_miss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v before fresh : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ)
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
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader (NarrowTailOut u v))
    (dfltCN : NarrowTailOut u v)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hNotAuxFull : ¬ concreteAuxBadFull rh grh column privateRates margin before fresh
      large env excl rawBadGs rawMidStep mainOf occurrence ordinal rawNextLeaf
      dfltCN rawTailN (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf) x)
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × NarrowTailOut u v)
    (midN midS : List Bool) (narSum : NarrowAfterWideOut)
    (hTailDepth : ∀ p, (rawTailN p).depth ≤ narrowTailBudget column fresh (u * v))
    (hpfxN : (pfxOfTail rh grh (B column) rawTailN (x.1, x.2.1)).read (List.ofFn x.2.2) = some (aN, midN))
    (hadmitN : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aN)
    (hBandDepth : ∀ i : Fin column.descending.length,
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf (x.1, x.2.1) aN i).depth ≤
        narrowBandBudget column fresh (u * v))
    (hBandMean : ∀ i : Fin column.descending.length,
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf (x.1, x.2.1) aN i).mean
        (fun b => PrivateVirtualUniform.indicator (b = true)) ≤ narrowBandThreshold40 column)
    (hNarRead : (adaptiveNarrowReader rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2).read midN = some (narSum, midS)) :
    missed narSum.report = false ∧
    (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf (x.1, x.2.1) aN)).read midN =
      some (false, midS) := by
  have hNotNar := (not_or.mp (not_or.mp hNotAuxFull).2).2
  have hTailEq : guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN = rawTailN := by
    funext p; unfold guardedNarrowTail; exact guardDepth_eq (hTailDepth p)
  have hRsEq : guardedNarrowBandReaders40 column privateRates fresh
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf) (x.1, x.2.1) aN =
      adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf (x.1, x.2.1) aN := by
    funext i; unfold guardedNarrowBandReaders40
    exact guardBandReader_eq (hBandDepth i) (hBandMean i)
  have hAnyRead : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf (x.1, x.2.1) aN)).read midN =
      some (missed narSum.report, midS) := by
    rw [anyBandMiss_adaptiveBandReaders_eq, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨narSum, midS, hNarRead, rfl⟩
  have hFalse : missed narSum.report = false := by
    cases hm : missed narSum.report with
    | false => rfl
    | true =>
      have hpfxNG : (pfxOfTail rh grh (B column)
          (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
          (x.1, x.2.1)).read (List.ofFn x.2.2) = some (aN, midN) := by
        rw [hTailEq]; exact hpfxN
      have hAnyG : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
          (guardedNarrowBandReaders40 column privateRates fresh
            (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf) (x.1, x.2.1) aN)).read midN =
          some (true, midS) := by
        rw [hRsEq, hAnyRead, hm]
      unfold narrowReportGapBad goldenNarrowMiss at hNotNar
      rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hNotNar
      exact False.elim (hNotNar ⟨aN, midN, true, midS, hpfxNG, hAnyG, hadmitN, rfl⟩)
  exact ⟨hFalse, hFalse ▸ hAnyRead⟩

/-! ### Section 6.5. Wide Items Word & Rational-Prime Bounds (`FibreAnchorData.hWideWordCap`) -/

theorem wide_items_word_props
    {N W rowCount M wideWordCap : ℕ}
    (c : RelaxedDispatchCm.Mount N)
    (hReady : WideDirectCoefficientCm.Ready c W)
    (hGeom : RelaxedTerminalParityCm.Geometry c)
    (hWidthLe : ∀ R, c.field.Active R → R.width ≤ LateUniformProbeFamily.width N)
    (hRatLeTop : c.rational ≤ wideTop N)
    (hTopLeCut : wideTop N ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (hN1 : 1 ≤ N)
    (hQLe : c.field.Q ≤ N) (hRLe : c.field.r ≤ N)
    (hWordCap : ∀ p bits tail w, p.size ≤ N.size → c.top p bits = some (.row w, tail) →
      width (BitTape.Private.Log.wordTree w) ≤ wideWordCap)
    (mainRecs : List (Record N))
    (hMainKeysLe : ∀ r ∈ mainRecs,
      (HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) r).length ≤ M)
    (coins tail : List Bool) (outs : List (Outcome N Word))
    (hQueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) mainRecs)).read coins =
        some (outs, tail))
    (hCutLeN : FifthOwnRationalPopulation.rationalCutoff N ≤ N) :
    let ps := WideMainDemandCm.primes (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) mainRecs
    let wideItems := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount N) ps outs
    wideItems.length ≤ mainRecs.length * M ∧
    ∀ it ∈ wideItems,
      it.occurrence = 1 ∧
      it.ordinal ≤ WideAuxJobInputCm.origin rowCount N + wideItems.length ∧
      it.prime ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      (∀ w, it.reply = .row w →
        wideTop N < it.prime ∧
        width (BitTape.Private.Log.wordTree w) ≤ wideWordCap ∧
        (∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
          q ≤ wideTop N) ∧
        ∀ a ∈ w, ∀ pe ∈ a.rational,
          pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧ pe.2 ≤ 3 * N.size) := by
  intro ps wideItems
  have hPsLen : ps.length ≤ mainRecs.length * M := by
    have hFlat : (CappedPrivateDescendantDemandCm.requests (wideTop N)
        (FifthOwnRationalPopulation.rationalCutoff N) mainRecs).flatten.length ≤ mainRecs.length * M := by
      unfold CappedPrivateDescendantDemandCm.requests
      have go : ∀ rs : List (Record N),
          (∀ r ∈ rs, (HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) r).length ≤ M) →
          (rs.map (HistoryDemandSurveyCm.mainKeys (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N))).flatten.length ≤
            rs.length * M := by
        intro rs; induction rs with
        | nil => intro _; simp
        | cons r tl ih =>
          intro h
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := h r List.mem_cons_self
          have h2 := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
          omega
      exact go mainRecs hMainKeysLe
    have hPsLeFlat : ps.length ≤ (CappedPrivateDescendantDemandCm.requests (wideTop N)
        (FifthOwnRationalPopulation.rationalCutoff N) mainRecs).flatten.length := by
      have hNd : ps.Nodup := (BandDemandTargetMountCm.key_order _).imp (fun h => Nat.ne_of_lt h)
      rw [← List.toFinset_card_of_nodup hNd]
      refine (Finset.card_le_card fun p hp => ?_).trans (List.toFinset_card_le _)
      rw [List.mem_toFinset] at hp ⊢
      exact List.mem_flatten.mpr ((BandDemandTargetMountCm.key_mem _ p).mp hp)
    exact hPsLeFlat.trans hFlat
  have hItemsLen : wideItems.length ≤ ps.length := by
    have go : ∀ (occ ord : ℕ) (xs : List ℕ) (os : List (Outcome N Word)),
        (WideReachedQueueArchiveCm.items occ ord xs os).length ≤ xs.length := by
      intro occ ord xs; induction xs generalizing ord with
      | nil => intro os; cases os <;> simp [WideReachedQueueArchiveCm.items]
      | cons p xs' ih =>
        intro os; cases os with
        | nil => simp [WideReachedQueueArchiveCm.items]
        | cons o os' =>
          simp only [WideReachedQueueArchiveCm.items, List.length_cons]
          exact Nat.succ_le_succ (ih (ord + 1) os')
    exact go _ _ ps outs
  have hItemsOrdLe : ∀ (occ ord : ℕ) (xs : List ℕ) (os : List (Outcome N Word)),
      ∀ it ∈ WideReachedQueueArchiveCm.items occ ord xs os,
        it.occurrence = occ ∧ it.ordinal ≤ ord + (WideReachedQueueArchiveCm.items occ ord xs os).length ∧
        it.prime ∈ xs := by
    intro occ ord xs; induction xs generalizing ord with
    | nil => intro os it hit; cases os <;> cases hit
    | cons p xs' ih =>
      intro os it hit
      cases os with
      | nil => cases hit
      | cons o os' =>
        simp only [WideReachedQueueArchiveCm.items, List.length_cons] at hit ⊢
        rcases List.mem_cons.mp hit with rfl | htl
        · exact ⟨rfl, Nat.le_add_right ord _, List.mem_cons_self⟩
        · obtain ⟨h1, h2, h3⟩ := ih (ord + 1) os' it htl
          exact ⟨h1, by omega, List.mem_cons_of_mem _ h3⟩
  refine ⟨hItemsLen.trans hPsLen, fun it hit => ?_⟩
  obtain ⟨hOcc1, hOrdLe, hPInPs⟩ := hItemsOrdLe 1 (WideAuxJobInputCm.origin rowCount N) ps outs it hit
  have hPSel := WideDemandRangesCm.selected mainRecs (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) it.prime hPInPs
  refine ⟨hOcc1, hOrdLe, hPSel.2.1, fun w hw => ?_⟩
  obtain ⟨_, hHitFn⟩ := wideQueue_item_hit c ps (WideAuxJobInputCm.origin rowCount N) coins tail outs hQueue it hit
  obtain ⟨bits, rem, hTopHit⟩ := hHitFn w hw
  have hPSz : it.prime.size ≤ N.size := Nat.size_le_size (hPSel.2.1.trans hCutLeN)
  have hWLe := hWordCap it.prime bits rem w hPSz hTopHit
  have hBoxAll := wide_box_of_top_hit hReady hGeom hWidthLe hTopHit
  have hVer := RelaxedReturnedColumnsCm.root_verified hTopHit
  have hRatProps : ∀ a ∈ w, ∀ pe ∈ a.rational,
      pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧ pe.2 ≤ 3 * N.size := by
    intro a ha pe hpe
    have hVR := (hVer a ha).2
    have hExp := validRational_exp_le hQLe hRLe hN1 (hBoxAll a ha) hVR pe hpe
    have hPeLe : pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N :=
      (hVR.2.1 pe hpe).2.1.trans (max_le (hRatLeTop.trans hTopLeCut)
        (max_le hPSel.2.1 (Nat.pow_pos (by decide : 0 < 2))))
    exact ⟨(hVR.2.1 pe hpe).1, hPeLe, hExp⟩
  have hRuleQ : ∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
      q ≤ wideTop N := fun q e hIn =>
    (WideRelaxedAuxSourceCm.low c it.prime it.occurrence it.ordinal hTopHit hIn).trans hRatLeTop
  exact ⟨hPSel.1, hWLe, hRuleQ, hRatProps⟩

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec6Cm
