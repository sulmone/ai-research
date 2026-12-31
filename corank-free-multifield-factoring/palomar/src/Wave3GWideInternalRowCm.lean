/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GWideScheduleBaseCm
public import WideReachedRowLossCm
public import WideReachedMountedLossCm
public import WideDirectScheduleRateCm
public import RetimedWidePaidIncomingCm
public import RetimedWideMarkedDirectDebitCm
public import RetimedWideReachedVolumeQuotaCm
public import RetimedWideExecutionArithmeticCm
public import RetimedWideGateCountCm
public import Mathlib.NumberTheory.Bertrand
public import WideAuxNumericScheduleCm
import all WideReachedGateCm

@[expose] public section

noncomputable section
namespace Wave3GWideInternalRowCm

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales ActualFieldDegree
open BitAuxiliaryNumberSchedule (Frame)
open WideAuxNumericScheduleCm (Rates first frame algebraicBase threshold)
open WideRetimedThresholdCm (cutDegree)
open RetimedWideGeometryCm (degreeRate rationalCap rationalLoss innerWidth child)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open FifthOwnRationalPopulation (rationalCutoff timeTop mesh mainRanges)
open WideReachedSuffixDebitCm (Compatible cap status rowStatus added total)
open LateAuxiliaryRowDebit (factor seed)
open AuxiliaryScheduleBounds (intervalPrimes)
open AuxiliaryIncomingReferenceBudget (band)
open Wave3GWideScheduleBaseCm (wideForm wideField wideMount alphabet_tendsto_atTop alphabet_four_mul_le
  alphabet_le_three_quarter_height stock_le_topBits_eventual harmonic_interval_le price_coeff_le
  iter_antitone two_tail_bounds marked_supported_congr wide_compatible_eventual)
open scoped Classical BigOperators Topology

theorem wide_internal_row_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (epsPos : 0 < (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000)
    (idx : Fin 25) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (odd : Odd N), MainPrivateGenusLimit.Rough N →
      ∀ {n M : ℕ},
      n + 2 = degree (degreeRate rates.base) N →
      M = height (degreeRate rates.base) N →
      ∀ (large : 64 ≤ N.size) (hM4 : 4 ≤ M) (rs : List Frame),
      (frame rates N (n + 2) idx.val).child = cap (algebraicBase rates N) rs →
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := (BitOrderedBaseSeed.seed N n M odd hM4).base.form
      added (M := M) u f (wideMount rh cg rates N n M)
        (frame rates N (n + 2) idx.val) rs ≤
        factor N * (seed N + sqrt (total (M := M) (algebraicBase rates N) u f
          (wideMount rh cg rates N n M) rs)) := by
  intro cg
  by_cases hAtBase : rates.iter idx.val = rates.base
  · filter_upwards [IntegerInputScales.geometry] with N geo
    intro nz odd _rough n M _hdeg hM large hM4 rs _hcap u f
    have hnext_base : rates.iter (idx.val + 1) = rates.base := by
      have hreal : (rates.iter (idx.val + 1) : ℝ) = (rates.base : ℝ) := by
        change (rates.child (rates.iter idx.val) : ℝ) = (rates.base : ℝ)
        rw [rates.child_real rad, hAtBase]
        unfold child
        exact max_eq_left ((RetimedWideGeometryCm.bounds lo hi epsPos.le epsHi).2.2.2.2.1.trans (by linarith))
      exact_mod_cast hreal
    have hRchild : (frame rates N (n + 2) idx.val).child = algebraicBase rates N := by
      change threshold rates N (n + 2) (rates.iter (idx.val + 1)) = algebraicBase rates N
      simp [threshold, hnext_base]
    have hRparent : (frame rates N (n + 2) idx.val).parent = algebraicBase rates N := by
      change threshold rates N (n + 2) (rates.iter idx.val) = algebraicBase rates N
      simp [threshold, hAtBase]
    have hempty : intervalPrimes (frame rates N (n + 2) idx.val).child
        (frame rates N (n + 2) idx.val).parent = ∅ := by
      rw [hRchild, hRparent]
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨h1, h2⟩ := mem_Ioc.mp (mem_filter.mp hq).1
      omega
    unfold added
    rw [hempty, sum_empty]
    have hf0 : 0 ≤ factor N := by unfold factor; exact pow_nonneg (zero_le_one.trans geo.1) _
    have hs0 : 0 ≤ seed N := rpow_nonneg (zero_le_one.trans geo.1) _
    exact mul_nonneg hf0 (add_nonneg hs0 (sqrt_nonneg _))
  · let β : ℝ := rates.base
    let ε : ℝ := rates.reserve
    let d : ℝ := degreeRate β
    let P : ℝ := rates.iter idx.val
    let W : ℝ := innerWidth β ε P
    let Yc : ℝ := child β ε P
    let dc : ℝ := cutDegree rates (rates.iter (idx.val + 1))
    have bp : 0 < β := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lo
    have dp : 0 < d := by unfold d degreeRate; positivity
    have dlt2 : d < 2 := by unfold d degreeRate; linarith only [hi]
    obtain ⟨hP_lo_q, hP_hi⟩ := WideDirectReportGeometryCm.iter_range rates rad lo hi epsPos.le epsHi idx.val
    have hP_lt_q : rates.base < rates.iter idx.val := lt_of_le_of_ne hP_lo_q (Ne.symm hAtBase)
    have hP_lt : β < P := by dsimp only [β, P]; exact_mod_cast hP_lt_q
    have hP_lo : β ≤ P := hP_lt.le
    have Pp : 0 < P := bp.trans hP_lt
    have hYc_eq : (rates.iter (idx.val + 1) : ℝ) = Yc := rates.child_real rad (rates.iter idx.val)
    have hW_eq : (rates.width (rates.iter idx.val) : ℝ) = W := rates.width_real (rates.iter idx.val)
    have dcp : 0 < dc := WideRetimedThresholdCm.positive rates bp _
    have geom : Window β W Yc := RetimedWideOrdinaryGeometryCm.inner lo hi epsPos.le epsHi hP_lo
    have wp : 0 < W := bp.trans_le geom.wide
    have yp : 0 < Yc := bp.trans_le geom.cutoff
    have hmargin : numerator β W / (3 * Yc) + rationalLoss β ≤ β - ε :=
      RetimedWideGeometryCm.inner_paid lo hi epsPos.le epsHi
    have hYc_lt_P : Yc < P := by
      have hc := (RetimedWideGeometryCm.contraction lo hi epsPos.le epsHi hP_lo).2
      dsimp only [Yc]
      linarith only [hc, hP_lt]
    have hwidth_ineq : β + ε ≤ 2 * W - Yc := by
      dsimp only [W, innerWidth]
      linarith only [hYc_lt_P]
    have hYc_lt_W : Yc < W := by
      have hc := (RetimedWideGeometryCm.contraction lo hi epsPos.le epsHi hP_lo).2
      dsimp only [Yc, W, innerWidth]
      linarith only [hc, hP_lo, epsPos]
    have hP_lt_7Yc : P < 7 * Yc := by
      have hd_lo : (57 / 40 : ℝ) ≤ d := by dsimp [d, degreeRate]; linarith only [lo]
      have hden_hi : RetimedWideGeometryCm.denominator β ε ≤ 3 := by
        have hrl : 0 ≤ rationalLoss β := by unfold rationalLoss rationalCap; positivity
        unfold RetimedWideGeometryCm.denominator
        linarith only [hi, hrl, epsPos.le]
      have hden_pos := (RetimedWideGeometryCm.bounds lo hi epsPos.le epsHi).2.1
      have hraw_le : RetimedWideGeometryCm.rawChild β ε P ≤ Yc := le_max_right _ _
      have hmul := (div_le_iff₀ hden_pos).mp hraw_le
      have hnum : P / 2 ≤ 1 / d + d * W := by
        dsimp only [W, innerWidth]
        have h1 : 0 ≤ 1 / d := by positivity
        have h2 : (1 : ℝ) * ((P + β + ε) / 2) ≤ d * ((P + β + ε) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hd_lo]) (by positivity)
        linarith only [h1, h2, bp, epsPos]
      have h3 : Yc * RetimedWideGeometryCm.denominator β ε ≤ 3 * Yc := by nlinarith only [hden_hi, yp]
      linarith only [hmul, hnum, h3, yp]
    obtain ⟨mid7, hP_mid7, hmid7_7⟩ := exists_between hP_lt_7Yc
    have hchildTop := alphabet_tendsto_atTop dcp yp
    have hiter0_ge : rates.iter (idx.val + 1) ≤ rates.iter 0 := by
      have hmono : ∀ m : ℕ, rates.iter m ≤ rates.iter 0 := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact (iter_antitone rates rad lo hi epsPos.le epsHi m).trans ihm
      exact hmono (idx.val + 1)
    have hcut_first : ∀ᶠ N : ℕ in atTop, ∀ {d_deg : ℕ}, d_deg = degree d N →
        (frame rates N d_deg idx.val).child ≤ (first rates N d_deg).child := by
      rcases eq_or_lt_of_le hiter0_ge with heq | hlt
      · refine Eventually.of_forall (fun N d_deg _ => ?_)
        change threshold rates N d_deg (rates.iter (idx.val + 1)) ≤ threshold rates N d_deg (rates.iter 0)
        rw [heq]
      · have hltR : Yc < (rates.iter 0 : ℝ) := by rw [← hYc_eq]; exact_mod_cast hlt
        filter_upwards [alphabet_four_mul_le dcp yp
          (WideRetimedThresholdCm.positive rates bp (rates.iter 0)) (yp.trans hltR) hltR] with N h4 d_deg hd
        have hi1 : (frame rates N d_deg idx.val).child = alphabet dc (rates.iter (idx.val + 1)) N :=
          WideRetimedThresholdCm.inner rates hd idx.val
        have hs0 : (first rates N d_deg).child =
            alphabet (cutDegree rates (rates.iter 0)) (rates.iter 0) N :=
          WideRetimedThresholdCm.source rates hd
        rw [hi1, hs0]
        rw [← hYc_eq] at h4
        omega
    filter_upwards [
      RetimedWidePaidIncomingCm.field rh grh (dr := d) (T := P) lo hi geom dcp (by norm_num : (0 : ℝ) ≤ 1025)
        dp Pp epsPos epsHi hmargin hwidth_ineq,
      RetimedWideMarkedDirectDebitCm.internal rh grh (β := rates.base) (ε := ε) (P := P) (dc := dc)
        lo hi epsPos epsHi hP_lo dcp,
      RetimedWideReachedVolumeQuotaCm.internal rh grh (β := rates.base) (ε := ε) (P := P) (dc := dc)
        lo hi epsPos epsHi hP_lo dcp,
      RetimedWideExecutionArithmeticCm.coefficients d dp dlt2,
      PhysicalAuxiliaryBaseCenter.scales d dp dlt2,
      WideDirectScheduleRateCm.large rates bp,
      WideDirectReportGeometryCm.eventual rates rad lo hi epsPos.le epsHi,
      stock_le_topBits_eventual,
      hcut_first,
      wide_compatible_eventual rates rad lo hi epsPos.le epsHi,
      hchildTop.eventually (AuxiliaryExecutedGatePrice.misses32 rh (Wave3GClosedAnalyticWitnessesCm.fibres rh grh)),
      alphabet_four_mul_le dcp yp dp Pp hYc_lt_P,
      alphabet_four_mul_le dcp yp dp wp hYc_lt_W,
      alphabet_le_three_quarter_height dp dp wp,
      alphabet_le_three_quarter_height dp dp Pp,
      alphabet_four_mul_le dp (by norm_num : (0 : ℝ) < 9 / 10) dcp yp
        (by linarith only [lo, geom.cutoff]),
      alphabet_four_mul_le dp (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 83 / 100) bp
        (by linarith only [lo]),
      (alphabet_tendsto_atTop dp (by norm_num : (0 : ℝ) < 9 / 10)).eventually_ge_atTop 8,
      (alphabetScale d P dp Pp).eventually (Iio_mem_nhds (lt_min (show P < 1025 by linarith only [hP_hi]) hP_mid7)),
      (alphabetScale dc Yc dcp yp).eventually (Ioi_mem_nhds (show mid7 / 7 < Yc by linarith)),
      mainRanges,
      IntegerInputScales.geometry,
      timeTop.eventually_gt_atTop 0,
      Dtop.eventually_ge_atTop 50000,
      eventually_gt_atTop (16 : ℕ)]
      with N hPaidIn hDirect hQuota hCoeff hScales hLarge hRep hStockTop hCutFirst hComp hChildNum
        hChildParent hChildW hWidthM hParentM h910Y h910Base hA910_8 hP_mid hYc_mid hMain hGeo hHpos hD50k hN16
    intro nz odd rough n M hdeg hM
    subst hM
    intro large hM4 rs hcap u f
    let M := height d N
    have hNpos : 0 < N := Nat.lt_trans (by decide : 0 < 16) hN16
    let seedObj := BitOrderedBaseSeed.seed N n M odd hM4
    let R := frame rates N (n + 2) idx.val
    let base := algebraicBase rates N
    let C := intervalPrimes base R.child
    letI : ∀ q : (C : Type), Fact q.val.Prime := fun q => ⟨(mem_filter.mp q.property).2⟩
    let e := bits dc Yc N
    let e₀ := bits d P N
    let Y := alphabet dc Yc N
    let V := alphabet d W N
    let y := alphabet d rationalCap N
    have hbaseEq : base = alphabet (83 / 100) β N := WideRetimedThresholdCm.common rates.base N
    have hRchild : R.child = Y := by
      have h := WideRetimedThresholdCm.inner rates hdeg idx.val
      simpa only [R, Y, dc, hYc_eq] using h
    have hRparent : R.parent = alphabet d P N := by
      have h := WideRetimedThresholdCm.exact rates hdeg (rates.iter idx.val)
      have hcd : cutDegree rates (rates.iter idx.val) = d := by
        unfold cutDegree
        rw [ite_eq_right hAtBase]
      simpa only [R, frame, hcd, P] using h
    have hRwidth : R.width = V := by
      change WideAuxNumericScheduleCm.auxiliary rates N (n + 2) (rates.width (rates.iter idx.val)) = V
      rw [WideAuxHandoffCm.alphabet rates hdeg, hW_eq]
    have hratEq : WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2) = y :=
      WideAuxHandoffCm.cutoff rates hdeg rad
    have hlower : R.child = 2 ^ e := hRchild
    have hupper : R.parent = 2 ^ e₀ := hRparent
    have hY_le_e0 : Y ≤ alphabet d P N := (Nat.le_mul_of_pos_left Y (by decide : 0 < 4)).trans hChildParent
    have hcuts : e ≤ e₀ := by
      have h1 : 2 ^ e ≤ 2 ^ e₀ := hY_le_e0
      by_contra hgt
      exact Nat.not_lt.mpr h1 (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge hgt))
    have hy_stock : y ≤ rationalCutoff N := by
      let hdummy := wideField rh cg N n M 0 0 []
      have h1 := (hRep hdummy hdeg).1
      change WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2) ≤ rationalCutoff N at h1
      rwa [hratEq] at h1
    have hY_stock : Y ≤ rationalCutoff N := by
      let hdummy := wideField rh cg N n M 0 0 []
      have hact : R ∈ (WideAuxNumericScheduleCm.mount rates hdummy).field.S.first ::
          (WideAuxNumericScheduleCm.mount rates hdummy).field.S.tail :=
        List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩)
      rw [← hRchild]
      exact (hRep hdummy hdeg).2 R hact
    have hy_rough : ∀ l : ℕ, l.Prime → l ≤ y → ¬ l ∣ N :=
      fun l hl hle => rough l hl (hle.trans (hy_stock.trans hStockTop))
    have hC_rough : ∀ q ∈ C, ¬ q ∣ N := by
      intro q hq
      have hqp : q.Prime := (mem_filter.mp hq).2
      have hqle : q ≤ Y := hRchild ▸ (mem_Ioc.mp (mem_filter.mp hq).1).2
      exact rough q hqp (hqle.trans (hY_stock.trans hStockTop))
    have hC_cop : ∀ Q ∈ fieldPrimes M, ∀ q ∈ C, Q.Coprime q := by
      intro Q hQ q hq
      have hqp : q.Prime := (mem_filter.mp hq).2
      have hQp : Q.Prime := (fieldPrimeData hQ).1
      have hqle : q ≤ 3 * M / 4 :=
        ((hRchild ▸ (mem_Ioc.mp (mem_filter.mp hq).1).2).trans hY_le_e0).trans hParentM
      have hltQ : q < Q := hqle.trans_lt (fieldPrimeData hQ).2.1
      exact hQp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hqp.pos hltQ)
    have hlogs : ∀ l : ℕ, 0 < l → l ≤ 2 ^ e₀ →
        log (l : ℝ) ≤ 1025 * H N ∧ log (l : ℝ) ≤ 7 * OriginalUniformSignedScales.levelY e := by
      intro l hlpos hlle
      have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hlpos
      have hlog_le : log (l : ℝ) ≤ log ((2 ^ e₀ : ℕ) : ℝ) :=
        log_le_log hlR (by exact_mod_cast hlle)
      have hP_lt1 : log ((2 ^ e₀ : ℕ) : ℝ) < min 1025 mid7 * H N :=
        (div_lt_iff₀ hHpos).mp hP_mid
      have hYc_gt : (mid7 / 7) * H N < log (Y : ℝ) :=
        (lt_div_iff₀ hHpos).mp hYc_mid
      have h1025 : min 1025 mid7 * H N ≤ 1025 * H N :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hHpos.le
      have hmid : min 1025 mid7 * H N ≤ mid7 * H N :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hHpos.le
      refine ⟨hlog_le.trans (hP_lt1.le.trans h1025), ?_⟩
      unfold OriginalUniformSignedScales.levelY
      change log (l : ℝ) ≤ 7 * log (Y : ℝ)
      linarith
    have hA910_ne0 : alphabet d (9 / 10) N ≠ 0 := Nat.ne_of_gt ((by decide : 0 < 8).trans_le hA910_8)
    obtain ⟨q₀, hq₀_pr, hq₀_gt, hq₀_le2⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (alphabet d (9 / 10) N) hA910_ne0
    letI : Fact q₀.Prime := ⟨hq₀_pr⟩
    have hq₀_2 : 2 < q₀ := (by decide : 2 < 8).trans_le (hA910_8.trans hq₀_gt.le)
    have hq₀_Y : q₀ ≤ Y := hq₀_le2.trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans h910Y)
    have hq₀_e0 : q₀ ≤ alphabet d P N := hq₀_Y.trans hY_le_e0
    have hτ_all := (hPaidIn n q₀ e₀ hdeg hq₀_2 hq₀_gt.le hq₀_Y hq₀_e0 le_rfl
      (hlogs q₀ hq₀_pr.pos hq₀_e0).1 hy_rough hlogs
      seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large).1
    let w : ℕ → ℕ → ℝ := fun k l => RetimedWidePaidOctaveCm.weight d W N (2 ^ k) e l
    have hw0 : ∀ k ∈ Ico e e₀, ∀ l ∈ band k, 0 ≤ w k l := by
      intro k hk l hl
      unfold w RetimedWidePaidOctaveCm.weight
      exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hτ_all k hk l hl).1.le)
    let μ_fn : ℕ → ℕ → ∀ l : ℕ, ZMod l → ℝ := fun Q r l s =>
      ∑ v ∈ AuxiliaryTaggedPoints.points l 1 y M V Q r s,
        PhysicalPointTest.ref (.ordinary (e := e)) ⌊AuxiliaryPointDensity.radius d N l Q r v⌋₊
          (FifthSourceUnit.step Q r v).natAbs
    let G_int : ∀ l : ℕ, ℕ → ℕ → ZMod l → (Fin (n + 2) → ℤ) → ℝ := fun l Q r s c =>
      if AuxiliaryOriginalMoment.count l 1 y M V Q (r, s) <
          AuxiliaryTaggedPopulation.reference l 1 y M V / 2 ∨
        RetimedWideGridProbabilityCm.bad 1 y (mesh N) M V Q (r, s) ≠ 0 then 1
      else RetimedWideOrdinaryTwoTailCm.bad (μ_fn Q r l s)
        (RetimedWideOrdinaryVarianceCm.rand (Q := Q) (r := r) 1 Y y M V (f Q r) s (some c))
    let direct : AuxiliaryRowRecurrence.State := fun l Q r s xs =>
      ¬ AuxiliaryExecutedHeight.Supported N xs ∨
        G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs) ≠ 0
    let prices : ℕ → ℝ
      | 0 => (D N) ^ 4
      | _ => (D N) ^ (103 : ℝ)
    have hbase_le_Y : base ≤ 2 ^ e := by
      rw [← hlower]
      have hmem : R ∈ List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val) :=
        List.mem_ofFn.mpr ⟨idx, rfl⟩
      have hall_comp : ∀ xs : List Frame, Compatible base xs → ∀ R' ∈ xs, base ≤ R'.child := by
        intro xs hxs R' hR'
        induction xs with
        | nil => cases hR'
        | cons x rest ih =>
          rcases List.mem_cons.mp hR' with rfl | hrest
          · exact hxs.1
          · exact ih hxs.2.2.2 hrest
      exact hall_comp _ (hComp hdeg) R hmem
    have hV_le_M : V ≤ height d N :=
      hWidthM.trans (Nat.div_le_of_le_mul (by omega : 3 * height d N ≤ 4 * height d N))
    have hlocal : ∀ Q ∈ fieldPrimes M, ∀ r ∈ offsets M, ∀ xs : List (Option ℤ),
        xs.length = n + 2 → ∀ k ∈ Ico e e₀, ∀ l ∈ band k, ∀ a ∈ range l,
          marked Q r (f Q r) (a : ZMod l) xs →
          (if rowStatus (wideMount rh cg rates N n M) R rs l Q r (a : ZMod l) xs then 1 / (l : ℝ) else 0) ≤
            (if direct l Q r (a : ZMod l) xs then 1 / (l : ℝ) else 0) +
              w k l * RetimedWideChildExchangeCm.loss (Q := Q) (r := r) (f Q r) xs
                (AuxiliaryActualIncidence.carrier 1 y M V Q r) R.child l a C
                (fun q s => status (wideMount rh cg rates N n M) rs q Q r s xs) := by
      intro Q hQ r hr xs hlen k hk l hl a ha hmark
      have hl_pr : l.Prime := (mem_filter.mp hl).2
      letI : Fact l.Prime := ⟨hl_pr⟩
      let s : ZMod l := (a : ZMod l)
      have hs_val : s.val = a := ZMod.val_natCast_of_lt (mem_range.mp ha)
      let c := wideMount rh cg rates N n M Q r xs
      have hc_Q : c.field.Q = Q := rfl
      have hc_r : c.field.r = r := rfl
      have hc_M : c.field.S.height = M := rfl
      have hc_base : c.field.S.base = base := rfl
      have hc_inv : c.field.S.inverse = base := rfl
      have hc_rat : c.rational = y := hratEq
      have hkeys_eq : WideReachedCleanDebitCm.keys c R = C := rfl
      have hcar_eq : WideReachedCleanDebitCm.carrier c R (.internal l s) =
          AuxiliaryActualIncidence.carrier 1 y M V Q r := by
        unfold WideReachedCleanDebitCm.carrier
        rw [hc_rat, hc_M, hRwidth, hc_Q, hc_r]
        rfl
      have hτp : 0 < RetimedWidePaidOctaveCm.threshold d W N (2 ^ k) e l := (hτ_all k hk l hl).1
      have hnum_cb : ¬ direct l Q r s xs →
          WideReachedLocalFailureCm.Numeric c R (.internal l s) (μ_fn Q r l s)
            ((R.width : ℝ) ^ 2 / ((1 : ℝ) * l)) ∧
          RetimedWidePaidOctaveCm.threshold d W N (2 ^ k) e l ≤ μ_fn Q r l s := by
        intro hnd
        have hsup : AuxiliaryExecutedHeight.Supported N xs := not_not.mp (not_or.mp hnd).1
        have hG0 : G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs) = 0 :=
          not_not.mp (not_or.mp hnd).2
        have hno_rat : ¬ (AuxiliaryOriginalMoment.count l 1 y M V Q (r, s) <
            AuxiliaryTaggedPopulation.reference l 1 y M V / 2 ∨
          RetimedWideGridProbabilityCm.bad 1 y (mesh N) M V Q (r, s) ≠ 0) := by
          intro hbad
          dsimp only [G_int] at hG0
          rw [ite_eq_left hbad] at hG0
          norm_num at hG0
        have hmany : AuxiliaryTaggedPopulation.reference l 1 y M V / 2 ≤
            (AuxiliaryTaggedPoints.points l 1 y M V Q r s).card :=
          le_of_not_gt (not_or.mp hno_rat).1
        dsimp only [G_int] at hG0
        rw [ite_eq_right hno_rat] at hG0
        obtain ⟨hoz_lo, hoz_hi⟩ := two_tail_bounds hG0
        have hl_lo : base < l :=
          (hbase_le_Y.trans (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1)).trans_lt
            (mem_Ioc.mp (mem_filter.mp hl).1).1
        have hl_hi : l ≤ alphabet d P N := by
          have h1 := (mem_Ioc.mp (mem_filter.mp hl).1).2
          have h2 : 2 * 2 ^ k ≤ 2 ^ e₀ := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (mem_Ico.mp hk).2)
          exact h1.trans h2
        have hpaid := hQuota l hl_pr hl_lo hl_hi Q hQ r hr s hmany
        have hτ_le : RetimedWidePaidOctaveCm.threshold d W N (2 ^ k) e l ≤ μ_fn Q r l s :=
          (hτ_all k hk l hl).2 Q hQ r hr s hmany
        have hl_lt_Q : l < Q := (hl_hi.trans hParentM).trans_lt (fieldPrimeData hQ).2.1
        have hbox : 16 ≤ c.field.S.height * R.width :=
          hLarge (wideField rh cg N n M Q r xs) rfl R
            (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨idx, rfl⟩))
        have halg_num : AuxiliaryExecutedFrameGate.Numeric N R.child := by
          rw [hRchild]
          intro x hx hcap_x hsm_x
          exact hChildNum N x hNpos hx hcap_x hsm_x
        have hden_gap : R.child ≤ R.width / 2 := by
          rw [hRchild, hRwidth]
          have : 2 * Y ≤ V := ((Nat.mul_le_mul_right Y (by decide : 2 ≤ 4)).trans hChildW)
          exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by rw [Nat.mul_comm]; exact this)
        have hcut_f : R.child ≤ c.field.S.first.child := hCutFirst hdeg
        have hargs : ∀ v ∈ WideReachedGateCm.ordinaryPoints c R (.internal l s),
            AuxiliaryExecutedArguments.rational 1 Q r v ≤ N ^ 3 ∧
            AuxiliaryExecutedArguments.algebraic l c.field.F v ≤ N ^ 3 := by
          intro v hv
          have hsub_dom : v ∈ (AuxiliaryExecutedFrame.Mode.internal l s).domain (height d N) V Q r := by
            have h1 := WideReachedQuotaGeometryCm.ordinary_subset c R (.internal l s) hl_pr hmark.1 hv
            have h2 := WideReachedQuotaGeometryCm.rational_subset c R (.internal l s) hl_pr hQ hr hl_lt_Q h1
            unfold WideReachedTrialLawCm.domain at h2
            rw [hc_M, hRwidth, hc_Q, hc_r] at h2
            exact h2
          have hcf : ∀ i, (c.field.F i).natAbs ≤ N := by
            intro i
            have h1 := hCoeff hdeg seedObj.base Q hQ r hr xs hsup i
            have hdc : ∀ j, drawCoordinate
                (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)) j =
                drawCoordinate xs j := by
              intro j
              by_cases hj : j < n + 2
              · rcases j with _ | _ | m <;>
                  simp [drawCoordinate, VectorCoefficientLaw.listed, PhysicalFiniteSampler.decode, hj]
              · have hj' : xs.length ≤ j := by omega
                simp [drawCoordinate, VectorCoefficientLaw.listed, hj, hj']
            have heq : c.field.F i = sampledForm Q r (seedObj.base.form Q r) xs i := by
              change sampledForm Q r (BitYSetup.Field.baseForm N n Q r)
                (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)) i = _
              unfold sampledForm
              simp only [hdc]
              rfl
            rwa [heq]
          exact RetimedWideExecutionArithmeticCm.arguments d (.internal l s) c.field.F Q r v
            hNpos hdeg hV_le_M hr hcf hScales.1 hsub_dom
        have hord_eq : ((WideReachedGateCm.ordinaryPoints c R (.internal l s)).card : ℝ) =
            RetimedWideOrdinaryVarianceCm.rand (Q := Q) (r := r) 1 Y y M V (f Q r) s
              (some (PhysicalFiniteSampler.decode (n + 2) xs)) := by
          have hgc := RetimedWideGateCountCm.internal (n := n) c R s rfl (f Q r) xs rfl hmark hlen
          rw [hc_rat, hc_M, hRwidth, hRchild, hc_Q, hc_r] at hgc
          exact hgc
        have hrat_eq : WideReachedGateCm.rationalPoints c R (.internal l s) =
            AuxiliaryTaggedPoints.points l 1 y M V Q r s := by
          unfold WideReachedGateCm.rationalPoints AuxiliaryExecutedFrame.Mode.rationalSet
          rw [hc_rat, hc_M, hRwidth, hc_Q, hc_r]
        refine ⟨⟨hl_pr, hmark.1, hQ, hr, hl_lt_Q, hbox, halg_num, hden_gap, hcut_f, hargs,
          by rw [hc_inv, hbaseEq]; exact Nat.pow_pos (by decide),
          hpaid.1, by rwa [hord_eq], by rwa [hord_eq],
          by rw [hrat_eq, hc_inv]; exact hpaid.2.1,
          by simp [AuxiliaryExecutedFrame.Mode.tag, AuxiliaryExecutedFrame.Mode.parent],
          by rw [hRwidth, hc_inv]; have h := hpaid.2.2; rw [Nat.cast_one] at h; exact h⟩, hτ_le⟩
      have hdeb := WideReachedMountedLossCm.internal rh cg c R rs s (f Q r) xs rfl rfl
        (direct l Q r s xs) hl_pr.pos hτp hnum_cb
      rw [hs_val, hcar_eq, hkeys_eq] at hdeb
      convert hdeb <;> rfl
    have hdirect_bound : (∑ k ∈ Ico e e₀, ∑ l ∈ band k,
        AuxiliaryRowRecurrence.term (M := M) u f direct l) ≤ factor N * seed N := by
      have hper_band : ∀ k ∈ Ico e e₀,
          (∑ l ∈ band k, AuxiliaryRowRecurrence.term (M := M) u f direct l) ≤ 5000 * seed N := by
        intro k hk
        have hper_l : ∀ l ∈ band k,
            AuxiliaryRowRecurrence.term (M := M) u f direct l ≤ 5000 * seed N * (1 / (l : ℝ)) := by
          intro l hl
          have hl_pr : l.Prime := (mem_filter.mp hl).2
          letI : Fact l.Prime := ⟨hl_pr⟩
          letI : NeZero l := ⟨hl_pr.ne_zero⟩
          rw [AuxiliaryRowRecurrence.termEq]
          unfold AuxiliaryChildDebit.childMass
          have hcongr : markedMean u M f (fun Q r (s : ZMod l) xs => if direct l Q r s xs then (1 : ℝ) else 0) =
              markedMean u M f (fun Q r (s : ZMod l) xs =>
                G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs)) := by
            apply marked_supported_congr large f
            intro Q r s xs _ hsup
            have hval : G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs) = 0 ∨
                G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs) = 1 := by
              dsimp only [G_int, RetimedWideOrdinaryTwoTailCm.bad]
              split
              · exact Or.inr rfl
              · split
                · exact Or.inr rfl
                · exact Or.inl rfl
            rcases hval with h0 | h1
            · simp [direct, hsup, h0]
            · simp [direct, hsup, h1]
          have hcongr' : markedMean u M f (fun Q r (s : ZMod l) xs =>
              @ite ℝ (direct l Q r s xs) (Classical.propDecidable _) 1 0) =
              markedMean u M f (fun Q r (s : ZMod l) xs =>
                G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs)) := by
            convert hcongr
          rw [hcongr']
          have hl_lo : base < l :=
            (hbase_le_Y.trans (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1)).trans_lt
              (mem_Ioc.mp (mem_filter.mp hl).1).1
          have hl_hi : l ≤ alphabet d P N := by
            have h1 := (mem_Ioc.mp (mem_filter.mp hl).1).2
            have h2 : 2 * 2 ^ k ≤ 2 ^ e₀ := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (mem_Ico.mp hk).2)
            exact h1.trans h2
          have hd_est : markedMean u M f (fun Q r (s : ZMod l) xs =>
              G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs)) ≤ 5000 * seed N :=
            (hDirect n l hl_lo hl_hi hdeg hy_rough
              seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large).2
          calc markedMean u M f (fun Q r (s : ZMod l) xs =>
                G_int l Q r s (PhysicalFiniteSampler.decode (n + 2) xs)) / (l : ℝ)
              ≤ (5000 * seed N) / (l : ℝ) := div_le_div_of_nonneg_right hd_est (Nat.cast_nonneg l)
            _ = 5000 * seed N * (1 / (l : ℝ)) := by ring
        calc (∑ l ∈ band k, AuxiliaryRowRecurrence.term (M := M) u f direct l)
            ≤ ∑ l ∈ band k, 5000 * seed N * (1 / (l : ℝ)) := sum_le_sum hper_l
          _ = 5000 * seed N * ∑ l ∈ band k, 1 / (l : ℝ) := by rw [← mul_sum]
          _ ≤ 5000 * seed N * 1 :=
              mul_le_mul_of_nonneg_left (AuxiliaryIncomingReferenceBudget.harmonic k)
                (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans hGeo.1) _))
          _ = 5000 * seed N := mul_one _
      have hcard_Ico : ((Ico e e₀).card : ℝ) ≤ 2050 * (D N) ^ 2 := by
        have h2e0_pos : 0 < 2 ^ e₀ := Nat.pow_pos (by decide)
        have hoct := (hlogs (2 ^ e₀) h2e0_pos le_rfl).1
        rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hoct
        have hlg : (1 / 2 : ℝ) ≤ log 2 :=
          (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
        have hhalf := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg e₀)
        have he0_le : (e₀ : ℝ) ≤ 2050 * H N := by linarith only [hoct, hhalf]
        have hH_le : H N ≤ (D N) ^ 2 := by
          unfold H
          rw [pow_two]
          have hroot : (D N) ^ (1 / 3 : ℝ) ≤ D N :=
            (rpow_le_rpow_of_exponent_le hGeo.1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one _)
          exact mul_le_mul hroot hGeo.2.2.2.2 (zero_le_one.trans hGeo.2.1) (zero_le_one.trans hGeo.1)
        have hc_le : ((Ico e e₀).card : ℝ) ≤ e₀ := by
          exact_mod_cast (show (Ico e e₀).card ≤ e₀ by simp only [Nat.card_Ico]; exact Nat.sub_le _ _)
        exact hc_le.trans (he0_le.trans (mul_le_mul_of_nonneg_left hH_le (by norm_num)))
      have hsum_Ico : (∑ k ∈ Ico e e₀, ∑ l ∈ band k, AuxiliaryRowRecurrence.term (M := M) u f direct l) ≤
          ((Ico e e₀).card : ℝ) * (5000 * seed N) := by
        calc _ ≤ ∑ _k ∈ Ico e e₀, 5000 * seed N := sum_le_sum hper_band
          _ = ((Ico e e₀).card : ℝ) * (5000 * seed N) := by rw [sum_const, nsmul_eq_mul]
      have hseed0 : 0 ≤ seed N := rpow_nonneg (zero_le_one.trans hGeo.1) _
      have hfac : 2050 * (D N) ^ 2 * 5000 ≤ factor N := by
        unfold factor
        have h1 : (2050 * 5000 : ℝ) ≤ (D N) ^ 2 := by nlinarith [hD50k]
        have h2 : 2050 * (D N) ^ 2 * 5000 ≤ (D N) ^ 4 := by nlinarith [h1]
        exact h2.trans (pow_le_pow_right₀ hGeo.1 (by decide : 4 ≤ 144))
      calc (∑ k ∈ Ico e e₀, ∑ l ∈ band k, AuxiliaryRowRecurrence.term (M := M) u f direct l)
          ≤ (2050 * (D N) ^ 2 * 5000) * seed N := by
            have := mul_le_mul_of_nonneg_right hcard_Ico (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5000) hseed0)
            linarith [hsum_Ico, this]
        _ ≤ factor N * seed N := mul_le_mul_of_nonneg_right hfac hseed0
    have hharm : (∑ q : (C : Type), 1 / (q.val : ℝ)) ≤ prices 0 :=
      harmonic_interval_le (hRchild ▸ hY_stock) hMain.2.2.2.2.2.2.2 hGeo (by linarith [hD50k])
    have hcoeff_pr : 0 ≤ prices 1 ∧ prices 1 * sqrt (prices 0) ≤ factor N :=
      ⟨rpow_nonneg (zero_le_one.trans hGeo.1) _, price_coeff_le hGeo.1 103 (by decide)⟩
    have henergy : ∀ q : (C : Type),
        markedMean u M f (fun Q r (s : ZMod q.val) xs =>
          (∑ k ∈ Ico e e₀, ∑ l ∈ band k, ∑ a ∈ range l,
            w k l * RetimedWideChildExchangeCm.incidence (Q := Q) (r := r) (f Q r) xs
              (AuxiliaryActualIncidence.carrier 1 y M V Q r) R.child l a q.val s.val) ^ 2) ≤
          (prices 1 / (q.val : ℝ)) ^ 2 := by
      intro q
      have hq_mem := q.property
      have hq_pr : q.val.Prime := (mem_filter.mp hq_mem).2
      obtain ⟨hq_lo, hq_hi⟩ := mem_Ioc.mp (mem_filter.mp hq_mem).1
      have h4base : 4 * alphabet d (9 / 10) N ≤ base := by rwa [hbaseEq]
      have hq_base910 : alphabet d (9 / 10) N ≤ q.val :=
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans h4base).trans hq_lo.le
      have hq_2 : 2 < q.val := (by decide : 2 < 8).trans_le (hA910_8.trans hq_base910)
      have hq_Y : q.val ≤ Y := hRchild ▸ hq_hi
      have hq_e0 : q.val ≤ alphabet d P N := hq_Y.trans hY_le_e0
      have hpaid_q := (hPaidIn n q.val e₀ hdeg hq_2 hq_base910 hq_Y hq_e0 le_rfl
        (hlogs q.val hq_pr.pos hq_e0).1 hy_rough hlogs
        seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large).2
      have hlhs : (fun Q r (s : ZMod q.val) xs =>
          (∑ k ∈ Ico e e₀, ∑ l ∈ band k, ∑ a ∈ range l,
            w k l * RetimedWideChildExchangeCm.incidence (Q := Q) (r := r) (f Q r) xs
              (AuxiliaryActualIncidence.carrier 1 y M V Q r) R.child l a q.val s.val) ^ 2) =
          (fun Q r (s : ZMod q.val) xs =>
            (∑ k ∈ Ico e e₀, RetimedWideOctaveLoadCm.load 1 y M V Y (2 ^ k) Q r (f Q r) s xs
              (RetimedWidePaidOctaveCm.weight d W N (2 ^ k) e)) ^ 2) := by
        funext Q r s xs
        rw [hRchild]
        rfl
      rw [hlhs]
      exact hpaid_q
    have hrow := WideReachedRowLossCm.internal u f (wideMount rh cg rates N n M) R rs C
      (fun Q r => AuxiliaryActualIncidence.carrier 1 y M V Q r) w direct prices
      hlower hupper hcuts (fun Q hQ r hr => (seedObj.base.valid Q hQ r hr).2.2.2.1)
      hC_cop hC_rough hw0
      (fun Q hQ r hr xs hlen k hk l hl a ha hmark => by
        convert hlocal Q hQ r hr xs hlen k hk l hl a ha hmark)
      hdirect_bound hharm hcoeff_pr henergy
    have hC_eq : C = intervalPrimes base (cap base rs) := by
      dsimp only [C]
      rw [hcap]
    have hmass : RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C : Type) => q.val)
        (fun q => status (wideMount rh cg rates N n M) rs q.val) =
        total (M := M) base u f (wideMount rh cg rates N n M) rs := by
      have hcongr_C : ∀ (C₁ C₂ : Finset ℕ)
          [i₁ : ∀ q : (C₁ : Type), Fact q.val.Prime] [i₂ : ∀ q : (C₂ : Type), Fact q.val.Prime],
          C₁ = C₂ →
          RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C₁ : Type) => q.val)
            (fun q => status (wideMount rh cg rates N n M) rs q.val) =
          RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C₂ : Type) => q.val)
            (fun q => status (wideMount rh cg rates N n M) rs q.val) := by
        rintro C₁ C₂ i₁ i₂ rfl
        have hi : i₁ = i₂ := Subsingleton.elim _ _
        subst hi
        rfl
      letI : ∀ q : (intervalPrimes base (cap base rs) : Type), Fact q.val.Prime :=
        fun q => ⟨(mem_filter.mp q.property).2⟩
      exact (hcongr_C C (intervalPrimes base (cap base rs)) hC_eq).trans
        (WideReachedSourceTailCm.mass_eq base u f (wideMount rh cg rates N n M) rs)
    rwa [hmass] at hrow

end Wave3GWideInternalRowCm

#print axioms Wave3GWideInternalRowCm.wide_internal_row_eventual
