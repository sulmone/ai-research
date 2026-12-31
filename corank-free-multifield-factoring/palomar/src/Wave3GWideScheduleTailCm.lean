/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GWideInternalRowCm
public import WideReachedSourceLossCm
public import RetimedWidePaidSourceChildCm
public import RetimedWideSourceDirectDebitCm
public import RetimedWideSourceExcludedSlotCm
public import WideAuxNumericScheduleCm
import all WideReachedGateCm

@[expose] public section

noncomputable section
namespace Wave3GWideScheduleTailCm

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales ActualFieldDegree
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideAuxNumericScheduleCm (Rates first frame algebraicBase)
open WideRetimedThresholdCm (cutDegree)
open RetimedWideGeometryCm (degreeRate rationalCap rationalLoss sourceCap sourceChild sourceWidth)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open FifthOwnRationalPopulation (rationalCutoff timeTop mesh mainRanges)
open WideReachedTreeDebitCm (Good)
open WideReachedSuffixDebitCm (Compatible cap status added total)
open LateAuxiliaryRowDebit (factor seed)
open AuxiliaryScheduleBounds (intervalPrimes)
open Wave3GWideScheduleBaseCm (wideForm wideField wideMount wideKeep decoded_of_no_none
  alphabet_tendsto_atTop alphabet_four_mul_le alphabet_le_three_quarter_height
  stock_le_topBits_eventual harmonic_interval_le price_coeff_le compatible_of_suffix
  two_tail_bounds wide_resident_eventual wide_compatible_eventual)
open Wave3GWideInternalRowCm (wide_internal_row_eventual)
open scoped Classical BigOperators Topology

theorem wide_source_row_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (epsPos : 0 < (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (odd : Odd N), MainPrivateGenusLimit.Rough N →
      ∀ {n M : ℕ},
      n + 2 = degree (degreeRate rates.base) N →
      M = height (degreeRate rates.base) N →
      ∀ (large : 64 ≤ N.size) (hM4 : 4 ≤ M),
      ∀ p : ℕ, p.Prime → algebraicBase rates N < p → p ≤ rationalCutoff N →
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := (BitOrderedBaseSeed.seed N n M odd hM4).base.form
      let tail := List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val)
      AuxiliaryCleanTape.tapeMean u M (n + 2) (fun Q r xs =>
        let c := wideMount rh cg rates N n M Q r xs
        if wideKeep N n M Q r xs ∧ ¬ Good c (.source p) (c.field.S.first :: c.field.S.tail)
        then 1 else 0) ≤
        factor N * (seed N + sqrt (total (M := M) (algebraicBase rates N) u f
          (wideMount rh cg rates N n M) tail)) := by
  intro cg
  let β : ℝ := rates.base
  let ε : ℝ := rates.reserve
  let d : ℝ := degreeRate β
  let W : ℝ := sourceWidth β ε
  let Yc : ℝ := sourceChild β ε
  have bp : 0 < β := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lo
  have dp : 0 < d := by unfold d degreeRate; positivity
  have dlt2 : d < 2 := by unfold d degreeRate; linarith only [hi]
  have geom : Window β W Yc := RetimedWideOrdinaryGeometryCm.source lo hi epsPos.le epsHi
  have wp : 0 < W := bp.trans_le geom.wide
  have yp : 0 < Yc := bp.trans_le geom.cutoff
  have hsc_lt_cap : Yc < sourceCap := (RetimedWideGeometryCm.bounds lo hi epsPos.le epsHi).2.2.2.2.2.2
  have hiter0_eq : (rates.iter 0 : ℝ) = Yc := by
    rw [rates.iter_real rad 0]
    exact max_eq_right geom.cutoff
  have hsc_gt_base : rates.iter 0 ≠ rates.base := by
    intro heq
    have hreal : (rates.iter 0 : ℝ) = β := by dsimp only [β]; exact_mod_cast heq
    rw [hiter0_eq] at hreal
    have hd_lo : (57 / 40 : ℝ) ≤ d := by dsimp [d, degreeRate]; linarith only [lo]
    have hden_hi : RetimedWideGeometryCm.denominator β ε ≤ 3 := by
      have hrl : 0 ≤ rationalLoss β := by unfold rationalLoss rationalCap; positivity
      unfold RetimedWideGeometryCm.denominator
      linarith only [hi, hrl, epsPos.le]
    have hsd_pos : 0 < RetimedWideGeometryCm.denominator β ε - d / 2 := by
      have hden_lo : (209 / 100 : ℝ) ≤ RetimedWideGeometryCm.denominator β ε := by
        have hrl_hi : rationalLoss β ≤ 1 / 4 := by
          unfold rationalLoss rationalCap
          apply (div_le_iff₀ (by positivity : 0 < 3 * degreeRate β * (1029 / 1000 : ℝ))).mpr
          linarith only [hd_lo]
        unfold RetimedWideGeometryCm.denominator
        linarith only [lo, hrl_hi, epsHi]
      have hd_hi : d ≤ 36 / 25 := by dsimp [d, degreeRate]; linarith only [hi]
      linarith only [hden_lo, hd_hi]
    have hYc_ge1 : (1 : ℝ) ≤ Yc := by
      unfold Yc sourceChild
      apply (le_div_iff₀ hsd_pos).mpr
      unfold sourceCap
      have h1 : 0 ≤ 1 / d := by positivity
      have h2 : (57 / 40 : ℝ) * 512 ≤ d * ((1024 + β + ε) / 2) :=
        mul_le_mul hd_lo (by linarith only [lo, epsPos]) (by norm_num) dp.le
      linarith only [h1, h2, hden_hi, dp]
    linarith [hreal, hi, hYc_ge1]
  have hdc_eq : cutDegree rates (rates.iter 0) = d := by
    unfold cutDegree
    rw [ite_eq_right hsc_gt_base]
  have hmargin : numerator β W / (3 * Yc) + rationalLoss β ≤ β - ε :=
    (RetimedWideGeometryCm.source_paid lo hi epsPos.le epsHi).le
  have hwidth_ineq : β + ε ≤ 2 * W - Yc - sourceCap := by
    dsimp only [W, Yc, sourceWidth]
    linarith
  have hYc_lt_W : Yc < W := by
    dsimp only [W, Yc, sourceWidth]
    linarith only [hsc_lt_cap, bp, epsPos]
  have hchildTop := alphabet_tendsto_atTop dp yp
  filter_upwards [
    RetimedWidePaidSourceChildCm.field rh grh (β := β) (W := W) (Yc := Yc) (dc := d)
      (K := 1025) (dr := 83 / 100) (T := sourceCap) (ε := ε)
      lo hi geom dp (by norm_num) (by norm_num) (by norm_num [sourceCap]) epsPos epsHi
      hmargin hwidth_ineq,
    RetimedWideSourceDirectDebitCm.source rh grh (β := β) (ε := ε) (dc := d)
      lo hi epsPos epsHi dp,
    RetimedWideReachedVolumeQuotaCm.source rh (β := rates.base) (ε := ε) (dc := d)
      lo hi epsPos epsHi dp,
    RetimedWideExecutionArithmeticCm.coefficients d dp dlt2,
    PhysicalAuxiliaryBaseCenter.scales d dp dlt2,
    WideDirectScheduleRateCm.large rates bp,
    WideDirectReportGeometryCm.eventual rates rad lo hi epsPos.le epsHi,
    stock_le_topBits_eventual,
    hchildTop.eventually (AuxiliaryExecutedGatePrice.misses32 rh (Wave3GClosedAnalyticWitnessesCm.fibres rh grh)),
    alphabet_four_mul_le dp yp dp wp hYc_lt_W,
    alphabet_le_three_quarter_height dp dp wp,
    alphabet_le_three_quarter_height dp dp yp,
    alphabet_le_three_quarter_height (d := d) (δv := 83 / 100) (E := sourceCap)
      dp (by norm_num) (by norm_num [sourceCap]),
    alphabet_four_mul_le dp (by norm_num : (0 : ℝ) < 9 / 10) dp yp
      (by linarith only [lo, geom.cutoff]),
    alphabet_four_mul_le dp (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 83 / 100) bp
      (by linarith only [lo]),
    (alphabet_tendsto_atTop dp (by norm_num : (0 : ℝ) < 9 / 10)).eventually_ge_atTop 8,
    (alphabetScale d Yc dp yp).eventually (Iio_mem_nhds (show Yc < 1025 by unfold sourceCap at hsc_lt_cap; linarith)),
    mainRanges,
    IntegerInputScales.geometry,
    timeTop.eventually_gt_atTop 0,
    Dtop.eventually_ge_atTop 50000,
    eventually_gt_atTop (16 : ℕ)]
    with N hPaidSrc hDirectSrc hQuotaSrc hCoeff hScales hLarge hRep hStockTop hChildNum
      hChildW hWidthM hChildM hCapM h910Y h910Base hA910_8 hYc1025 hMain hGeo hHpos hD50k hN16
  intro nz odd rough n M hdeg hM
  subst hM
  intro large hM4 p hp_pr hp_lo hp_hi u f tail
  let M := height d N
  have hNpos : 0 < N := Nat.lt_trans (by decide : 0 < 16) hN16
  let seedObj := BitOrderedBaseSeed.seed N n M odd hM4
  let R := first rates N (n + 2)
  let base := algebraicBase rates N
  let C := intervalPrimes base R.child
  letI : ∀ q : (C : Type), Fact q.val.Prime := fun q => ⟨(mem_filter.mp q.property).2⟩
  let e := bits d Yc N
  let Y := alphabet d Yc N
  let V := alphabet d W N
  let y := alphabet d rationalCap N
  have hbaseEq : base = alphabet (83 / 100) β N := WideRetimedThresholdCm.common rates.base N
  have hRchild : R.child = Y := by
    have h := WideRetimedThresholdCm.source rates hdeg
    simpa only [R, Y, hdc_eq, hiter0_eq] using h
  have hRwidth : R.width = V := by
    change WideAuxNumericScheduleCm.auxiliary rates N (n + 2) rates.sourceWidth = V
    rw [WideAuxHandoffCm.alphabet rates hdeg, rates.sourceWidth_real rad]
  have hratEq : WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2) = y :=
    WideAuxHandoffCm.cutoff rates hdeg rad
  have hstock_eq : rationalCutoff N = alphabet (83 / 100) sourceCap N :=
    WideDirectReportGeometryCm.stock_alphabet N
  have hp_cap : p ≤ alphabet (83 / 100) sourceCap N := hstock_eq ▸ hp_hi
  have hy_stock : y ≤ rationalCutoff N := by
    let hdummy := wideField rh cg N n M 0 0 []
    have h1 := (hRep hdummy hdeg).1
    change WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2) ≤ rationalCutoff N at h1
    rwa [hratEq] at h1
  have hY_stock : Y ≤ rationalCutoff N := by
    let hdummy := wideField rh cg N n M 0 0 []
    have hact : R ∈ (WideAuxNumericScheduleCm.mount rates hdummy).field.S.first ::
        (WideAuxNumericScheduleCm.mount rates hdummy).field.S.tail := List.mem_cons_self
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
      (hRchild ▸ (mem_Ioc.mp (mem_filter.mp hq).1).2).trans hChildM
    have hltQ : q < Q := hqle.trans_lt (fieldPrimeData hQ).2.1
    exact hQp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hqp.pos hltQ)
  have hp_cop_N : N.Coprime p :=
    (hp_pr.coprime_iff_not_dvd.mpr (rough p hp_pr (hp_hi.trans hStockTop))).symm
  have hlogY : log (Y : ℝ) ≤ 1025 * H N := ((div_lt_iff₀ hHpos).mp hYc1025).le
  let A₀ := alphabet d (9 / 10) N
  have hA0_ne0 : A₀ ≠ 0 := Nat.ne_of_gt ((by decide : 0 < 8).trans_le hA910_8)
  have h2A0_ne0 : 2 * A₀ ≠ 0 := Nat.mul_ne_zero (by decide) hA0_ne0
  obtain ⟨q₁, hq₁_pr, hq₁_gt, hq₁_le⟩ := Nat.exists_prime_lt_and_le_two_mul A₀ hA0_ne0
  obtain ⟨q₂, hq₂_pr, hq₂_gt, hq₂_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * A₀) h2A0_ne0
  let q₀ := if p = q₁ then q₂ else q₁
  have hq₀_pr : q₀.Prime := by dsimp [q₀]; split <;> assumption
  letI : Fact q₀.Prime := ⟨hq₀_pr⟩
  have hq₀_ne_p : p ≠ q₀ := by
    dsimp [q₀]
    split
    · rename_i heq
      have hlt : q₁ < q₂ := hq₁_le.trans_lt hq₂_gt
      omega
    · assumption
  have hq₀_cop_p : p.Coprime q₀ := (hp_pr.coprime_iff_not_dvd.mpr (fun hdvd =>
    hq₀_ne_p ((hq₀_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd).symm))
  have hq₀_lo : A₀ ≤ q₀ := by
    dsimp [q₀]
    split
    · exact ((Nat.le_mul_of_pos_left A₀ (by decide : 0 < 2)).trans hq₂_gt.le)
    · exact hq₁_gt.le
  have hq₀_2 : 2 < q₀ := (by decide : 2 < 8).trans_le (hA910_8.trans hq₀_lo)
  have hq₀_Y : q₀ ≤ Y := by
    have h4 : 4 * A₀ ≤ Y := h910Y
    dsimp [q₀]
    split
    · exact (hq₂_le.trans_eq (by ring : 2 * (2 * A₀) = 4 * A₀)).trans h4
    · exact (hq₁_le.trans (Nat.mul_le_mul_right A₀ (by decide : 2 ≤ 4))).trans h4
  have hq₀_cap : q₀ ≤ alphabet (83 / 100) sourceCap N := hq₀_Y.trans (hstock_eq ▸ hY_stock)
  have hq₀_log : log (q₀ : ℝ) ≤ 1025 * H N :=
    (log_le_log (Nat.cast_pos.mpr hq₀_pr.pos) (by exact_mod_cast hq₀_Y)).trans hlogY
  have hPaid0 := hPaidSrc n q₀ p hdeg hq₀_2 hq₀_lo hq₀_Y hp_pr.pos hp_cop_N hq₀_cop_p
    hp_cap hq₀_cap hq₀_log hy_rough seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large
  have hτ_pos : 0 < RetimedWidePaidSourceChildCm.threshold d W N p e := hPaid0.1
  let w_src : ℝ := RetimedWidePaidSourceChildCm.weight d W N p e
  have hw_src0 : 0 ≤ w_src := div_nonneg (by norm_num) hτ_pos.le
  let μ_src : ℕ → ℕ → ℝ := fun Q r =>
    ∑ v ∈ AuxiliaryTaggedPoints.points 1 p y M V Q r (0 : ZMod 1),
      PhysicalPointTest.ref (.ordinary (e := e)) ⌊AuxiliaryPointDensity.radius d N 1 Q r v⌋₊
        (FifthSourceUnit.step Q r v).natAbs
  let G_src : ℕ → ℕ → Option (Fin (n + 2) → ℤ) → ℝ := fun Q r x =>
    if AuxiliaryOriginalMoment.count 1 p y M V Q (r, 0) <
        AuxiliaryTaggedPopulation.reference 1 p y M V / 2 ∨
      RetimedWideGridProbabilityCm.bad (q := 1) p y (mesh N) M V Q (r, 0) ≠ 0
    then 1 else RetimedWideOrdinaryTwoTailCm.bad (μ_src Q r)
      (RetimedWideOrdinaryVarianceCm.rand (Q := Q) (r := r) p Y y M V (f Q r) (0 : ZMod 1) x)
  let direct_src : ℕ → ℕ → List (Option ℤ) → Prop := fun Q r xs =>
    G_src Q r (PhysicalAuxiliaryCountLaw.completed xs) ≠ 0
  let prices : ℕ → ℝ
    | 0 => (D N) ^ 4
    | _ => (D N) ^ (100 : ℝ)
  have hV_le_M : V ≤ height d N :=
    hWidthM.trans (Nat.div_le_of_le_mul (by omega : 3 * height d N ≤ 4 * height d N))
  have hcomplete : ∀ Q r xs, xs.length = n + 2 → wideKeep N n M Q r xs →
      xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs) := by
    intro Q r xs hlen hk
    exact decoded_of_no_none hlen (PhysicalFieldSetup.returned (N := N) Q r _ xs _ hk.2.2.2).complete
  have hpointwise : ∀ Q ∈ fieldPrimes M, ∀ r ∈ offsets M, ∀ xs : List (Option ℤ),
      xs.length = n + 2 → wideKeep N n M Q r xs →
      (if ¬ Good (wideMount rh cg rates N n M Q r xs) (.source p) (R :: tail) then (1 : ℝ) else 0) ≤
        (if direct_src Q r xs then 1 else 0) +
          w_src * RetimedWideChildExchangeCm.loss (Q := Q) (r := r) (f Q r) xs
            (AuxiliaryActualIncidence.carrier p y M V Q r) R.child 1 0 C
            (fun q s => status (wideMount rh cg rates N n M) tail q Q r s xs) := by
    intro Q hQ r hr xs hlen hk
    let c := wideMount rh cg rates N n M Q r xs
    have hc_Q : c.field.Q = Q := rfl
    have hc_r : c.field.r = r := rfl
    have hc_M : c.field.S.height = M := rfl
    have hc_base : c.field.S.base = base := rfl
    have hc_inv : c.field.S.inverse = base := rfl
    have hc_rat : c.rational = y := hratEq
    have hcar_eq : WideReachedCleanDebitCm.carrier c R (.source p) =
        AuxiliaryActualIncidence.carrier p y M V Q r := by
      unfold WideReachedCleanDebitCm.carrier
      rw [hc_rat, hc_M, hRwidth, hc_Q, hc_r]
      rfl
    have hkeys_eq : WideReachedCleanDebitCm.keys c R = C := rfl
    have hnum_src : ¬ direct_src Q r xs →
        WideReachedLocalFailureCm.Numeric c R (.source p) (μ_src Q r)
          ((R.width : ℝ) ^ 2 / ((p : ℝ) * 1)) ∧
        RetimedWidePaidSourceChildCm.threshold d W N p e ≤ μ_src Q r := by
      intro hnd
      have hG0 : G_src Q r (PhysicalAuxiliaryCountLaw.completed xs) = 0 := not_not.mp hnd
      have hdec := hcomplete Q r xs hlen hk
      have hcomp_xs : PhysicalAuxiliaryCountLaw.completed xs =
          some (PhysicalFiniteSampler.decode (n + 2) xs) := by
        unfold PhysicalAuxiliaryCountLaw.completed
        rw [ite_eq_left hdec]
      have hno_rat : ¬ (AuxiliaryOriginalMoment.count 1 p y M V Q (r, 0) <
          AuxiliaryTaggedPopulation.reference 1 p y M V / 2 ∨
        RetimedWideGridProbabilityCm.bad (q := 1) p y (mesh N) M V Q (r, 0) ≠ 0) := by
        intro hbad
        dsimp only [G_src] at hG0
        rw [ite_eq_left hbad] at hG0
        norm_num at hG0
      have hmany : AuxiliaryTaggedPopulation.reference 1 p y M V / 2 ≤
          (AuxiliaryTaggedPoints.points 1 p y M V Q r (0 : ZMod 1)).card :=
        le_of_not_gt (not_or.mp hno_rat).1
      dsimp only [G_src] at hG0
      rw [ite_eq_right hno_rat, hcomp_xs] at hG0
      obtain ⟨hoz_lo, hoz_hi⟩ := two_tail_bounds hG0
      have hpaid := hQuotaSrc p hp_pr.pos hp_cap Q hQ r hr (0 : ZMod 1) hmany
      have hτ_le : RetimedWidePaidSourceChildCm.threshold d W N p e ≤ μ_src Q r :=
        hPaid0.2.1 Q hQ r hr hmany
      have hp_lt_Q : p < Q := (hp_cap.trans hCapM).trans_lt (fieldPrimeData hQ).2.1
      have hbox : 16 ≤ c.field.S.height * R.width :=
        hLarge (wideField rh cg N n M Q r xs) rfl R List.mem_cons_self
      have halg_num : AuxiliaryExecutedFrameGate.Numeric N R.child := by
        rw [hRchild]
        intro x hx hcap_x hsm_x
        exact hChildNum N x hNpos hx hcap_x hsm_x
      have hden_gap : R.child ≤ R.width / 2 := by
        rw [hRchild, hRwidth]
        have : 2 * Y ≤ V := ((Nat.mul_le_mul_right Y (by decide : 2 ≤ 4)).trans hChildW)
        exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by rw [Nat.mul_comm]; exact this)
      have hargs : ∀ v ∈ WideReachedGateCm.ordinaryPoints c R (.source p),
          AuxiliaryExecutedArguments.rational p Q r v ≤ N ^ 3 ∧
          AuxiliaryExecutedArguments.algebraic 1 c.field.F v ≤ N ^ 3 := by
        intro v hv
        have hsub_dom : v ∈ (AuxiliaryExecutedFrame.Mode.source p).domain (height d N) V Q r := by
          have h1 := WideReachedQuotaGeometryCm.ordinary_subset c R (.source p) hp_pr trivial hv
          have h2 := WideReachedQuotaGeometryCm.rational_subset c R (.source p) hp_pr hQ hr hp_lt_Q h1
          unfold WideReachedTrialLawCm.domain at h2
          rw [hc_M, hRwidth, hc_Q, hc_r] at h2
          exact h2
        have hcf : ∀ i, (c.field.F i).natAbs ≤ N := by
          intro i
          have h1 := hCoeff hdeg seedObj.base Q hQ r hr xs hk.2.2.1 i
          have heq : c.field.F i = sampledForm Q r (seedObj.base.form Q r) xs i := by
            change sampledForm Q r (BitYSetup.Field.baseForm N n Q r)
              (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)) i = _
            rw [← hdec]
            rfl
          rwa [heq]
        exact RetimedWideExecutionArithmeticCm.arguments d (.source p) c.field.F Q r v
          hNpos hdeg hV_le_M hr hcf hScales.1 hsub_dom
      have hord_eq : ((WideReachedGateCm.ordinaryPoints c R (.source p)).card : ℝ) =
          RetimedWideOrdinaryVarianceCm.rand (Q := Q) (r := r) p Y y M V (f Q r) (0 : ZMod 1)
            (some (PhysicalFiniteSampler.decode (n + 2) xs)) := by
        have hgc := RetimedWideGateCountCm.source (n := n) c R p rfl (f Q r) xs rfl
        rw [hc_rat, hc_M, hRwidth, hRchild, hc_Q, hc_r] at hgc
        exact hgc
      have hrat_eq : WideReachedGateCm.rationalPoints c R (.source p) =
          AuxiliaryTaggedPoints.points 1 p y M V Q r (0 : ZMod 1) := by
        unfold WideReachedGateCm.rationalPoints AuxiliaryExecutedFrame.Mode.rationalSet
        rw [hc_rat, hc_M, hRwidth, hc_Q, hc_r]
      refine ⟨⟨hp_pr, trivial, hQ, hr, hp_lt_Q, hbox, halg_num, hden_gap, le_rfl, hargs,
        by rw [hc_inv, hbaseEq]; exact Nat.pow_pos (by decide),
        hpaid.1, by rwa [hord_eq], by rwa [hord_eq],
        by rw [hrat_eq, hc_inv]; exact hpaid.2.1,
        by simp [AuxiliaryExecutedFrame.Mode.tag, AuxiliaryExecutedFrame.Mode.parent],
        by rw [hRwidth, hc_inv]; have h := hpaid.2.2; rw [Nat.cast_one] at h; exact h⟩, hτ_le⟩
    have hdeb := WideReachedMountedLossCm.source rh cg c R tail p (f Q r) xs rfl rfl
      (direct_src Q r xs) hτ_pos hnum_src
    rw [hcar_eq, hkeys_eq] at hdeb
    convert hdeb <;> rfl
  have hdirect_bound : AuxiliaryCleanTape.tapeMean u M (n + 2)
      (fun Q r xs => if direct_src Q r xs then 1 else 0) ≤ factor N * seed N := by
    have hite_eq : (fun Q r xs => if direct_src Q r xs then (1 : ℝ) else 0) =
        fun Q r xs => G_src Q r (PhysicalAuxiliaryCountLaw.completed xs) := by
      funext Q r xs
      have hval : G_src Q r (PhysicalAuxiliaryCountLaw.completed xs) = 0 ∨
          G_src Q r (PhysicalAuxiliaryCountLaw.completed xs) = 1 := by
        dsimp only [G_src, RetimedWideOrdinaryTwoTailCm.bad]
        split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
      rcases hval with h0 | h1
      · simp [direct_src, h0]
      · simp [direct_src, h1]
    rw [hite_eq]
    have hd_est : AuxiliaryCleanTape.tapeMean u M (n + 2)
        (fun Q r xs => G_src Q r (PhysicalAuxiliaryCountLaw.completed xs)) ≤ 68 * seed N :=
      hDirectSrc n p hdeg hp_pr.pos hp_cap hp_cop_N hy_rough
        seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large
    have hseed0 : 0 ≤ seed N := rpow_nonneg (zero_le_one.trans hGeo.1) _
    have h68 : (68 : ℝ) ≤ factor N := by
      unfold factor
      have : (68 : ℝ) ≤ D N := by linarith [hD50k]
      exact this.trans (le_self_pow₀ hGeo.1 (by decide : 144 ≠ 0))
    exact hd_est.trans (mul_le_mul_of_nonneg_right h68 hseed0)
  have hharm : (∑ q : (C : Type), 1 / (q.val : ℝ)) ≤ prices 0 :=
    harmonic_interval_le (hRchild ▸ hY_stock) hMain.2.2.2.2.2.2.2 hGeo (by linarith [hD50k])
  have hcoeff_pr : 0 ≤ prices 1 ∧ prices 1 * sqrt (prices 0) ≤ factor N :=
    ⟨rpow_nonneg (zero_le_one.trans hGeo.1) _, price_coeff_le hGeo.1 100 (by decide)⟩
  have henergy : ∀ q : (C : Type),
      markedMean u M f (fun Q r (s : ZMod q.val) xs =>
        (w_src * RetimedWideChildExchangeCm.incidence (Q := Q) (r := r) (f Q r) xs
          (AuxiliaryActualIncidence.carrier p y M V Q r) R.child 1 0 q.val s.val) ^ 2) ≤
        (prices 1 / (q.val : ℝ)) ^ 2 := by
    intro q
    have hq_pr : q.val.Prime := (mem_filter.mp q.property).2
    by_cases hdvd : q.val ∣ p
    · rw [hRchild, RetimedWideSourceExcludedSlotCm.marked u f w_src hdvd]
      positivity
    · have hcop_pq : p.Coprime q.val := (hq_pr.coprime_iff_not_dvd.mpr hdvd).symm
      obtain ⟨hq_lo, hq_hi⟩ := mem_Ioc.mp (mem_filter.mp q.property).1
      have h4base : 4 * A₀ ≤ base := by rwa [hbaseEq]
      have hq_A0 : A₀ ≤ q.val :=
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans h4base).trans hq_lo.le
      have hq_2 : 2 < q.val := (by decide : 2 < 8).trans_le (hA910_8.trans hq_A0)
      have hq_Y : q.val ≤ Y := hRchild ▸ hq_hi
      have hq_cap : q.val ≤ alphabet (83 / 100) sourceCap N := hq_Y.trans (hstock_eq ▸ hY_stock)
      have hq_log : log (q.val : ℝ) ≤ 1025 * H N :=
        (log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by exact_mod_cast hq_Y)).trans hlogY
      have hpaid_q := (hPaidSrc n q.val p hdeg hq_2 hq_A0 hq_Y hp_pr.pos hp_cop_N hcop_pq
        hp_cap hq_cap hq_log hy_rough
        seedObj.binary seedObj.monic seedObj.irreducible seedObj.degree seedObj.base large).2.2
      have hlhs : (fun Q r (s : ZMod q.val) xs =>
          (w_src * RetimedWideChildExchangeCm.incidence (Q := Q) (r := r) (f Q r) xs
            (AuxiliaryActualIncidence.carrier p y M V Q r) R.child 1 0 q.val s.val) ^ 2) =
          (fun Q r (s : ZMod q.val) xs =>
            (w_src * RetimedWideChildExchangeCm.incidence (Q := Q) (r := r) (f Q r) xs
              (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0 q.val s.val) ^ 2) := by
        funext Q r s xs
        rw [hRchild]
      rw [hlhs]
      exact hpaid_q
  have hsrc := WideReachedSourceLossCm.source u f (wideMount rh cg rates N n M) R tail C
    (fun Q r => AuxiliaryActualIncidence.carrier p y M V Q r) w_src hw_src0
    (wideKeep N n M) direct_src prices
    (fun Q hQ r hr => (seedObj.base.valid Q hQ r hr).2.2.2.1)
    hC_cop hC_rough hcomplete
    (fun Q hQ r hr xs hlen hk => by convert hpointwise Q hQ r hr xs hlen hk)
    (by convert hdirect_bound) hharm hcoeff_pr henergy
  have hC_eq : C = intervalPrimes base (cap base tail) := by
    dsimp only [C, tail, R]
    have hlink : (first rates N (n + 2)).child = (frame rates N (n + 2) 0).parent :=
      (WideAuxNumericScheduleCm.linked rates N (n + 2) 0).1
    have hhead : List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val) =
        frame rates N (n + 2) 0 ::
          (List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val)).drop 1 := by
      have hlen : 0 < (List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val)).length := by
        simp only [List.length_ofFn]
        decide
      have h0 := (List.getElem_cons_drop hlen).symm
      simpa only [List.drop_zero, List.getElem_ofFn, Nat.zero_add] using h0
    rw [hhead, cap, hlink]
  have hmass : RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C : Type) => q.val)
      (fun q => status (wideMount rh cg rates N n M) tail q.val) =
      total (M := M) base u f (wideMount rh cg rates N n M) tail := by
    have hcongr_C : ∀ (C₁ C₂ : Finset ℕ)
        [i₁ : ∀ q : (C₁ : Type), Fact q.val.Prime] [i₂ : ∀ q : (C₂ : Type), Fact q.val.Prime],
        C₁ = C₂ →
        RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C₁ : Type) => q.val)
          (fun q => status (wideMount rh cg rates N n M) tail q.val) =
        RetimedWideSameFieldRecurrenceCm.mass (M := M) u f (fun q : (C₂ : Type) => q.val)
          (fun q => status (wideMount rh cg rates N n M) tail q.val) := by
      rintro C₁ C₂ i₁ i₂ rfl
      have hi : i₁ = i₂ := Subsingleton.elim _ _
      subst hi
      rfl
    letI : ∀ q : (intervalPrimes base (cap base tail) : Type), Fact q.val.Prime :=
      fun q => ⟨(mem_filter.mp q.property).2⟩
    exact (hcongr_C C (intervalPrimes base (cap base tail)) hC_eq).trans
      (WideReachedSourceTailCm.mass_eq base u f (wideMount rh cg rates N n M) tail)
  rw [hmass] at hsrc
  exact hsrc

private theorem source_tail_superpoly_eventual :
    ∀ᶠ N : ℕ in atTop, ∀ n M base : ℕ,
      ∀ (u : FifthWindowCase.Sampler) (f : ℕ → ℕ → FieldIncidences.Form (n + 2)),
      ∀ (resident : WideReachedSuffixDebitCm.Resident N) (rows : List Frame),
        Compatible base rows → rows.length = 24 + 1 →
        (∀ R rs, (R :: rs) <:+ rows →
          added (M := M) u f resident R rs ≤
            factor N * (seed N + sqrt (total (M := M) base u f resident rs))) →
        ∀ loss : ℝ,
          loss ≤ factor N * (seed N + sqrt (total (M := M) base u f resident rows)) →
          loss ≤ (D N) ^ (-B N / 2 ^ 24) := by
  filter_upwards [IntegerInputScales.geometry,
    Dtop.eventually_ge_atTop 16,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop (300 * (2 : ℝ) ^ 25)] with N scale d16 hBbig
  intro n M base u f resident rows valid eqLength debit loss hloss
  have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  have h25 : (2 : ℝ) ^ 25 = 33554432 := by norm_num
  rw [h25] at hBbig
  let D₀ := D N
  let K := 2 * factor N
  let δ := seed N
  have hD1 : (1 : ℝ) ≤ D₀ := scale.1
  have dp : (0 : ℝ) < D₀ := zero_lt_one.trans_le hD1
  have B0 : (0 : ℝ) ≤ B N := by linarith [hBbig]
  have δ0 : (0 : ℝ) < δ := rpow_pos_of_pos dp _
  have δ1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hD1 (by linarith only [B0])
  have coef : (1 : ℝ) ≤ factor N := one_le_pow₀ (n := 144) hD1
  have K1 : (1 : ℝ) ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans
    (le_mul_of_one_le_right (by norm_num) coef)
  have iterBound (k : ℕ) :=
    AuxiliaryScheduleBounds.iteration δ0 δ1 K1 (LateAuxiliarySourceSupply.majorant N) rfl (fun _ => le_rfl) k
  have paid (k : ℕ) (hk : k ≤ 24) :
      LateAuxiliarySourceSupply.majorant N (k + 1) ≤ D₀ ^ (-6 * B N / 2 ^ 24) := by
    have h4K2 : 4 * K ^ 2 = (16 : ℝ) * D₀ ^ (288 : ℝ) := by
      dsimp only [K, factor, D₀]
      have same : (D N) ^ (288 : ℝ) = (D N) ^ (288 : ℕ) := by
        simpa only [Nat.cast_ofNat] using (rpow_natCast (D N) 288)
      rw [same, mul_pow, ← pow_mul, show 144 * 2 = 288 by decide]
      ring
    have den : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 24 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    have hDiv : (1 : ℝ) / (2 : ℝ) ^ 24 ≤ 1 / (2 : ℝ) ^ k :=
      one_div_le_one_div_of_le (pow_pos (by norm_num) k) den
    have er : -7 * B N * (1 / (2 : ℝ) ^ k) ≤ -7 * B N / 2 ^ 24 := by
      have hmul := mul_le_mul_of_nonneg_left hDiv (show (0 : ℝ) ≤ 7 * B N by linarith)
      linarith
    have hpow := rpow_le_rpow_of_exponent_le hD1 er
    refine (iterBound k).trans ?_
    rw [h4K2]
    change (16 * D₀ ^ (288 : ℝ)) * (D₀ ^ (-7 * B N)) ^ (1 / (2 : ℝ) ^ k) ≤ D₀ ^ (-6 * B N / 2 ^ 24)
    rw [← rpow_mul dp.le]
    have hstep1 : 16 * D₀ ^ (288 : ℝ) * D₀ ^ (-7 * B N * (1 / (2 : ℝ) ^ k)) ≤
        D₀ * D₀ ^ (288 : ℝ) * D₀ ^ (-7 * B N / 2 ^ 24) := by
      have hA : 16 * D₀ ^ (288 : ℝ) ≤ D₀ * D₀ ^ (288 : ℝ) :=
        mul_le_mul_of_nonneg_right d16 (rpow_nonneg dp.le _)
      exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
        (mul_le_mul_of_nonneg_right hA (rpow_nonneg dp.le _))
    have hstep2 : D₀ * D₀ ^ (288 : ℝ) * D₀ ^ (-7 * B N / 2 ^ 24) =
        D₀ ^ (289 + -7 * B N / 2 ^ 24) := by
      nth_rw 1 [← rpow_one D₀]
      rw [← rpow_add dp, ← rpow_add dp]
      congr 1; ring
    have hexp2 : (289 : ℝ) + -7 * B N / 2 ^ 24 ≤ -6 * B N / 2 ^ 24 := by
      rw [h24]; linarith [hBbig]
    exact hstep1.trans (hstep2.symm ▸ rpow_le_rpow_of_exponent_le hD1 hexp2)
  have majLe1 : ∀ k ≤ 24, LateAuxiliarySourceSupply.majorant N k ≤ 1 := by
    intro k hk
    cases k with
    | zero => exact zero_le_one
    | succ t =>
      refine (paid t (by omega)).trans (rpow_le_one_of_one_le_of_nonpos hD1 ?_)
      rw [h24]; linarith [hBbig]
  have bound : ∀ (xs : List Frame), Compatible base xs → xs <:+ rows → xs.length ≤ 24 + 1 →
      total (M := M) base u f resident xs ≤ LateAuxiliarySourceSupply.majorant N xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _
      unfold total cap
      change (∑ q ∈ intervalPrimes base base, _) ≤ 0
      have empty : intervalPrimes base base = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨lo, hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        exact (not_lt_of_ge hi) lo
      rw [empty, sum_empty]
    | cons R rs ih =>
      intro xsValid xsSuf xsLen
      have small : rs.length ≤ 24 := by simp only [List.length_cons] at xsLen; omega
      have suffix : rs <:+ rows := (show rs <:+ R :: rs from ⟨[R], rfl⟩).trans xsSuf
      have old := ih xsValid.2.2.2 suffix (small.trans (Nat.le_succ _))
      let a := total (M := M) base u f resident rs
      have a0 := WideReachedSuffixDebitCm.nonnegative (M := M) base u f resident rs
      have a1 : a ≤ 1 := old.trans (majLe1 rs.length small)
      have root : a ≤ sqrt a := by
        have r : sqrt (a ^ 2) ≤ sqrt a := sqrt_le_sqrt (by rw [pow_two]; exact mul_le_of_le_one_right a0 a1)
        rwa [sqrt_sq a0] at r
      have fee := debit R rs xsSuf
      change added (M := M) u f resident R rs ≤ factor N * (seed N + sqrt a) at fee
      have duplicate : a ≤ factor N * (seed N + sqrt a) :=
        root.trans ((le_add_of_nonneg_left δ0.le).trans
          (le_mul_of_one_le_left (add_nonneg δ0.le (sqrt_nonneg _)) coef))
      have step : a + added (M := M) u f resident R rs ≤ (2 * factor N) * (seed N + sqrt a) :=
        (add_le_add duplicate fee).trans_eq (by ring)
      rw [WideReachedSuffixDebitCm.carry base u f resident R rs xsValid, List.length_cons]
      exact step.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (sqrt_le_sqrt old) (seed N)) (by unfold factor; positivity))
  have hTotLe : total (M := M) base u f resident rows ≤ D₀ ^ (-6 * B N / 2 ^ 24) := by
    have h1 := bound rows valid ⟨[], rfl⟩ eqLength.le
    rw [eqLength] at h1
    exact h1.trans (paid 24 le_rfl)
  have hSqrtLe : sqrt (total (M := M) base u f resident rows) ≤ D₀ ^ (-3 * B N / 2 ^ 24) := by
    have h1 : sqrt (total (M := M) base u f resident rows) ≤ sqrt (D₀ ^ (-6 * B N / 2 ^ 24)) :=
      sqrt_le_sqrt hTotLe
    have h2 : sqrt (D₀ ^ (-6 * B N / 2 ^ 24)) = D₀ ^ (-3 * B N / 2 ^ 24) := by
      rw [Real.sqrt_eq_rpow, ← rpow_mul dp.le]
      congr 1; ring
    exact h1.trans_eq h2
  have hSeedLe : seed N ≤ D₀ ^ (-3 * B N / 2 ^ 24) :=
    rpow_le_rpow_of_exponent_le hD1 (by rw [h24]; linarith [hBbig])
  have hFacEq : factor N = D₀ ^ (144 : ℝ) := by
    dsimp only [factor, D₀]
    simpa only [Nat.cast_ofNat] using (rpow_natCast (D N) 144).symm
  have hFinal : factor N * (seed N + sqrt (total (M := M) base u f resident rows)) ≤
      D₀ ^ (-B N / 2 ^ 24) := by
    have hSum : seed N + sqrt (total (M := M) base u f resident rows) ≤
        2 * D₀ ^ (-3 * B N / 2 ^ 24) := by linarith
    have h1 : factor N * (seed N + sqrt (total (M := M) base u f resident rows)) ≤
        (2 * D₀ ^ (144 : ℝ)) * D₀ ^ (-3 * B N / 2 ^ 24) := by
      have hF0 : (0 : ℝ) ≤ factor N := by unfold factor; positivity
      have hmul := mul_le_mul_of_nonneg_left hSum hF0
      rw [hFacEq] at hmul ⊢
      exact hmul.trans_eq (by ring)
    have h2 : (2 * D₀ ^ (144 : ℝ)) * D₀ ^ (-3 * B N / 2 ^ 24) ≤
        (D₀ * D₀ ^ (144 : ℝ)) * D₀ ^ (-3 * B N / 2 ^ 24) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [d16]) (rpow_nonneg dp.le _))
        (rpow_nonneg dp.le _)
    have h3 : (D₀ * D₀ ^ (144 : ℝ)) * D₀ ^ (-3 * B N / 2 ^ 24) =
        D₀ ^ (145 + -3 * B N / 2 ^ 24) := by
      nth_rw 1 [← rpow_one D₀]
      rw [← rpow_add dp, ← rpow_add dp]
      congr 1; ring
    have hexp : (145 : ℝ) + -3 * B N / 2 ^ 24 ≤ -B N / 2 ^ 24 := by
      rw [h24]; linarith [hBbig]
    exact h1.trans (h2.trans (h3.symm ▸ rpow_le_rpow_of_exponent_le hD1 hexp))
  exact hloss.trans hFinal

theorem wide_badTail_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (epsPos : 0 < (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M : ℕ} (large : 64 ≤ N.size) (env : 0 < envSize M),
      n + 2 = degree (degreeRate rates.base) N →
      M = height (degreeRate rates.base) N →
      ∀ p : ℕ, p.Prime → algebraicBase rates N < p → p ≤ rationalCutoff N →
      (WideReachedOriginalTapeCm.law N n M large env).mean
        (WideReachedErasureRawMixCm.bad
          (WideReachedOriginalTapeCm.reached (wideKeep N n M) (wideMount rh cg rates N n M)) p) ≤
        (D N) ^ (-B N / 2 ^ 24) := by
  intro cg
  have dp : 0 < degreeRate rates.base := by unfold degreeRate; positivity
  filter_upwards [
    wide_compatible_eventual rates rad lo hi epsPos.le epsHi,
    eventually_all.mpr (wide_internal_row_eventual rh grh rates rad lo hi epsPos epsHi),
    wide_source_row_eventual rh grh rates rad lo hi epsPos epsHi,
    source_tail_superpoly_eventual,
    (AuxiliaryFieldGeometry.heightTop (degreeRate rates.base) dp).eventually_ge_atTop 4]
    with N hComp hRows hSrc hTail hM4_ev
  intro nz odd rough n M large env hdeg hM p hp_pr hp_lo hp_hi
  have hM4 : 4 ≤ M := hM ▸ hM4_ev
  let u := AuxiliaryActualRootLaw.sampler N large
  let f := (BitOrderedBaseSeed.seed N n M odd hM4).base.form
  let tail := List.ofFn (fun i : Fin 25 => frame rates N (n + 2) i.val)
  let base := algebraicBase rates N
  rw [WideReachedOriginalTapeCm.bad_exact n M p large env (wideKeep N n M) (wideMount rh cg rates N n M)]
  have hcomp_tail : Compatible base tail := hComp hdeg
  have hlen_tail : tail.length = 24 + 1 := by simp only [tail, List.length_ofFn]
  have hcharge : ∀ R rs, (R :: rs) <:+ tail →
      added (M := M) u f (wideMount rh cg rates N n M) R rs ≤
        factor N * (seed N + sqrt (total (M := M) base u f (wideMount rh cg rates N n M) rs)) := by
    intro R rs hsuf
    have hcomp_suf : Compatible base (R :: rs) := compatible_of_suffix hsuf hcomp_tail
    have hR_mem : R ∈ tail := hsuf.mem List.mem_cons_self
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hR_mem
    exact hRows idx odd rough hdeg hM large hM4 rs hcomp_suf.2.2.1
  have hsrc_le := hSrc odd rough hdeg hM large hM4 p hp_pr hp_lo hp_hi
  exact hTail n M base u f (wideMount rh cg rates N n M) tail hcomp_tail hlen_tail hcharge _ hsrc_le

theorem wide_stage_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (epsPos : 0 < (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M : ℕ}, 64 ≤ N.size → 0 < envSize M →
      n + 2 = degree (degreeRate rates.base) N →
      M = height (degreeRate rates.base) N →
      ∀ (main : List (CappedPrivateDescendantDemandCm.Record N))
        (occurrence ordinal lower top columns width : ℕ)
        (next : Mount N → List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word) →
          FairStoppedSuffix.Reader CofinalWideFirstErasureCm.Leaf),
      WideReachedStockLiveCm.RationalPrimes main →
      algebraicBase rates N ≤ top →
      0 < columns →
      main.length ≤ 64 * columns →
      48 * columns ≤ (MainOutcomeBitsCm.flags main).count true →
      BitTape.Packing.Survey.largest
        (CappedPrivateDescendantDemandCm.requests lower (rationalCutoff N) main) ≤ width →
      width ≤ ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ →
      let hi_cut := rationalCutoff N
      let ps := WideMainDemandCm.primes top hi_cut main
      (CofinalWideFirstErasureRelativeCm.stage
        (CofinalWideFirstFieldLawCm.fields N M n (wideKeep N n M) (wideMount rh cg rates N n M))
        main occurrence ordinal lower top hi_cut (32 * columns) ps next).mean
        PrivateVirtualUniform.indicator ≤ (1 / 20 : ℝ) := by
  intro cg
  filter_upwards [
    wide_resident_eventual rh grh rates rad lo hi,
    wide_badTail_eventual rh grh rates rad lo hi epsPos epsHi,
    Wave3GAuxiliaryLossCm.wide_erasure_allowance,
    IntegerInputScales.geometry,
    eventually_gt_atTop (0 : ℕ)]
    with N hRes hTail hAllow hGeo hNpos
  intro nz odd rough n M large env hdeg hM main occurrence ordinal lower top columns width next
    hRatPr hBaseTop hCols hInv hSucc hFits hWidthCap hi_cut ps
  have hD0 : 0 ≤ (D N) ^ (-B N / 2 ^ 24) := rpow_nonneg (zero_le_one.trans hGeo.1) _
  have hlive : ∀ a ∈ (WideReachedOriginalTapeCm.law N n M large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached (wideKeep N n M) (wideMount rh cg rates N n M) a = some c →
      ∀ p ∈ WideMainDemandCm.primes top (rationalCutoff N) main,
        ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p = true := by
    intro a _ha c hreach p hp
    unfold WideReachedOriginalTapeCm.reached at hreach
    split at hreach
    · have hc : wideMount rh cg rates N n M a.1.1 a.1.2 a.2 = c := Option.some.inj hreach
      subst hc
      let c0 := wideMount rh cg rates N n M a.1.1 a.1.2 a.2
      have hparent : c0.field.S.first.parent = rationalCutoff N :=
        WideReachedStockLiveCm.parent rates (wideField rh cg N n M a.1.1 a.1.2 a.2) hNpos
      have hbt : c0.field.S.base ≤ top := hBaseTop
      exact WideReachedStockLiveCm.live c0 top main hRatPr hbt hparent.symm.le p hp
    · simp at hreach
  have hbad : ∀ p ∈ WideMainDemandCm.primes top (rationalCutoff N) main,
      (WideReachedOriginalTapeCm.law N n M large env).mean
        (WideReachedErasureRawMixCm.bad
          (WideReachedOriginalTapeCm.reached (wideKeep N n M) (wideMount rh cg rates N n M)) p) ≤
        (D N) ^ (-B N / 2 ^ 24) := by
    intro p hp
    obtain ⟨ks, rows, hmem⟩ := (BandDemandTargetMountCm.key_mem _ _).mp hp
    have hq : p ∈ (CappedPrivateDescendantDemandCm.requests top (rationalCutoff N) main).flatten :=
      List.mem_flatten.mpr ⟨ks, rows, hmem⟩
    obtain ⟨habove, hbelow, hoffered⟩ := WideReachedErasureKeysCm.request_interval hq
    have hp_pr : p.Prime := WideReachedStockLiveCm.offered_prime hRatPr hoffered
    exact hTail odd rough large env hdeg hM p hp_pr (hBaseTop.trans_lt habove) hbelow
  exact Wave3GAuxiliaryLossCm.wide_stage_loss large env
    (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)
    (wideKeep N n M) (wideMount rh cg rates N n M) main occurrence ordinal lower top columns width next
    (hRes large env hdeg hM) hCols hInv hSucc hFits hlive hbad (hAllow hWidthCap) hD0

end Wave3GWideScheduleTailCm

#print axioms Wave3GWideScheduleTailCm.wide_source_row_eventual
#print axioms Wave3GWideScheduleTailCm.wide_badTail_eventual
#print axioms Wave3GWideScheduleTailCm.wide_stage_eventual
