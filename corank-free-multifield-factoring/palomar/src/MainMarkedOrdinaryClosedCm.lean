/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryStageCm
public import MainMarkedDensityEnvelopeCm
public import MainMarkedReferenceGrowthCm
public import MainMarkedLevelGeometryCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelGeometryCm
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The regular Main marked ordinary-count tail follows from the
rational strip count and close-pair bounds on its actual address. -/
noncomputable section
namespace MainMarkedOrdinaryClosedCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthWindowCase (topBits timeBits boxBits)
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rationalCutoff)
open MainRetimedMarkedReserveCm (level step theta)
open MainRetimedCutRecurrenceCm (base stop)
open MainParentChildIncidences (carrier tapeForm)
open FieldIncidences (candidates)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma)
open Wave3GMainRetimedSite (siteOf radius)
open MainRetimedMarkedAxisCm (axis)
open OriginalSignedRootTape (finiteMean)
open Wave3GMainRetimedIdealPair (AxisBounds)
open private step_gap tail_bounds from MainMarkedLevelGeometryCm
open private time_large from MainHybridLevelGapCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 8900000

theorem tail (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ)≤B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q Q r : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let fast := BitPrivateNumberSchedule.high N e
      let e' := step N B e fast
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 6≤j → 2<q → q≤2^e → LatePrivateCutoffs.units B N<q → 2^e' < q → e'≠base N B →
      V≤3*M/4 → (∀ p : ℕ,p.Prime → p≤y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size),
      let f := family.form Q r
      let S := childBox q y M V Q r s
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let L₀ := Wave3GMainTerminalTape.tape B N big T
      let m := childReference q y M V
      let μ := finiteMean N.size (sigma N B) T (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
      m/2≤(S.card:ℝ) →
      ((FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card:ℝ) ≤ m^2/sqrt (ShortDescent.angleBins N:ℝ) →
      L₀.prob (fun xs => μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) (2^e') q s.val).card:ℝ)-μ|)≤
        (D N)^(-6*IntegerInputScales.B N) := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le blo
  have lo : (9508/10000:ℚ)≤B := (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using blo)
  have b0 : 0≤B := (by norm_num : (0:ℚ)≤9508/10000).trans lo
  filter_upwards [MainMarkedOrdinaryStageCm.tail rh grh bp (AuxiliaryOuterBand.factor 1),
    MainMarkedDensityEnvelopeCm.envelope rh grh,MainMarkedReferenceGrowthCm.rational rh blo,
    MainMarkedReferenceGrowthCm.products rh blo bhi,MainMarkedPairSpectralCm.lower_axis bp,
    MainRetimedMarkedAxisCm.continuation bp,MainMarkedCroppedAxisCm.cells rh,time_large,high_big,stock_geometry,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<1)),
    (LatePrivateCutoffs.units_limit (c:=969/1000) (by norm_num : (0:ℝ)<((969/1000:ℚ):ℝ))).eventually
      (Ioi_mem_nhds (by norm_num : (968/1000:ℝ)<((969/1000:ℚ):ℝ))),
    Wave3GPrivateTenMainInputs.field_height_scale.eventually (Iio_mem_nhds (by norm_num : (500/409:ℝ)<1223/1000)),
    (Wave3GMainNoiseLimit.noise_scale bp).eventually (Iio_mem_nhds (by norm_num [Wave3GMainTerminalRoom.mainNoiseRate] :
      Wave3GMainTerminalRoom.mainNoiseRate<697/1000)),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,geometry]
    with N ordinary envelope rational growth lower upper cropped large high stock topLimit stopLimit height noise scale time geo
  intro n q Q r prime j e fast e' M V y deg j6 q2 qcap qAbove active regular wfit rough hQ hr s adm b irr mon bd family big
    f S T L₀ m μ pop close
  let Y := E e'
  let h := fun v => (FifthSourceUnit.step Q r v).natAbs
  let X := fun v => radius B N n q (h v) v
  let o : OriginalMainCalibration.Mode e e' 1 zero_lt_one := .ordinary
  let d := fun v => PhysicalPointTest.ref o.ask ⌊X v⌋₊ (h v)
  have qp := prime.out.pos
  have Wp : 0<workScale N := mul_pos (by linarith only [scale]) (by linarith only [time])
  have timeSmall : 100≤timeBits N := (by decide : 100≤10000).trans large
  have timeMid : 1000≤timeBits N := (by decide : 1000≤10000).trans large
  have eBounds := tail_bounds b0 bhi timeSmall high stock.2.1 j j6
  have eHi : e≤topBits N := eBounds.2.trans ((stock.2.2 0 (by decide)).1)
  have entered : stop N < e := by
    by_contra! small
    exact regular (by dsimp only [e']; rw [step,ite_eq_left small])
  have Hp : 0<H N := by linarith only [time]
  have yFit : e'≤e := (MainRetimedMarkedReserveCm.contraction b0 bhi timeSmall e fast entered (high e)).trans (by omega)
  have log2 := (log_pos (by norm_num : (1:ℝ)<2)).le
  have Yhi : Y≤workScale N := by
    have h : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ Wp).mp topLimit).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (yFit.trans eHi)) log2).trans h
  have Ylo : (968/1000:ℝ)*H N≤Y := by
    have abs : stop N≤e' := by dsimp only [e']; rw [step,ite_eq_right (not_le_of_gt entered)]; exact le_max_left _ _
    have eq : 2^stop N=LatePrivateCutoffs.units (969/1000) N := by
      unfold stop; rw [MainRetimedCutRecurrenceCm.floor_eq,Wave3GMainRetimedStop.cutoff]
    have h := ((lt_div_iff₀ Hp).mp stopLimit).le
    rw [←eq,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr abs) log2)
  have box := step_gap N B lo large e eBounds.1 fast (high e)
  have VY : Y≤log (V:ℝ) := by
    unfold Y E V width
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←MainRetimedCutRecurrenceCm.floor_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show e'≤boxBits e (base N B) by omega)) log2
  have yEq : OriginalUniformSignedScales.levelY e'=Y := by simp [OriginalUniformSignedScales.levelY,Y,E,log_pow]
  have Yp : 0<Y := by linarith only [Ylo,time]
  have qRatio : log (q:ℝ)≤7*Y := ((log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)).trans_eq
    (by simp [E,log_pow])).trans (MainMarkedPairSpectralCm.parent_ratio B e fast entered timeMid)
  have data (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V Q r s v := pointData s hQ hr hv
  have qLo := rational e q eBounds.1 eHi prime.out qAbove qcap
  have many : 1 < S.card := by
    by_contra! few
    have few' : (S.card:ℝ)≤1 := by exact_mod_cast few
    have a : exp ((96/100:ℝ)*H N)≤2 := by linarith only [qLo,pop,few']
    have h := (le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr a
    linarith only [h,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have occupied : S.Nonempty := card_pos.mp (zero_lt_one.trans many)
  have first := occupied
  obtain ⟨v₀,hv₀⟩ := first
  have V0 : (0:ℝ)<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have M0 : (0:ℝ)<M := Nat.cast_pos.mpr ((fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2)
  have Vtop : V≤Wave3GPrivateTenMainInputs.width N B (topBits N) := by
    unfold V Wave3GPrivateTenMainInputs.width boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have m := Nat.mul_le_mul_left 5001 eHi
    omega
  have vLog : log (V:ℝ)≤(35/100:ℝ)*workScale N := by
    have vt : 0<(width N B (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have v := log_le_log V0 (Nat.cast_le.mpr Vtop)
    have s := ((div_lt_iff₀ Wp).mp noise).le
    unfold sigma Wave3GPrivateTenMainInputs.top at s
    push_cast at s
    have jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
    rw [log_mul (pow_ne_zero _ vt.ne') (pow_ne_zero _ jp.ne'),log_pow,log_pow] at s
    norm_num at s
    linarith only [s,v,log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp jp)),Wp]
  have prof (v : ℕ×ℕ) (hv : v∈S) : h v≤N ∧ 2≤X v ∧ AxisBounds N e e' (X v) ∧ log (h v:ℝ)≤2*workScale N := by
    let p := data v hv
    let pt := siteOf p
    have den := (Nat.zero_le _).trans_lt p.below
    have hLog := log_le_log (Nat.cast_pos.mpr pt.pos) (show (h v:ℝ)≤(M:ℝ)*V by exact_mod_cast pt.high)
    rw [log_mul M0.ne' V0.ne'] at hLog
    change log (h v:ℝ)≤log (M:ℝ)+log (V:ℝ) at hLog
    have Mh : log (M:ℝ)≤(1223/1000:ℝ)*workScale N := ((div_lt_iff₀ Wp).mp height).le
    have hm : log (h v:ℝ)≤2*workScale N := by linarith only [hLog,vLog,Mh,Wp.le]
    have hl := lower (n+2) q (h v) V deg qp pt.pos pt.low v den pt.left pt.right
    change (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log (X v) at hl
    have z := mul_le_mul_of_nonneg_left VY (show 0<rootScale N by linarith only [scale]).le
    have bigY := mul_le_mul_of_nonneg_right scale Yp.le
    have xLo : rootScale N/5*Y≤log (X v) := by linarith only [hl,z,bigY,qRatio,Wp.le,Yp.le]
    obtain ⟨pos,xHi⟩ := upper (n+2) e q (h v) deg entered qp pt.pos pt.high v den p.below.le pt.right fast
    change 0<X v at pos
    change log (X v)≤((n+2:ℕ):ℝ)*theta fast*Y at xHi
    rw [deg] at xHi
    have X2 : 2≤X v := (log_le_log_iff (by norm_num) pos).mp (by
      linarith only [bigY,xLo,Ylo,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    have actual := cropped e e' fast (X v) pos ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤968/1000) Hp.le).trans Ylo)
      Yhi (MainMarkedPairSpectralCm.parent_ratio B e fast entered timeMid) xLo xHi
    have np : 0<N := Nat.size_pos.mp ((by decide : 0<64).trans_le big)
    have identity := FifthOwnRationalPopulation.rootIdentity geo.1 geo.2.1
    have bound : h v≤N := by
      have hp : 0<(h v:ℝ) := Nat.cast_pos.mpr pt.pos
      apply Nat.cast_le.mp ((log_le_log_iff hp (Nat.cast_pos.mpr np)).mp _)
      have z := mul_le_mul_of_nonneg_right scale Wp.le
      linarith only [identity,z,hm,Wp.le]
    exact ⟨bound,X2,actual,hm⟩
  have YL : (24/25:ℝ)*H N≤Y := (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ)≤968/1000) Hp.le).trans Ylo
  obtain ⟨density,densityPos,refCap,refSum⟩ := envelope B e e' deg qp hQ hr s big (yEq.symm ▸ YL) (yEq.symm ▸ Yhi)
    occupied (fun v hv => ⟨(prof v hv).1,(prof v hv).2.1,(prof v hv).2.2.1⟩)
  have m0 : 0 < m := (exp_pos _).trans_le qLo
  have low := growth n j q (h v₀) deg j6 prime.out qAbove active qcap regular eBounds.1 eHi
    (siteOf (data v₀ hv₀)).pos (siteOf (data v₀ hv₀)).high (prof v₀ hv₀).2.2.2 v₀
    ((Nat.zero_le _).trans_lt (data v₀ hv₀).below) (data v₀ hv₀).below.le
    (siteOf (data v₀ hv₀)).left (siteOf (data v₀ hv₀)).right
  have pay : exp ((2/1000:ℝ)*H N) ≤ m*density := low.trans (mul_le_mul_of_nonneg_left (refCap v₀ hv₀) m0.le)
  exact ordinary e fast deg q2 qcap entered eHi Ylo Yhi VY wfit rough hQ hr s adm irr mon bd family big density
    densityPos many m0 pop pay close refSum refCap

end MainMarkedOrdinaryClosedCm

#print axioms MainMarkedOrdinaryClosedCm.tail
