/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourcePairGeometryCm
public import MainTenSourcePointBridgeCm
public import MainTenSourcePairTransferCm
public import Wave3GMainRetimedTypical
public import Wave3GMainRetimedProxy
public import Wave3GMainRetimedScalarTape
public import Wave3GMainRetimedCenter
public import MainRoutedOwnTail
public import Batteries.Tactic.OpenPrivate
import all MainRoutedOwnTail
import all Wave3GMainRetimedPairAt

@[expose] public section

/-! The unmarked Main scalar proxy and its rare exception are
evaluated on the original retimed vector at the tested source point. -/
noncomputable section
namespace MainTenSourceProxyCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthHighBoxes (E)
open FifthWindowCase (topBits boxBits)
open Wave3GPrivateTenMainInputs (degree sigma fieldHeight width top δ)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level)
open Wave3GMainRoute10 (route10)
open Wave3GMainRetimedSite (radius siteOf stepAbs)
open Wave3GMainRetimedFarPair (score)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open FifthSourceIdealPair (multiplier scalarWidth)
open FifthOwnFieldCount (probabilityWithExhaustion)
open private scalarRef from Wave3GMainRetimedPairAt
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8600000

theorem point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n y p Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → base N B ≤ e → LatePrivateCutoffs.units B N < p → p≤2^e →
      p.Prime → Q∈fieldPrimes M → r∈offsets M →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),∀ v : ℕ×ℕ,
      v∈FifthOwnRationalPopulation.points y M V p Q r →
      let f := family.form Q r
      let h := (FifthSourceUnit.step Q r v).natAbs
      let X := radius B N n 1 h v
      let o : Mode e e' 1 zero_lt_one := .ordinary
      let d := ref o.ask ⌊X⌋₊ h
      let count := fun x=>FifthOwnFieldCount.fieldValue n Q r f v x
      let R := fun x=>score N n e' h X o.ask (count x)
      let U := fun x=>(test o.ask).read (count x)-R x
      let bad := fun x=>OriginalMainScalarTypical.bad N h X (count x)
      0 < d ∧ (∀ x,|R x|≤1 ∧ 0 ≤ U x ∧ U x ≤ MainRoutedOwnCenter.cap N*d ∧
        (¬bad x → |U x-d|≤(D N)^(-(1/4:ℝ))*d)) ∧
      probabilityWithExhaustion (sigma N B) N.size (n+2) bad ≤ MainRoutedOwnPoint.rate N := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainTenSourcePairGeometryCm.reached rh lo hi,MainTenSourceAxisOneCm.axis_bounds rh lo hi,
    MainMarkedEarlyLevelCm.geometry hi,Wave3GMainRoutedPoint.level_top,
    Wave3GMainRetimedProxy.cap rh 1 zero_lt_one,Wave3GMainRetimedTypical.typical rh grh 1 zero_lt_one,
    Wave3GMainRetimedCenter.centered bp,Wave3GMainRetimedScalarTape.own,OriginalMainLocalCount.scalarPrices,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<1 by norm_num [δ,TenScreenSchedule.delta_10])),
    IntegerInputScales.schedule 2,geometry,scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000]
    with N phys axes levels topLevel proxy typical center exceptional prices dim sched geo large time
  intro i n y p Q r j e e' M V deg elo above pcap pp hQ hr b family v hv f h X o d count R U bad
  have j5 : j≤5 := by fin_cases i <;> decide
  have j6 : j<6 := by omega
  let pv := MainTenSourcePointBridgeCm.unmarked pp hQ hr hv
  let pt := siteOf pv
  have den : 0<v.2 := (Nat.zero_le _).trans_lt pv.below
  have hp : 0<h := pt.pos
  have Vtop : V ≤ width N B (top N) := by
    unfold V width boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have m := Nat.mul_le_mul_left 5001 (topLevel j j5)
    omega
  obtain ⟨eEq,nextEq,_,_,_,_,Ylo,Yhi,ratio,YV,_⟩ := levels j j6
  change level N B j=e at eEq
  change level N B (j+1)=e' at nextEq
  have Yeq : levelY e'=E e' := by simp [levelY,E,log_pow]
  have H0 : 0 ≤ H N := by linarith only [time]
  have loY : (24/25:ℝ)*H N ≤ levelY e' := by
    rw [Yeq,←nextEq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans Ylo
  have hiY : levelY e' ≤ workScale N := by rwa [Yeq,←nextEq]
  have Rp : 0 < rootScale N := by linarith only [large]
  have Yp : 0 < levelY e' := by linarith only [loY,time]
  have bigY := mul_le_mul_of_nonneg_right large Yp.le
  have aEq : X=MainRetimedMarkedAxisCm.axis N B (degree N) 1 h v := by
    unfold X radius MainRetimedMarkedAxisCm.axis
    rw [deg]
  have Xshape := axes j j6 p h v (eEq.symm ▸ elo) above (eEq.symm ▸ pcap) hp (eEq.symm ▸ pt.low)
    (eEq.symm ▸ pt.high) den pv.below.le (eEq.symm ▸ pt.left) (eEq.symm ▸ pt.right)
  rw [eEq,nextEq,←aEq] at Xshape
  have Xp : 0 < X := zero_lt_two.trans_le Xshape.2.1
  have strong : rootScale N/5*levelY e' ≤ log X := by rw [Yeq]; exact Xshape.2.2.1
  have pLog (l : ℕ) (l0 : 0<l) (lcap : l≤2^e) : log (l:ℝ)≤7*levelY e' := by
    have h : log (l:ℝ) ≤ E e := (log_le_log (Nat.cast_pos.mpr l0) (Nat.cast_le.mpr lcap)).trans_eq (by simp [E,log_pow])
    rw [Yeq,←nextEq]
    exact h.trans ((eEq ▸ ratio).trans (by rw [nextEq,←Yeq]; linarith only [Yp.le]))
  have volume : ((1:ℕ):ℝ)/1≤8*(V:ℝ)^2 := by
    have v1 : 1≤(V:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    rw [Nat.cast_one]
    nlinarith only [v1,one_le_pow₀ (n:=2) v1]
  have geom := phys j j6 p h 1 1 v (eEq.symm ▸ elo) above (eEq.symm ▸ pcap)
    (by decide) (by norm_num) le_rfl (eEq.symm ▸ volume) hp (eEq.symm ▸ pt.low) (eEq.symm ▸ pt.high) den pv.below.le
    (eEq.symm ▸ pt.left) (eEq.symm ▸ pt.right)
  rw [eEq,nextEq,←aEq,←Yeq] at geom
  have spec : (workScale N+rootScale N*levelY e')/10≤15*log X-33*log (h:ℝ) := by
    simpa only [Nat.mul_one,div_one] using geom.2.2.2.2.2
  have crop : 4 ≤ X/(((2^e':ℕ):ℝ)^(256:ℝ)) := by
    have y0 : 0<((2^e':ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xp (rpow_pos_of_pos y0 _))).mp
    rw [log_div Xp.ne' (rpow_pos_of_pos y0 _).ne',log_rpow y0]
    rw [←show levelY e'=log ((2^e':ℕ):ℝ) from rfl]
    linarith only [strong,bigY,loY,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have spectral : (L N)^16 ≤ log X := by
    have sched' := sched.2.2.2.2.2.2.1
    linarith only [strong,bigY,loY,sched',H0]
  have dn : (n:ℝ)+2≤2048*rootScale N := by
    have h := ((div_lt_iff₀ Rp).mp dim).le
    change (degree N:ℝ)≤1*rootScale N at h
    have dEq : (n:ℝ)+2=(degree N:ℝ) := by exact_mod_cast deg
    linarith only [dEq,h,Rp.le]
  have spec' : (workScale N+rootScale N*levelY e')/10≤
      15*log X-33*log (h:ℝ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
    simpa only [show PhysicalProgressionMargin.parent (test o.ask)=1 from rfl,Nat.cast_one,log_one,mul_zero,sub_zero] using spec
  have c := proxy n e e' h X o hp Xp loY hiY crop geom.2.2.2.2.1
  have t := typical n e e' h X o hp geom.1 Xp dn loY hiY spectral pLog spec' geom.2.2.2.2.1
  have d0 : 0 < d := (exp_pos _).trans_le (scalarRef Xp geom.2.2.2.1 geom.2.2.2.2.1 H0)
  have factor := prices.2.2 h geom.1
  have terms (x : Fin (n+2)→ℤ) : |R x|≤1 ∧ 0 ≤ U x ∧ U x ≤ MainRoutedOwnCenter.cap N*d ∧
      (¬bad x → |U x-d|≤(D N)^(-(1/4:ℝ))*d) := by
    obtain ⟨a,b,c⟩ := c (count x)
    exact ⟨a,b,c.trans (mul_le_mul_of_nonneg_right factor d0.le),(fun h=>t (count x) h)⟩
  have hn : multiplier Q r v≠0 := Int.natAbs_pos.mp ((stepAbs Q r v).symm ▸ hp)
  let root := MainRoutedOwnScalar.unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
  let T := PhysicalScalarException.width root (scalarWidth n v (sigma N B:ℝ))
  have same : 8*(N.size:ℝ)^11*T=X := by
    unfold T PhysicalScalarException.width root MainRoutedOwnScalar.unmarked X radius PhysicalOuterSpan.axis scalarWidth
    rw [←Int.cast_abs,←Nat.cast_natAbs,stepAbs,Nat.cast_one,div_one,show n+2-1=n+1 by omega]
    ring
  have margin : workScale N/150 ≤ log X-log (h:ℝ) := by
    have a : 0 ≤ log (h:ℝ) := log_nonneg (Nat.one_le_cast.mpr hp)
    have b : 0 ≤ rootScale N*levelY e' := mul_nonneg Rp.le Yp.le
    linarith only [a,b,spec]
  have centered : |(root.F:ℝ)/root.q| ≤ X/2 := by
    have hc : |(FieldIncidences.evaluation f v:ℝ)/((1:ℕ):ℝ)| ≤ X/2 :=
      center deg (by decide : 0<1) hQ hr family pv
    simpa only [root, MainRoutedOwnScalar.unmarked, Nat.cast_one, Int.cast_one] using hc
  have hEq : root.h.natAbs=h := stepAbs Q r v
  have nativeMargin : workScale N/150 ≤ log (8*(N.size:ℝ)^11*T)-log (root.h.natAbs:ℝ) := by
    rw [same,hEq]
    exact margin
  exact ⟨d0,terms,by
    have bound := exceptional (B:=B) deg f v hn den pv.below.le pv.primitive (pt.right.trans Vtop)
      (same.symm ▸ Xp) nativeMargin (same.symm ▸ centered)
    change probabilityWithExhaustion (sigma N B) N.size (n+2) (fun x =>
      OriginalMainScalarTypical.bad N root.h.natAbs (8*(N.size:ℝ)^11*T) (count x)) ≤ MainRoutedOwnPoint.rate N at bound
    rw [same,hEq] at bound
    exact bound⟩

end MainTenSourceProxyCm

#print axioms MainTenSourceProxyCm.point
