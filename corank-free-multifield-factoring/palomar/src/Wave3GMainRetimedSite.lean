/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedRadius
public import Wave3GMainRetimedRefCompare
public import Wave3GMainRetimedPairSpectrum
public import Wave3GMainRoutedPoint

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedSite

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open OriginalUniformSignedScales (levelY)
open Wave3GPrivateTenMainInputs (degree fieldHeight width top base sigma)
open Wave3GMainRetimedIdealPair (AxisBounds)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open TenScreenSchedule (delta_10)
open AuxiliaryOuterReferences (Site)
open scoped Classical Topology

set_option maxRecDepth 17300
set_option maxHeartbeats 6200000

def radius (B : ℚ) (N n q h : ℕ) (v : ℕ×ℕ) : ℝ :=
  PhysicalOuterSpan.axis (n+2) (8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)) h v.2 ((v.1:ℝ)/v.2)

theorem stepAbs (Q r : ℕ) (v : ℕ×ℕ) :
    (FifthSourceIdealPair.multiplier Q r v).natAbs=(FifthSourceUnit.step Q r v).natAbs := by
  unfold FifthSourceUnit.step
  rw [Int.natAbs_neg]

def siteOf {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (p : PointData q y M V Q r s v) : Site M V := by
  obtain ⟨den,t0,tU⟩ := FifthChildPairAtSearch.strip p
  have low : ((M:ℝ)*(V:ℝ))/8 ≤ (FifthSourceUnit.step Q r v).natAbs := by
    rw [stepHeight p,Int.natAbs_mul]
    change ((M:ℝ)*(V:ℝ))/8 ≤ ((2*FifthSourceIdealPair.rationalHeight Q r v:ℕ):ℝ)
    have h : (M:ℝ)*(V:ℝ)≤16*(FifthSourceIdealPair.rationalHeight Q r v:ℝ) := by
      exact_mod_cast p.heightLower
    push_cast
    linarith only [h]
  exact ⟨_,v.2,_,Int.natAbs_pos.mpr (stepPositive p).ne',low,stepBound p,den,
    denominatorLe p.denominator,t0,tU.trans (by norm_num)⟩

/-- The retimed route's shared cutoffs, including the widest physical
box and every parent divisor, obey the exact scalar and pair ranges. -/
theorem routeBounds {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N : ℕ in atTop,∀ j : Fin 10,
    let e := levelBits N (route10 j)
    let e' := levelBits N (route10 j+1)
    let V := width N B e
    let Y := levelY e'
    V≤width N B (top N) ∧ workScale N/300≤log (V:ℝ) ∧
    log (V:ℝ)≤(9/20:ℝ)*workScale N ∧ (7/10:ℝ)*log (V:ℝ)≤Y ∧ Y≤log (V:ℝ) ∧
    (24/25:ℝ)*H N≤Y ∧ Y≤workScale N ∧
    (∀ p : ℕ,0<p → p≤2^e → log (p:ℝ)≤workScale N ∧ log (p:ℝ)≤7*Y) := by
  filter_upwards [Wave3GMainRoutedWidth.bounds bp bhi,Wave3GMainRoutedPoint.level_top,
    scaleTop.eventually_ge_atTop 1000,timeTop.eventually_gt_atTop 0] with N w topL aBig Hpos
  intro j e e' V Y
  have J : route10 j≤5 := by fin_cases j <;> decide
  have Vtop : V≤width N B (top N) := by
    unfold V width FifthWindowCase.boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have pay := Nat.mul_le_mul_left 5001 (topL (route10 j) J)
    change 5001*e ≤ 5001*top N at pay
    omega
  have yEq : Y=FifthHighBoxes.E e' := by simp [Y,FifthHighBoxes.E,levelY,log_pow]
  obtain ⟨Vlo,Vhi,YL,YU,_⟩ := w j
  rw [←yEq] at YL YU
  have Wlarge : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right aBig Hpos.le
  have W0 : 0≤workScale N := (mul_nonneg (by norm_num) Hpos.le).trans Wlarge
  have ymin : (24/25:ℝ)*H N≤Y := by linarith only [YL,Vlo,Wlarge,Hpos]
  have yMax : Y≤workScale N := YU.trans (Vhi.trans (by linarith only [W0]))
  refine ⟨Vtop,Vlo,Vhi,YL,YU,ymin,yMax,?_⟩
  intro p pp pE
  have bp : (2:ℝ)>0 := by norm_num
  have l := log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pE)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at l
  have m : (5001:ℝ)*e≤10000*(boxBits e (base N B):ℝ) := by
    exact_mod_cast widthMargin e (base N B)
  have L2 : 0≤log 2 := log_nonneg (by norm_num)
  have v : log (V:ℝ)=(boxBits e (base N B):ℝ)*log 2 := by simp [V,width,log_pow]
  have pV : log (p:ℝ)≤2*log (V:ℝ) := by
    have scale := mul_le_mul_of_nonneg_right m L2
    have E0 := mul_nonneg (Nat.cast_nonneg e) L2
    nlinarith only [scale,E0,v,l]
  exact ⟨by linarith only [pV,Vhi,W0],by linarith only [pV,YL,Vlo,W0]⟩

/-- Exact deterministic certificates on the retimed ordinary and
marked Main sites. The same radius is passed to both scalar kernels. -/
theorem calibrate (rh : RiemannHypothesis) {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 10) {n q y Q r : ℕ},n+2=degree N → 0<q → q≤2^topBits N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let e := levelBits N (route10 j)
    let e' := levelBits N (route10 j+1)
    let V := width N B e
    let Y := levelY e'
    ∀ {s : ZMod q} {v : ℕ×ℕ} (pv : PointData q y M V Q r s v),
    let h := (siteOf pv).h
    let X := radius B N n q h v
    h≤N ∧ 13≤⌊X⌋₊ ∧ (L N)^16≤log X ∧
    4≤X/(((2^e':ℕ):ℝ)^(256:ℝ)) ∧ AxisBounds N e e' X ∧
    ((degree N:ℝ)-1)*(log (V:ℝ)-log 2)≤log X ∧
    log X≤((degree N:ℝ)-1)*log (V:ℝ)+4*workScale N ∧
    (workScale N+rootScale N*Y)/10≤15*log X-33*log (h:ℝ) := by
  have dPos : 0<delta_10 := by norm_num [delta_10]
  filter_upwards [routeBounds bp bhi,Wave3GMainRetimedRadius.actual_log bp,
    Wave3GMainRetimedAxisBounds.bounds rh,Wave3GMainRoute10Scales.retimed_height_bounds,
    Wave3GMainRetimedPairSpectrum.bounds,(ActualFieldDegree.scale dPos).1.eventually
      (lt_mem_nhds (by norm_num [delta_10] : (4/5:ℝ)<delta_10)),
    geometry,scaleTop.eventually_ge_atTop 100000,workTop.eventually_ge_atTop 10000,
    IntegerInputScales.schedule 2,timeTop.eventually_gt_atTop 0]
    with N route logs axis height pair degL geo rBig Wbig sch Hp
  intro j n q y Q r deg qp qt M e e' V Y s v pv h X
  obtain ⟨Vtop,Vlo,Vhi,YL,YU,Yh,Yhigh,pLog⟩ := route j
  let site := siteOf pv
  have W0 : 0≤workScale N := by linarith only [Wbig]
  have v0 : 0<v.2 := (Nat.zero_le _).trans_lt pv.below
  have Vp : 0<V := v0.trans_le site.right
  have Mp : 0<M := Nat.pos_of_mul_pos_right (site.pos.trans_le site.high)
  have vle : 0≤log (V:ℝ) := by linarith only [Vlo,Wbig]
  have Vlog : log (V:ℝ)≤workScale N := Vhi.trans (by linarith only [Wbig])
  have hL : 0<(h:ℝ) := Nat.cast_pos.mpr site.pos
  have heightU : log (M:ℝ)≤(5/4:ℝ)*workScale N := height.2
  have logH : log (h:ℝ)≤2*workScale N := by
    have t := log_le_log hL (show (h:ℝ)≤(M:ℝ)*V by exact_mod_cast site.high)
    rw [log_mul (Nat.cast_pos.mpr Mp : (0:ℝ)<M).ne' (Nat.cast_pos.mpr Vp : (0:ℝ)<V).ne'] at t
    linarith only [t,Vhi,heightU,Wbig]
  obtain ⟨Xp,XL,XU⟩ := logs deg qp qt site.pos v v0 pv.below.le site.left site.right logH
  change 0<X at Xp
  have r0 : 0<rootScale N := by linarith only [rBig]
  have Dlow : (4/5:ℝ)*rootScale N≤degree N := ((lt_div_iff₀ r0).mp degL).le
  have dL : (3/4:ℝ)*rootScale N≤(degree N:ℝ)-1 := by linarith only [Dlow,rBig]
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have vHalf : log (V:ℝ)/2≤log (V:ℝ)-log 2 := by linarith only [log2,Vlo,Wbig]
  have a := mul_le_mul dL vHalf (by linarith only [vle] : 0≤log (V:ℝ)/2) (by linarith only [dL,rBig] : 0≤(degree N:ℝ)-1)
  have radial : (3/8:ℝ)*rootScale N*log (V:ℝ)≤log X := by
    have eq : (3/8:ℝ)*rootScale N*log (V:ℝ)=((3/4:ℝ)*rootScale N)*(log (V:ℝ)/2) := by ring
    rw [eq]
    exact a.trans XL
  have room := mul_le_mul_of_nonneg_right rBig vle
  have logHard : 100*workScale N≤log X := by nlinarith only [radial,room,Vlo,Wbig]
  have size : 13≤⌊X⌋₊ := by
    apply Nat.le_floor
    apply (log_le_log_iff (by norm_num : (0:ℝ)<13) Xp).mp
    linarith only [logHard,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  have X2 : 2≤X := (by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff Xp.le).mp size)
  have widthLog : (L N)^16≤log X := by
    have h := mul_le_mul_of_nonneg_right rBig Hp.le
    change 100000*H N≤workScale N at h
    linarith only [logHard,h,sch.2.2.2.2.2.2.1,Hp]
  have boxRoom : 4≤X/(((2^e':ℕ):ℝ)^(256:ℝ)) := by
    let U : ℝ := ((2^e':ℕ):ℝ)
    have uP : 0<U := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xp (rpow_pos_of_pos uP _))).mp
    change log 4≤log (X/U^(256:ℝ))
    rw [log_div Xp.ne' (rpow_pos_of_pos uP _).ne',log_rpow uP]
    change log 4≤log X-256*Y
    linarith only [radial,room,YU,Vlo,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have time : H N≤2*Y := by linarith only [Yh,Hp]
  have ax : AxisBounds N e e' X := axis e e' X (log (V:ℝ)) X2 time Vlog Vlo YL YU XL XU
    (fun p pp pE=>(pLog p pp pE).1)
  have simple : ((1:ℕ):ℝ)/1≤8*(V:ℝ)^2/((1:ℕ):ℝ) := by
    simp only [Nat.cast_one,div_one]
    have v : (1:ℝ)≤V := Nat.one_le_cast.mpr Vp
    nlinarith only [v,sq_nonneg ((V:ℝ)-1)]
  have data := pair M V 1 h 1 1 1 X Y Mp Vp (by decide) site.pos (by decide) (by decide) (by norm_num)
    le_rfl (by exact_mod_cast site.high) simple heightU Vlo Vhi YL YU
    (by simpa only [Nat.cast_one,log_one] using W0) XL
  simp only [Nat.mul_one,Nat.cast_one,div_one,log_one,mul_zero,sub_zero] at data
  exact ⟨data.1,size,widthLog,boxRoom,ax,XL,XU,data.2.2.2⟩

end Wave3GMainRetimedSite

#print axioms Wave3GMainRetimedSite.routeBounds
#print axioms Wave3GMainRetimedSite.calibrate
