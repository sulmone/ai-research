/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainUnmarkedCoefficientPairCm

@[expose] public section

/-! Compare the ordinary source reference to the moment's fixed
anchor on the same unmarked box. -/
noncomputable section
namespace MainTenSourceAnchorReferenceCm

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (points rootScale workScale scaleTop timeTop)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedIdealPair (AxisBounds)
open OriginalUniformSignedScales (levelY)
open MainUnmarkedCoefficientPairCm (anchorRef anchorRadius ordinaryRef)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 8500000

theorem compare (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) {n p y Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → MainRetimedCutRecurrenceCm.base N B ≤ e →
      LatePrivateCutoffs.units B N<p → p≤2^e → p.Prime →
      Q∈fieldPrimes M → r∈offsets M →
      ∀ v∈points y M V p Q r,
      anchorRef B N n e e' ≤ AuxiliaryOuterBand.factor 1*ordinaryRef B N n 1 e' Q r v := by
  have bp : 0< (B:ℝ) := (by norm_num : (0:ℝ)< 9508/10000).trans_le lo
  have Bhi : (B:ℝ) ≤ 24/25 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hi
  have bh : (B:ℝ) < 9614997/10000000 := Bhi.trans_lt (by norm_num)
  have dp : 0< Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GMainRetimedSite.calibrate rh bp bh,Wave3GMainRetimedRefCompare.compare rh grh 1 zero_lt_one,
    MainUnmarkedCoefficientPairCm.anchor_geometry rh lo hi,MainMarkedEarlyLevelCm.geometry hi,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds
      (show Wave3GPrivateTenMainInputs.δ< 1 by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N calibrated close anchor levels degreeCap scale time big
  intro i n p y Q r j e e' M V deg baseFit above cap prime hQ hr v hv
  have j6 : j<6 := by fin_cases i <;> decide
  obtain ⟨ee,ee',_,_,_,_,yl,yu,_,_,_⟩ := levels j j6
  change level N B j=e at ee
  change level N B (j+1)=e' at ee'
  have Yeq : levelY e'=E (level N B (j+1)) := by simp [ee',levelY,E,log_pow]
  have H0 : 0 ≤ H N := by linarith only [time]
  have YL : (24/25:ℝ)*H N ≤ levelY e' := by
    rw [Yeq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans yl
  have YU : levelY e' ≤ workScale N := by rwa [Yeq]
  have Mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have Vp : 0<V := Nat.pow_pos (by decide)
  let pv := MainTenSourcePointBridgeCm.unmarked prime hQ hr hv
  let left := siteOf pv
  let right : AuxiliaryOuterReferences.Site M V :=
    ⟨M*V,V,0,Nat.mul_pos Mp Vp,by
      rw [Nat.cast_mul]
      exact div_le_self (by positivity) (by norm_num),le_rfl,
      div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := radius B N n 1 h v
  let R := anchorRadius B N n e
  let c := 8*(N.size:ℝ)^11*(sigma N B:ℝ)
  have q1 : 1≤2^topBits N := Nat.one_le_pow _ _ (by decide)
  have L := calibrated i (q:=1) deg (by decide) q1 pv
  obtain ⟨_,anchor13,anchorAxisBounds⟩ := anchor j j6 deg (ee.symm ▸ baseFit) above
    (ee.symm ▸ cap) Mp
  rw [ee] at anchor13 anchorAxisBounds
  rw [ee'] at anchorAxisBounds
  have lAxis : AxisBounds N e e' X := L.2.2.2.2.1
  have rAxis : AxisBounds N e e' R := anchorAxisBounds
  have floorTwo (u : ℝ) (hu : 13≤⌊u⌋₊) : 2 ≤ u := by
    have u0 : 0 ≤ u := by
      by_contra! neg
      rw [Nat.floor_of_nonpos neg.le] at hu
      omega
    exact (Nat.le_floor_iff u0).mp (by omega : 2≤⌊u⌋₊)
  have X2 := floorTwo X L.2.1
  have R2 := floorTwo R anchor13
  have size0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
  have sigma0 : 0<(sigma N B:ℝ) := Nat.cast_pos.mpr (sigma_pos B big)
  have c0 : 0<c := by dsimp [c]; positivity
  have R0 : 0<rootScale N := zero_lt_one.trans_le scale
  have dim : ((n+2:ℕ):ℝ)≤2048*rootScale N := by
    rw [deg]
    have a := ((div_lt_iff₀ R0).mp degreeCap).le
    change (degree N:ℝ)≤1*rootScale N at a
    linarith only [a,R0.le]
  have pointAxis : X=PhysicalOuterSpan.axis (n+2) c left.h left.b left.t := by
    change radius B N n 1 h v=PhysicalOuterSpan.axis (n+2) c h v.2 ((v.1:ℝ)/v.2)
    simp only [radius,c,Nat.cast_one,div_one]
  have anchorAxis : R=PhysicalOuterSpan.axis (n+2) c right.h right.b right.t := by
    change radius B N n 1 (M*V) (0,V)=
      PhysicalOuterSpan.axis (n+2) c ((M*V:ℕ):ℝ) (V:ℝ) 0
    simp only [radius,c,Nat.cast_one,div_one,Nat.cast_zero,zero_div]
  let o : OriginalMainCalibration.Mode e e' 1 zero_lt_one := .ordinary
  have np : 0<n+2 := by omega
  have comparison := close (n+2) e e' c left right o Mp Vp np dim c0 L.1 YL YU
    (pointAxis ▸ X2) (anchorAxis ▸ R2) (pointAxis ▸ lAxis) (anchorAxis ▸ rAxis)
  change PhysicalPointTest.ref o.ask ⌊R⌋₊ right.h ≤ AuxiliaryOuterBand.factor 1*
    PhysicalPointTest.ref o.ask ⌊X⌋₊ left.h
  simpa only [←pointAxis,←anchorAxis] using comparison

end MainTenSourceAnchorReferenceCm

#print axioms MainTenSourceAnchorReferenceCm.compare
