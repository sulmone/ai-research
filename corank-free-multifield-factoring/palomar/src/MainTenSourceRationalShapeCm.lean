/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyLevelCm
public import MainMarkedRationalProfileCm
public import Wave3GMainRoutedWidth
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm
import all MainRetimedCutRecurrenceCm
import all MainHybridLevelGapCm

@[expose] public section

/-! Calibrate the unmarked rational sieve at the width of each
of the ten mounted Main roots, using its actual retained prime. -/
noncomputable section
namespace MainTenSourceRationalShapeCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open FifthWindowCase (topBits boxBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base stop floor_eq)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (fieldHeight width δ)
open scoped Topology
open private stock_geometry from MainRetimedPlanRateCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private time_large from MainHybridLevelGapCm

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7900000

structure Shape (N M V p : ℕ) : Prop where
  largeM : 32≤M
  largeV : 32≤V
  fits : max (max p (rationalCutoff N)) V≤3*M/4
  square : V^2≤M
  bits : 64≤rationalBits N
  num : 1≤tops M V p
  room : tops M V p*V≤M^2
  logMMax : log (M:ℝ)≤(1223/1000:ℝ)*workScale N
  logVMin : workScale N/300≤log (V:ℝ)
  logVMax : log (V:ℝ)≤(35/100:ℝ)*workScale N
  widthBits : log (V:ℝ)≤N.size
  volume : workScale N/2000000≤2*log (V:ℝ)-log (p:ℝ)
  lower : rootScale N/4096≤log (tops M V p:ℝ)/log (rationalCutoff N:ℝ)
  upper : log (tops M V p:ℝ)/log (rationalCutoff N:ℝ)≤(17/10000:ℝ)*rootScale N
  mesoscale : log (tops M V p:ℝ)/log (rationalCutoff N:ℝ)≤log (rationalCutoff N:ℝ)
  window : log (rationalCutoff N:ℝ)≤(log (tops M V p:ℝ)/log (rationalCutoff N:ℝ))^4

theorem geometry {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ i : Fin 10,∀ p : ℕ,p.Prime → LatePrivateCutoffs.units B N < p →
      p≤2^levelBits N (route10 i) → Shape N (Wave3GPrivateTenMainInputs.fieldHeight N) (width N B (levelBits N (route10 i))) p := by
  have b0 : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have hs : (B:ℝ) < 9614997/10000000 := by
    have h : (B:ℝ)≤24/25 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hi
    linarith only [h]
  have bp : 0≤B := (Rat.cast_nonneg (K:=ℝ)).mp b0.le
  filter_upwards [MainMarkedRationalProfileCm.reached lo 32,MainMarkedEarlyLevelCm.geometry hi,
    Wave3GMainRoutedWidth.bounds b0 hs,Wave3GMainRoutedPoint.level_top,stock_geometry,time_large,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<7/10)),
    scaleTop.eventually_ge_atTop (max 10000 (2200*(4096:ℝ)^4)),timeTop.eventually_ge_atTop 1000,
    workTop.eventually_ge_atTop 100000,IntegerInputScales.geometry,IntegerInputScales.powers 1]
    with N profile early widths topLevel stock large topScale big time work geo growth
  intro i p pp above cap
  let j := route10 i
  let e := levelBits N j
  let V := width N B e
  let M := Wave3GPrivateTenMainInputs.fieldHeight N
  let y := rationalCutoff N
  let X := tops M V p
  let Y := log (y:ℝ)
  let W := workScale N
  let R := rootScale N
  have j5 : j≤5 := by fin_cases i <;> decide
  have eTop : e≤topBits N := topLevel j j5
  have eLo : base N B≤e := (floor_lt_stop bp hi ((by decide : 100≤10000).trans large)).le.trans
    (stock.2.1.trans (stock.2.2 j (by omega)).1)
  obtain ⟨V32,pro⟩ := profile e p eLo eTop above
  have M0 : 0 < (M:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 32).trans_le pro.height)
  have V0 : 0 < (V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
  have y0 : 0 < (y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Hp : 0 < H N := by linarith only [time]
  have Rlo : 10000≤R := (le_max_left _ _).trans big
  have Rp : 0 < R := by linarith only [Rlo]
  have Wp : 0 < W := mul_pos Rp Hp
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have log8 : log 8≤7 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have pHi : log (p:ℝ)≤(7/10:ℝ)*W := by
    have top := ((div_lt_iff₀ Wp).mp topScale).le
    have h : log (p:ℝ)≤E e := (log_le_log p0 (Nat.cast_le.mpr cap)).trans_eq (by simp [e,j,E,log_pow])
    exact (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr eTop) (log_nonneg (by norm_num)))).trans top
  have Vl : W/300≤log (V:ℝ) := (widths i).1
  have Vh : log (V:ℝ)≤(35/100:ℝ)*W := pro.logVMax
  have Ml : (122/100:ℝ)*W≤log (M:ℝ) := pro.logM
  have Mh : log (M:ℝ)≤(1223/1000:ℝ)*W := pro.logMMax
  have lowY : 1023*H N≤Y := pro.ylo
  have highY : Y≤1025*H N := pro.yhi
  have Yp : 0 < Y := (mul_pos (by norm_num) Hp).trans_le lowY
  have rLarge := mul_le_mul_of_nonneg_right Rlo Hp.le
  change 10000*H N≤W at rLarge
  have fits (t : ℕ) (t0 : 0 < (t:ℝ)) (cap : log (t:ℝ)≤(7/10:ℝ)*W) : t≤3*M/4 := by
    have b : (2:ℝ)*t≤M := (log_le_log_iff (mul_pos (by norm_num) t0) M0).mp (by
      rw [log_mul (by norm_num) t0.ne']
      linarith only [cap,Ml,work,log2])
    have t2 : 2*t≤M := by exact_mod_cast b
    omega
  have room1 := fits p p0 pHi
  have room2 := fits y y0 (by linarith only [highY,rLarge,Hp.le])
  have room3 := fits V V0 (by linarith only [Vh,Wp.le])
  have square : V^2≤M := by
    have le := (log_le_log_iff (sq_pos_of_pos V0) M0).mp (by rw [log_pow]; norm_num; linarith only [Vh,Ml,Wp.le])
    exact_mod_cast le
  have room : X*V≤M^2 := calc
    _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _ ≤ M^2 := by simpa only [sq] using Nat.mul_le_mul_left M square
  let t := log ((M:ℝ)*V/(8*p))
  have tEq : t=log (M:ℝ)+log (V:ℝ)-log 8-log (p:ℝ) := by
    unfold t
    rw [log_div (mul_pos M0 V0).ne' (mul_pos (by norm_num) p0).ne',log_mul M0.ne' V0.ne',log_mul (by norm_num) p0.ne']
    ring
  have tLo : (1/2:ℝ)*W≤t := by linarith only [tEq,Ml,Vl,pHi,work,log8]
  have tHi : t≤(16/10:ℝ)*W :=
    by linarith only [tEq,Mh,Vh,log_natCast_nonneg p,log_nonneg (by norm_num : (1:ℝ)≤8),Wp.le]
  have floor : X=⌊exp t⌋₊ := by
    change tops M V p=_
    rw [topsFloor M V p pp.pos,show exp t=(M:ℝ)*V/(8*p) from exp_log (div_pos (mul_pos M0 V0) (mul_pos (by norm_num) p0))]
  obtain ⟨X0,Xlo,Xhi⟩ := floorExpLog (show log 2≤t by linarith only [tLo,work,log2])
  rw [←floor] at X0 Xlo Xhi
  have Xlow : (2/5:ℝ)*W≤log (X:ℝ) := by linarith only [Xlo,tLo,work,log2]
  have Xhigh : log (X:ℝ)≤(16/10:ℝ)*W := Xhi.trans tHi
  have uLo : R/4096≤log (X:ℝ)/Y := by
    apply (le_div_iff₀ Yp).mpr
    have h := mul_le_mul_of_nonneg_left highY Rp.le
    change (2/5:ℝ)*(R*H N)≤log (X:ℝ) at Xlow
    rw [div_mul_eq_mul_div]
    linarith only [h,Xlow,mul_nonneg Rp.le Hp.le]
  have uHi : log (X:ℝ)/Y≤(17/10000:ℝ)*R := by
    apply (div_le_iff₀ Yp).mpr
    have h := mul_le_mul_of_nonneg_left lowY Rp.le
    change (16/10:ℝ)*(R*H N)≥log (X:ℝ) at Xhigh
    rw [mul_assoc]
    linarith only [h,Xhigh,mul_nonneg Rp.le Hp.le]
  have uY : log (X:ℝ)/Y≤Y := by
    have h : R≤H N := le_mul_of_one_le_right Rp.le geo.2.1
    linarith only [uHi,h,lowY,Hp.le]
  have u4 : Y≤(log (X:ℝ)/Y)^4 := by
    have logD : lam N≤2*R := by
      rw [pow_one] at growth
      change L N≤R at growth
      linarith only [growth,geo.2.2.1]
    have Htop := mul_le_mul_of_nonneg_left logD Rp.le
    change H N≤R*(2*R) at Htop
    have powL := pow_le_pow_left₀ (div_nonneg Rp.le (by norm_num)) uLo 4
    have huge : (2200:ℝ)*4096^4≤R := (le_max_right _ _).trans big
    have q : (2200:ℝ)*4096^4≤R^2 := huge.trans (by nlinarith only [Rlo,sq_nonneg (R-1)])
    have z := mul_le_mul_of_nonneg_right q (sq_nonneg R)
    rw [div_pow] at powL
    nlinarith only [powL,z,highY,Htop,sq_nonneg R]
  have volume : W/2000000≤2*log (V:ℝ)-log (p:ℝ) := by
    have w := FifthWindowCase.widthMargin e (Wave3GPrivateTenMainInputs.base N B)
    have b : (5001:ℝ)*e≤10000*boxBits e (Wave3GPrivateTenMainInputs.base N B) := by exact_mod_cast w
    have basis : log (V:ℝ)=E (boxBits e (Wave3GPrivateTenMainInputs.base N B)) := by
      simp [V,width,E,log_pow]
    have price : 5001*E e≤10000*E (boxBits e (Wave3GPrivateTenMainInputs.base N B)) := by
      simpa only [E,mul_assoc] using mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ)≤2))
    rw [←basis] at price
    have pLog : log (p:ℝ)≤E e := (log_le_log p0 (Nat.cast_le.mpr cap)).trans_eq (by simp [e,j,E,log_pow])
    have early' := early j (by omega)
    have yLower := early'.2.2.2.2.2.1
    have eqCore : level N B j=e := early'.1
    have down : level N B (j+1)≤e := eqCore ▸ early'.2.2.1
    have lower : (3/1000:ℝ)*W≤E e := yLower.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr down) (log_nonneg (by norm_num : (1:ℝ)≤2)))
    linarith only [price,pLog,lower,Wp.le]
  exact ⟨pro.height,V32,max_le (max_le room1 room2) room3,square,pro.bits,X0,room,Mh,Vl,Vh,
    pro.widthBits,volume,uLo,uHi,uY,u4⟩

end MainTenSourceRationalShapeCm

#print axioms MainTenSourceRationalShapeCm.geometry
