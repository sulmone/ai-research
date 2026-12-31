/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyLevelCm
public import MainMarkedOctaveShapeCm
public import MainMarkedRationalProfileCm

@[expose] public section

/-! Reach the calibrated divided scalar axis at all six actual early
Main cutoffs, including the internal level without its own source tag. -/
noncomputable section
namespace MainMarkedEarlyAxisCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale rootIdentity scaleTop timeTop)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree δ fieldHeight width)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level theta)
open MainRetimedMarkedAxisCm (axis)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

theorem axis_bounds (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,∀ q h : ℕ,∀ v : ℕ×ℕ,
      let e := level N B j
      let e' := level N B (j+1)
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let X := axis N B (degree N) q h v
      base N B≤e → LatePrivateCutoffs.units B N < q → q≤2^e →
      0 < h → (M:ℝ)*V/8≤h → h≤M*V → 0 < v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      h≤N ∧ 2≤X ∧ rootScale N/5*Y≤log X ∧ log X≤(degree N:ℝ)*theta false*Y ∧ AxisBounds N e e' X := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedEarlyLevelCm.geometry hi,MainMarkedPairSpectralCm.lower_axis bp,
    MainRetimedMarkedAxisCm.overhead bp,MainMarkedCroppedAxisCm.cells rh,MainMarkedRationalProfileCm.reached lo 1,
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<δ by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,IntegerInputScales.geometry,eventually_gt_atTop 0]
    with N early lower upper cells profile dim root time geo np
  intro j j6 q h v e e' Y M V X elo above qcap hp hlo hhi den num left right
  have q0 : 0 < q := Nat.zero_lt_of_lt above
  obtain ⟨eq,eq',drop,top,room,yLower,yH,yHi,eRatio,yV,vY⟩ := early j j6
  have W0 : 0 < workScale N := mul_pos (by linarith only [root]) (by linarith only [time])
  have h0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have V0 : 0 < (V:ℝ) := Nat.cast_pos.mpr (den.trans_le right)
  have M0 : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (hp.trans_le hhi))
  have Rp : 0 < rootScale N := by linarith only [root]
  have Hp : 0 < H N := by linarith only [time]
  have Yp : 0 < Y := by linarith only [time,yH]
  have profile := (profile e q elo top above).2
  have hLog := log_le_log h0 (show (h:ℝ)≤(M:ℝ)*V by exact_mod_cast hhi)
  rw [log_mul M0.ne' V0.ne'] at hLog
  have Id := rootIdentity geo.1 geo.2.1
  have hN : h≤N := by
    have large := mul_le_mul_of_nonneg_right root W0.le
    exact Nat.cast_le.mp ((log_le_log_iff h0 (Nat.cast_pos.mpr np)).mp
      (by linarith only [hLog,profile.logMMax,profile.logVMax,Id,large,W0.le]))
  have qLog := (log_le_log (Nat.cast_pos.mpr q0) (Nat.cast_le.mpr qcap)).trans
     ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans eRatio)
  have xLo : (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log X :=
    lower (degree N) q h V rfl q0 hp hlo v den left right
  have x1 := mul_le_mul_of_nonneg_left yV Rp.le
  have x2 := mul_le_mul_of_nonneg_right root Yp.le
  change log (q:ℝ)≤3*Y at qLog
  change rootScale N*Y≤rootScale N*log (V:ℝ) at x1
  have strong : rootScale N/5*Y≤log X := by
    let R := rootScale N*Y
    have rootY : 1000000*Y≤R := x2
    have res : R/5≤(8179/10000:ℝ)*R-3*Y := by linarith only [rootY,Yp.le]
    have sub := sub_le_sub (mul_le_mul_of_nonneg_left x1 (by norm_num : (0:ℝ)≤8179/10000)) qLog
    have left : (8179/10000:ℝ)*R-3*Y≤
        (8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ) := by
      simpa only [R,mul_assoc] using sub
    have right : (8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log X := by
      exact (by
        have z := mul_nonneg (by norm_num : (0:ℝ)≤1915/1000) W0.le
        linarith only [z,xLo])
    rw [div_mul_eq_mul_div]
    exact res.trans (left.trans right)
  have ⟨Xp,xUp⟩ := upper (degree N) q h V rfl q0 hp hhi v den num right
  change 0 < X at Xp
  change log X≤(degree N:ℝ)*log (V:ℝ)+(961/500:ℝ)*workScale N at xUp
  have dLow := ((lt_div_iff₀ Rp).mp dim).le
  change (4/5:ℝ)*rootScale N≤degree N at dLow
  have d0 : (0:ℝ)≤degree N := Nat.cast_nonneg _
  have wd : (1000:ℝ) * workScale N ≤ (degree N:ℝ)*Y := by
    have lower := mul_le_mul (show (800000:ℝ)≤degree N by linarith only [dLow,root])
      yLower (show 0≤(3/1000:ℝ)*workScale N by positivity) d0
    linarith only [lower,W0.le]
  have bound : log X≤(degree N:ℝ)*theta false*Y := by
    have dV := mul_le_mul_of_nonneg_left vY d0
    norm_num [theta]
    nlinarith only [xUp,dV,wd,W0.le]
  have X2 : 2≤X := (log_le_log_iff (by norm_num : (0:ℝ)<2) Xp).mp
    (by linarith only [strong,x2,yH,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have axis := cells e e' false X Xp
    ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤968/1000) Hp.le).trans yH) yHi
    (eRatio.trans (by linarith only [Yp.le])) strong bound
  exact ⟨hN,X2,strong,bound,axis⟩

end MainMarkedEarlyAxisCm

#print axioms MainMarkedEarlyAxisCm.axis_bounds
