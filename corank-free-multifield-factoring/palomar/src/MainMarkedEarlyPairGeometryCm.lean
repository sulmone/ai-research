/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyAxisCm

@[expose] public section

/-! Both marked pair charts use the exact printed early cutoff.
The determinant period and the spectral margin use that same chart. -/
noncomputable section
namespace MainMarkedEarlyPairGeometryCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale rootIdentity scaleTop timeTop)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level)
open MainRetimedMarkedAxisCm (axis)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7800000

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,∀ q h k p : ℕ,∀ (τ : ℝ) (v : ℕ×ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let X := axis N B (degree N) q h v
      base N B≤e → LatePrivateCutoffs.units B N < q → q≤2^e →
      0 < p → p≤2^e → 0 < k → 0 < τ → τ≤1 → (k:ℝ)/τ≤8*(V:ℝ)^2/q →
      0 < h → (M:ℝ)*V/8≤h → h≤M*V → 0 < v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      h≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y ∧ 13≤⌊X⌋₊ ∧ AxisBounds N e e' X ∧
      (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  filter_upwards [MainMarkedEarlyLevelCm.geometry hi,MainMarkedEarlyAxisCm.axis_bounds rh lo hi,
    MainMarkedPairSpectralCm.lower_axis bp,MainMarkedRationalProfileCm.reached lo 1,
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,IntegerInputScales.geometry,eventually_gt_atTop 0]
    with N early ax lower profile root time geo np
  intro j j6 q h k p τ v e e' Y M V X elo above qcap pp pcap kp τp τ1 volume hp hlo hhi den num left right
  have q0 : 0 < q := Nat.zero_lt_of_lt above
  obtain ⟨eq,eq',drop,top,room,yLower,yH,yHi,eRatio,yV,vY⟩ := early j j6
  change E e≤3*Y at eRatio
  change (968/1000:ℝ)*H N≤Y at yH
  change Y≤log (V:ℝ) at yV
  change log (V:ℝ)≤(5/4:ℝ)*Y at vY
  obtain ⟨hN,X2,axisLow,axisHigh,axes⟩ := ax j j6 q h v elo above qcap hp hlo hhi den num left right
  have W0 : 0 < workScale N := mul_pos (by linarith only [root]) (by linarith only [time])
  have Yp : 0 < Y := by linarith only [time,yH]
  have h0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have k0 : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have V0 : 0 < (V:ℝ) := Nat.cast_pos.mpr (den.trans_le right)
  have M0 : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right (hp.trans_le hhi))
  have prof := (profile e q elo top above).2
  have hLog := log_le_log h0 (show (h:ℝ)≤(M:ℝ)*V by exact_mod_cast hhi)
  rw [log_mul M0.ne' V0.ne'] at hLog
  have hMax : log (h:ℝ)≤(1223/1000:ℝ)*workScale N+log (V:ℝ) := by
    linarith only [hLog,prof.logMMax]
  have period := volume.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr q0))
  have perLog := log_le_log (div_pos k0 τp) period
  rw [log_mul (by norm_num) (pow_ne_zero _ V0.ne'),log_pow] at perLog
  have log8 : log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have periodMax : log ((k:ℝ)/τ)≤2*log (V:ℝ)+3 := by norm_num at perLog; linarith only [perLog,log8]
  have kLog := (log_le_log k0 ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right k0.le τ1))).trans periodMax
  have YPeriod : log ((k:ℝ)/τ)≤10*Y := by linarith only [periodMax,vY,yH,time]
  have kN : k≤N := by
    have env := rootIdentity geo.1 geo.2.1
    have rN := mul_le_mul_of_nonneg_right root W0.le
    have bigW : (1000000000:ℝ)≤workScale N := by
      have t := mul_le_mul root time (by norm_num : (0:ℝ)≤1000) (by linarith only [root] : 0≤rootScale N)
      norm_num at t
      exact t
    exact Nat.cast_le.mp ((log_le_log_iff k0 (Nat.cast_pos.mpr np)).mp
      (by linarith only [kLog,prof.logVMax,rN,env,bigW]))
  have qLog := (log_le_log (Nat.cast_pos.mpr q0) (Nat.cast_le.mpr qcap)).trans
     ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans eRatio)
  have pLog := (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pcap)).trans
     ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans eRatio)
  have xLo : (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log X :=
    lower (degree N) q h V rfl q0 hp hlo v den left right
  have margin := MainMarkedNearPhysicalCm.margin root time yH yV xLo hMax periodMax
    (qLog.trans (by linarith only [Yp.le])) (pLog.trans (by linarith only [Yp.le]))
  have margin' : (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) := by
    rw [Nat.cast_mul,mul_div_assoc,log_mul h0.ne' (div_pos k0 τp).ne']
    exact margin
  have floor : 13≤⌊X⌋₊ := by
    have Xp : 0 < X := zero_lt_two.trans_le X2
    apply Nat.le_floor
    apply (log_le_log_iff (by norm_num : (0:ℝ)<13) Xp).mp
    have low := mul_le_mul_of_nonneg_right root Yp.le
    change rootScale N/5*Y≤log X at axisLow
    rw [div_mul_eq_mul_div] at axisLow
    linarith only [low,axisLow,yH,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  exact ⟨hN,kN,YPeriod,floor,axes,margin'⟩

end MainMarkedEarlyPairGeometryCm

#print axioms MainMarkedEarlyPairGeometryCm.reached
