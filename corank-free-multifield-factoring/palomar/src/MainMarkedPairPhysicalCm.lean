/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedPairSpectralCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! Apply the spectral margin to the physical same-field pair
period and actual divisors of the corrected continuation. -/
noncomputable section
namespace MainMarkedPairPhysicalCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rootIdentity)
open FifthWindowCase (topBits timeBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainRetimedCutRecurrenceCm (stop)
open MainRetimedMarkedReserveCm (step theta width_reserve)
open MainRetimedMarkedAxisCm (axis)
open private time_large from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6700000

theorem continuation {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ (d e q h k p : ℕ) (fast : Bool) (τ : ℝ),
      let y := step N B e fast
      let Y := E y
      let V := width N B e
      d=degree N → stop N < e → e≤topBits N → (968/1000:ℝ)*H N≤Y → Y≤log (V:ℝ) →
      0<q → q≤2^e → 0<p → p≤2^e → 0<h → 0<k → 0<τ → τ≤1 →
      (fieldHeight N:ℝ)*V/8≤h → h≤fieldHeight N*V → (k:ℝ)/τ≤8*(V:ℝ)^2/q →
      ∀ v : ℕ×ℕ, 0<v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      h≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y ∧
      (workScale N+rootScale N*Y)/20≤15*log (axis N B d q h v)-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) := by
  filter_upwards [MainMarkedPairSpectralCm.lower_axis bp,time_large,
    Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Iio_mem_nhds (by norm_num : (500/409:ℝ)<1223/1000)),
    (Wave3GMainNoiseLimit.noise_scale bp).eventually (Iio_mem_nhds (by norm_num [Wave3GMainTerminalRoom.mainNoiseRate] :
      Wave3GMainTerminalRoom.mainNoiseRate<697/1000)),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,IntegerInputScales.geometry,
    eventually_gt_atTop (0:ℕ)] with N radius large height noise root time geo np
  intro d e q h k p fast τ y Y V deg regular top Ylo Vbox qp qcap pp pcap hp kp τp τ1 hLow hHigh period v den vb vbHi
  have Rp : 0<rootScale N := by linarith only [root]
  have Hp : 0<H N := by linarith only [time]
  have Wp : 0<workScale N := mul_pos Rp Hp
  have Yp : 0<Y := by linarith only [Ylo,time]
  have V0 : (0:ℝ)<V := Nat.cast_pos.mpr (den.trans_le vbHi)
  have h0 : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have k0 : (0:ℝ)<k := Nat.cast_pos.mpr kp
  have q0 : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have p0 : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have M0 : (0:ℝ)<fieldHeight N := Nat.cast_pos.mpr (by
    by_contra! zero
    have no : fieldHeight N=0 := Nat.le_zero.mp zero
    simp only [no,zero_mul] at hHigh
    omega)
  have j0 : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Yq := MainMarkedPairSpectralCm.parent_ratio B e fast regular ((by decide : 1000≤10000).trans large)
  have qLog := (log_le_log q0 (Nat.cast_le.mpr qcap)).trans ((by simp [E,log_pow]) : log ((2^e:ℕ):ℝ)≤E e)
  have pLog := (log_le_log p0 (Nat.cast_le.mpr pcap)).trans ((by simp [E,log_pow]) : log ((2^e:ℕ):ℝ)≤E e)
  have qL := qLog.trans Yq
  have pL := pLog.trans Yq
  have hLog := log_le_log h0 (show (h:ℝ)≤(fieldHeight N:ℝ)*V by exact_mod_cast hHigh)
  rw [log_mul M0.ne' V0.ne'] at hLog
  have hMax : log (h:ℝ)≤(1223/1000:ℝ)*workScale N+log V := by
    linarith only [hLog,((div_lt_iff₀ Wp).mp height).le]
  have periodFree := period.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr qp))
  have perLog := log_le_log (div_pos k0 τp) periodFree
  rw [log_mul (by norm_num) (pow_ne_zero _ V0.ne'),log_pow] at perLog
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log8 : log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]; norm_num; linarith only [log2]
  have periodMax : log ((k:ℝ)/τ)≤2*log (V:ℝ)+3 := by norm_num at perLog; linarith only [perLog,log8]
  have kLog := (log_le_log k0 ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right k0.le τ1))).trans periodMax
  have Vratio : log (V:ℝ)≤(theta fast:ℝ)*Y := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (width_reserve B e fast regular ((by decide : 1000≤10000).trans large))
    push_cast at h
    rw [MainRetimedCutRecurrenceCm.floor_eq N B] at h
    have t := mul_le_mul_of_nonneg_left h (log_pos (by norm_num : (1:ℝ)<2)).le
    change _≤log 2*((theta fast:ℝ)*(y:ℝ)) at t
    unfold V width Y E
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    nlinarith only [t,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (timeBits N)) (log_pos (by norm_num : (1:ℝ)<2)).le]
  have periodY : log ((k:ℝ)/τ)≤10*Y := by
    cases fast <;> norm_num [theta] at Vratio <;> linarith only [periodMax,Vratio,Ylo,time,Yp]
  have vTop : V≤width N B (topBits N) := by
    unfold V width FifthWindowCase.boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have z := Nat.mul_le_mul_left 5001 top
    omega
  have vAbs : log (V:ℝ)≤(35/100:ℝ)*workScale N := by
    have top0 : 0<(width N B (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have v := log_le_log V0 (Nat.cast_le.mpr vTop)
    have sigmaBound := ((div_lt_iff₀ Wp).mp noise).le
    unfold Wave3GPrivateTenMainInputs.sigma Wave3GPrivateTenMainInputs.top at sigmaBound
    push_cast at sigmaBound
    rw [log_mul (pow_ne_zero _ top0.ne') (pow_ne_zero _ j0.ne'),log_pow,log_pow] at sigmaBound
    norm_num at sigmaBound
    linarith only [v,sigmaBound,log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np)),Wp]
  have Nlog := rootIdentity geo.1 geo.2.1
  have room := mul_le_mul_of_nonneg_right root Wp.le
  have Wbig : (1000000000:ℝ)≤workScale N := by
    have h := mul_le_mul root time (by norm_num : (0:ℝ)≤1000) Rp.le
    norm_num at h
    exact h
  have boundH : h≤N := by
    apply Nat.cast_le.mp ((log_le_log_iff h0 (Nat.cast_pos.mpr np)).mp _)
    linarith only [hMax,vAbs,Nlog,room,Wp]
  have boundK : k≤N := by
    apply Nat.cast_le.mp ((log_le_log_iff k0 (Nat.cast_pos.mpr np)).mp _)
    linarith only [kLog,vAbs,Nlog,room,Wbig]
  have first := radius d q h V deg qp hp hLow v den vb vbHi
  have charge := MainMarkedPairSpectralCm.margin root time Ylo Vbox first hMax periodMax qL pL
  rw [Nat.cast_mul,mul_div_assoc,log_mul h0.ne' (div_pos k0 τp).ne']
  exact ⟨boundH,boundK,periodY,charge⟩

end MainMarkedPairPhysicalCm

#print axioms MainMarkedPairPhysicalCm.continuation
