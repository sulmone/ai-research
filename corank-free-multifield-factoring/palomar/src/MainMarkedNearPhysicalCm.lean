/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedPairPhysicalCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! The same physical marked axis also has the stronger spectral
reserve required for the positive near pair. -/
noncomputable section
namespace MainMarkedNearPhysicalCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthWindowCase (topBits timeBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainRetimedCutRecurrenceCm (stop)
open MainRetimedMarkedReserveCm (step)
open MainRetimedMarkedAxisCm (axis)
open private time_large from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6400000

theorem margin {N : ℕ} {Y V X h period q p : ℝ}
    (Rp : (1000000:ℝ)≤rootScale N) (Hp : 1000≤H N)
    (lowY : (968/1000:ℝ)*H N≤Y) (YV : Y≤V)
    (axis : (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*V-q≤X)
    (height : h≤(1223/1000:ℝ)*workScale N+V) (det : period≤2*V+3)
    (qcap : q≤7*Y) (pcap : p≤7*Y) :
    (workScale N+rootScale N*Y)/10 ≤ 15*X-33*(h+period)-15*p := by
  let R := rootScale N
  let W := workScale N
  have R0 : 0≤R := by dsimp only [R]; linarith only [Rp]
  have V0 : 0≤V := by linarith only [Hp,lowY,YV]
  have Y0 : 0≤Y := by linarith only [Hp,lowY]
  have Wbig : 1000000000≤W := by
    have a := mul_le_mul Rp Hp (by norm_num : (0:ℝ)≤1000) R0
    norm_num at a
    exact a
  have size := mul_le_mul_of_nonneg_left lowY R0
  change R*((968/1000:ℝ)*H N)≤R*Y at size
  have rW : R*((968/1000:ℝ)*H N)=(968/1000:ℝ)*W := by unfold W workScale; ring
  rw [rW] at size
  have t := mul_le_mul_of_nonneg_left YV R0
  have tiny := mul_le_mul_of_nonneg_right Rp V0
  change (1000000:ℝ)*V≤R*V at tiny
  change (W+R*Y)/10≤_
  change (1915/1000:ℝ)*W+(8179/10000:ℝ)*R*V-q≤X at axis
  change h≤(1223/1000:ℝ)*W+V at height
  nlinarith only [size,t,tiny,axis,height,det,qcap,pcap,YV,Wbig,Y0]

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
      (workScale N+rootScale N*Y)/10≤15*log (axis N B d q h v)-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) := by
  filter_upwards [MainMarkedPairPhysicalCm.continuation bp,MainMarkedPairSpectralCm.lower_axis bp,time_large,
    Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Iio_mem_nhds (by norm_num : (500/409:ℝ)<1223/1000)),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000] with N outer radius large height root time
  intro d e q h k p fast τ y Y V deg regular top Ylo Vbox qp qcap pp pcap hp kp τp τ1 hLow hHigh period v den vb vbHi
  obtain ⟨hN,kN,periodY,_⟩ := outer d e q h k p fast τ deg regular top Ylo Vbox qp qcap pp pcap hp kp τp τ1
    hLow hHigh period v den vb vbHi
  have Wp : 0<workScale N := mul_pos (by linarith only [root]) (by linarith only [time])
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
  have Yq := MainMarkedPairSpectralCm.parent_ratio B e fast regular ((by decide : 1000≤10000).trans large)
  have qLog := (log_le_log q0 (Nat.cast_le.mpr qcap)).trans ((by simp [E,log_pow]) : log ((2^e:ℕ):ℝ)≤E e)
  have pLog := (log_le_log p0 (Nat.cast_le.mpr pcap)).trans ((by simp [E,log_pow]) : log ((2^e:ℕ):ℝ)≤E e)
  have hLog := log_le_log h0 (show (h:ℝ)≤(fieldHeight N:ℝ)*V by exact_mod_cast hHigh)
  rw [log_mul M0.ne' V0.ne'] at hLog
  have hMax : log (h:ℝ)≤(1223/1000:ℝ)*workScale N+log V := by
    linarith only [hLog,((div_lt_iff₀ Wp).mp height).le]
  have periodFree := period.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr qp))
  have periodLog := log_le_log (div_pos k0 τp) periodFree
  rw [log_mul (by norm_num) (pow_ne_zero _ V0.ne'),log_pow] at periodLog
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log8 : log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]; norm_num; linarith only [log2]
  have periodMax : log ((k:ℝ)/τ)≤2*log (V:ℝ)+3 := by norm_num at periodLog; linarith only [periodLog,log8]
  have first := radius d q h V deg qp hp hLow v den vb vbHi
  have charge := margin root time Ylo Vbox first hMax periodMax (qLog.trans Yq) (pLog.trans Yq)
  rw [Nat.cast_mul,mul_div_assoc,log_mul h0.ne' (div_pos k0 τp).ne']
  exact ⟨hN,kN,periodY,charge⟩

end MainMarkedNearPhysicalCm

#print axioms MainMarkedNearPhysicalCm.continuation
