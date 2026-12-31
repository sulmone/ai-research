/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorAxes

@[expose] public section

noncomputable section
namespace Wave3GMainFloorPairRoom

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology

set_option maxRecDepth 15000
set_option maxHeartbeats 4800000

/-- The actual marked determinant and angle preserve the stronger
/10 reserve at the widened last Main box. -/
theorem room (V : ℕ→ℕ) {w : ℝ} (whi : w<1)
    (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ (h k q : ℕ) (τ X Y : ℝ),
    0<h → 0<k → 0<q → 0<V N → 0<τ → τ≤1 →
    (k:ℝ)/τ ≤ 8*(V N:ℝ)^2/q →
    (47/50:ℝ)*H N≤Y → Y≤H N →
    (27041/10000:ℝ)*workScale N≤log X →
    log (h:ℝ)≤(12226/10000:ℝ)*workScale N →
    h≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y ∧
    (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ) := by
  filter_upwards [vscale.eventually (gt_mem_nhds whi),
    timeTop.eventually_ge_atTop 100,scaleTop.eventually_ge_atTop 100000,geometry,
    eventually_gt_atTop (0:ℕ)] with N vcap Hbig rBig geo np
  intro h k q τ X Y hp kp qp vp τp τ1 period yl yu Xlo hlog
  have hp0 : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have kp0 : (0:ℝ)<k := Nat.cast_pos.mpr kp
  have vp0 : (0:ℝ)<V N := Nat.cast_pos.mpr vp
  have Hp : 0<H N := by linarith only [Hbig]
  have wBig := mul_le_mul_of_nonneg_right rBig Hp.le
  change 100000*H N≤workScale N at wBig
  have w0 : 0≤workScale N := (mul_nonneg (by norm_num) Hp.le).trans wBig
  have root := rootIdentity geo.1 geo.2.1
  have ample := mul_le_mul_of_nonneg_right rBig w0
  have vhi := ((div_lt_one Hp).mp vcap).le
  have q1 : (1:ℝ)≤q := Nat.one_le_cast.mpr qp
  have bound : (k:ℝ)/τ≤8*(V N:ℝ)^2 := period.trans (div_le_self (by positivity) q1)
  have b := log_le_log (div_pos kp0 τp) bound
  rw [log_mul (by norm_num) (pow_pos vp0 _).ne',log_pow,Nat.cast_ofNat] at b
  have ξ : log ((k:ℝ)/τ)≤3*H N := by
    linarith only [b,vhi,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have kt : log (k:ℝ)≤3*H N := (log_le_log kp0 ((le_div_iff₀ τp).mpr
    (mul_le_of_le_one_right kp0.le τ1))).trans ξ
  have hN : h≤N := Nat.cast_le.mp ((log_le_log_iff hp0 (Nat.cast_pos.mpr np)).mp
    (by linarith only [hlog,ample,root,w0]))
  have kN : k≤N := Nat.cast_le.mp ((log_le_log_iff kp0 (Nat.cast_pos.mpr np)).mp
    (by linarith only [kt,ample,root,wBig,Hp]))
  have pay : log (((h*k:ℕ):ℝ)/τ)≤log (h:ℝ)+3*H N := by
    rw [Nat.cast_mul,mul_div_assoc,log_mul hp0.ne' (div_pos kp0 τp).ne']
    linarith only [ξ]
  have y := mul_le_mul_of_nonneg_left yu (by linarith only [rBig] : 0≤rootScale N)
  change rootScale N*Y≤workScale N at y
  exact ⟨hN,kN,by linarith only [ξ,yl,Hp],by linarith only [pay,y,wBig,Xlo,hlog,Hp]⟩

end Wave3GMainFloorPairRoom

#print axioms Wave3GMainFloorPairRoom.room
