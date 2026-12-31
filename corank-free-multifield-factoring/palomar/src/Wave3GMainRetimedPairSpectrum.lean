/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairKernel

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPairSpectrum

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology

set_option maxHeartbeats 4100000
set_option maxRecDepth 15500

/-- The actual native pair period, including the angular denominator,
fits the retimed routed spectral reserve on both axes. This uses the
integer period bound for the selected pair, rather than a separately
sampled label or a one-point period. -/
theorem bounds :
    ∀ᶠ N : ℕ in atTop,∀ (M V q h k p : ℕ) (τ X Y : ℝ),
      let d := (Wave3GPrivateTenMainInputs.degree N:ℝ)
      0 < M → 0 < V → 0 < q → 0 < h → 0 < k → 0 < p → 0 < τ → τ ≤ 1 →
      (h:ℝ) ≤ (M:ℝ)*V → (k:ℝ)/τ ≤ 8*(V:ℝ)^2/q →
      log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
      workScale N/300 ≤ log (V:ℝ) → log (V:ℝ) ≤ (9/20:ℝ)*workScale N →
      (7/10:ℝ)*log (V:ℝ) ≤ Y → Y ≤ log (V:ℝ) →
      log (p:ℝ) ≤ workScale N →
      (d-1)*(log (V:ℝ)-log 2) ≤ log X →
      h ≤ N ∧ k ≤ N ∧ log ((k:ℝ)/τ) ≤ 10*Y ∧
      (workScale N+rootScale N*Y)/10 ≤ 15*log X-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have dgt : (4/5:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [geometry,(ActualFieldDegree.scale dp).1.eventually (lt_mem_nhds dgt),
    scaleTop.eventually_ge_atTop 100000,workTop.eventually_ge_atTop 10000,
    eventually_gt_atTop (0:ℕ)] with N geo deg rp wp Np
  intro M V q h k p τ X Y d Mp Vp qp hp kp pp τp τ1 hV period Mlog Vlo Vhi YL YU pLog Xlog
  have W0 : 0 < workScale N := by linarith only [wp]
  have r0 : 0 < rootScale N := by linarith only [rp]
  have dp : (4/5:ℝ)*rootScale N ≤ d := ((lt_div_iff₀ r0).mp deg).le
  have dm : (3/4:ℝ)*rootScale N ≤ d-1 := by linarith only [dp,rp]
  have l8 : log 8 ≤ 7 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have l2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have vr : (0:ℝ) < V := Nat.cast_pos.mpr Vp
  have mr : (0:ℝ) < M := Nat.cast_pos.mpr Mp
  have kr : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have hr : (0:ℝ) < h := Nat.cast_pos.mpr hp
  have qr : (0:ℝ) < q := Nat.cast_pos.mpr qp
  have q1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr qp
  have pPeriod : (k:ℝ)/τ ≤ 8*(V:ℝ)^2 :=
    period.trans (div_le_self (by positivity) q1)
  have PPeriod : log ((k:ℝ)/τ) ≤ log 8+2*log (V:ℝ) := by
    have u := log_le_log (div_pos kr τp) pPeriod
    rwa [log_mul (by norm_num) (pow_pos vr 2).ne',log_pow,Nat.cast_ofNat] at u
  have klog : log (k:ℝ) ≤ log 8+2*log (V:ℝ) :=
    (log_le_log kr ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right kr.le τ1))).trans PPeriod
  have hlog : log (h:ℝ) ≤ log (M:ℝ)+log (V:ℝ) := by
    have h := log_le_log hr hV
    rwa [log_mul mr.ne' vr.ne'] at h
  have nlog := rootIdentity geo.1 geo.2.1
  have rr := mul_le_mul_of_nonneg_right rp W0.le
  have hN : h ≤ N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff hr (Nat.cast_pos.mpr Np)).mp
    rw [←nlog]
    linarith only [hlog,Mlog,Vhi,rr,W0]
  have kN : k ≤ N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff kr (Nat.cast_pos.mpr Np)).mp
    rw [←nlog]
    linarith only [klog,Vhi,rr,W0,wp,l8]
  have kY : log ((k:ℝ)/τ) ≤ 10*Y := by linarith only [PPeriod,l8,YL,Vlo,wp]
  have mlog : log (((h*k:ℕ):ℝ)/τ) ≤ 3*workScale N := by
    rw [Nat.cast_mul,mul_div_assoc,log_mul hr.ne' (div_pos kr τp).ne']
    linarith only [hlog,PPeriod,Mlog,Vhi,l8,wp]
  have Vhalf : log (V:ℝ)/2 ≤ log (V:ℝ)-log 2 := by linarith only [Vlo,wp,l2]
  have V0 : 0 ≤ log (V:ℝ) := by linarith only [Vlo,W0]
  have radial : (3/8:ℝ)*rootScale N*log (V:ℝ) ≤ log X := by
    have a := mul_le_mul dm Vhalf (by linarith only [V0]) (by linarith only [dm,r0])
    exact (show (3/8:ℝ)*rootScale N*log (V:ℝ) ≤ _ by
      rw [show (3/8:ℝ)*rootScale N*log (V:ℝ)=((3/4:ℝ)*rootScale N)*(log (V:ℝ)/2) by ring]
      exact a).trans Xlog
  have pool := mul_le_mul rp Vlo (by positivity : 0 ≤ workScale N/300) r0.le
  have y := mul_le_mul_of_nonneg_left YU r0.le
  refine ⟨hN,kN,kY,?_⟩
  nlinarith only [radial,pool,y,mlog,pLog,W0,show (0:ℝ) ≤ rootScale N*log (V:ℝ) by positivity]

end Wave3GMainRetimedPairSpectrum

#print axioms Wave3GMainRetimedPairSpectrum.bounds
