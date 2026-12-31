/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoutedWidth
public import Wave3GMainNoiseLimit
public import Wave3GMainRetimedProgression
public import Wave3GMainRetimedMarkRoot
import all Wave3GMainRetimedMarkRoot
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedRadius

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree)
open FifthWindowCase (topBits)
open FifthSourceIdealPair (scalarWidth dividedWidth multiplier)
open MainRoutedOwnScalar (unmarked)
open scoped Topology
open private degreeFits from Wave3GTerminalLaw
open private wide from Wave3GMainRetimedMarkRoot

/-- Actual centered Main radius at one marked or unmarked point.
The root modulus is absorbed by the already retained noise. -/
theorem actual_log {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop,
    ∀ {n q h V : ℕ},n+2=degree N → 0<q → q≤2^topBits N → 0<h →
    ∀ (v : ℕ×ℕ),0<v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
    let X := PhysicalOuterSpan.axis (n+2) (8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)) h v.2 ((v.1:ℝ)/v.2)
    log (h:ℝ)≤2*workScale N →
    0<X ∧ ((degree N:ℝ)-1)*(log (V:ℝ)-log 2)≤log X ∧
    log X≤((degree N:ℝ)-1)*log (V:ℝ)+4*workScale N := by
  have dp : 0<Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ<2 := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have sig := (Wave3GMainNoiseLimit.noise_scale bp).eventually (gt_mem_nhds
    (show Wave3GMainTerminalRoom.mainNoiseRate<1 by norm_num [Wave3GMainTerminalRoom.mainNoiseRate]))
  filter_upwards [degreeFits dp du,sig,
    AuxiliaryPrintedScales.logBitCost.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,workTop.eventually_ge_atTop 10000]
    with N fits sm sbit Jbig Wbig
  intro n q h V deg qp qt hp v vb ab vbLo vbHi X hcap
  let t := (v.1:ℝ)/v.2
  let W := workScale N
  let j : ℝ := N.size
  let row := ‖EvaluationPlane.row (n+2) t‖
  have j0 : 0<j := Nat.cast_pos.mpr (by omega)
  have sigma0 : 0<(sigma N B:ℝ) := Nat.cast_pos.mpr (sigma_pos B ((by decide : 64≤2000).trans Jbig))
  have W0 : 0<W := by linarith only [Wbig]
  have b0 : 0<(v.2:ℝ) := Nat.cast_pos.mpr vb
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (vb.trans_le vbHi)
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have t1 : t≤1 := (div_le_one b0).mpr (Nat.cast_le.mpr ab)
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have row1 : 1≤row := FifthHighEndpoint.rowLower (by omega) _
  have row0 : 0<row := zero_lt_one.trans_le row1
  let s := (sigma N B:ℝ)/(q:ℝ)
  have s0 : 0<s := div_pos sigma0 q0
  have s1 : 1 ≤ s := (Nat.one_le_cast.mpr (by omega : 1≤N.size)).trans (wide (B:=B) Jbig qp qt)
  have sU : s≤(sigma N B:ℝ) := div_le_self sigma0.le (Nat.one_le_cast.mpr qp)
  have Xeq : X=8*j^11*(s*(v.2:ℝ)^(n+1)*row*(h:ℝ)) := by
    unfold X PhysicalOuterSpan.axis
    rw [show n+2-1=n+1 by omega]
    dsimp only [j,row,t,s]
    ring
  have Xp : 0<X := by
    rw [Xeq]
    positivity
  have xlog : log X = log 8+11*log j+log s+(n+1:ℕ)*log (v.2:ℝ)+log row+log (h:ℝ) := by
    rw [Xeq,log_mul (by positivity : (8*j^11:ℝ)≠0)
      (by positivity : s*(v.2:ℝ)^(n+1)*row*(h:ℝ) ≠ 0),
      log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ j0.ne'),
      log_mul (by positivity : s*(v.2:ℝ)^(n+1)*row ≠ 0) h0.ne',
      log_mul (by positivity : s*(v.2:ℝ)^(n+1) ≠ 0) row0.ne',
      log_mul s0.ne' (pow_ne_zero _ b0.ne')]
    simp only [log_pow, Nat.cast_ofNat]
    ring
  have lower : log (V:ℝ)-log 2≤log (v.2:ℝ) := by
    have h := log_le_log (half_pos V0) vbLo
    rwa [log_div V0.ne' (by norm_num : (2:ℝ)≠0)] at h
  have upper := log_le_log b0 (Nat.cast_le.mpr vbHi)
  have index : ((n+1:ℕ):ℝ)=(degree N:ℝ)-1 := by
    rw [←deg]
    push_cast
    ring
  have scaleBound : log s≤W := by
    apply (log_le_log s0 sU).trans
    simpa only [one_mul] using ((div_lt_iff₀ W0).mp sm).le
  have jBound : log j≤W/100 := by
    have z := ((div_lt_iff₀ W0).mp sbit).le
    linarith only [z]
  have rowU := (log_le_log row0 (FifthHighEndpoint.rowUpper (by omega) t0 t1)).trans
    (log_le_log (Nat.cast_pos.mpr (by omega : 0<n+2)) (Nat.cast_le.mpr (deg.trans_le fits)))
  have rowBound : log row≤W/100 := rowU.trans jBound
  have floor0 : 0≤log 8+11*log j+log s+log row+log (h:ℝ) := by
    have h1 : (1:ℝ)≤h := Nat.one_le_cast.mpr hp
    have j1 : (1:ℝ)≤j := Nat.one_le_cast.mpr (by omega)
    have sLog := log_nonneg s1
    linarith only [log_nonneg (by norm_num : (1:ℝ)≤8),log_nonneg j1,sLog,log_nonneg row1,log_nonneg h1]
  refine ⟨Xp,?_ ,?_⟩
  · rw [←index]
    linarith only [xlog,floor0,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (n+1))]
  · rw [←index]
    have l8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    linarith only [xlog,scaleBound,jBound,rowBound,hcap,Wbig,l8,
      mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (n+1))]

end Wave3GMainRetimedRadius

#print axioms Wave3GMainRetimedRadius.actual_log
