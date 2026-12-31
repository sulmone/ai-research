/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainScalarBad and MainRoutedOwnPoint.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Wave3GMainRetimedTypical
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedScalarBad

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open GaussianFibres ScalarConditioned BinaryCoefficientLaw FifthOwnRationalPopulation
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree width top)
open FifthSourceIdealPair (scalarWidth)
open scoped Classical Topology

open private degreeFits from Wave3GTerminalLaw

set_option maxRecDepth 16500
set_option maxHeartbeats 5200000

/-- A retimed axis with the physical scalar margin pays both Gaussian
tails and the full excluded content score. -/
theorem margins :
    ∀ᶠ N : ℕ in atTop,∀ (h : ℕ) (X : ℝ),0<h → 0<X →
    workScale N/150≤log X-log (h:ℝ) →
    let T := X/(8*(N.size:ℝ)^11)
    let Λ := (L N)^16
    0<T ∧ 2≤T/(h:ℝ) ∧ exp (4*Λ)*(h:ℝ)≤T ∧
      OriginalMainProxyRadial.threshold N X/T≤exp (-(Λ/2)) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 1000,
    IntegerInputScales.schedule 2,scaleTop.eventually_ge_atTop 2000,eventually_gt_atTop (0:ℕ)]
    with N size large sch ax np
  intro h X hp Xp margin T Λ
  let W := workScale N
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Tp : 0<T := div_pos Xp (by positivity)
  have HL : Λ≤H N := sch.2.2.2.2.2.2.1
  have L1 : 1≤L N := by linarith only [large]
  have L2 : (L N)^2≤Λ := pow_le_pow_right₀ L1 (by decide)
  have huge : 1000*L N≤Λ := (mul_le_mul_of_nonneg_right large (zero_le_one.trans L1)).trans
    (by simpa only [pow_two] using L2)
  have Λ0 : 0≤Λ := (mul_nonneg (by norm_num) (zero_le_one.trans L1)).trans huge
  have H0 := Λ0.trans HL
  have Wx : 2000*Λ≤W := by
    have p := mul_le_mul_of_nonneg_right ax H0
    change 2000*H N≤W at p
    exact (mul_le_mul_of_nonneg_left HL (by norm_num)).trans p
  have spread : W/150≤log X-log (h:ℝ) := margin
  have jlog := (log_le_iff_le_exp j0).mpr size
  have log8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have hr : (h:ℝ)/T≤exp (-(4*Λ)) := (log_le_iff_le_exp (div_pos hR Tp)).mp (by
    dsimp only [T]
    rw [log_div hR.ne' Tp.ne',log_div Xp.ne' (by positivity : 8*(N.size:ℝ)^11≠0),
      log_mul (by norm_num : (8:ℝ)≠0) (pow_pos j0 11).ne',log_pow]
    push_cast
    linarith only [spread,jlog,log8,Wx,huge,large])
  have half : exp (-(4*Λ))≤(1/2:ℝ) := by
    rw [←exp_log (by norm_num : (0:ℝ)<1/2),exp_le_exp,
      log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one]
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [huge,large,log2]
  have two : 2≤T/(h:ℝ) := (le_div_iff₀ hR).mpr (by
    have r := (div_le_iff₀ Tp).mp (hr.trans half)
    linarith only [r])
  have cap : exp (4*Λ)*(h:ℝ)≤T := by
    have z := (div_le_iff₀ Tp).mp hr
    rw [exp_neg,inv_mul_eq_div] at z
    have v := (le_div_iff₀ (exp_pos (4*Λ))).mp z
    simpa only [mul_comm] using v
  have zr : OriginalMainProxyRadial.threshold N X/T≤exp (-(Λ/2)) := by
    have eq : OriginalMainProxyRadial.threshold N X/T=32*(N.size:ℝ)^11*exp (-Λ) := by
      apply (div_eq_iff Tp.ne').mpr
      dsimp only [T,Λ,OriginalMainProxyRadial.threshold]
      field_simp [j0.ne'] ; ring
    rw [eq,←exp_log (by norm_num : (0:ℝ)<32),←exp_log (pow_pos j0 11),←exp_add,←exp_add,log_pow,exp_le_exp]
    push_cast
    have l32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    linarith only [jlog,huge,large,l32]
  exact ⟨Tp,two,cap,zr⟩

/-- The full original Gaussian signed exception at the literal
retimed scalar root. Marked and unmarked transfers use this same law. -/
theorem ideal :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (n : ℕ) (v : ℕ×ℕ) (R : Root),
    n+2=degree N → 0<v.2 → v.1≤v.2 → v.1.Coprime v.2 → v.2≤width N B (top N) →
    let s := scalarWidth n v (sigma N B:ℝ)
    let T := PhysicalScalarException.width R s
    let h := R.h.natAbs
    let X := 8*(N.size:ℝ)^11*T
    0<X → workScale N/150≤log X-log (h:ℝ) → |(R.F:ℝ)/R.q|≤X/2 →
    |FibreWeights.conditioned (CoefficientLaw.raw (sigma N B:ℝ))
      (ScalarCoefficientPlane.target n v.1 v.2) R.allowed
      (fun j => OriginalMainScalarBad.test N h X (R.divide j).natAbs)|≤
      52*exp (-OriginalMainScalarBad.rate N) := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [margins,OnePointAtInput.badMass,degreeFits dp du,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,IntegerInputScales.powers 12,
    geometry,IntegerInputScales.schedule 2,eventually_gt_atTop (0:ℕ)]
    with N setup model fit big powers geo sched np
  intro B n v R deg vb ab prim vTop S T h X Xp sp cent
  let σ := sigma N B
  let W := width N B (top N)
  let R₀ := 4*(N.size:ℝ)^11
  let z := OriginalMainProxyRadial.threshold N X
  have hp : 0<h := Int.natAbs_pos.mpr R.hn
  have jpos : 0<N.size := (by decide : 0<2000).trans_le big
  have Jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr jpos
  have oneJ : (1:ℝ)≤N.size := Nat.one_le_cast.mpr jpos
  have Tc : X/(8*(N.size:ℝ)^11)=T := by
    unfold X
    field_simp [Jp.ne']
  have sk := setup h X hp Xp sp
  dsimp only at sk
  rw [Tc] at sk
  obtain ⟨Tp,Th,grid,trim⟩ := sk
  have z0 : 0≤z := mul_nonneg (mul_nonneg (by norm_num) Xp.le) (exp_pos _).le
  have cover : |(R.F:ℝ)/R.q|+R₀*T≤X := by
    dsimp only [R₀] at *
    change |(R.F:ℝ)/R.q|≤(8*(N.size:ℝ)^11*T)/2 at cent
    dsimp only [X]
    linarith only [cent]
  have jL : (L N)^12≤N.size := by
    have la := zero_lt_one.trans_le geo.2.1
    have p := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at p
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ln : log (N:ℝ)≤(N.size:ℝ) := p.trans (by nlinarith only [lg,Jp.le])
    have da : rootScale N≤D N := by
      change (D N)^(1/3:ℝ)≤D N
      nth_rw 2 [←rpow_one (D N)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have dJ : D N≤N.size := (div_le_iff₀ la).mpr (by
      have h := le_mul_of_one_le_right Jp.le geo.2.1
      exact ln.trans h)
    exact powers.trans (da.trans dJ)
  have rad : OriginalMainScalarBad.rate N≤Real.pi*R₀^2/2 := by
    have l := jL.trans (le_self_pow₀ oneJ (by decide : (22:ℕ)≠0))
    have p : 1≤Real.pi := by linarith only [Real.pi_gt_three]
    have q := mul_le_mul_of_nonneg_right p (pow_nonneg Jp.le 22)
    have id : R₀^2=16*(N.size:ℝ)^22 := by dsimp only [R₀];rw [mul_pow,←pow_mul];norm_num
    rw [id]
    have L0 : 0≤(L N)^12 := pow_nonneg (by linarith only [sched.2.1]) _
    dsimp only [OriginalMainScalarBad.rate]
    linarith only [l,q,L0]
  have nSmall : n+2≤N.size := deg.trans_le fit
  have jr : (2000:ℝ)≤N.size := Nat.cast_le.mpr big
  have sp₀ : (1:ℝ)≤σ := Nat.one_le_cast.mpr (sigma_pos B ((by decide : 64≤2000).trans big))
  have vb' : (v.2:ℝ)≤(σ:ℝ)/(2*(N.size:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<2*(N.size:ℝ))).mpr
    have l : (v.2:ℝ)≤W := Nat.cast_le.mpr vTop
    have W1 : (1:ℝ)≤W := Nat.one_le_cast.mpr (vb.trans_le vTop)
    have J2 : (2:ℝ)≤N.size := by linarith only [jr]
    have m : (v.2:ℝ)*(2*(N.size:ℝ))≤(W:ℝ)*(N.size:ℝ)^2 := by
      exact mul_le_mul l (by nlinarith only [sq_nonneg ((N.size:ℝ)-1),J2])
        (mul_nonneg (by norm_num) Jp.le) (Nat.cast_nonneg _)
    have b : (W:ℝ)≤(W:ℝ)^2 := by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right W1 (Nat.cast_nonneg W)
    have c : (N.size:ℝ)^2≤(N.size:ℝ)^10 := pow_le_pow_right₀ oneJ (by decide)
    apply m.trans
    dsimp only [σ,W,sigma]
    push_cast
    exact mul_le_mul b c (sq_nonneg _) (sq_nonneg _)
  obtain ⟨smooth,gauss⟩ := OriginalMainScalarBad.smoothing jr nSmall (Nat.cast_nonneg v.1)
    (Nat.cast_le.mpr ab) (Nat.cast_pos.mpr vb) vb'
  obtain ⟨u,w,bez⟩ := prim.isCoprime
  have raw := model R n (v.1:ℤ) (v.2:ℤ) u w σ R₀ z X (Int.natCast_pos.mpr vb) bez sp₀
    (by positivity) z0
  simp only [Int.cast_natCast] at raw
  have bound := raw smooth gauss Th grid trim rad cover
  simpa only [OriginalMainScalarBad.observation,OriginalMainScalarBad.rate,OriginalScalarScoreTypical.smallScore,h,σ,z] using bound

end Wave3GMainRetimedScalarBad

#print axioms Wave3GMainRetimedScalarBad.margins
#print axioms Wave3GMainRetimedScalarBad.ideal
