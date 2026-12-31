/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairKernel

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPairDebts

open Filter Real IntegerInputScales
open BinaryCoefficientLaw
open Wave3GPrivateTenMainInputs (degree width top sigma)
open scoped Classical Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

theorem gaussian_debts : ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (g : Geometry) (n : ℕ),
    n+2=degree N → g.width ≤ (width N B (top N):ℝ) → g.σ=(sigma N B:ℝ) →
    let debt := FifthRadialDensity.stripDebt N+H N
    64*GaussianSlice.tail (N.size:ℝ) ≤ exp (-debt)/2 ∧
      (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1 ≤ exp (-debt)/16 := by
  have deg := (ActualFieldDegree.scale (by norm_num : (0:ℝ) < 409/500)).1.eventually
    (gt_mem_nhds (by norm_num : (409/500:ℝ) < 1))
  filter_upwards [geometry,deg,InputDegreeScale.logTop.eventually_ge_atTop 60000,
    eventually_gt_atTop (0:ℕ)] with N geo deg big np
  intro B g n dn wid sd debt
  let t := (N.size:ℝ)
  let V := (width N B (top N):ℝ)
  let s := t^10/sqrt 6
  have tp : 0 < t := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have dp := zero_lt_one.trans_le geo.1
  have lp := zero_lt_one.trans_le geo.2.1
  have cap := log_le_log (Nat.cast_pos.mpr np : (0:ℝ) < N) (show (N:ℝ) ≤ 2^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at cap
  have lg2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have ln : log (N:ℝ) ≤ t := by
    change log (N:ℝ) ≤ t*log 2 at cap
    exact cap.trans (le_of_sub_nonpos (by nlinarith only [mul_le_mul_of_nonneg_left lg2 tp.le]))
  have large : 60000 ≤ t := big.trans ln
  have t1 : 1 ≤ t := by linarith only [large]
  have id : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
  have setD := le_mul_of_one_le_right dp.le geo.2.1
  rw [id] at setD
  have scaleD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ) ≤ 1)
  have rateD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ) ≤ 1)
  rw [rpow_one] at scaleD rateD
  have Hcap := mul_le_mul_of_nonneg_right scaleD lp.le
  change H N ≤ _ at Hcap
  rw [id] at Hcap
  have sp := rpow_pos_of_pos dp (1/3:ℝ)
  change (degree N:ℝ)/(D N)^(1/3:ℝ) < 1 at deg
  have dc := (div_lt_one sp).mp deg
  have nl : (n:ℝ) ≤ degree N := by exact_mod_cast (show n ≤ degree N by omega)
  have nT := nl.trans (dc.le.trans (scaleD.trans (setD.trans ln)))
  have cost : debt ≤ 4200*t := by
    change 4096*H N+80*(D N)^(13/100:ℝ)+H N ≤ _
    linarith only [Hcap,rateD,setD,ln,tp]
  have dn : 0 ≤ debt := by
    have x := mul_nonneg sp.le lp.le
    have y := rpow_nonneg dp.le (13/100:ℝ)
    change 0 ≤ 4096*H N+80*(D N)^(13/100:ℝ)+H N
    change 0 ≤ H N at x
    linarith only [x,y]
  have sq6 := sqrt_pos.mpr (by norm_num : (0:ℝ) < 6)
  have sq6U : sqrt (6:ℝ) ≤ 3 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have t2 := mul_le_mul_of_nonneg_left large tp.le
  have tpow := pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 10)
  have sw : t ≤ s := (le_div_iff₀ sq6).mpr (by nlinarith only [t2,tpow,mul_le_mul_of_nonneg_left sq6U tp.le,tp])
  have pi1 := (by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le
  have size := pow_le_pow_left₀ tp.le sw 2
  have thetaR := le_mul_of_one_le_left (sq_nonneg s) pi1
  have pi2 := le_mul_of_one_le_left (sq_nonneg t) pi1
  have nreal : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have lm := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 1024) (add_pos_of_nonneg_of_pos nreal zero_lt_one))
  have log128 : Real.log (128:ℝ) ≤ 127 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)]
  have sqt : 60000*t ≤ t^2 := by nlinarith only [t2]
  have far : debt+Real.log (128:ℝ) ≤ Real.pi*t^2/2 := by
    calc
      _ ≤ 4200*t+127 := add_le_add cost log128
      _ ≤ 60000*t/2 := by linarith only [large]
      _ ≤ t^2/2 := div_le_div_of_nonneg_right sqt (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right pi2 (by norm_num)
  have paid : debt+log (1024*((n:ℝ)+1)) ≤ Real.pi*s^2 := by
    nlinarith only [cost,lm,nT,size,thetaR,t2,large]
  have Vp : 0 < V := by simp only [V,width,Nat.cast_pow,Nat.cast_ofNat];positivity
  have sigma : s ≤ g.σ/(sqrt 6*g.width^2) := by
    have smaller := pow_le_pow_left₀ g.wp.le wid 2
    have exactScale : (V^2*t^10)/(sqrt 6*V^2)=s := by
      dsimp only [s]
      field_simp [Vp.ne',sq6.ne']
    rw [←exactScale,sd,sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg tp.le _))
      (mul_pos sq6 (sq_pos_of_pos g.wp)) (mul_le_mul_of_nonneg_left smaller sq6.le)
  have paid' := paid.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tp.trans_le sw).le sigma 2) Real.pi_pos.le)
  have lifted := GaussianErrorPrices.tilted n _ debt ((tp.trans_le sw).trans_le sigma) dn paid'
  have tail : GaussianSlice.tail t ≤ exp (-debt)/128 := by
    rw [←exp_log (by norm_num : (0:ℝ) < 128),←exp_sub]
    exact exp_le_exp.mpr (by linarith only [far])
  constructor
  · linarith only [tail]
  · unfold BinaryCoefficientLaw.err
    exact lifted


end Wave3GMainRetimedPairDebts

#print axioms Wave3GMainRetimedPairDebts.gaussian_debts
