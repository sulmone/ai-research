/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalProgression
public import Wave3GRetimedQuotaDensity

@[expose] public section

noncomputable section
namespace Wave3GMainRoutedSpectrum

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open OriginalMainOrdinaryWindows (smallWidth)
open scoped Topology

/-- The early-window radius leaves room for the progression and
keeps its smoothness index in the fixed saddle range. -/
theorem price_cropped {N : ℕ} (aBig : (100000000:ℝ)≤rootScale N)
    (Wbig : (10000:ℝ)≤workScale N) (H0 : 0≤H N)
    {d X Y logV h : ℝ} (h0 : 0<h)
    (dL : (4/5:ℝ)*rootScale N≤d) (dU : d≤(9/10:ℝ)*rootScale N)
    (V0 : workScale N/300≤logV)
    (YL : (7/10:ℝ)*logV≤Y) (YU : Y≤logV)
    (lower : (d-1)*(logV-log 2)-300*workScale N≤log X)
    (upper : log X≤(d-1)*logV+4*workScale N)
    (hcap : log h≤2*workScale N) :
    let u := log X/Y
    let f := smallWidth N.size ⌈u⌉₊
    rootScale N/2≤u ∧ u≤(3/2:ℝ)*rootScale N ∧ u≤(3/2:ℝ)*d ∧
    (log (1/f)≤H N/2 → 0<f →
      (workScale N+rootScale N*Y)/20≤15*log X-33*log (h/f)) := by
  intro u f
  let W := workScale N
  let a := rootScale N
  have W0 : 0<W := by linarith only [Wbig]
  have a0 : 0<a := by linarith only [aBig]
  have vBig : 100/3≤logV := by linarith only [V0,Wbig]
  have v0 : 0<logV := by linarith only [vBig]
  have Y0 : 0<Y := by linarith only [YL,v0]
  have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have q : (24/25:ℝ)*logV≤logV-log 2 := by linarith only [l2,vBig]
  have d0 : 0≤d-1 := by linarith only [dL,aBig]
  have low : (7/10:ℝ)*a*logV≤log X := by
    have q1 := mul_le_mul_of_nonneg_left q d0
    have e := mul_le_mul_of_nonneg_right dL v0.le
    have n := mul_le_mul_of_nonneg_right aBig v0.le
    have drift : (100000000:ℝ)*(W/300)≤a*logV :=
      mul_le_mul aBig V0 (div_nonneg W0.le (by norm_num)) a0.le
    change (4/5:ℝ)*a*logV≤d*logV at e
    change (100000000:ℝ)*logV≤a*logV at n
    change (7/10:ℝ)*a*logV≤_
    nlinarith only [lower,q1,e,n,drift,v0,W0]
  have uL : a/2≤u := by
    apply (le_div_iff₀ Y0).mpr
    have t := mul_le_mul_of_nonneg_left YU (by positivity : 0≤a/2)
    linarith only [t,low,mul_pos a0 v0]
  have cost : 4*W≤(1/50:ℝ)*d*logV := by
    have room : 200≤(1/300:ℝ)*d := by linarith only [dL,aBig]
    have t := mul_le_mul_of_nonneg_right room W0.le
    have s := mul_le_mul_of_nonneg_left V0 (show 0≤d by linarith only [d0])
    nlinarith only [s,t]
  have uD : u≤(3/2:ℝ)*d := by
    apply (div_le_iff₀ Y0).mpr
    have bound := mul_le_mul_of_nonneg_left YL (show 0≤(3/2:ℝ)*d by linarith only [d0])
    nlinarith only [upper,cost,bound,v0,mul_nonneg (show 0≤d by linarith only [d0]) v0.le]
  refine ⟨uL,uD.trans ?_,uD,fun fcost fp => ?_⟩
  · linarith only [dU,a0]
  rw [log_div h0.ne' fp.ne']
  rw [log_div one_ne_zero fp.ne',log_one,zero_sub] at fcost
  have Ha : H N≤W := le_mul_of_one_le_left H0 (by linarith only [aBig] : 1≤a)
  have y := mul_le_mul_of_nonneg_left YU a0.le
  have ax : 100000000*(W/300)≤a*logV :=
    mul_le_mul aBig V0 (div_nonneg W0.le (by norm_num)) a0.le
  nlinarith only [low,hcap,fcost,Ha,y,ax,W0]

end Wave3GMainRoutedSpectrum

#print axioms Wave3GMainRoutedSpectrum.price_cropped
