/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGeometryCm

@[expose] public section

/-! Uniform saddle and spectral margins on the retimed wide windows. -/
noncomputable section
namespace RetimedWideScalarScalesCm

open Real RetimedWideGeometryCm

set_option maxHeartbeats 3300000
set_option maxRecDepth 19500

theorem margin {B ε W Y : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (width : B ≤ W) (cut : B ≤ Y) (ratio : Y ≤ 2*W)
    (paid : (1/degreeRate B+degreeRate B*W)/(3*Y)+rationalLoss B ≤ B-ε) :
    (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Y ∧
    (1/degreeRate B+degreeRate B*W)/Y ≤ 72/25 ∧
    (1+Y)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B := by
  have Bp : 0 < B := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have Yp := Bp.trans_le cut
  have Wp := Bp.trans_le width
  have d : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith only [lo]
  have dp : 0 < degreeRate B := (by norm_num : (0:ℝ)<57/40).trans_le d
  have inverse : 1/degreeRate B ≤ 1 := by
    apply (div_le_iff₀ dp).mpr
    simpa only [one_mul] using (by norm_num : (1:ℝ)≤57/40).trans d
  have r0 : 0 ≤ rationalLoss B := by unfold rationalLoss rationalCap; positivity
  have h := mul_le_mul_of_nonneg_right d Wp.le
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ Yp).mpr
    linarith only [ratio,h, Wp, one_div_nonneg.mpr dp.le]
  · rw [show (1/degreeRate B+degreeRate B*W)/Y =
      3*((1/degreeRate B+degreeRate B*W)/(3*Y)) by ring]
    linarith only [paid, r0, hi, eps0]
  · rw [show 33/degreeRate B = 33*(1/degreeRate B) by ring]
    linarith only [inverse, h, ratio, width, lo]

theorem inner {B ε P : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) (parent : B ≤ P) :
    let W := innerWidth B ε P
    let Y := child B ε P
    (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Y ∧
    (1/degreeRate B+degreeRate B*W)/Y ≤ 72/25 ∧
    (1+Y)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B := by
  intro W Y
  have steps := (contraction lo hi eps0 epsHi parent).2
  have yp : Y ≤ P := by linarith only [steps,parent]
  have width : B ≤ W := by dsimp only [W, innerWidth]; linarith only [parent,eps0]
  have ratio : Y ≤ 2*W := by
    dsimp only [W, innerWidth]
    linarith only [yp,eps0,lo]
  exact margin lo hi eps0 width (le_max_left _ _) ratio (inner_paid lo hi eps0 epsHi)

theorem source {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    let W := sourceWidth B ε
    let Y := sourceChild B ε
    (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Y ∧
    (1/degreeRate B+degreeRate B*W)/Y ≤ 72/25 ∧
    (1+Y)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B := by
  intro W Y
  obtain ⟨dp, den, _, rate, _, yp, ycap⟩ := bounds lo hi eps0 epsHi
  have hp : 0 < denominator B ε-degreeRate B/2 := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*denominator B ε)).mp rate
    linarith only [h,den]
  have d : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith only [lo]
  have positive : 0 ≤ rationalLoss B := by unfold rationalLoss rationalCap; positivity
  have denCap : denominator B ε-degreeRate B/2 ≤ 3 := by
    unfold denominator
    linarith only [eps0,hi,positive,dp]
  have large : 512 ≤ (sourceCap+B+ε)/2 := by unfold sourceCap; linarith only [lo,eps0]
  have yLarge : B ≤ Y := by
    unfold Y sourceChild
    apply (le_div_iff₀ hp).mpr
    have volume := mul_le_mul d large (by norm_num : (0:ℝ)≤512) dp.le
    have cap := mul_le_mul hi denCap hp.le (by norm_num : (0:ℝ)≤24/25)
    rw [mul_div_assoc]
    linarith only [volume,cap,one_div_nonneg.mpr dp.le]
  have wLarge : B ≤ W := by dsimp only [W, sourceWidth, sourceCap]; linarith only [hi,yp,eps0]
  have ratio : Y ≤ 2*W := by dsimp only [W, sourceWidth, sourceCap]; linarith only [lo,eps0]
  exact margin lo hi eps0 wLarge yLarge ratio (source_paid lo hi eps0 epsHi).le

end RetimedWideScalarScalesCm

#print axioms RetimedWideScalarScalesCm.inner
#print axioms RetimedWideScalarScalesCm.source
