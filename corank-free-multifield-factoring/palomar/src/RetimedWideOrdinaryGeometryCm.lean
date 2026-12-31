/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGeometryCm

@[expose] public section

/-! The exact wide source and internal cutoffs satisfy the numerical
hypotheses of the checked finite ordinary-point bound. -/
noncomputable section
namespace RetimedWideOrdinaryGeometryCm

open Real RetimedWideGeometryCm

set_option maxRecDepth 19000
set_option maxHeartbeats 4300000

def numerator (B W : ℝ) := 1/degreeRate B + degreeRate B*W

structure Window (B W Y : ℝ) : Prop where
  wide : B ≤ W
  cutoff : B ≤ Y
  lower : (7/10:ℝ) ≤ numerator B W/Y
  upper : numerator B W/Y ≤ 72/25
  spectral : (1+Y)/10+1 ≤ 15*numerator B W - 33/degreeRate B

private theorem numerator_floor {B W : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (wide : B ≤ W) : 2 ≤ numerator B W := by
  have dLo : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith
  have dHi : degreeRate B ≤ (36/25:ℝ) := by unfold degreeRate; linarith
  have dp := (by norm_num : 0<(57/40:ℝ)).trans_le dLo
  have inv : (25/36:ℝ) ≤ 1/degreeRate B := by
    have h := one_div_le_one_div_of_le dp dHi
    norm_num at h ⊢
    exact h
  have mul := mul_le_mul dLo (lo.trans wide) (by norm_num : (0:ℝ)≤95/100) dp.le
  unfold numerator
  linarith only [inv, mul]

private theorem assemble {B W Y : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (wide : B ≤ W) (cutoff : B ≤ Y) (left : Y ≤ numerator B W)
    (right : numerator B W/Y ≤ 72/25) : Window B W Y := by
  have yp := (by norm_num : 0<(95/100:ℝ)).trans_le (lo.trans cutoff)
  have ratio : (1:ℝ) ≤ numerator B W/Y := by
    exact (le_div_iff₀ yp).mpr (by simpa only [one_mul] using left)
  have dLo : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith
  have inv : 33/degreeRate B ≤ 24 := by
    apply (div_le_iff₀ ((by norm_num : 0<(57/40:ℝ)).trans_le dLo)).mpr
    linarith only [dLo]
  exact ⟨wide, cutoff, (by norm_num : (7/10:ℝ)≤1).trans ratio, right,
    by linarith only [left, inv, numerator_floor lo hi wide]⟩

theorem inner {B ε P : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) (parent : B ≤ P) :
    Window B (innerWidth B ε P) (child B ε P) := by
  let W := innerWidth B ε P
  let Y := child B ε P
  let d := degreeRate B
  let a := numerator B W
  have wide : B ≤ W := by dsimp [W, innerWidth]; linarith only [parent,eps0]
  have cut : B ≤ Y := le_max_left _ _
  have yp := (by norm_num : 0<(95/100:ℝ)).trans_le (lo.trans cut)
  have dp := (bounds lo hi eps0 epsHi).1
  have denHi : denominator B ε ≤ (72/25:ℝ) := by
    have loss : 0 ≤ rationalLoss B := by unfold rationalLoss rationalCap; positivity
    unfold denominator
    linarith only [hi, loss, eps0]
  have dLo : (57/40:ℝ) ≤ d := by dsimp [d,degreeRate]; linarith only [lo]
  have inv : 1 / d ≤ (40/57:ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : 0<(57/40:ℝ)) dLo
    norm_num at h ⊢
    exact h
  have loss : rationalLoss B ≤ (1/4:ℝ) := by
    unfold rationalLoss rationalCap
    apply (div_le_iff₀ (by positivity : 0<3*degreeRate B*(1029/1000:ℝ))).mpr
    linarith only [dLo]
  have denLo : (1:ℝ) ≤ denominator B ε := by
    unfold denominator
    linarith only [lo, loss, epsHi]
  have denPos := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) denLo
  have large : 2 ≤ a := numerator_floor lo hi wide
  have left : Y ≤ a := by
    apply max_le (by linarith only [hi, large])
    apply (div_le_iff₀ denPos).mpr
    exact le_mul_of_one_le_right (by linarith only [large] : 0≤a) denLo
  have right : a/Y ≤ 72/25 := by
    have form : a/denominator B ε ≤ Y := le_max_right _ _
    have z := (div_le_iff₀ denPos).mp form
    apply (div_le_iff₀ yp).mpr
    exact z.trans ((mul_le_mul_of_nonneg_left denHi yp.le).trans_eq (mul_comm _ _))
  exact assemble lo hi wide cut left right

theorem source {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    Window B (sourceWidth B ε) (sourceChild B ε) := by
  let W := sourceWidth B ε
  let Y := sourceChild B ε
  let d := degreeRate B
  let D := denominator B ε
  let a := numerator B W
  obtain ⟨dp,denPos,_,slope,_,yp,_⟩ := bounds lo hi eps0 epsHi
  have dLo : (57/40:ℝ) ≤ d := by dsimp [d,degreeRate]; linarith only [lo]
  have dHi : d ≤ (36/25:ℝ) := by dsimp [d,degreeRate]; linarith only [hi]
  have wide : B ≤ W := by dsimp [W,sourceWidth,sourceCap]; linarith only [yp,hi,eps0]
  have loss : rationalLoss B ≤ (1/4:ℝ) := by
    unfold rationalLoss rationalCap
    apply (div_le_iff₀ (by positivity : 0<3*degreeRate B*(1029/1000:ℝ))).mpr
    linarith only [dLo]
  have denLo : (209/100:ℝ) ≤ D := by dsimp [D,denominator]; linarith only [lo, loss, epsHi]
  have denHi : D ≤ (72/25:ℝ) := by
    have loss0 : 0 ≤ rationalLoss B := by unfold rationalLoss rationalCap; positivity
    dsimp [D,denominator]
    linarith only [hi,loss0,eps0]
  have sep : 1 ≤ D-d/2 := by linarith only [denLo,dHi]
  have sepPos := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) sep
  have yform : Y*(D-d/2) = 1/d+d*(sourceCap+B+ε)/2 := by
    dsimp only [Y,D,d,sourceChild]
    exact div_mul_cancel₀ _ sepPos.ne'
  have rightTerm : 1 ≤ 1/d+d*(sourceCap+B+ε)/2 := by
    have p : (1024:ℝ) ≤ sourceCap+B+ε := by unfold sourceCap; linarith only [lo,eps0]
    have z := mul_le_mul dLo p (by norm_num : (0:ℝ)≤1024) dp.le
    linarith only [z, (one_div_pos.mpr dp)]
  have rightLarge : (72/25:ℝ) ≤ 1/d+d*(sourceCap+B+ε)/2 := by
    have p : (1024:ℝ) ≤ sourceCap+B+ε := by unfold sourceCap; linarith only [lo,eps0]
    have z := mul_le_mul dLo p (by norm_num : (0:ℝ)≤1024) dp.le
    linarith only [z, (one_div_pos.mpr dp)]
  have cut : B ≤ Y := by
    have z : Y*(D-d/2) ≤ Y*(72/25:ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [denHi,dp] : D-d/2≤72/25) yp.le
    have q := rightLarge.trans (yform.symm ▸ z)
    linarith only [hi, q]
  have eq : a = Y*D := by
    dsimp only [a,numerator,W,sourceWidth]
    dsimp only [d,D] at yform
    nlinarith only [yform]
  have left : Y ≤ a := by
    rw [eq]
    exact le_mul_of_one_le_right yp.le (by linarith only [denLo])
  have right : a/Y ≤ 72/25 := by
    rw [eq, mul_comm, mul_div_cancel_right₀ D yp.ne']
    exact denHi
  exact assemble lo hi wide cut left right

end RetimedWideOrdinaryGeometryCm

#print axioms RetimedWideOrdinaryGeometryCm.inner
#print axioms RetimedWideOrdinaryGeometryCm.source
