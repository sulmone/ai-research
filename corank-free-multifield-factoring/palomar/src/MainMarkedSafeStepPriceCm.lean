/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLateStepCm

@[expose] public section

/-! Pay the returned late step at fixed polynomial gain and preserve
the terminal seed's negative slack for the actual depth stack. -/
noncomputable section
namespace MainMarkedSafeStepPriceCm

open Filter Real IntegerInputScales
open MainMarkedFibreParentMeanCm (constant)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6100000

theorem price : ∀ᶠ N : ℕ in atTop,∀ k  ≤  N.size,∀ mass : ℝ,0  ≤  mass →
    let C := 4/constant
    mass+54*(k:ℝ)*(D N)^(-6*B N+3)+C*((D N)^(18135:ℝ)*(mass+(D N)^(-6*B N))+(D N)^(-3*B N+3))  ≤  
      (D N)^(-(11/4:ℝ)*B N)+(D N)^(18137:ℝ)*mass := by
  let C := 4/constant
  have C0 : 0  ≤  C := by unfold C constant AuxiliaryOuterBand.factor; positivity
  filter_upwards [geometry,eventually_gt_atTop 0,Dtop.eventually_ge_atTop (max 162 C),
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 100] with N geo N0 large many
  intro k kN mass mass0 c
  let d := D N
  let b := B N
  have d0 : 0 < d := zero_lt_one.trans_le geo.1
  have dBig : 162  ≤  d := (le_max_left _ _).trans large
  have cBig : C  ≤  d := (le_max_right _ _).trans large
  have d2 : 2  ≤  d := by linarith only [dBig]
  have bit := logSize N0
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have size : (N.size:ℝ)  ≤  3*d^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le,one_le_pow₀ (n:=2) geo.1]
  have k2 := (Nat.cast_le.mpr kN).trans size
  have Bbig : 1000000  ≤  b := by
    have m : (100:ℝ)  ≤  N.size.size := by exact_mod_cast many
    unfold b B
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)  ≤  110) (show (110:ℝ)  ≤  10+(N.size.size:ℝ) by linarith only [m]) 3
    norm_num at p
    exact (by norm_num : (1000000:ℝ)≤1331000).trans p
  have pd (x : ℝ) : 0  ≤  d^x := rpow_nonneg d0.le _
  have dp (x : ℝ) (h : 0  ≤  x) : 1  ≤  d^x := one_le_rpow geo.1 h
  have powder (u v : ℝ) : d^u*d^v=d^(u+v) := (rpow_add d0 u v).symm
  have gain : 1+C*d^(18135:ℝ)  ≤  d^(18137:ℝ) := by
    have p0 := pd (18135:ℝ)
    have one := dp (18136:ℝ) (by norm_num)
    have cPay := mul_le_mul_of_nonneg_right cBig p0
    rw [show d*d^(18135:ℝ)=d^(18136:ℝ) by nth_rw 1 [←rpow_one d]; rw [powder]; norm_num] at cPay
    have cap : (2:ℝ)*d^(18136:ℝ)  ≤  d^(18137:ℝ) := by
      have w := mul_le_mul_of_nonneg_right d2 (pd (18136:ℝ))
      exact w.trans_eq (by nth_rw 1 [←rpow_one d]; rw [powder]; norm_num)
    linarith only [one,cPay,cap]
  have own : 54*(k:ℝ)*d^(-6*b+3)  ≤  d^(-3*b+4) := by
    have x := mul_le_mul_of_nonneg_left k2 (by norm_num : (0:ℝ)  ≤  54)
    have p := mul_le_mul_of_nonneg_right dBig (sq_nonneg d)
    have z : 54*(k:ℝ)  ≤  d^(3:ℝ) := by
      rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
      nlinarith only [x,p]
    refine (mul_le_mul_of_nonneg_right z (pd (-6*b+3))).trans ?_
    rw [powder]
    exact rpow_le_rpow_of_exponent_le geo.1 (by linarith only [Bbig])
  have err : C*d^(-3*b+3)  ≤  d^(-3*b+4) :=
    (mul_le_mul_of_nonneg_right cBig (pd (-3*b+3))).trans_eq (by nth_rw 1 [←rpow_one d]; rw [powder]; congr 1; ring)
  have recognition : C*d^(18135:ℝ)*d^(-6*b)  ≤  d^(-3*b+4) := by
    have low := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cBig (pd (18135:ℝ))) (pd (-6*b))
    refine low.trans ?_
    rw [show d*d^(18135:ℝ)=d^(18136:ℝ) by nth_rw 1 [←rpow_one d]; rw [powder]; norm_num,powder]
    exact rpow_le_rpow_of_exponent_le geo.1 (by linarith only [Bbig])
  have three : (3:ℝ)*d^(-3*b+4)  ≤  d^(-(11/4:ℝ)*b) := by
    have x := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ d by linarith only [dBig]) (pd (-3*b+4))
    rw [show d*d^(-3*b+4)=d^(-3*b+5) by nth_rw 1 [←rpow_one d]; rw [powder]; congr 1; ring] at x
    exact x.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [Bbig]))
  have gain' := mul_le_mul_of_nonneg_right gain mass0
  change mass+54*(k:ℝ)*d^(-6*b+3)+C*(d^(18135:ℝ)*(mass+d^(-6*b))+d^(-3*b+3)) ≤ 
      d^(-(11/4:ℝ)*b)+d^(18137:ℝ)*mass
  nlinarith only [own,err,recognition,three,gain']

end MainMarkedSafeStepPriceCm

#print axioms MainMarkedSafeStepPriceCm.price
