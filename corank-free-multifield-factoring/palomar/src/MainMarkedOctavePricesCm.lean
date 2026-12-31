/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveFieldCm

@[expose] public section

/-! Price the finite sum of actual complete bands before the
harmonic sum over entering child primes. -/
noncomputable section
namespace MainMarkedOctavePricesCm

open Filter Real IntegerInputScales
open MainMarkedOctaveFieldCm (scale levelCap)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6500000

theorem rate : ∀ᶠ N : ℕ in atTop,∀ q k : ℕ,0 < q → k≤N.size →
    let η := (D N)^(-7*B N)
    let cap := (k:ℝ)*levelCap N q
    let err := 2*((k:ℝ)+1)*sqrt (39*η)*scale N q+
      (k:ℝ)*(102*(D N)^(300010:ℝ)*sqrt η*scale N q)
    cap≤(D N)^(18135:ℝ)/q ∧ err≤(D N)^(-3*B N)/q := by
  let K := AuxiliaryOuterBand.factor 1
  have K0 : 0≤K := (exp_pos _).le.trans (le_max_left _ _)
  filter_upwards [geometry,eventually_gt_atTop 0,Dtop.eventually_ge_atTop (max 6 (500*K)),
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 100] with N geo N0 Dlarge many
  intro q k qp kN η cap err
  let d := D N
  have d0 : 0 < d := zero_lt_one.trans_le geo.1
  have d6 : 6≤d := (le_max_left _ _).trans Dlarge
  have constant : 500*K≤d := (le_max_right _ _).trans Dlarge
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have bit := logSize N0
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have size : (N.size:ℝ)≤3*d^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le,one_le_pow₀ (n:=2) geo.1]
  have k2 : (k:ℝ)≤3*d^2 := (Nat.cast_le.mpr kN).trans size
  have k3 : (k:ℝ)+1≤d^3 := by
    have add := mul_le_mul_of_nonneg_right d6 (sq_nonneg d)
    nlinarith only [k2,add,one_le_pow₀ (n:=2) geo.1]
  have k3' : (k:ℝ)≤d^3 := by linarith only [k3]
  have rate : exp (9000*L N)≤d^(18000:ℝ) := by
    have eq : L N=log 2+log d := log_mul (by norm_num) d0.ne'
    have ll := log_le_log (by norm_num : (0:ℝ) < 2) ((by norm_num : (2:ℝ)≤6).trans d6)
    rw [rpow_def_of_pos d0]
    exact exp_le_exp.mpr (by linarith only [eq,ll])
  have canonical (u v : ℝ) : d^u*d^v=d^(u+v) := (rpow_add d0 u v).symm
  have dPower : d^3=d^(3:ℝ) := by rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
  have capBound : 12*K≤d := (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ)≤500) K0).trans constant
  constructor
  · apply (le_div_iff₀ q0).mpr
    calc
      cap*(q:ℝ)=(12*K)*((k:ℝ)*exp (9000*L N)*d^(130:ℝ)) := by
        unfold cap levelCap scale
        field_simp [q0.ne']
        ring
      _ ≤ d*(d^3*d^(18000:ℝ)*d^(130:ℝ)) :=
        mul_le_mul capBound (mul_le_mul_of_nonneg_right
          (mul_le_mul k3' rate (exp_pos _).le (pow_nonneg d0.le _)) (rpow_nonneg d0.le _))
          (by positivity) d0.le
      _ ≤ d^(18135:ℝ) := by
        rw [dPower,canonical,canonical]
        nth_rw 1 [←rpow_one d]
        rw [canonical]
        apply rpow_le_rpow_of_exponent_le geo.1
        norm_num
  have sqrtη : sqrt η=d^(-(7/2:ℝ)*B N) := by
    unfold η d
    rw [sqrt_eq_rpow,←rpow_mul d0.le]
    congr 1
    ring
  have sqbound : sqrt (39*η)≤7*sqrt η := by
    rw [sqrt_mul (by norm_num : (0:ℝ)≤39)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg _)
  have price : 1≤d^(300010:ℝ) := one_le_rpow geo.1 (by norm_num)
  have xp : 0≤d^(300010:ℝ)*sqrt η := mul_nonneg (rpow_nonneg d0.le _) (sqrt_nonneg _)
  have sumBound : 2*((k:ℝ)+1)*sqrt (39*η)+k*(102*d^(300010:ℝ)*sqrt η)≤
      116*(d^3*(d^(300010:ℝ)*sqrt η)) := by
    have h : sqrt (39*η)≤7*(d^(300010:ℝ)*sqrt η) :=
      sqbound.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sqrt_nonneg _) price) (by norm_num))
    have a := mul_le_mul (mul_le_mul_of_nonneg_left k3 (by norm_num : (0:ℝ)≤2)) h
      (sqrt_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_right k3' (show 0≤102*d^(300010:ℝ)*sqrt η by positivity)
    nlinarith only [a,b]
  have factor := mul_le_mul_of_nonneg_right (show (464:ℝ)≤500 by norm_num) K0
  have small : 300144≤B N/2 := by
    have h : (100:ℝ)≤N.size.size := by exact_mod_cast many
    have lhs : (110:ℝ)^3≤(10+(N.size.size:ℝ))^3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h]) 3
    unfold B
    linarith only [lhs]
  apply (le_div_iff₀ q0).mpr
  calc
    err*(q:ℝ) = (4*K)*((2*((k:ℝ)+1)*sqrt (39*η)+k*(102*d^(300010:ℝ)*sqrt η))*d^(130:ℝ)) := by
      unfold err scale
      field_simp [q0.ne']
      ring
    _ ≤ (464*K)*(d^3*d^(300010:ℝ)*sqrt η*d^(130:ℝ)) := by
      have a := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right sumBound (rpow_nonneg d0.le 130))
        (show 0≤4*K by positivity)
      convert a using 1; ring
    _ ≤ d*(d^3*d^(300010:ℝ)*sqrt η*d^(130:ℝ)) :=
      mul_le_mul_of_nonneg_right (factor.trans constant) (by positivity)
    _ ≤ d^(-3*B N) := by
      rw [dPower,sqrtη,canonical,canonical,canonical]
      nth_rw 1 [←rpow_one d]
      rw [canonical]
      apply rpow_le_rpow_of_exponent_le geo.1
      linarith only [small]

end MainMarkedOctavePricesCm

#print axioms MainMarkedOctavePricesCm.rate
