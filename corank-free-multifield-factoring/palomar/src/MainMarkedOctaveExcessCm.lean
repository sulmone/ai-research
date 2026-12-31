/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedConditionalCountCm

@[expose] public section

/-! A positive proxy cap and a signed residual square pay the excess
on a good marked rational address for the complete parent band. -/
noncomputable section
namespace MainMarkedOctaveExcessCm

open Finset Filter Real IntegerInputScales
open OriginalSignedRootTape (finiteMass finiteMean)
open OriginalUniformBandMix (rootMeanMono)
open MainFibreResidualSquare (powerPrice residualPrice)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6500000

theorem excess {d j σ J : ℕ} (E : Set (Fin d→ℤ)) (S : Finset (ℕ×ℕ))
    (Y F : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) {P P₂ η m b H₀ : ℝ}
    (jp : 0<j) (sp : 0<σ) (ep : 0<finiteMass j σ E)
    (P0 : 0 ≤ P) (η0 : 0 ≤ η) (P₂0 : 0 ≤ P₂) (m0 : 0 < m) (b0 : 0 < b) (_J0 : 0<(J:ℝ))
    (size : (S.card:ℝ) ≤ 3*m) (ref : exp ((2/1000:ℝ)*H₀) ≤ m*b)
    (close : ((FifthChildSlopeGrid.pairSet J S).card:ℝ) ≤ m^2/sqrt (J:ℝ))
    (diagonal : P*exp (-((2/1000:ℝ)*H₀)) ≤ η) (near : P/sqrt (J:ℝ) ≤ η)
    (proxy : ∀ v∈S,∀ x,Y v x-F v x ≤ P₂*b)
    (residual : finiteMean j σ E (fun x => (∑v∈S,F v x)^2) ≤ 
      P*b*(S.card:ℝ)+P*b^2*(FifthChildSlopeGrid.pairSet J S).card+η*b^2*(S.card:ℝ)^2) :
    finiteMean j σ E (fun x => (max ((∑v∈S,Y v x)-3*P₂*(m*b)) 0)^2) ≤ 13*η*(m*b)^2 := by
  have sizePay : P*b*(S.card:ℝ) ≤ 3*η*(m*b)^2 := by
    have a := mul_le_mul_of_nonneg_left size (mul_nonneg P0 b0.le)
    have inv := one_div_le_one_div_of_le (exp_pos _) ref
    rw [show 1/exp ((2/1000:ℝ)*H₀)=exp (-((2/1000:ℝ)*H₀)) by rw [one_div,exp_neg]] at inv
    have p := (mul_le_mul_of_nonneg_left inv P0).trans diagonal
    have norm : P ≤ η*(m*b) := (div_le_iff₀ (mul_pos m0 b0)).mp (by rwa [div_eq_mul_one_div])
    have c := mul_le_mul_of_nonneg_right norm (show 0 ≤ m*b by positivity)
    nlinarith only [a,c]
  have nearPay : P*b^2*(FifthChildSlopeGrid.pairSet J S).card ≤ η*(m*b)^2 := by
    have t := mul_le_mul_of_nonneg_left close (mul_nonneg P0 (sq_nonneg b))
    calc
      _  ≤  P*b^2*(m^2/sqrt (J:ℝ)) := t
      _ = (P/sqrt (J:ℝ))*(m*b)^2 := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right near (sq_nonneg _)
  have farPay : η*b^2*(S.card:ℝ)^2 ≤ 9*η*(m*b)^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) S.card) size 2
    have t := mul_le_mul_of_nonneg_left h (mul_nonneg η0 (sq_nonneg b))
    nlinarith only [t]
  have domination (x : Fin d→ℤ) : (max ((∑v∈S,Y v x)-3*P₂*(m*b)) 0)^2 ≤ (∑v∈S,F v x)^2 := by
    have t := sum_le_sum (s:=S) (fun v hv=>proxy v hv x)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at t
    have sized := mul_le_mul_of_nonneg_right size (mul_nonneg P₂0 b0.le)
    have bound : (∑v∈S,Y v x)-3*P₂*(m*b) ≤ ∑v∈S,F v x := by
      nlinarith only [t,sized]
    have a : max ((∑v∈S,Y v x)-3*P₂*(m*b)) 0 ≤ |∑v∈S,F v x| :=
      max_le (bound.trans (le_abs_self _)) (abs_nonneg _)
    exact (pow_le_pow_left₀ (le_max_right _ _) a 2).trans_eq (sq_abs _)
  apply (rootMeanMono sp jp E ep.le domination).trans (residual.trans _)
  linarith only [sizePay,nearPay,farPay]

end MainMarkedOctaveExcessCm

#print axioms MainMarkedOctaveExcessCm.excess
