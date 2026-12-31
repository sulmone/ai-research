/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctavePricedCm
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Pay the actual finite child-prime harmonic sum inside a Main
cutoff and absorb its fixed polynomial factor in the step price. -/
noncomputable section
namespace MainMarkedHarmonicCm

open Finset Filter Real IntegerInputScales
open FifthWindowCase (topBits)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6400000

theorem harmonic (K : Finset ℕ) (X : ℕ) (bounds : K⊆Icc 1 X) :
    (∑q∈K,(1:ℝ)/(q:ℝ))≤1+log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg bounds (fun q _ _=>div_nonneg zero_le_one (Nat.cast_nonneg q))).trans
    (by simpa only [one_div] using h)

theorem rate : ∀ᶠ N : ℕ in atTop,∀ e ≤ topBits N,∀ K : Finset ℕ, K⊆Icc 1 (2^e) →
    (∑q∈K,(1:ℝ)/(q:ℝ))≤(D N)^(3:ℝ) := by
  filter_upwards [IntegerInputScales.geometry,Dtop.eventually_ge_atTop 4,eventually_gt_atTop 0] with N geo big n0
  intro e top K bounds
  have eN : e≤N.size := top.trans ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)))
  let d := D N
  have d0 : 0 ≤ d := zero_le_one.trans geo.1
  have b2 : 4≤d^2 := by nlinarith only [big,sq_nonneg (d-2)]
  have p4 := mul_le_mul_of_nonneg_right big (sq_nonneg d)
  have logId : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have bits := logSize n0
  have bounded : (N.size:ℝ) ≤ 3*d^2 := by
    nlinarith only [bits,logId,mul_le_mul_of_nonneg_left geo.2.2.2.2 d0,b2]
  have price : 1+log ((2^e:ℕ):ℝ) ≤ d^3 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have logBound : log 2≤1 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg (α:=ℝ) e)
    have eBound : (e:ℝ)≤N.size := Nat.cast_le.mpr eN
    nlinarith only [h,eBound,bounded,p4,b2]
  have cast : d^3=(D N)^(3:ℝ) := by
    change d^3=d^(3:ℝ)
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
  exact (harmonic K (2^e) bounds).trans (price.trans_eq cast)

end MainMarkedHarmonicCm

#print axioms MainMarkedHarmonicCm.rate
