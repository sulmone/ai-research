/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LatePrivateCutoffs
public import Mathlib.NumberTheory.Chebyshev
import all LatePrivateCutoffs

@[expose] public section

noncomputable section
namespace Wave3GMainColumnVolume

open Real Filter IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

theorem degree_small {δ : ℝ} (pos : 0 < δ) :
    Tendsto (fun N => (ActualFieldDegree.degree δ N : ℝ)/H N) atTop (𝓝 0) := by
  have sizes : Tendsto (fun N : ℕ => (N.size.size : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)
  have second : Tendsto (fun N : ℕ => (N.size.size : ℝ)*log 2) atTop atTop :=
    sizes.atTop_mul_const (log_pos (by norm_num))
  have p := (ActualFieldDegree.scale pos).2.mul second.inv_tendsto_atTop
  rw [mul_zero] at p
  apply p.congr'
  filter_upwards [second.eventually_gt_atTop 0] with N bit
  change (ActualFieldDegree.degree δ N : ℝ)*(N.size.size : ℝ)*log 2/H N*
    ((N.size.size : ℝ)*log 2)⁻¹ = _
  field_simp [bit.ne', left_ne_zero_of_mul bit.ne']

/-- One Main field has at most degree many ideal labels over each
prime. Those labels and the rational columns together take a vanishing
fraction of the scheduled private quota. -/
theorem main_small {δ : ℝ} (degreePos : 0 < δ) {B : ℚ} (basePos : 0 < (B : ℝ))
    (ε : ℝ) (εpos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((ActualFieldDegree.degree δ N+1)*Nat.primeCounting (LatePrivateCutoffs.units B N) : ℕ) : ℝ) ≤
        ε*(LatePrivateCutoffs.units B N : ℝ) := by
  let u := fun N => (LatePrivateCutoffs.units B N : ℝ)
  have logScale := LatePrivateCutoffs.units_limit basePos
  have half := logScale.eventually (Ioi_mem_nhds (half_lt_self basePos))
  have grows : Tendsto u atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [timeTop.eventually_gt_atTop 0,half,
      timeTop.eventually_ge_atTop (log (max 1 x)/((B:ℝ)/2))] with N Hp lo large
    have upos : 0 < u N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have h : log (max 1 x) ≤ log (u N) :=
      ((div_le_iff₀ (half_pos basePos)).mp large).trans
        ((mul_comm _ _).le.trans ((lt_div_iff₀ Hp).mp lo).le)
    exact (le_max_right 1 x).trans ((log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _))
      upos).mp h)
  have cheb := grows.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have deg := (degree_small degreePos).add timeTop.inv_tendsto_atTop
  rw [add_zero] at deg
  have small := deg.eventually (Iio_mem_nhds (show 0 < ε*(B:ℝ)/6 by positivity))
  filter_upwards [cheb,small,half,timeTop.eventually_gt_atTop 0] with N primes hi lo Hp
  have upos : 0 < u N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have high := (lt_div_iff₀ Hp).mp lo
  have lp : 0 < log (u N) := (mul_pos (half_pos basePos) Hp).trans high
  have d0 : 0 ≤ (ActualFieldDegree.degree δ N : ℝ)+1 := by positivity
  have p : (Nat.primeCounting (LatePrivateCutoffs.units B N) : ℝ) ≤ 3*u N/log (u N) := by
    have h : (Nat.primeCounting (LatePrivateCutoffs.units B N) : ℝ) ≤ (log 4+1)*u N/log (u N) := by
      simpa only [u,Nat.floor_natCast] using primes
    have log4 : log (4:ℝ)+1 ≤ 3 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      have log2 : log (2:ℝ) ≤ 1 := by simpa only [sub_self,show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      norm_num
      linarith only [log2]
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right log4 upos.le) lp.le)
  have d : 3*((ActualFieldDegree.degree δ N : ℝ)+1) ≤ ε*log (u N) := by
    have db : ((ActualFieldDegree.degree δ N : ℝ)+1)/H N < ε*(B:ℝ)/6 := by
      simpa only [Pi.add_apply,Pi.inv_apply,add_div,one_div] using hi
    have first := (div_lt_iff₀ Hp).mp db
    have second := mul_le_mul_of_nonneg_left high.le εpos.le
    linarith only [first,second]
  push_cast
  calc
    _ ≤ ((ActualFieldDegree.degree δ N : ℝ)+1)*(3*u N/log (u N)) :=
      mul_le_mul_of_nonneg_left p d0
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_iff₀ lp]
      have paid := mul_le_mul_of_nonneg_right d upos.le
      nlinarith only [paid]

end Wave3GMainColumnVolume

#print axioms Wave3GMainColumnVolume.main_small
