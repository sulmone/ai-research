/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedSmoothTail
public import MainRoutedOwnScalar
import all MainRoutedOwnScalar
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedScalar

open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree width top)
open FifthSourceIdealPair (scalarError scalarWidth dividedWidth center multiplier)
open OriginalMainScalarObservation (scalarConstant)
open MainRoutedOwnScalar (unmarked)
open GaussianFibres
open scoped Topology Classical BigOperators

open private degreeFits from Wave3GTerminalLaw

set_option maxHeartbeats 4100000
set_option maxRecDepth 15000

theorem sigma_room {N : ℕ} {B : ℚ} (large : 2000 ≤ N.size) {b : ℕ}
    (bv : b ≤ width N B (top N)) : (b:ℝ) ≤ (sigma N B:ℝ)/(2*N.size) := by
  let j : ℝ := N.size
  let V : ℝ := width N B (top N)
  have vp : 1 ≤ V := Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (by decide))
  have j2 : 2 ≤ j := Nat.cast_le.mpr ((by decide : 2 ≤ 2000).trans large)
  have jp : 0 < j := by linarith only [j2]
  have jj : 1 ≤ j := by linarith only [j2]
  have j10 := pow_le_pow_right₀ jj (by decide : 2 ≤ 10)
  have jpay : 2*j ≤ j^10 := by nlinarith only [mul_le_mul_of_nonneg_right j2 jp.le,j10]
  have v2 := le_self_pow₀ vp (by decide : (2:ℕ)≠0)
  have bv' : (b:ℝ) ≤ V := Nat.cast_le.mpr bv
  have q := mul_le_mul (bv'.trans v2) jpay (mul_nonneg (by norm_num) jp.le) (sq_nonneg V)
  apply (le_div_iff₀ (by linarith only [jp] : 0 < 2*j)).mpr
  simpa only [sigma,Nat.cast_mul,Nat.cast_pow,V,j] using q

private theorem flat {N n Q r : ℕ} {B : ℚ} (large : 2000 ≤ N.size)
    (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (vp : 0 < v.2)
    (hn : multiplier Q r v≠0) :
    let root := unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
    thetaError (dividedWidth root (scalarWidth n v (sigma N B:ℝ))/(root.h.natAbs:ℝ)) ≤ 1/2 := by
  intro R
  have h : (0:ℝ) < R.h.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have z : dividedWidth R (scalarWidth n v (sigma N B:ℝ))/(R.h.natAbs:ℝ) = scalarWidth n v (sigma N B:ℝ) := by
    unfold dividedWidth
    have one : R.q=1 := rfl
    rw [one,Int.cast_one,div_one]
    exact mul_div_cancel_right₀ _ h.ne'
  have sum : (2:ℝ) ≤ sigma N B := by
    have largeJ : 2 ≤ N.size := (by decide : 2 ≤ 2000).trans large
    have p : N.size ≤ N.size^10 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (zero_lt_two.trans_le largeJ) (by decide : 1 ≤ 10)
    have r : 1 ≤ (width N B (top N))^2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
    exact_mod_cast largeJ.trans (p.trans (le_mul_of_one_le_left (Nat.zero_le _) r))
  have s : (sigma N B:ℝ) ≤ scalarWidth n v (sigma N B:ℝ) := by
    unfold scalarWidth
    have u : (1:ℝ) ≤ v.2 := Nat.one_le_cast.mpr vp
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ u) (FifthHighEndpoint.rowLower (by omega) _))
  rw [z]
  exact (thetaErrorAntitone (by norm_num : 0 < (2:ℝ)) (sum.trans s)).trans GaussianContent.flatTwo

/-- The unconditioned Main one-point smooth lower bound now uses the
exact retimed dyadic reader. The remaining hypothesis is a deterministic
ordinary progression count at the displayed central window, rather than
any assumption on the coefficient kernel. -/
theorem unmarked_point_lower :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (n Q r b : ℕ),n+2=degree N →
      ∀ (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ),0 < v.2 → v.1 ≤ v.2 →
        v.1.Coprime v.2 → v.2 ≤ width N B (top N) →
      ∀ (hn : multiplier Q r v≠0) (d : ℝ),exp (-H N) ≤ d →
      let R := unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
      let T := dividedWidth R (scalarWidth n v (sigma N B:ℝ))
      let J := GaussianSlice.window T (R.h.natAbs:ℝ) R.x₀ (center R) 4
      (1/512:ℝ)*d*(T/(R.h.natAbs:ℝ)) ≤ 
        ∑ i ∈ J,ScalarPopulations.ordinary b (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs →
      scalarConstant (1/512)*d ≤ FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun x=>ScalarPopulations.ordinary b (FifthOwnFieldCount.fieldValue n Q r f v x)) := by
  let c := scalarConstant (1/512)
  have cp : 0 < c := by unfold c scalarConstant; positivity
  have dp : 0 < Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    FifthOwnSeparated.coefficientPrices,timeTop.eventually_ge_atTop (max 1 (-log c))]
    with N dimension big coeff cbig
  intro B n Q r b degree_eq f v vp slope prim above hn d density R T J count
  have dim := degree_eq.trans_le dimension
  have fits := FifthOwnProxyLaw.kernelFactor (Nat.cast_le.mpr big) dim
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr slope) (Nat.cast_pos.mpr vp) (sigma_room big above)
  change scalarError v (sigma N B:ℝ) < 1 ∧ (1+scalarError v (sigma N B:ℝ))^(n+1)/
    (1-scalarError v (sigma N B:ℝ))^(n+1) ≤ 2 at fits
  have large := (by decide : 64 ≤ 2000).trans big
  have debt : 2*exp (-((N.size:ℝ)^10)) ≤ c*d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left density cp.le)
    rw [←exp_log (by norm_num : (0:ℝ) < 2),←exp_log cp,←exp_add,←exp_add,exp_le_exp]
    have J : (2000:ℝ) ≤ N.size := Nat.cast_le.mpr big
    have j2 : (N.size:ℝ)^2 ≤ (N.size:ℝ)^10 := pow_le_pow_right₀ (by linarith only [J]) (by decide)
    have hp : H N ≤ N.size := coeff.2.2.2.1
    have limit := (le_max_right 1 (-log c)).trans cbig
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith only [j2,hp,limit,lg,J,sq_nonneg ((N.size:ℝ)-2)]
  exact MainRoutedOwnScalar.finiteAt f v vp prim hn large (sigma_pos B large) dim fits.1 fits.2
    b (1/512) d (flat big f v vp hn) count debt

end Wave3GMainRetimedScalar

#print axioms Wave3GMainRetimedScalar.unmarked_point_lower
