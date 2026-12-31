module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace BoundedMultiplicitySmooth

open Finset

/-! ### 1. Ordered Prime Tuple Multinomial Reciprocal Identity (Prop 4.1(a)) -/

/-- Sum of `∏_{i < j} (1 / t_i)` over all `j`-tuples `t : Fin j → P_shell` equals `(∑_{p ∈ P_shell} 1/p)^j`. -/
theorem sum_prod_inv_eq_pow (P_shell : Finset ℕ) (j : ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin j => P_shell),
      (∏ i : Fin j, (1 / (t i : ℝ))) =
    (∑ p ∈ P_shell, (1 / (p : ℝ))) ^ j := by
  calc
    ∑ t ∈ Fintype.piFinset (fun _ : Fin j => P_shell), (∏ i : Fin j, (1 / (t i : ℝ)))
        = ∏ _i : Fin j, (∑ p ∈ P_shell, (1 / (p : ℝ))) := by
            symm
            exact Finset.prod_univ_sum (fun _ => P_shell) (fun _ p => 1 / (p : ℝ))
    _ = (∑ p ∈ P_shell, (1 / (p : ℝ))) ^ j := by
            simp [Finset.prod_const]

/-! ### 2. Input Preprocessing Dichotomy (Prop 6.1) -/

/-- Every composite integer `M ≥ 2` with no prime divisor `≤ Y0` has a prime divisor `p > Y0` with `p^2 ≤ M`. -/
theorem rough_composite_dichotomy (M Y0 : ℕ) (hM : 2 ≤ M) (hcomp : ¬ M.Prime)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ Y0 → ¬ (p ∣ M)) :
    ∃ p : ℕ, p.Prime ∧ Y0 < p ∧ p ∣ M ∧ p * p ≤ M := by
  have hpos : 0 < M := by omega
  have hne1 : M ≠ 1 := by omega
  have hprime : (Nat.minFac M).Prime := Nat.minFac_prime hne1
  have hdvd : Nat.minFac M ∣ M := Nat.minFac_dvd M
  have hgt : Y0 < Nat.minFac M := by
    by_contra hle
    have hle' : Nat.minFac M ≤ Y0 := le_of_not_gt hle
    exact hrough (Nat.minFac M) hprime hle' hdvd
  have hsq : Nat.minFac M * Nat.minFac M ≤ M := by
    simpa [sq] using Nat.minFac_sq_le_self hpos hcomp
  exact ⟨Nat.minFac M, hprime, hgt, hdvd, hsq⟩

/-! ### 3. Geometric Las Vegas Epoch Expectation & Schedule Dovetailing (§6.1) -/

/-- If each epoch succeeds with probability `p ≥ 1/2` and costs `C_epoch ≥ 0`,
the expected cost `C_epoch / p` is at most `2 * C_epoch`. -/
theorem las_vegas_epoch_mean_le (p C_epoch : ℝ) (hp : 1 / 2 ≤ p) (hC : 0 ≤ C_epoch) :
    C_epoch / p ≤ 2 * C_epoch := by
  have hp_pos : 0 < p := by linarith
  rw [div_le_iff₀ hp_pos]
  nlinarith

/-- Factor-of-2 epoch overhead is absorbed into `ε/2` exponent slack once `log 2 ≤ (ε/2) * ℓ`. -/
theorem eventual_exp_slack_absorption (C ε ℓ : ℝ) (_hε : 0 < ε) (_hℓ : 0 < ℓ)
    (hlog : Real.log 2 ≤ (ε / 2) * ℓ) :
    2 * Real.exp ((C + ε / 2) * ℓ) ≤ Real.exp ((C + ε) * ℓ) := by
  have h2 : (2 : ℝ) ≤ Real.exp ((ε / 2) * ℓ) := by
    rw [← Real.log_le_log_iff (by norm_num) (Real.exp_pos _), Real.log_exp]
    exact hlog
  have hmul : 2 * Real.exp ((C + ε / 2) * ℓ) ≤
      Real.exp ((ε / 2) * ℓ) * Real.exp ((C + ε / 2) * ℓ) :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have heq : Real.exp ((ε / 2) * ℓ) * Real.exp ((C + ε / 2) * ℓ) =
      Real.exp ((C + ε) * ℓ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

/-- Schedule dovetailing eventual bound (`o(1)` convergence to `C`). -/
theorem dovetail_schedule_eventual_bound (C : ℝ) (hC : 0 ≤ C) (ℓ meanTime : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N ≥ N0,
      0 < ℓ N ∧ Real.log 2 ≤ δ * ℓ N ∧ meanTime N ≤ 2 * Real.exp ((C + δ) * ℓ N))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N1 : ℕ, ∀ N ≥ N1,
      meanTime N ≤ Real.exp ((C + ε) * ℓ N) ∧
      Real.log (max 1 (meanTime N)) / ℓ N ≤ C + ε := by
  obtain ⟨N0, hN0⟩ := h (ε / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hℓpos, hlog, hmean⟩ := hN0 N hN
  have hbound : meanTime N ≤ Real.exp ((C + ε) * ℓ N) := by
    have h1 := eventual_exp_slack_absorption C ε (ℓ N) hε hℓpos hlog
    linarith
  refine ⟨hbound, ?_⟩
  have hmax_pos : 0 < max 1 (meanTime N) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmax_le : max 1 (meanTime N) ≤ Real.exp ((C + ε) * ℓ N) := by
    apply max_le
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg (by linarith) hℓpos.le)
    · exact hbound
  have hlog_le : Real.log (max 1 (meanTime N)) ≤ (C + ε) * ℓ N := by
    rw [← Real.log_exp ((C + ε) * ℓ N)]
    exact Real.log_le_log hmax_pos hmax_le
  rw [div_le_iff₀ hℓpos]
  linarith

end BoundedMultiplicitySmooth

#print axioms BoundedMultiplicitySmooth.sum_prod_inv_eq_pow
#print axioms BoundedMultiplicitySmooth.rough_composite_dichotomy
#print axioms BoundedMultiplicitySmooth.las_vegas_epoch_mean_le
#print axioms BoundedMultiplicitySmooth.eventual_exp_slack_absorption
#print axioms BoundedMultiplicitySmooth.dovetail_schedule_eventual_bound
