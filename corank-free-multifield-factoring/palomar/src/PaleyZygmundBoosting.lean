module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace PaleyZygmundBoosting

open Finset

section PaleyZygmund

variable {α : Type*}

/-- Weighted expectation of `W` over `Ω` with weights `P`. -/
noncomputable def expect (Ω : Finset α) (P W : α → ℝ) : ℝ :=
  ∑ ω ∈ Ω, P ω * W ω

/-- Weighted second moment of `W` over `Ω` with weights `P`. -/
noncomputable def secondMoment (Ω : Finset α) (P W : α → ℝ) : ℝ :=
  ∑ ω ∈ Ω, P ω * (W ω) ^ 2

/-- Weight of the event `{ω ∈ Ω : 0 < W ω}`. -/
noncomputable def posProb (Ω : Finset α) (P W : α → ℝ) : ℝ :=
  ∑ ω ∈ Ω.filter (fun ω => 0 < W ω), P ω

/-- Finite weighted Paley-Zygmund inequality:
`expect^2 ≤ posProb * secondMoment`. -/
theorem paley_zygmund_weighted
    (Ω : Finset α) (P W : α → ℝ)
    (hP : ∀ ω ∈ Ω, 0 ≤ P ω)
    (hW : ∀ ω ∈ Ω, 0 ≤ W ω) :
    (expect Ω P W) ^ 2 ≤ posProb Ω P W * secondMoment Ω P W := by
  classical
  set S := Ω.filter (fun ω => 0 < W ω) with hS
  -- On S, W ω > 0, so P ω * W ω = (sqrt (P ω) * 1) * (sqrt (P ω) * W ω).
  have hsum_eq : expect Ω P W = ∑ ω ∈ S, (Real.sqrt (P ω) * 1) * (Real.sqrt (P ω) * W ω) := by
    unfold expect
    rw [← Finset.sum_filter_add_sum_filter_not Ω (fun ω => 0 < W ω)]
    have hzero : ∑ ω ∈ Ω.filter (fun ω => ¬ 0 < W ω), P ω * W ω = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      rw [Finset.mem_filter] at hω
      have hPω : 0 ≤ P ω := hP ω hω.1
      have hWω : 0 ≤ W ω := hW ω hω.1
      have hnot : ¬ 0 < W ω := hω.2
      have hW0 : W ω = 0 := le_antisymm (le_of_not_gt hnot) hWω
      rw [hW0, mul_zero]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro ω hω
    have hPω : 0 ≤ P ω := hP ω (Finset.mem_filter.mp hω).1
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt hPω
    calc P ω * W ω = (Real.sqrt (P ω) * Real.sqrt (P ω)) * W ω := by rw [hsq]
      _ = (Real.sqrt (P ω) * 1) * (Real.sqrt (P ω) * W ω) := by ring
  -- Cauchy-Schwarz on S.
  have hcs : (∑ ω ∈ S, (Real.sqrt (P ω) * 1) * (Real.sqrt (P ω) * W ω)) ^ 2
      ≤ (∑ ω ∈ S, (Real.sqrt (P ω) * 1) ^ 2) * (∑ ω ∈ S, (Real.sqrt (P ω) * W ω) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun ω => Real.sqrt (P ω) * 1) (fun ω => Real.sqrt (P ω) * W ω)
    exact this
  -- Identify the two factors.
  have hA : (∑ ω ∈ S, (Real.sqrt (P ω) * 1) ^ 2) = posProb Ω P W := by
    unfold posProb
    rw [hS]
    apply Finset.sum_congr rfl
    intro ω hω
    have hPω : 0 ≤ P ω := hP ω (Finset.mem_filter.mp hω).1
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt hPω
    calc (Real.sqrt (P ω) * 1) ^ 2 = Real.sqrt (P ω) * Real.sqrt (P ω) := by ring
      _ = P ω := hsq
  have hB : (∑ ω ∈ S, (Real.sqrt (P ω) * W ω) ^ 2) = secondMoment Ω P W := by
    unfold secondMoment
    rw [← Finset.sum_filter_add_sum_filter_not Ω (fun ω => 0 < W ω)]
    have hzero : ∑ ω ∈ Ω.filter (fun ω => ¬ 0 < W ω), P ω * (W ω) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      rw [Finset.mem_filter] at hω
      have hWω : 0 ≤ W ω := hW ω hω.1
      have hnot : ¬ 0 < W ω := hω.2
      have hW0 : W ω = 0 := le_antisymm (le_of_not_gt hnot) hWω
      rw [hW0]
      ring
    rw [hzero, add_zero]
    rw [hS]
    apply Finset.sum_congr rfl
    intro ω hω
    have hPω : 0 ≤ P ω := hP ω (Finset.mem_filter.mp hω).1
    have hsq : Real.sqrt (P ω) * Real.sqrt (P ω) = P ω := Real.mul_self_sqrt hPω
    calc (Real.sqrt (P ω) * W ω) ^ 2
        = (Real.sqrt (P ω) * Real.sqrt (P ω)) * (W ω) ^ 2 := by ring
      _ = P ω * (W ω) ^ 2 := by rw [hsq]
  -- Rewrite the goal using hsum_eq, then rewrite RHS via hA, hB, then apply hcs.
  rw [hsum_eq]
  rw [← hA, ← hB]
  exact hcs

/-- If `secondMoment > 0`, then `expect^2 / secondMoment ≤ posProb`. -/
theorem paley_zygmund_weighted_div
    (Ω : Finset α) (P W : α → ℝ)
    (hP : ∀ ω ∈ Ω, 0 ≤ P ω)
    (hW : ∀ ω ∈ Ω, 0 ≤ W ω)
    (h2 : 0 < secondMoment Ω P W) :
    (expect Ω P W) ^ 2 / secondMoment Ω P W ≤ posProb Ω P W := by
  have h := paley_zygmund_weighted Ω P W hP hW
  rw [div_le_iff₀ h2]
  linarith

end PaleyZygmund

section Boosting

/-- `(1 - p)^K ≤ exp(-K * p)` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_le_exp_neg
    (p : ℝ) (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-(K : ℝ) * p) := by
  have hbase : 1 - p ≤ Real.exp (-p) := by
    have h := Real.add_one_le_exp (-p)
    linarith
  have hbase0 : 0 ≤ 1 - p := by linarith
  have hpow : (1 - p) ^ K ≤ (Real.exp (-p)) ^ K := by
    exact pow_le_pow_left₀ hbase0 hbase K
  have hexp : (Real.exp (-p)) ^ K = Real.exp (-(K : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hexp]
  exact hpow

/-- Multi-prime union failure bound: `Q_count * (1 - p)^K ≤ Q_count * exp(-K * p)`. -/
theorem multi_prime_union_failure_le
    (Q_count p : ℝ) (hQ : 0 ≤ Q_count) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    Q_count * (1 - p) ^ K ≤ Q_count * Real.exp (-(K : ℝ) * p) := by
  have h := one_sub_pow_le_exp_neg p hp0 hp1 K
  exact mul_le_mul_of_nonneg_left h hQ

end Boosting

section Chebyshev

variable {α : Type*}

/-- Finite weighted Chebyshev inequality. -/
theorem chebyshev_weighted
    (Ω : Finset α) (P : α → ℝ) (X : α → ℝ) (μ δ : ℝ)
    (hP : ∀ ω ∈ Ω, 0 ≤ P ω) (hδ : 0 < δ) :
    (∑ ω ∈ Ω.filter (fun ω => δ ≤ |X ω - μ|), P ω) * δ ^ 2
      ≤ ∑ ω ∈ Ω, P ω * (X ω - μ) ^ 2 := by
  classical
  set S := Ω.filter (fun ω => δ ≤ |X ω - μ|) with hS
  have hsplit : ∑ ω ∈ Ω, P ω * (X ω - μ) ^ 2
      = (∑ ω ∈ S, P ω * (X ω - μ) ^ 2)
        + ∑ ω ∈ Ω.filter (fun ω => ¬ δ ≤ |X ω - μ|), P ω * (X ω - μ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Ω (fun ω => δ ≤ |X ω - μ|)]
  have hnonneg : 0 ≤ ∑ ω ∈ Ω.filter (fun ω => ¬ δ ≤ |X ω - μ|), P ω * (X ω - μ) ^ 2 := by
    apply Finset.sum_nonneg
    intro ω hω
    have hPω : 0 ≤ P ω := hP ω (Finset.mem_filter.mp hω).1
    positivity
  have hSbound : (∑ ω ∈ S, P ω) * δ ^ 2 ≤ ∑ ω ∈ S, P ω * (X ω - μ) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ω hω
    have hmem := Finset.mem_filter.mp hω
    have hPω : 0 ≤ P ω := hP ω hmem.1
    have hδle : δ ≤ |X ω - μ| := hmem.2
    have hsq : δ ^ 2 ≤ (X ω - μ) ^ 2 := by
      have h1 : δ ^ 2 ≤ |X ω - μ| ^ 2 := by
        exact pow_le_pow_left₀ (le_of_lt hδ) hδle 2
      rwa [sq_abs] at h1
    exact mul_le_mul_of_nonneg_left hsq hPω
  rw [hsplit]
  linarith

/-- Union bound across `D` ideals, each with failure weight `≤ ε_fail`. -/
theorem union_bound_D_ideals
    (D : ℕ) (ε_fail : ℝ) (_hε : 0 ≤ ε_fail)
    (failWeight : Fin D → ℝ)
    (hfail : ∀ i, failWeight i ≤ ε_fail) :
    (∑ i : Fin D, failWeight i) ≤ (D : ℝ) * ε_fail := by
  calc (∑ i : Fin D, failWeight i)
      ≤ ∑ _i : Fin D, ε_fail := Finset.sum_le_sum (fun i _ => hfail i)
    _ = (D : ℝ) * ε_fail := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp

end Chebyshev

end PaleyZygmundBoosting

#print axioms PaleyZygmundBoosting.paley_zygmund_weighted
#print axioms PaleyZygmundBoosting.paley_zygmund_weighted_div
#print axioms PaleyZygmundBoosting.one_sub_pow_le_exp_neg
#print axioms PaleyZygmundBoosting.multi_prime_union_failure_le
#print axioms PaleyZygmundBoosting.chebyshev_weighted
#print axioms PaleyZygmundBoosting.union_bound_D_ideals
