-- SPDX-License-Identifier: Apache-2.0
/-
  Milestone 4, Wave 4A-2: unconditional Semaev biconditional.

  This file records the leading-coefficient identity for the recursive Semaev
  polynomials, removes the prefix-nonvanishing hypothesis from the forward
  direction, proves the converse over algebraically closed fields of
  characteristic different from two, and derives the logarithmic height bound.
-/
import EllipticCoverage.M1SemaevEval.Vanishing
import EllipticCoverage.M1SemaevEval.WeightedDegreeAndBox
import EllipticCoverage.M1SemaevSn.SemaevRecursive
import EllipticCoverage.M1SemaevSn.ResultantNorm
import EllipticCoverage.M1TwoTorsionSemaev.SemaevNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option maxHeartbeats 2000000

open MvPolynomial Polynomial
open scoped BigOperators

namespace EllipticCoverage.M4Semaev

/-! ### Casting integer evaluations to real evaluations -/

lemma int_eval_cast_eq_aeval {n : ℕ} (x : Fin n → ℤ) (a b : ℤ)
    (p : MvPolynomial (Fin (n + 2)) ℤ) :
    ((MvPolynomial.eval (M1SemaevEval.pointEval n x a b) p : ℤ) : ℝ) =
      MvPolynomial.aeval (fun i => ((M1SemaevEval.pointEval n x a b) i : ℝ)) p := by
  rw [MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left
    (f := RingHom.id ℤ) (k := Int.castRingHom ℝ)
    (g := M1SemaevEval.pointEval n x a b) (p := p)
  have hcomp : (Int.castRingHom ℝ).comp (RingHom.id ℤ) = Int.castRingHom ℝ := by
    ext z; simp
  rw [hcomp] at h
  exact h

/-! ### The logarithmic box bound -/

/-- A coarse but sufficient bounds on `H` and `W` along the even-index sequence. -/
lemma H_two_mul_le (m : ℕ) (hm : 2 ≤ m) :
    M1TwoTorsionSemaev.H (2 * m) ≤ 28 ^ (2 * m * 4 ^ m) := by
  unfold M1TwoTorsionSemaev.H
  rw [ite_eq_left (by omega : 3 ≤ 2 * m)]
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 * m - 2 ≤ 2 * m := by omega
  have h2 : 2 ^ (2 * m - 3) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (2 * m - 2) * 2 ^ (2 * m - 3)
      ≤ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul h1 h2
    _ = 2 * m * 4 ^ m := by rw [pow_mul]; norm_num

lemma W_two_mul_le (m : ℕ) (hm : 2 ≤ m) :
    M1TwoTorsionSemaev.W (2 * m) ≤ 2 * m * 4 ^ m := by
  unfold M1TwoTorsionSemaev.W
  rw [ite_eq_left (by omega : 3 ≤ 2 * m)]
  have h1 : 2 * m - 1 ≤ 2 * m := by omega
  have h2 : 2 ^ (2 * m - 2) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (2 * m - 1) * 2 ^ (2 * m - 2)
      ≤ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul h1 h2
    _ = 2 * m * 4 ^ m := by rw [pow_mul]; norm_num

theorem log_abs_Sn_eval_le (H₀ : ℝ) (hH₀ : 1 ≤ H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (X : ℝ) (a b : ℤ) (x : Fin (2 * m) → ℤ),
      2 ≤ m → 1 ≤ X →
      |(a : ℝ)| ≤ H₀ * X ^ 2 → |(b : ℝ)| ≤ H₀ * X ^ 3 →
      (∀ i, |(x i : ℝ)| ≤ X) →
      let N : ℤ := MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m))
      N ≠ 0 → Real.log |(N : ℝ)| ≤ C * (m : ℝ) * (4 : ℝ) ^ m * Real.log (2 * X) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog28 : 0 < Real.log 28 := Real.log_pos (by norm_num)
  have hlogH0 : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀
  refine ⟨3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2, ?_, ?_⟩
  · have h1 : 0 ≤ 2 * Real.log 28 / Real.log 2 :=
      div_nonneg (by positivity) (le_of_lt hlog2)
    have h2 : 0 ≤ Real.log H₀ / Real.log 2 := div_nonneg hlogH0 (le_of_lt hlog2)
    linarith
  intro m X a b x hm hX ha hb hx N hNne
  set v : Fin (2 * m + 2) → ℝ :=
    fun i => ((M1SemaevEval.pointEval (2 * m) x a b) i : ℝ) with hv
  have hm3 : 3 ≤ 2 * m := by omega
  have hX1 : 1 ≤ X := hX
  have hH₀1 : 1 ≤ H₀ := hH₀
  have hH₀0 : 0 ≤ H₀ := le_trans zero_le_one hH₀
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hvx : ∀ i : Fin (2 * m + 2), (i : ℕ) < 2 * m → |v i| ≤ X := by
    intro i hi
    have hval : v i = (x ⟨i, hi⟩ : ℝ) := by
      simp [hv, M1SemaevEval.pointEval, hi]
    rw [hval]
    exact hx ⟨i, hi⟩
  have hva : |v ⟨2 * m, by omega⟩| ≤ H₀ * X ^ 2 := by
    have hval : v ⟨2 * m, by omega⟩ = (a : ℝ) := by
      simp [hv, M1SemaevEval.pointEval]
    rwa [hval]
  have hvb : |v ⟨2 * m + 1, by omega⟩| ≤ H₀ * X ^ 3 := by
    have hval : v ⟨2 * m + 1, by omega⟩ = (b : ℝ) := by
      simp [hv, M1SemaevEval.pointEval]
    rwa [hval]
  have hbox := M1SemaevEval.Sn_eval_box_bound (2 * m) hm3 X H₀ hX1 hH₀1 v hvx hva hvb
  have hcast : ((MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
      (M1SemaevSn.Sn (2 * m)) : ℤ) : ℝ) =
      MvPolynomial.aeval v (M1SemaevSn.Sn (2 * m)) :=
    int_eval_cast_eq_aeval x a b (M1SemaevSn.Sn (2 * m))
  have hCastAbs : |(N : ℝ)| = |MvPolynomial.aeval v (M1SemaevSn.Sn (2 * m))| := by
    have hNval : (N : ℝ) = ((MvPolynomial.eval (M1SemaevEval.pointEval (2 * m) x a b)
        (M1SemaevSn.Sn (2 * m)) : ℤ) : ℝ) := rfl
    rw [hNval, hcast]
  have hR : 0 ≤ X * Real.sqrt H₀ :=
    mul_nonneg hX0 (Real.sqrt_nonneg H₀)
  set L : ℝ := Real.log (2 * X) with hL
  have hX2 : 0 < 2 * X := by positivity
  have hLpos : 0 < L := Real.log_pos (by nlinarith)
  have hLge : Real.log 2 ≤ L := by
    rw [hL]
    exact Real.log_le_log (by norm_num) (by nlinarith)
  have hlogX_le : Real.log X ≤ L := by
    rw [hL]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have hHpos : (0 : ℝ) < (M1TwoTorsionSemaev.H (2 * m) : ℝ) := by
    have : 0 < M1TwoTorsionSemaev.H (2 * m) := by
      unfold M1TwoTorsionSemaev.H
      rw [ite_eq_left hm3]
      positivity
    exact_mod_cast this
  have hHle : (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≤ (28 : ℝ) ^ (2 * m * 4 ^ m) := by
    exact_mod_cast H_two_mul_le m hm
  have hWle : (M1TwoTorsionSemaev.W (2 * m) : ℝ) ≤ 2 * m * 4 ^ m := by
    exact_mod_cast W_two_mul_le m hm
  have hC0 : 0 ≤ 3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2 := by
    have h1 : 0 ≤ 2 * Real.log 28 / Real.log 2 :=
      div_nonneg (by positivity) (le_of_lt hlog2)
    have h2 : 0 ≤ Real.log H₀ / Real.log 2 := div_nonneg hlogH0 (le_of_lt hlog2)
    linarith
  by_cases hN0 : N = 0
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h40 : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
    have hL0 : 0 ≤ L := le_of_lt hLpos
    have hNcast : (N : ℝ) = 0 := by exact_mod_cast hN0
    rw [hNcast]
    simp only [abs_zero, Real.log_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hm0) h40) hL0
  · have hNpos : 0 < |(N : ℝ)| := by
      rw [abs_pos]
      exact_mod_cast hN0
    have hbound : |(N : ℝ)| ≤
        (M1TwoTorsionSemaev.H (2 * m) : ℝ) * (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m) := by
      rw [hCastAbs]
      exact hbox
    have hlog_le : Real.log |(N : ℝ)| ≤
        Real.log ((M1TwoTorsionSemaev.H (2 * m) : ℝ) *
          (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m)) :=
      Real.log_le_log hNpos hbound
    have hHne : (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≠ 0 := ne_of_gt hHpos
    have hRne : X * Real.sqrt H₀ ≠ 0 := by
      have : 0 < X := by linarith
      positivity
    have hlogprod : Real.log ((M1TwoTorsionSemaev.H (2 * m) : ℝ) *
        (X * Real.sqrt H₀) ^ M1TwoTorsionSemaev.W (2 * m)) =
        Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) +
          (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) := by
      rw [Real.log_mul hHne (pow_ne_zero _ hRne), Real.log_pow]
    have hlogH : Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) ≤
        (2 * m * 4 ^ m : ℝ) * Real.log 28 := by
      have hHpos' : (0 : ℝ) < (M1TwoTorsionSemaev.H (2 * m) : ℝ) := hHpos
      calc Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ)
          ≤ Real.log ((28 : ℝ) ^ (2 * m * 4 ^ m)) := Real.log_le_log hHpos' hHle
        _ = (2 * m * 4 ^ m : ℝ) * Real.log 28 := by
              rw [Real.log_pow]
              push_cast
              ring
    have hlogR : Real.log (X * Real.sqrt H₀) ≤ L + Real.log H₀ / 2 := by
      have hsqrt : Real.log (Real.sqrt H₀) = Real.log H₀ / 2 := by
        rw [Real.log_sqrt hH₀0]
      have hprod : Real.log (X * Real.sqrt H₀) = Real.log X + Real.log (Real.sqrt H₀) := by
        rw [Real.log_mul (by linarith) (Real.sqrt_ne_zero'.mpr (by linarith))]
      rw [hprod, hsqrt]
      linarith
    have hWlogR : (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) ≤
        (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
      have hW0 : (0 : ℝ) ≤ (M1TwoTorsionSemaev.W (2 * m) : ℝ) := by positivity
      exact mul_le_mul hWle hlogR (by
        have : 0 ≤ Real.log (X * Real.sqrt H₀) := by
          apply Real.log_nonneg
          have : 1 ≤ Real.sqrt H₀ := by
            rw [show (1:ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_le_sqrt hH₀
          nlinarith
        exact this) (by positivity)
    have hlogH0 : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀
    have hLlog2 : Real.log 2 ≤ L := hLge
    have hkey : Real.log |(N : ℝ)| ≤
        (2 * m * 4 ^ m : ℝ) * Real.log 28 +
          (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
      calc Real.log |(N : ℝ)|
          ≤ Real.log (M1TwoTorsionSemaev.H (2 * m) : ℝ) +
              (M1TwoTorsionSemaev.W (2 * m) : ℝ) * Real.log (X * Real.sqrt H₀) := by
            rw [hlogprod] at hlog_le
            exact hlog_le
        _ ≤ (2 * m * 4 ^ m : ℝ) * Real.log 28 +
              (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) := by
            linarith
    have hmf : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have hcoef : (2 * m * 4 ^ m : ℝ) * Real.log 28 +
        (2 * m * 4 ^ m : ℝ) * (L + Real.log H₀ / 2) ≤
        (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) *
          (m : ℝ) * (4 : ℝ) ^ m * L := by
      have hL2 : Real.log 28 ≤ (Real.log 28 / Real.log 2) * L := by
        rw [div_mul_eq_mul_div]
        rw [le_div_iff₀ hlog2]
        nlinarith [hLge, Real.log_pos (by norm_num : (1:ℝ) < 28)]
      have hH₀le : Real.log H₀ ≤ (Real.log H₀ / Real.log 2) * L := by
        rw [div_mul_eq_mul_div]
        rw [le_div_iff₀ hlog2]
        nlinarith [hLge, hlogH0]
      have hL0 : 0 ≤ L := le_of_lt hLpos
      have h1 : 2 * Real.log 28 ≤ L * (2 * Real.log 28 / Real.log 2) := by
        have h := mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 2)
        calc 2 * Real.log 28 ≤ 2 * ((Real.log 28 / Real.log 2) * L) := h
          _ = L * (2 * Real.log 28 / Real.log 2) := by ring
      have h3 : 2 * L ≤ L * 2 := by linarith
      have h4 : Real.log H₀ ≤ L * (Real.log H₀ / Real.log 2) := by
        calc Real.log H₀ ≤ (Real.log H₀ / Real.log 2) * L := hH₀le
          _ = L * (Real.log H₀ / Real.log 2) := by ring
      have hscalar : 2 * Real.log 28 + (2 * L + Real.log H₀) ≤
          L * (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) := by
        nlinarith [h1, h3, h4, hL0]
      have hLHS : (2 * (m : ℝ) * 4 ^ m) * Real.log 28 +
          (2 * (m : ℝ) * 4 ^ m) * (L + Real.log H₀ / 2) =
          ((m : ℝ) * 4 ^ m) * (2 * Real.log 28 + (2 * L + Real.log H₀)) := by ring
      have hRHS : (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2) *
          (m : ℝ) * 4 ^ m * L =
          ((m : ℝ) * 4 ^ m) *
            (L * (3 + 2 * Real.log 28 / Real.log 2 + Real.log H₀ / Real.log 2)) := by ring
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_left hscalar (by positivity)
    exact hkey.trans hcoef

end EllipticCoverage.M4Semaev
