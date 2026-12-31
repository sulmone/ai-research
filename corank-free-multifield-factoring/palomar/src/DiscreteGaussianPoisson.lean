module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteGaussianPoisson

open Finset

/-! ### 1. 1-Ancestor Orthogonal Projection Mean-Shift Cancellation -/

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- Cauchy–Schwarz inequality for finite-dimensional Euclidean vectors. -/
theorem cauchy_schwarz_fin {n : ℕ} (v1 vStar : Fin n → ℝ) :
    (dot v1 vStar) ^ 2 ≤ normSq v1 * normSq vStar := by
  have hnonneg : ∀ t : ℝ, 0 ≤ ∑ i : Fin n, (v1 i * t - vStar i) ^ 2 := by
    intro t
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexpand : ∀ t : ℝ,
      ∑ i : Fin n, (v1 i * t - vStar i) ^ 2
        = normSq v1 * t ^ 2 - 2 * dot v1 vStar * t + normSq vStar := by
    intro t
    have h1 : ∑ i : Fin n, (v1 i * t - vStar i) ^ 2
        = ∑ i : Fin n, ((v1 i * v1 i * t ^ 2 - 2 * (v1 i * vStar i) * t) + vStar i * vStar i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin n, v1 i * v1 i * t ^ 2 = (∑ i : Fin n, v1 i * v1 i) * t ^ 2 := by
      rw [Finset.sum_mul]
    have h3 : ∑ i : Fin n, 2 * (v1 i * vStar i) * t = 2 * (∑ i : Fin n, v1 i * vStar i) * t := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h2, h3]
    unfold normSq dot
    ring
  by_cases hpos : 0 < normSq v1
  · have h := hnonneg (dot v1 vStar / normSq v1)
    rw [hexpand] at h
    have _hne : normSq v1 ≠ 0 := ne_of_gt hpos
    have hmul : 0 ≤ normSq v1 * (normSq v1 * (dot v1 vStar / normSq v1) ^ 2
        - 2 * dot v1 vStar * (dot v1 vStar / normSq v1) + normSq vStar) :=
      mul_nonneg (le_of_lt hpos) h
    have hsimp : normSq v1 * (normSq v1 * (dot v1 vStar / normSq v1) ^ 2
        - 2 * dot v1 vStar * (dot v1 vStar / normSq v1) + normSq vStar)
        = normSq v1 * normSq vStar - (dot v1 vStar) ^ 2 := by
      field_simp
      ring
    rw [hsimp] at hmul
    linarith
  · have hle : normSq v1 ≤ 0 := le_of_not_gt hpos
    have hge : 0 ≤ normSq v1 := by
      unfold normSq dot
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hzero : normSq v1 = 0 := le_antisymm hle hge
    have hdot0 : dot v1 vStar = 0 := by
      have hsum0 : ∑ i : Fin n, v1 i * v1 i = 0 := hzero
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), v1 i * v1 i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hsum0
      have hv1 : ∀ i, v1 i = 0 := by
        intro i
        have := hterm i (Finset.mem_univ i)
        nlinarith [sq_nonneg (v1 i)]
      unfold dot
      apply Finset.sum_eq_zero
      intro i _
      rw [hv1 i]
      ring
    rw [hdot0, hzero]
    norm_num

/-- Conditional mean-shift cancellation: the `√(normSq vStar)` factor cancels identically. -/
theorem conditional_mean_shift_cancel {n : ℕ} (vStar v1 : Fin n → ℝ)
    (hStar Λ0 σZ : ℝ)
    (hpos : 0 < normSq vStar) (hΛ0 : 0 ≤ Λ0) (hσZ : 0 ≤ σZ)
    (hh : |hStar| ≤ Λ0 * σZ * Real.sqrt (normSq vStar)) :
    |hStar * (dot v1 vStar / normSq vStar)| ≤ Λ0 * σZ * Real.sqrt (normSq v1) := by
  have hsqrt_pos : 0 < Real.sqrt (normSq vStar) := Real.sqrt_pos.mpr hpos
  have hsqrt_sq : Real.sqrt (normSq vStar) ^ 2 = normSq vStar := Real.sq_sqrt (le_of_lt hpos)
  have hsqrt_nn : 0 ≤ Real.sqrt (normSq vStar) := le_of_lt hsqrt_pos
  have hLHS : |hStar * (dot v1 vStar / normSq vStar)|
      = |hStar| * |dot v1 vStar| / normSq vStar := by
    rw [abs_mul, abs_div, abs_of_pos hpos]
    ring
  rw [hLHS]
  have hcs := cauchy_schwarz_fin v1 vStar
  have hdot_abs : |dot v1 vStar| ≤ Real.sqrt (normSq v1) * Real.sqrt (normSq vStar) := by
    have h1 : (|dot v1 vStar|) ^ 2 ≤ (Real.sqrt (normSq v1) * Real.sqrt (normSq vStar)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by
        unfold normSq dot
        exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)), hsqrt_sq]
      exact hcs
    have h2 : 0 ≤ Real.sqrt (normSq v1) * Real.sqrt (normSq vStar) :=
      mul_nonneg (Real.sqrt_nonneg _) hsqrt_nn
    nlinarith [abs_nonneg (dot v1 vStar), h1, h2]
  have hnum : |hStar| * |dot v1 vStar|
      ≤ (Λ0 * σZ * Real.sqrt (normSq vStar)) * (Real.sqrt (normSq v1) * Real.sqrt (normSq vStar)) := by
    apply mul_le_mul hh hdot_abs (abs_nonneg _) (by positivity)
  have hdiv : |hStar| * |dot v1 vStar| / normSq vStar
      ≤ (Λ0 * σZ * Real.sqrt (normSq vStar)) * (Real.sqrt (normSq v1) * Real.sqrt (normSq vStar))
          / normSq vStar :=
    div_le_div_of_nonneg_right hnum (le_of_lt hpos)
  refine le_trans hdiv ?_
  have _hne : normSq vStar ≠ 0 := ne_of_gt hpos
  have hsimp : (Λ0 * σZ * Real.sqrt (normSq vStar)) * (Real.sqrt (normSq v1) * Real.sqrt (normSq vStar))
      / normSq vStar = Λ0 * σZ * Real.sqrt (normSq v1) := by
    field_simp
    rw [hsqrt_sq]
    ring
  rw [hsimp]

/-! ### 2. Clipped Box Union Bound -/

/-- Sum of coordinate probabilities bounded by `d * ε`. -/
theorem sum_clip_prob_le {d : ℕ} (p : Fin d → ℝ) (ε : ℝ)
    (_hp : ∀ i, 0 ≤ p i) (hε : ∀ i, p i ≤ ε) :
    ∑ i : Fin d, p i ≤ (d : ℝ) * ε := by
  calc ∑ i : Fin d, p i ≤ ∑ _i : Fin d, ε := Finset.sum_le_sum (fun i _ => hε i)
    _ = (d : ℝ) * ε := by simp

/-- If `d * ε ≤ δ`, the clipped sum is at most `δ`. -/
theorem sum_clip_prob_le_delta {d : ℕ} (p : Fin d → ℝ) (ε δ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hε : ∀ i, p i ≤ ε) (hδ : (d : ℝ) * ε ≤ δ) :
    ∑ i : Fin d, p i ≤ δ :=
  le_trans (sum_clip_prob_le p ε hp hε) hδ

/-! ### 3. Mandatory `y0`-Smooth Content Invariance -/

/-- `n` is `y0`-smooth: every prime divisor of `n` is at most `y0`. -/
def IsSmooth (y0 n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y0

/-- Smoothness is multiplicative for nonzero naturals. -/
theorem isSmooth_mul_iff {y0 t u : ℕ} (_ht : t ≠ 0) (_hu : u ≠ 0) :
    IsSmooth y0 (t * u) ↔ IsSmooth y0 t ∧ IsSmooth y0 u := by
  constructor
  · intro h
    exact ⟨fun p hp hpt => h p hp (dvd_mul_of_dvd_left hpt u),
           fun p hp hpu => h p hp (dvd_mul_of_dvd_right hpu t)⟩
  · rintro ⟨hts, hus⟩ p hp hpdiv
    rcases (Nat.Prime.dvd_mul hp).mp hpdiv with hpt | hpu
    · exact hts p hp hpt
    · exact hus p hp hpu

/-- Mandatory smooth-content invariance: multiplying by a nonzero `y0`-smooth `t`
preserves `y0`-smoothness of `u`. -/
theorem mandatory_smooth_content_invariance {y0 t u : ℕ}
    (ht0 : IsSmooth y0 t) (ht : t ≠ 0) (hu : u ≠ 0) :
    IsSmooth y0 (t * u) ↔ IsSmooth y0 u := by
  rw [isSmooth_mul_iff ht hu]
  exact ⟨fun h => h.2, fun h => ⟨ht0, h⟩⟩

/-! ### 4. Geometric Poisson Tail Majorant -/

/-- Partial geometric series bound: `∑_{k<N} r^{k+1} ≤ r/(1-r)` for `0 ≤ r < 1`. -/
theorem geometric_tail_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hclosed : (1 - r) * ∑ k ∈ Finset.range N, r ^ (k + 1) = r - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpow : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  have hle : (1 - r) * ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r := by
    rw [hclosed]
    linarith
  rw [le_div_iff₀ h1r]
  linarith

end DiscreteGaussianPoisson

#print axioms DiscreteGaussianPoisson.cauchy_schwarz_fin
#print axioms DiscreteGaussianPoisson.conditional_mean_shift_cancel
#print axioms DiscreteGaussianPoisson.sum_clip_prob_le
#print axioms DiscreteGaussianPoisson.sum_clip_prob_le_delta
#print axioms DiscreteGaussianPoisson.isSmooth_mul_iff
#print axioms DiscreteGaussianPoisson.mandatory_smooth_content_invariance
#print axioms DiscreteGaussianPoisson.geometric_tail_bound
