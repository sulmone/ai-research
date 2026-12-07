module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace DLP.Engine

/-- The exponent scale, with the logarithm in base two. -/
noncomputable def rate (b : ℝ) : ℝ := b / Real.sqrt (Real.logb 2 b)

private theorem log_ge_one {b : ℝ} (hb : 2 ≤ b) : 1 ≤ Real.logb 2 b := by
  calc _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
       _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hb

theorem rate_pos {b : ℝ} (hb : 2 ≤ b) : 0 < rate b := by
  unfold rate
  exact div_pos (by linarith) (Real.sqrt_pos.2 (by have := log_ge_one hb; linarith))

/-- A single envelope for the sublinear powers and logarithms in the cost. -/
theorem log_cost_le :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℝ, 2 ≤ b →
      b ^ (399 / 400 : ℝ) * Real.logb 2 b ≤ A * rate b := by
  let d : ℝ := 1 / 800
  let k : ℝ := 1 / (d * Real.log 2)
  have hd : 0 < d := by norm_num [d]
  have hk : 0 < k := div_pos one_pos (mul_pos hd (Real.log_pos (by norm_num)))
  refine ⟨k ^ 2, by positivity, fun b hb => ?_⟩
  have hb0 : 0 < b := by linarith
  have hlog := log_ge_one hb
  have hs : Real.sqrt (Real.logb 2 b) ≤ Real.logb 2 b := by
    have hsq := Real.sq_sqrt (show 0 ≤ Real.logb 2 b by linarith)
    nlinarith [Real.sqrt_nonneg (Real.logb 2 b)]
  have hlogUp : Real.logb 2 b ≤ k * b ^ d := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hb0 d)
    rw [Real.log_rpow hb0] at h
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    dsimp [k]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    exact (le_div_iff₀ hd).2 (by linarith)
  have hp : b ^ (399 / 400 : ℝ) * b ^ d * b ^ d = b := by
    rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
    norm_num [d]
  unfold rate
  rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < Real.logb 2 b))]
  calc
    _ ≤ b ^ (399 / 400 : ℝ) * (k * b ^ d) * (k * b ^ d) := by
      gcongr
      exact hs.trans hlogUp
    _ = k ^ 2 * (b ^ (399 / 400 : ℝ) * b ^ d * b ^ d) := by ring
    _ = _ := by rw [hp]

theorem log_one_le {b : ℝ} (hb : 2 ≤ b) : 1 ≤ Real.logb 2 b := log_ge_one hb

theorem log_polynomial {b y : ℝ} {p : ℕ} (hb : 2 ≤ b) (hy : 0 < y)
    (h : y ≤ b ^ p) : Real.logb 2 y ≤ (p : ℝ) * Real.logb 2 b := by
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hy h
  rwa [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < b)] at hlog

theorem power_bound {b k : ℝ} {i j : ℕ} (_hb : 0 ≤ b) (hk : 0 ≤ k) (hj : j ≠ 0)
    (h : k ^ j ≤ b) : k ^ i ≤ b ^ ((i : ℝ) / j) := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have h' := Real.rpow_le_rpow (pow_nonneg hk _) h
    (show 0 ≤ (i : ℝ) / j by positivity)
  rw [← Real.rpow_natCast k j, ← Real.rpow_mul hk] at h'
  have he : (j : ℝ) * (i / j) = i := by field_simp
  rwa [he, Real.rpow_natCast] at h'

theorem inv_power_bound {b k : ℝ} (hb : 0 < b) (hk : 0 < k)
    (h : b ≤ k ^ 400) : b / k ≤ b ^ (399 / 400 : ℝ) := by
  have h' := Real.rpow_le_rpow hb.le h (by norm_num : 0 ≤ (1 / 400 : ℝ))
  rw [← Real.rpow_natCast k 400, ← Real.rpow_mul hk.le] at h'
  norm_num at h'
  apply (div_le_iff₀ hk).2
  calc
    b = b ^ (399 / 400 : ℝ) * b ^ (1 / 400 : ℝ) := by
      rw [← Real.rpow_add hb]
      norm_num
    _ ≤ _ := by gcongr

/-- A linear change of size parameter preserves the exponent scale. -/
theorem rate_rescale (A : ℝ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ n b : ℝ, 2 ≤ n → 2 ≤ b → n ≤ A * b →
      rate n ≤ D * rate b := by
  obtain ⟨a, ha, hlog⟩ := log_cost_le
  refine ⟨a + 2 * A, by positivity, fun n b hn hb hnB => ?_⟩
  have hn0 : 0 < n := by linarith
  have hb0 : 0 < b := by linarith
  have hp := rate_pos hb
  have hs : 1 ≤ Real.sqrt (Real.logb 2 n) := by
    simpa using Real.sqrt_le_sqrt (log_ge_one hn)
  have hbS : 0 < Real.sqrt (Real.logb 2 b) := Real.sqrt_pos.2 (by have := log_ge_one hb; linarith)
  by_cases h : b ≤ n ^ 2
  · have hlogn := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hb0 h
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hn0] at hlogn
    have hs' : Real.sqrt (Real.logb 2 b) ≤ 2 * Real.sqrt (Real.logb 2 n) := by
      calc
        _ ≤ Real.sqrt (4 * Real.logb 2 n) := Real.sqrt_le_sqrt (by
          have := log_ge_one hn
          norm_num at hlogn
          linarith)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hh : rate n ≤ (2 * A) * rate b := by
      unfold rate
      rw [mul_div_assoc']
      apply (div_le_div_iff₀ (by linarith : 0 < Real.sqrt (Real.logb 2 n)) hbS).2
      calc
        _ ≤ n * (2 * Real.sqrt (Real.logb 2 n)) := by gcongr
        _ ≤ A * b * (2 * Real.sqrt (Real.logb 2 n)) := by gcongr
        _ = _ := by ring
    exact hh.trans (by gcongr; linarith)
  · -- If n² is below b, n lies below the square root of b.
    have hpow : n ≤ b ^ (1 / 2 : ℝ) := by
      by_contra! hh
      have hh' : (b ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ n ^ 2 := by gcongr
      rw [← Real.rpow_mul_natCast hb0.le] at hh'
      norm_num at hh'
      exact h hh'
    calc
      rate n ≤ n := div_le_self hn0.le hs
      _ ≤ b ^ (1 / 2 : ℝ) := hpow
      _ ≤ b ^ (399 / 400 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ b ^ (399 / 400 : ℝ) * Real.logb 2 b := le_mul_of_one_le_right (by positivity) (log_ge_one hb)
      _ ≤ a * rate b := hlog b hb
      _ ≤ _ := by gcongr; linarith

/-- Products, sums, and fixed powers in the host simulation preserve the rate. -/
theorem host_cost_le (q : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ A : ℝ, 0 < A ∧ ∀ (b : ℝ), 2 ≤ b → ∀ (len T S : ℕ),
      (len : ℝ) ≤ (2 : ℝ) ^ (a * rate b) →
      (T : ℝ) ≤ (2 : ℝ) ^ (a * rate b) →
      (S : ℝ) ≤ (2 : ℝ) ^ (a * rate b) →
      ((q * (T + 1) * (len + S + 1) ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (A * rate b) := by
  obtain ⟨k, hk, h⟩ := log_cost_le
  have hrate (b : ℝ) (hb : 2 ≤ b) : 1 ≤ k * rate b := by
    have h1 := Real.one_le_rpow (show 1 ≤ b by linarith) (by norm_num : 0 ≤ (399 / 400 : ℝ))
    nlinarith [mul_le_mul h1 (log_ge_one hb) (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ b ^ (399 / 400 : ℝ)), h b hb]
  refine ⟨(q + 1) * (a + 2 * k) + (q + 1) * k, by positivity, fun b hb len T S hlen hT hS => ?_⟩
  let m := (2 : ℝ) ^ (a * rate b)
  have hm : 1 ≤ m := Real.one_le_rpow (by norm_num) (mul_nonneg ha (rate_pos hb).le)
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ ((q + 1) * k * rate b) := by
    calc
      _ ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      _ = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hrate b hb])
  have hbase : 4 * m ≤ (2 : ℝ) ^ ((a + 2 * k) * rate b) := by
    dsimp [m]
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hrate b hb])
  push_cast
  calc
    _ ≤ (q : ℝ) * ((2 : ℝ) ^ ((a + 2 * k) * rate b)) ^ (q + 1) := by
      rw [pow_succ']
      have h₁ : (T : ℝ) + 1 ≤ (2 : ℝ) ^ ((a + 2 * k) * rate b) := by
        exact (show (T : ℝ) + 1 ≤ 4 * m by linarith [show (T : ℝ) ≤ m from hT]).trans hbase
      have h₂ : (len : ℝ) + S + 1 ≤ (2 : ℝ) ^ ((a + 2 * k) * rate b) := by
        exact (show (len : ℝ) + S + 1 ≤ 4 * m by
          linarith [show (len : ℝ) ≤ m from hlen, show (S : ℝ) ≤ m from hS]).trans hbase
      rw [← mul_assoc]
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring)

end DLP.Engine
