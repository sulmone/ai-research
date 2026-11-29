import Step2.CostModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Step 2, phase B2: elementary asymptotics of `Λ`

* `Λ_mono`: `Λ` is monotone on `[16, ∞)` (DESIGN.md T10).
* `poly_le_exp_Λ`: every polynomial in `log N` is at most `exp(δ Λ(N))` eventually, for `δ > 0`.
* `bitLen_le_log`: `bit(N) ≤ 2 log N + 1`.
-/

namespace Step2

open Filter Topology Real

theorem log_ge_one_of_ge_three {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx)

theorem Λ_nonneg {N : ℕ} (hN : 3 ≤ N) : 0 ≤ Λ N := by
  have h1 : 1 ≤ Real.log N := log_ge_one_of_ge_three (by exact_mod_cast hN)
  have h2 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg h1
  unfold Λ
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h2 _)

theorem Λ_mono {a N : ℕ} (ha : 3 ≤ a) (h : a ≤ N) : Λ a ≤ Λ N := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (a : ℝ) ≤ N := by exact_mod_cast h
  have h1 : 1 ≤ Real.log a := log_ge_one_of_ge_three ha'
  have hlog : Real.log a ≤ Real.log N := Real.log_le_log (by linarith) haN
  have h2 : Real.log (Real.log a) ≤ Real.log (Real.log N) := Real.log_le_log (by linarith) hlog
  have h3 : 0 ≤ Real.log (Real.log a) := Real.log_nonneg h1
  unfold Λ
  apply mul_le_mul
  · exact Real.rpow_le_rpow (by linarith) hlog (by norm_num)
  · exact Real.rpow_le_rpow h3 h2 (by norm_num)
  · exact Real.rpow_nonneg h3 _
  · exact Real.rpow_nonneg (by linarith [hlog]) _

/-- `K (y³ + 1)^k ≤ exp(δ y)` for large real `y`. -/
theorem poly_le_exp_real (K : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, K * (y ^ 3 + 1) ^ k ≤ Real.exp (δ * y) := by
  have ho := (isLittleO_pow_exp_pos_mul_atTop (3 * k) hδ).bound
    (c := 1 / (|K| * 2 ^ k + 1)) (by positivity)
  filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.exp_pos _).le] at hy
  have hpow : (y ^ 3 + 1) ^ k ≤ 2 ^ k * y ^ (3 * k) := by
    rw [pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1:ℝ) ≤ y ^ 3 := one_le_pow₀ hy1
    nlinarith
  have hK : K * (y ^ 3 + 1) ^ k ≤ |K| * (2 ^ k * y ^ (3 * k)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg K))
  have hpos : 0 < |K| * 2 ^ k + 1 := by positivity
  calc K * (y ^ 3 + 1) ^ k ≤ |K| * (2 ^ k * y ^ (3 * k)) := hK
    _ = (|K| * 2 ^ k) * y ^ (3 * k) := by ring
    _ ≤ (|K| * 2 ^ k) * (1 / (|K| * 2 ^ k + 1) * Real.exp (δ * y)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (|K| * 2 ^ k) / (|K| * 2 ^ k + 1) * Real.exp (δ * y) := by ring
    _ ≤ 1 * Real.exp (δ * y) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [div_le_one hpos]; linarith
    _ = Real.exp (δ * y) := one_mul _

theorem tendsto_log_nat : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Eventually `(log N)^{1/3} ≤ Λ(N)`. -/
theorem cuberoot_le_Λ : ∀ᶠ N : ℕ in atTop, Real.log N ^ (1 / 3 : ℝ) ≤ Λ N := by
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (Real.exp 1)] with N hN
  have h1 : 1 ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  unfold Λ
  have : 1 ≤ Real.log (Real.log N) ^ (2 / 3 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have h0 : 0 ≤ Real.log N ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (le_trans (Real.exp_pos 1).le hN) _
  nlinarith

/-- Every polynomial in `log N` is eventually at most `exp(δ Λ(N))`. -/
theorem poly_le_exp_Λ (K : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K * (Real.log N + 1) ^ k ≤ Real.exp (δ * Λ N) := by
  have ht : Tendsto (fun N : ℕ => Real.log N ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_nat
  filter_upwards [ht.eventually (poly_le_exp_real K k hδ), cuberoot_le_Λ,
    tendsto_log_nat.eventually_ge_atTop 0] with N h1 h2 h3
  have hcube : (Real.log N ^ (1 / 3 : ℝ)) ^ 3 = Real.log N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]; norm_num
  rw [hcube] at h1
  exact le_trans h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hδ.le))

theorem bitLen_le_log {N : ℕ} (hN : 1 ≤ N) : (bitLen N : ℝ) ≤ 2 * Real.log N + 1 := by
  have hb : bitLen N = Nat.log 2 N + 1 := by
    show Nat.log2 N + 1 = _; rw [Nat.log2_eq_log_two]
  rw [hb]; push_cast
  have hp : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hl : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hp
  have h2 := Real.log_two_gt_d9
  have hL : 0 ≤ (Nat.log 2 N : ℝ) := by positivity
  nlinarith

end Step2
