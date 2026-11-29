import ScaleCosts

/-! Uniform parameter facts used by (A.2), the low-frequency bound and the tuple bound. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Six

/-- Basic uniform sizes of the parameters on a compact λ interval. -/
theorem paramBasic {lo hi : ℝ} (hlo : 0 < lo) (hrange : lo ≤ hi) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
      3 < X ∧ 1 ≤ d X ∧ 1 ≤ k X lam ∧ (k X lam : ℝ) ≤ K * Real.sqrt (Real.log X) ∧
      Real.log X / 2 ≤ L X ∧ L X ≤ Real.log X ∧
      Real.sqrt (Real.log X) / (2 * K) ≤ a X lam ∧ 0 < scale X := by
  obtain ⟨K, hK, h⟩ := factorialAndScale (θ := 1/2) (A := 1) (C := 1) hlo hrange
    (by norm_num) (by norm_num) one_pos one_pos
  refine ⟨K, hK, ?_⟩
  have hd : Tendsto d atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h 1 one_pos, eventually_gt_atTop (16 : ℝ), hd.eventually_ge_atTop 1]
    with X hX hX16 hd1 lam hlam
  obtain ⟨hk0, -, hall⟩ := hX
  obtain ⟨hmono, -, -⟩ := hall lam hlam
  have hX0 : 0 < X := by linarith
  have hlog : Real.log 4 ≤ Real.log X / 2 := by
    have h16 : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by norm_num) hX16.le
    linarith
  have hlog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log X := by linarith
  have hL : L X = Real.log X - Real.log 2 := Real.log_div hX0.ne' (by norm_num)
  have hdpos : 0 < d X := by linarith
  have hsc : 0 < scale X := Real.sqrt_pos.mpr (mul_pos hb hdpos)
  have hl : 0 < lam := hlo.trans_le hlam.1
  have hLpos : 0 < L X := by rw [hL]; linarith
  have hk1 : 1 ≤ k X lam := by
    unfold k
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < (1 + 2 / d X) * L X / Real.log (y X lam) := by
      unfold y; rw [Real.log_exp]; positivity
    linarith
  have hkK : (k X lam : ℝ) ≤ K * Real.sqrt (Real.log X) := by
    refine le_trans ?_ hk0
    exact_mod_cast Nat.le_succ_of_le hmono
  have hkpos : (0:ℝ) < k X lam := by exact_mod_cast hk1
  refine ⟨by linarith, hd1, hk1, hkK, by rw [hL]; linarith, by rw [hL]; linarith, ?_, hsc⟩
  unfold a
  rw [div_le_div_iff₀ (by positivity) hkpos]
  have hs : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hb.le
  have hL2 : Real.log X / 2 ≤ L X := by rw [hL]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hkK hs]

/-- Pull an eventual statement in ℓ = log X back to X. -/
theorem eventually_logX {P : ℝ → Prop} (h : ∀ᶠ l : ℝ in atTop, P l) :
    ∀ᶠ X : ℝ in atTop, P (Real.log X) := Real.tendsto_log_atTop.eventually h

/-- log l is eventually below any positive multiple of √l. -/
theorem log_le_sqrt (c : ℝ) (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, Real.log l ≤ c * Real.sqrt l := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with l hl h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hl
  exact hl

/-- t_X = √(log X log log X) is eventually below any positive multiple of log X. -/
theorem scale_le (η : ℝ) (hη : 0 < η) : ∀ᶠ X : ℝ in atTop, scale X ≤ η * Real.log X := by
  have h := eventually_logX ((log_le_sqrt (η ^ 2) (by positivity)).and (eventually_ge_atTop 1))
  filter_upwards [h] with X ⟨hl, h1⟩
  have hb : 0 ≤ Real.log X := by linarith
  have hs : Real.sqrt (Real.log X) ≤ Real.log X := Real.sqrt_le_self_iff.mpr (Or.inr h1)
  unfold scale
  rw [Real.sqrt_le_left (by positivity)]
  calc Real.log X * Real.log (Real.log X) ≤ Real.log X * (η ^ 2 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ hb
        exact hl.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by ring

/-- Constant, √l and √l·log l terms are eventually below any positive multiple of l. -/
theorem small_terms (c₀ c₁ c₂ η : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, c₀ + c₁ * Real.sqrt l + c₂ * (Real.sqrt l * Real.log l) ≤ η * l := by
  have h1 := log_le_sqrt (η / (3 * (|c₂| + 1))) (by positivity)
  have h2 := Real.tendsto_sqrt_atTop.eventually_ge_atTop (3 * (|c₁| + 1) / η)
  filter_upwards [h1, h2, eventually_ge_atTop (3 * (|c₀| + 1) / η), eventually_ge_atTop 1]
    with l hl hs hl0 h1l
  have hsq : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have hlog0 : 0 ≤ Real.log l := Real.log_nonneg h1l
  have t0 : c₀ ≤ η * l / 3 := by
    have := (div_le_iff₀ hη).mp hl0
    linarith only [this, le_abs_self c₀]
  have t1 : c₁ * Real.sqrt l ≤ η * l / 3 := by
    have h := (div_le_iff₀ hη).mp hs
    have e1 : c₁ * Real.sqrt l ≤ (|c₁| + 1) * Real.sqrt l :=
      mul_le_mul_of_nonneg_right (by linarith only [le_abs_self c₁]) hs0
    have e2 : 3 * (|c₁| + 1) * Real.sqrt l ≤ Real.sqrt l * η * Real.sqrt l :=
      mul_le_mul_of_nonneg_right h hs0
    have e3 : Real.sqrt l * η * Real.sqrt l = η * l := by
      rw [mul_comm (Real.sqrt l) η, mul_assoc, hsq]
    linarith only [e1, e2, e3]
  have t2 : c₂ * (Real.sqrt l * Real.log l) ≤ η * l / 3 := by
    have hp : 0 ≤ Real.sqrt l * Real.log l := mul_nonneg hs0 hlog0
    have e1 : c₂ * (Real.sqrt l * Real.log l) ≤ (|c₂| + 1) * (Real.sqrt l * Real.log l) :=
      mul_le_mul_of_nonneg_right (by linarith only [le_abs_self c₂]) hp
    have e2 : Real.sqrt l * Real.log l ≤ Real.sqrt l * (η / (3 * (|c₂| + 1)) * Real.sqrt l) :=
      mul_le_mul_of_nonneg_left hl hs0
    have e3 : (|c₂| + 1) * (Real.sqrt l * (η / (3 * (|c₂| + 1)) * Real.sqrt l)) =
        η * (Real.sqrt l * Real.sqrt l) / 3 := by
      field_simp
    rw [hsq] at e3
    have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ |c₂| + 1)
    linarith only [e1, e3, e4]
  linarith only [t0, t1, t2]

/-- A constant plus a multiple of log l is eventually below any positive multiple of √l. -/
theorem log_small (c₀ c₁ η : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, c₀ + c₁ * Real.log l ≤ η * Real.sqrt l := by
  have h1 := log_le_sqrt (η / (2 * (|c₁| + 1))) (by positivity)
  have h2 := Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * (|c₀| + 1) / η)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with l hl hs h1l
  have hlog0 : 0 ≤ Real.log l := Real.log_nonneg h1l
  have t0 : c₀ ≤ η * Real.sqrt l / 2 := by
    have := (div_le_iff₀ hη).mp hs
    linarith only [this, le_abs_self c₀]
  have t1 : c₁ * Real.log l ≤ η * Real.sqrt l / 2 := by
    have e1 : c₁ * Real.log l ≤ (|c₁| + 1) * Real.log l :=
      mul_le_mul_of_nonneg_right (by linarith only [le_abs_self c₁]) hlog0
    have e2 := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ |c₁| + 1)
    have e3 : (|c₁| + 1) * (η / (2 * (|c₁| + 1)) * Real.sqrt l) = η * Real.sqrt l / 2 := by
      field_simp
    linarith only [e1, e2, e3]
  linarith only [t0, t1]

end Six
