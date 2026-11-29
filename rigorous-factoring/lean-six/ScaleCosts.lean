import Parameters

noncomputable section
open Set Filter
open scoped Topology
namespace Six

/-- The count after paying for the kernel, tuple multiplicity and prime weights. -/
def rawCount (X lam θ A C : ℝ) : ℝ :=
  A * (X * δ X θ / (w X lam * Real.sqrt (k X lam) * (k X lam).factorial)) *
    (w X lam / (C * a X lam)) ^ k X lam

/-- q is the scale of the tuple length before division by λ. Eventually t_X = q d. -/
private def q (X : ℝ) := Real.sqrt (Real.log X / d X)
private def correction (X : ℝ) := (1 + 2 / d X) * (1 - Real.log 2 / Real.log X)

private theorem d_atTop : Tendsto d atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem q_atTop : Tendsto q atTop atTop := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h' : Tendsto (fun X => d X / Real.log X) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h, ?_⟩
    filter_upwards [d_atTop.eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_gt_atTop 0]
      with X hd hL using div_pos hd hL
  unfold q
  simpa [q, Function.comp_def] using Real.tendsto_sqrt_atTop.comp h'.inv_tendsto_nhdsGT_zero

private theorem correction_lim : Tendsto correction atTop (𝓝 1) := by
  have h₁ := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop d_atTop
  have h₂ := (tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop
  unfold correction
  simpa [correction] using (h₁.const_add 1).mul (h₂.const_sub 1)

private theorem scale_ident {X : ℝ} (hb : 0 < Real.log X) (hd : 0 < d X) :
    scale X = q X * d X ∧ Real.log X = scale X * q X := by
  unfold scale q
  change √(Real.log X * d X) = _ ∧ _ = √(Real.log X * d X) * _
  rw [Real.sqrt_mul hb.le, Real.sqrt_div hb.le]
  have h := Real.sq_sqrt hd.le
  have h' := Real.sq_sqrt hb.le
  have hn := (Real.sqrt_pos.mpr hd).ne'
  constructor <;> field_simp <;> nlinarith

private theorem ceil_interval {X lam : ℝ} (hX : 0 < X) (hb : 0 < Real.log X)
    (hd : 0 < d X) (hg : 0 < correction X) (hl : 0 < lam) :
    let v := correction X * q X / lam
    v ≤ (k X lam : ℝ) ∧ (k X lam : ℝ) < v + 1 := by
  have ht : 0 < scale X := Real.sqrt_pos.mpr (mul_pos hb hd)
  have hq : 0 < q X := Real.sqrt_pos.mpr (div_pos hb hd)
  have hbq := (scale_ident hb hd).2
  have hid : (1 + 2 / d X) * L X / Real.log (y X lam) = correction X * q X / lam := by
    simp only [L, Real.log_div hX.ne' (by norm_num : (2 : ℝ) ≠ 0), y, Real.log_exp, correction]
    field_simp
    rw [hbq]
    ring
  unfold k
  rw [hid]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩


/-- Bound log(k!) by k log(k), and use w√k ≤ log X. The resulting loss
has one term of order k d/2, and all other terms are of smaller order. -/
private theorem rawCount_bound {X lam θ A C K F : ℝ} (hX : 2 < X)
    (hd : 1 ≤ d X) (hA : 0 < A) (hC : 0 < C) (hK : 0 < K)
    (hk : 0 < k X lam) (hkmax : (k X lam : ℝ) ≤ K * √(Real.log X))
    (hloss : Real.log (64 / A) + d X + (k X lam : ℝ) *
      (d X / 2 + Real.log K + Real.log (C * d X)) ≤ F) :
    X ^ θ * Real.exp (-F) ≤ rawCount X lam θ A C := by
  let n := k X lam
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hk
  have hn0 : 0 < (n : ℝ) := by linarith
  have hb : 0 < Real.log X := Real.log_pos (by linarith)
  have hL : 0 < L X := Real.log_pos (by linarith : 1 < X / 2)
  have hL' : L X ≤ Real.log X := Real.log_le_log (by linarith : 0 < X / 2) (by linarith)
  have ha : 0 < a X lam := div_pos hL hn0
  have hw : 0 < w X lam := div_pos ha (by linarith)
  have hd' : 0 < d X := by linarith
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hwidth : w X lam * √(n : ℝ) ≤ Real.log X := by
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hn)
    calc
      _ ≤ w X lam * (n : ℝ) := mul_le_mul_of_nonneg_left hs hw.le
      _ ≤ a X lam * (n : ℝ) := mul_le_mul_of_nonneg_right (div_le_self ha.le hd) hn0.le
      _ = L X := div_mul_cancel₀ _ hn0.ne'
      _ ≤ _ := hL'
  have hln : Real.log (n : ℝ) ≤ d X / 2 + Real.log K := by
    have := Real.log_le_log hn0 hkmax
    rwa [Real.log_mul hK.ne' (Real.sqrt_pos.mpr hb).ne', Real.log_sqrt hb.le, add_comm] at this
  have hfact : Real.log (n.factorial : ℝ) ≤ n * Real.log (n : ℝ) := by
    have hh : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
    simpa only [Real.log_pow] using Real.log_le_log hfac hh
  have hW := Real.log_le_log (mul_pos hw (Real.sqrt_pos.mpr hn0)) hwidth
  have hpow : X * δ X θ = X ^ θ / 64 := by
    unfold δ
    rw [← mul_div_assoc, mul_comm X, ← Real.rpow_add_one (by linarith : X ≠ 0)]
    ring_nf
  have hratio : w X lam / (C * a X lam) = (C * d X)⁻¹ := by
    unfold w
    field_simp
  unfold rawCount
  rw [hpow, hratio]
  change X ^ θ * Real.exp (-F) ≤
    A * (X ^ θ / 64 / (w X lam * √(n : ℝ) * n.factorial)) * (C * d X)⁻¹ ^ n
  have hxpow := Real.rpow_pos_of_pos (show 0 < X by linarith) θ
  have hnroot := Real.sqrt_pos.mpr hn0
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hxpow.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hA.ne' (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div hxpow.ne' (by norm_num),
    Real.log_mul (by positivity) hfac.ne', Real.log_pow, Real.log_inv]
  rw [Real.log_div (by norm_num) hA.ne'] at hloss
  change Real.log (w X lam * √(n : ℝ)) ≤ d X at hW
  change Real.log 64 - Real.log A + d X +
      (n : ℝ) * (d X / 2 + Real.log K + Real.log (C * d X)) ≤ F at hloss
  nlinarith [mul_le_mul_of_nonneg_left hln hn0.le]


/-- The upper endpoint absorbs at most one rounding unit, uniformly over λ ≤ hi. -/
private def upper (hi X : ℝ) := correction X + hi / q X
private def unitLoss (K C X : ℝ) := 1 / 2 + (Real.log K + Real.log C + Real.log (d X)) / d X

private theorem upper_lim (hi : ℝ) : Tendsto (upper hi) atTop (𝓝 1) := by
  unfold upper
  simpa using correction_lim.add ((tendsto_const_nhds (x := hi)).div_atTop q_atTop)

private theorem unitLoss_lim (K C : ℝ) : Tendsto (unitLoss K C) atTop (𝓝 (1 / 2)) := by
  unfold unitLoss
  have hc := (tendsto_const_nhds (x := Real.log K + Real.log C)).div_atTop d_atTop
  have hg := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp d_atTop
  simpa [Function.comp_def, add_div] using (hc.add hg).const_add (1 / 2 : ℝ)

set_option linter.unusedVariables false in
/-- The ceiling and factorial losses, uniformly over the compact parameter interval. -/
theorem factorialAndScale {lo hi θ A C : ℝ} (hlo : 0 < lo) (hrange : lo ≤ hi)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ((k X lo + 1 : ℕ) : ℝ) ≤ K * Real.sqrt (Real.log X) ∧
      ((k X lo + 1 : ℕ) : ℝ) ≤ X ^ ε ∧
      ∀ lam ∈ Icc lo hi, k X lam ≤ k X lo ∧
        |(k X lam : ℝ) / (Real.log X / Real.log (y X lam)) - 1| ≤ ε ∧
        X ^ θ * Real.exp (-(1 / (2 * lam) + ε) * scale X) ≤ rawCount X lam θ A C := by
  let K := 2 / lo + 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε
  -- The two factors tend to 1 and 1/2. Since λ ≥ lo, the error stays uniform.
  have hproduct := (upper_lim hi).mul (unitLoss_lim K C)
  have hprod := hproduct.eventually_lt_const (show (1:ℝ) * (1/2) < 1/2 + ε/2 * lo by nlinarith [mul_pos hε hlo])
  have hsmall : Tendsto (fun X : ℝ => (Real.log (64/A) / d X + 1) / q X) atTop (𝓝 0) :=
    (((tendsto_const_nhds (x := Real.log (64/A))).div_atTop d_atTop).add_const 1).div_atTop q_atTop
  have hrpow := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.const_mul K
  have hpow := hrpow.eventually_lt_const (show K * 0 < 1 by simp)
  filter_upwards [eventually_gt_atTop (2 : ℝ), d_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, correction_lim.eventually_const_lt zero_lt_one,
    correction_lim.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    correction_lim.eventually_const_lt (show 1-ε < 1 by linarith),
    (upper_lim hi).eventually_lt_const (show 1 < 1+ε by linarith), hprod,
    (unitLoss_lim K C).eventually_const_lt (show 0 < (1/2 : ℝ) by norm_num),
    hsmall.eventually_lt_const (half_pos hε), hpow] with X hX hd hb hg hg' hgl hgu hprod hu hsm hpw
  have hXpos : 0 < X := by linarith
  have hdpos : 0 < d X := by linarith
  have hbpos : 0 < Real.log X := by linarith
  have hq : 0 < q X := Real.sqrt_pos.mpr (div_pos hbpos hdpos)
  have ht : 0 < scale X := Real.sqrt_pos.mpr (mul_pos hbpos hdpos)
  obtain ⟨htq, hbq⟩ := scale_ident hbpos hdpos
  have hqle : q X ≤ √(Real.log X) := Real.sqrt_le_sqrt (div_le_self hbpos.le hd)
  have hroot : 1 ≤ √(Real.log X) := by simpa using Real.sqrt_le_sqrt hb
  have hceil := ceil_interval hXpos hbpos hdpos hg hlo
  have hn0 : ((k X lo + 1 : ℕ) : ℝ) ≤ K * √(Real.log X) := by
    push_cast
    dsimp [K]
    have H : correction X * q X / lo ≤ (2 / lo) * √(Real.log X) := by
      rw [div_mul_eq_mul_div]
      gcongr
    nlinarith [hceil.2]
  refine ⟨hn0, hn0.trans ?_, ?_⟩
  · have hp : 0 < X ^ ε := Real.rpow_pos_of_pos hXpos _
    change K * (Real.log X / X ^ ε) < 1 at hpw
    rw [← mul_div_assoc, div_lt_iff₀ hp, one_mul] at hpw
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hb)) hK.le).trans hpw.le
  intro lam hlam
  have hl := hlo.trans_le hlam.1
  have hmono : k X lam ≤ k X lo := by
    unfold k y
    simp only [Real.log_exp]
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.log_nonneg (by linarith : 1 ≤ X/2)))
      (mul_pos hlo ht) (mul_le_mul_of_nonneg_right hlam.1 ht.le)
  obtain ⟨hlow, hceil'⟩ := ceil_interval hXpos hbpos hdpos hg hl
  have hkpos : 0 < k X lam := by
    have : (0:ℝ) < (k X lam : ℝ) := (div_pos (mul_pos hg hq) hl).trans_le hlow
    exact_mod_cast this
  -- After multiplying by λ, the ceiling contributes at most hi.
  have hupper : (k X lam : ℝ) * lam ≤ upper hi X * q X := by
    have hh := (lt_div_iff₀ hl).mp (show (k X lam : ℝ) - 1 < correction X * q X / lam by linarith)
    unfold upper
    rw [add_mul, div_mul_cancel₀ _ hq.ne']
    nlinarith [hlam.2]
  have hnorm : Real.log X / Real.log (y X lam) = q X / lam := by
    rw [y, Real.log_exp, hbq]
    field_simp
  refine ⟨hmono, ?_, ?_⟩
  · rw [hnorm, div_div_eq_mul_div, abs_le]
    constructor
    · have hh := (div_le_iff₀ hl).mp hlow
      have := (div_le_div_iff_of_pos_right hq).mpr hh
      rw [mul_div_cancel_right₀ _ hq.ne'] at this
      linarith
    · have := (div_le_div_iff_of_pos_right hq).mpr hupper
      rw [mul_div_cancel_right₀ _ hq.ne'] at this
      linarith
  have hkmax : (k X lam : ℝ) ≤ K * √(Real.log X) := by
    exact (Nat.cast_le.mpr (Nat.le_succ_of_le hmono)).trans hn0
  rw [neg_mul]
  apply rawCount_bound hX hd hA hC hK hkpos hkmax
  -- Split ε equally between the fixed prefactor and the cost per prime.
  have hrest : Real.log (64/A) + d X ≤ ε/2 * scale X := by
    change (Real.log (64/A) / d X + 1) / q X < ε/2 at hsm
    have h₁ := (div_lt_iff₀ hq).mp hsm
    have h₂ := mul_lt_mul_of_pos_right h₁ hdpos
    rw [add_mul, div_mul_cancel₀ _ hdpos.ne', one_mul, mul_assoc, ← htq] at h₂
    exact h₂.le
  have hterm : (k X lam : ℝ) * (d X / 2 + Real.log K + Real.log (C * d X)) ≤
      (1 / (2 * lam) + ε/2) * scale X := by
    have hf : d X / 2 + Real.log K + Real.log (C * d X) = unitLoss K C X * d X := by
      unfold unitLoss
      rw [add_mul, div_mul_cancel₀ _ hdpos.ne', Real.log_mul hC.ne' hdpos.ne']
      ring
    rw [hf, htq]
    have h₁ := mul_le_mul_of_nonneg_right hupper hu.le
    change upper hi X * unitLoss K C X < 1/2 + ε/2 * lo at hprod
    have h₂ := mul_le_mul_of_nonneg_right (le_trans hprod.le
      (add_le_add_right (mul_le_mul_of_nonneg_left hlam.1 (half_pos hε).le) _)) hq.le
    have h₃ : (k X lam : ℝ) * unitLoss K C X ≤ (1/(2*lam) + ε/2) * q X := by
      apply (le_div_iff₀ hl).mpr at hupper
      field_simp
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₃ hdpos.le]
  linarith [hrest, hterm]

end Six
