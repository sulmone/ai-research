import Mathlib
import Parameters

/-! Reduction of (A.1) (`Six.smoothedExplicitFormula`) to two named analytic premises,
`WeilExplicitFormula` and `ZeroWindowCount`, plus ordinary RH. Both premises are stated
below as `Prop`s and passed as explicit arguments; neither is assumed as an axiom.
Everything else in this file is proved. -/
noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Topology ContDiff FourierTransform

namespace SixA1
open Six

/-! Copies of the `Six` definitions (identical bodies, so they unfold to the same terms). -/
def phaseA (t u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

def primesA (X lam : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp (a X lam + w X lam)⌋₊).filter Nat.Prime

def bpA (f : ℝ → ℝ) (X lam : ℝ) (p : ℕ) : ℝ :=
  Real.log p / (w X lam * p) * f ((Real.log p - a X lam) / w X lam)

/-! ## Parameters -/

lemma d_atTop : Tendsto d atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma d_div_log : Tendsto (fun X => d X / Real.log X) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  simpa [Function.comp_def, d] using h

/-- Eventually, uniformly in `lam ≥ lo`, the tuple length is positive and `w ≥ 1`. -/
lemma params_eventually {lo : ℝ} (hlo : 0 < lo) :
    ∀ᶠ X : ℝ in atTop, 4 ≤ X ∧ 2 ≤ d X ∧
      ∀ lam : ℝ, lo ≤ lam → 0 < k X lam ∧ 1 ≤ w X lam := by
  have hε : 0 < min (lo ^ 2 / 16) (1 / 4) := lt_min (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℝ), d_atTop.eventually_ge_atTop 2,
    d_div_log.eventually (gt_mem_nhds hε)] with X hX hd hdb
  refine ⟨hX, hd, ?_⟩
  intro lam hlam
  have hlam0 : 0 < lam := lt_of_lt_of_le hlo hlam
  set b := Real.log X with hbdef
  have hb4 : Real.log 4 ≤ b := Real.log_le_log (by norm_num) hX
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := by linarith
  have hd0 : 0 < d X := by linarith
  have hL : L X = b - Real.log 2 := by
    simp only [L, b]; rw [Real.log_div (by linarith) (by norm_num)]
  have hLb : b / 2 ≤ L X := by rw [hL]; linarith
  have hdb' : d X / b < min (lo ^ 2 / 16) (1 / 4) := hdb
  have hdb1 : d X ≤ lo ^ 2 / 16 * b := by
    have := (div_lt_iff₀ hb).mp (lt_of_lt_of_le hdb' (min_le_left _ _)); linarith
  have hdb2 : d X ≤ b / 4 := by
    have := (div_lt_iff₀ hb).mp (lt_of_lt_of_le hdb' (min_le_right _ _)); linarith
  set s := scale X with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (mul_pos hb hd0)
  have hs2 : s ^ 2 = b * d X := Real.sq_sqrt (mul_pos hb hd0).le
  -- d / s ≤ lo / 4, i.e. 4 d ≤ lo s
  have hds : 4 * d X ≤ lo * s := by
    have h1 : (4 * d X) ^ 2 ≤ (lo * s) ^ 2 := by
      rw [mul_pow lo s, hs2]; nlinarith [mul_le_mul_of_nonneg_left hdb1 hd0.le]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hlo hs0]
  have hy : Real.log (y X lam) = lam * s := by simp [y, s]
  set v := (1 + 2 / d X) * L X / Real.log (y X lam) with hvdef
  have hL0 : 0 < L X := by linarith
  have hv0 : 0 < v := by rw [hvdef, hy]; positivity
  have hk1 : 0 < k X lam := Nat.ceil_pos.mpr hv0
  have hkv : (k X lam : ℝ) < v + 1 := Nat.ceil_lt_add_one hv0.le
  have hcorr : 1 + 2 / d X ≤ 2 := by
    have : 2 / d X ≤ 1 := (div_le_one hd0).mpr hd
    linarith
  -- v d ≤ L / 2
  have hvd : v * d X ≤ L X / 2 := by
    rw [hvdef, hy]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : (1 + 2 / d X) * L X * d X ≤ 2 * L X * d X := by
      have := mul_le_mul_of_nonneg_right hcorr (by positivity : 0 ≤ L X * d X)
      nlinarith
    have h2 : 2 * L X * d X * 4 ≤ L X * (lo * s) * 2 := by nlinarith
    have h3 : L X * (lo * s) ≤ L X * (lam * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam hs0.le) hL0.le
    nlinarith
  have hkd : (k X lam : ℝ) * d X ≤ L X := by
    have := mul_le_mul_of_nonneg_right hkv.le hd0.le
    nlinarith
  refine ⟨hk1, ?_⟩
  have hk0 : (0 : ℝ) < k X lam := by exact_mod_cast hk1
  simp only [w, a]
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

/-! ## The scaled bump on the log scale -/

/-- The density `w⁻¹ f((u-a)/w)` of `ν`. -/
def bump (f : ℝ → ℝ) (a w u : ℝ) : ℝ := f ((u - a) / w) / w

/-- The test with the RH weight `e^{-u/2}` folded in. -/
def wtd (g : ℝ → ℝ) (u : ℝ) : ℝ := g u * Real.exp (-u / 2)

lemma bump_eq_zero {f : ℝ → ℝ} (hsupp : tsupport f ⊆ Icc (-1) 1) {a w u : ℝ} (hw : 0 < w)
    (hu : u ∉ Icc (a - w) (a + w)) (g : ℝ → ℝ) (hg : tsupport g ⊆ tsupport f) :
    g ((u - a) / w) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hu
  have := hsupp (hg hm)
  rw [mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw] at this
  constructor <;> linarith [this.1, this.2]

/-- L¹ norms of the weighted bump and its second derivative, uniformly for `w ≥ 1`. -/
lemma bump_norms {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Icc (-1) 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a w : ℝ, 1 ≤ w →
      (∫ u, |wtd (bump f a w) u|) + (∫ u, |iteratedDeriv 2 (wtd (bump f a w)) u|) ≤
        K * Real.exp (-(a - w) / 2) := by
  have hcpt : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  obtain ⟨hd0, hf1⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨hd1, hf2⟩ := contDiff_infty_iff_deriv.mp hf1
  set f1 := deriv f
  set f2 := deriv f1
  have hc1 : HasCompactSupport f1 := hcpt.deriv
  have hc2 : HasCompactSupport f2 := hc1.deriv
  obtain ⟨M0, hM0⟩ := hcpt.exists_bound_of_continuous hf.continuous
  obtain ⟨M1, hM1⟩ := hc1.exists_bound_of_continuous hf1.continuous
  obtain ⟨M2, hM2⟩ := hc2.exists_bound_of_continuous hf2.continuous
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM2' : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  refine ⟨4 * (M0 + M1 + M2), by positivity, ?_⟩
  intro a w hw
  have hw0 : 0 < w := by linarith
  set E := Real.exp (-(a - w) / 2)
  have hE : 0 < E := Real.exp_pos _
  set c := (M0 + M1 + M2) * E / w
  set S := Icc (a - w) (a + w)
  have hS : MeasurableSet S := measurableSet_Icc
  have hvol : volume.real S = 2 * w := by
    rw [Real.volume_real_Icc]; rw [max_eq_left (by linarith)]; ring
  have hexp : ∀ u ∈ S, Real.exp (-u / 2) ≤ E := fun u hu =>
    Real.exp_le_exp.mpr (by linarith [hu.1])
  have hint : Integrable (S.indicator fun _ => c) :=
    (integrableOn_const (by simp [S, Real.volume_Icc])).integrable_indicator hS
  have hintc : ∫ u, S.indicator (fun _ => c) u = 2 * (M0 + M1 + M2) * E := by
    rw [integral_indicator_const _ hS, hvol, smul_eq_mul]; simp only [c]; field_simp
  -- explicit first and second derivatives
  let v : ℝ → ℝ := fun u => (u - a) / w
  have hv : ∀ u, HasDerivAt v (1 / w) u := fun u => by
    simpa using ((hasDerivAt_id u).sub_const a).div_const w
  have hexpd : ∀ u, HasDerivAt (fun u => Real.exp (-u / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
    fun u => by simpa using ((hasDerivAt_id u).neg.div_const 2).exp
  let h1 : ℝ → ℝ := fun u => (f1 (v u) / w / w) * Real.exp (-u / 2) +
    (f (v u) / w) * (Real.exp (-u / 2) * (-1 / 2))
  let h2 : ℝ → ℝ := fun u => Real.exp (-u / 2) / w *
    (f2 (v u) / w ^ 2 - f1 (v u) / w + f (v u) / 4)
  have hD1 : deriv (wtd (bump f a w)) = h1 := by
    funext u
    apply HasDerivAt.deriv
    have hfv : HasDerivAt (fun u => f (v u) / w) (f1 (v u) * (1 / w) / w) u :=
      (((hd0 (v u)).hasDerivAt).comp u (hv u)).div_const w
    have := hfv.mul (hexpd u)
    convert this using 1
    all_goals first | (funext x; simp only [wtd, bump, Pi.mul_apply, v]; done) | (dsimp only [h1]; ring)
  have hD2 : deriv h1 = h2 := by
    funext u
    apply HasDerivAt.deriv
    have hf1v : HasDerivAt (fun u => f1 (v u) / w / w) (f2 (v u) * (1 / w) / w / w) u :=
      ((((hd1 (v u)).hasDerivAt).comp u (hv u)).div_const w).div_const w
    have hfv : HasDerivAt (fun u => f (v u) / w) (f1 (v u) * (1 / w) / w) u :=
      (((hd0 (v u)).hasDerivAt).comp u (hv u)).div_const w
    have := (hf1v.mul (hexpd u)).add (hfv.mul ((hexpd u).mul_const (-1 / 2)))
    convert this using 1
    simp only [h2]; field_simp; ring
  have h2eq : iteratedDeriv 2 (wtd (bump f a w)) = h2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD1, hD2]
  have hsub1 : tsupport f1 ⊆ tsupport f := tsupport_deriv_subset
  have hsub2 : tsupport f2 ⊆ tsupport f := tsupport_deriv_subset.trans hsub1
  -- pointwise domination
  have hdom0 : ∀ u, |wtd (bump f a w) u| ≤ S.indicator (fun _ => c) u := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
      have h0 : |f (v u)| ≤ M0 := by simpa using hM0 (v u)
      simp only [wtd, bump, abs_mul, abs_div, abs_of_pos hw0, abs_of_pos (Real.exp_pos _), c]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hw0]
      exact mul_le_mul (by linarith) (hexp u hu) (Real.exp_pos _).le (by positivity)
    · rw [indicator_of_notMem hu]
      simp [wtd, bump, bump_eq_zero hsupp hw0 hu f subset_rfl]
  have hdom2 : ∀ u, |iteratedDeriv 2 (wtd (bump f a w)) u| ≤ S.indicator (fun _ => c) u := by
    intro u
    rw [h2eq]
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
      have h0 : |f (v u)| ≤ M0 := by simpa using hM0 (v u)
      have h1' : |f1 (v u)| ≤ M1 := by simpa using hM1 (v u)
      have h2' : |f2 (v u)| ≤ M2 := by simpa using hM2 (v u)
      have hw2 : 1 ≤ w ^ 2 := by nlinarith
      have hin : |f2 (v u) / w ^ 2 - f1 (v u) / w + f (v u) / 4| ≤ M0 + M1 + M2 := by
        have a1 : |f2 (v u) / w ^ 2| ≤ M2 := by
          rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < w ^ 2)]
          exact (div_le_self (abs_nonneg _) hw2).trans h2'
        have a2 : |f1 (v u) / w| ≤ M1 := by
          rw [abs_div, abs_of_pos hw0]; exact (div_le_self (abs_nonneg _) hw).trans h1'
        have a3 : |f (v u) / 4| ≤ M0 := by
          rw [abs_div]; norm_num; linarith [abs_nonneg (f (v u))]
        calc _ ≤ |f2 (v u) / w ^ 2 - f1 (v u) / w| + |f (v u) / 4| := abs_add_le _ _
          _ ≤ |f2 (v u) / w ^ 2| + |f1 (v u) / w| + |f (v u) / 4| := by
              linarith [abs_sub (f2 (v u) / w ^ 2) (f1 (v u) / w)]
          _ ≤ _ := by linarith
      simp only [h2, abs_mul, abs_div, abs_of_pos hw0, abs_of_pos (Real.exp_pos _), c]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hw0.le
      rw [mul_comm]
      exact mul_le_mul hin (hexp u hu) (Real.exp_pos _).le (by positivity)
    · rw [indicator_of_notMem hu]
      simp [h2, v, bump_eq_zero hsupp hw0 hu f subset_rfl, bump_eq_zero hsupp hw0 hu f1 hsub1,
        bump_eq_zero hsupp hw0 hu f2 hsub2]
  have i0 := integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) hint
    (Eventually.of_forall hdom0)
  have i2 := integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) hint
    (Eventually.of_forall hdom2)
  rw [hintc] at i0 i2
  linarith

/-! ## The analytic input -/

/-- The modulated von Mangoldt sum of a log-scale test `g`: `∑ Λ(n) n⁻¹ g(log n) n^{-it}`. -/
def lamSum (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / n * g (Real.log n) : ℝ) : ℂ) *
    phaseA t (Real.log n)

/-! ### Two integrations by parts (proved) -/

/-- `|∫ h(u) e^{iξu} du| ≤ 40 (‖h‖₁ + ‖h''‖₁)/(1+ξ²)`, from Mathlib's
`Real.one_add_pow_mul_norm_fourier_le`. -/
lemma osc_bound {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) (ξ : ℝ) :
    ‖∫ u, (h u : ℂ) * Complex.exp (Complex.I * ξ * u)‖ ≤
      40 * ((∫ u, |h u|) + ∫ u, |iteratedDeriv 2 h u|) / (1 + ξ ^ 2) := by
  obtain ⟨hd0, -, hh1⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh)
  obtain ⟨hd1, -, hh2⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv h) by simpa using hh1)
  have hc1 : HasCompactSupport (deriv h) := hc.deriv
  have hc2 : HasCompactSupport (deriv (deriv h)) := hc1.deriv
  let F : ℝ → ℂ := fun x => (h x : ℂ)
  have hF1 : deriv F = fun x => ((deriv h x : ℝ) : ℂ) := by
    funext x; exact ((hd0 x).hasDerivAt.ofReal_comp).deriv
  have hF2 : deriv (deriv F) = fun x => ((deriv (deriv h) x : ℝ) : ℂ) := by
    rw [hF1]; funext x; exact ((hd1 x).hasDerivAt.ofReal_comp).deriv
  have hit2 : iteratedDeriv 2 h = deriv (deriv h) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hFit2 : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hFc : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp hh
  have hint : ∀ k ≤ 2, Integrable (iteratedDeriv k F) := by
    intro k hk
    interval_cases k
    · simp only [iteratedDeriv_zero]
      exact (hh.continuous.integrable_of_hasCompactSupport hc).ofReal
    · rw [iteratedDeriv_one, hF1]
      exact (hh1.continuous.integrable_of_hasCompactSupport hc1).ofReal
    · rw [hFit2, hF2]
      exact (hh2.continuous.integrable_of_hasCompactSupport hc2).ofReal
  have key := Real.one_add_pow_mul_norm_fourier_le (n := 2) (by exact_mod_cast hFc) hint
    (-ξ / (2 * Real.pi))
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq : 𝓕 F (-ξ / (2 * Real.pi)) = ∫ u, (h u : ℂ) * Complex.exp (Complex.I * ξ * u) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext v
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp
  rw [heq, hFit2, hF2] at key
  simp only [Complex.norm_real, Real.norm_eq_abs, F] at key
  rw [← hit2] at key
  set I0 := ∫ u, |h u| with hI0def
  set I2 := ∫ u, |iteratedDeriv 2 h u|
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => abs_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => abs_nonneg _
  have hpi2 : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  set N := ‖∫ u, (h u : ℂ) * Complex.exp (Complex.I * ξ * u)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hw : |(-ξ / (2 * Real.pi))| ^ 2 = ξ ^ 2 / (2 * Real.pi) ^ 2 := by
    rw [sq_abs, div_pow, neg_sq]
  rw [hw] at key
  have key' : (1 + ξ ^ 2 / (2 * Real.pi) ^ 2) * N ≤ I0 + I2 := by
    have := mul_le_mul_of_nonneg_left hpi2 hI2; linarith
  have h40 : (2 * Real.pi) ^ 2 ≤ 40 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [le_div_iff₀ (by positivity)]
  have hpos : 0 < (2 * Real.pi) ^ 2 := by positivity
  have : (1 + ξ ^ 2) * N ≤ (2 * Real.pi) ^ 2 * ((1 + ξ ^ 2 / (2 * Real.pi) ^ 2) * N) := by
    have e : (2 * Real.pi) ^ 2 * (1 + ξ ^ 2 / (2 * Real.pi) ^ 2) = (2 * Real.pi) ^ 2 + ξ ^ 2 := by
      field_simp
    rw [← mul_assoc, e]
    have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  nlinarith

/-! ### The two analytic premises (stated as `Prop`s, not assumed) -/

/-- Nontrivial zeros of ζ: the zeros in the open critical strip. -/
def zetaZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- Multiplicity of a zero. -/
def mult (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ

/-- Laplace transform of a log-scale test: `∫ g(u) e^{su} du`. -/
def lap (g : ℝ → ℝ) (s : ℂ) : ℂ := ∫ u, (g u : ℂ) * Complex.exp (s * u)

/-- **Premise: the Weil–Guinand explicit formula** (an unconditional theorem of analytic
number theory, not proved in this project). For a real C² test `g` with compact support in
`[1, ∞)`, in the variable `u = log x`:
`∑ Λ(n)/n · g(log n) n^{-it} = ĝ(-it) - ∑_ρ m_ρ ĝ(ρ-1-it) - ∑_{m≥1} ĝ(-2m-1-it)`, where
`ĝ(s) = ∫ g(u) e^{su} du`, `ρ` runs over the nontrivial zeros with multiplicity, and both
series converge absolutely. Equivalently, with `F(x) = g(log x) x^{-1-it}`:
`∑ Λ(n) F(n) = ∫ F - ∑_ρ ∫ F(x) x^{ρ-1} dx - ∫ F(x) dx/(x(x²-1))`.
Source: a variant of Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 5.12 (which is stated
there in a symmetric form).
Levent Alpöge's Lean development (archive SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`) has explicit formulas for a sharp cutoff
(`GlobalTheory.ExplicitFormula.truncated_explicit_formula`) and for fixed weights, but no
statement in this form was found there; this premise is not taken from it. -/
def WeilExplicitFormula : Prop :=
  ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ Ici 1 → ∀ t : ℝ,
    Summable (fun ρ : zetaZeros => (mult ρ : ℂ) * lap g (ρ - 1 - Complex.I * t)) ∧
    Summable (fun m : ℕ => lap g (-2 * ((m : ℂ) + 1) - 1 - Complex.I * t)) ∧
    lamSum g t = lap g (-Complex.I * t)
      - (∑' ρ : zetaZeros, (mult ρ : ℂ) * lap g (ρ - 1 - Complex.I * t))
      - ∑' m : ℕ, lap g (-2 * ((m : ℂ) + 1) - 1 - Complex.I * t)

/-- **Premise: the unit-window zero count** (unconditional): `N(T+1) - N(T-1) ≪ log(|T|+2)`,
counted with multiplicity, for every real `T`. Source: Levent Alpöge's Lean development
(archive SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`), file
`lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FinsumMemLeOfSubset.lean`,
declaration `GlobalTheory.ZeroWindow.count_zeros_window` at the primitive character modulo 1.
That declaration rests on `GlobalTheory.ZetaWide.main` (same directory, `ImportsMore.lean`).
The archive has no licence, so no code from it is included here; this statement is our own
formulation of the cited result (classically, Titchmarsh, *The Theory of the Riemann
Zeta-Function*, Theorem 9.2). -/
def ZeroWindowCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ 1 ∧ riemannZeta ρ = 0}.Finite ∧
    ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ 1 ∧ riemannZeta ρ = 0},
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ C * Real.log (|T| + 2)

/-- `(1 + 2 log(1+2|j|))/(1+j²)` is summable over ℤ. -/
lemma summable_logWeight :
    Summable (fun j : ℤ => (1 + 2 * Real.log (1 + 2 * |(j : ℝ)|)) / (1 + (j : ℝ) ^ 2)) := by
  have hg : Summable (fun j : ℤ => 20 * (|(j : ℝ)| ^ (-(3 / 2 : ℝ)) + if j = 0 then 1 else 0)) :=
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 3 / 2)).add
      (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).mul_left 20
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hg
  · have : 0 ≤ Real.log (1 + 2 * |(j : ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (j : ℝ)])
    positivity
  · set x := |(j : ℝ)| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    have hjsq : (j : ℝ) ^ 2 = x ^ 2 := (sq_abs _).symm
    rw [hjsq]
    have hlog : Real.log (1 + 2 * x) ≤ 2 * Real.sqrt (1 + 2 * x) := by
      have := Real.log_le_rpow_div (x := 1 + 2 * x) (ε := 1 / 2) (by linarith) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    by_cases hj : j = 0
    · subst hj
      simp
      rw [hx]; simp
    · rw [if_neg hj, add_zero]
      have hx1 : 1 ≤ x := by
        rw [hx]; exact_mod_cast Int.one_le_abs hj
      -- x^{-3/2} = 1 / (x * √x)
      have hrp : x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
        rw [Real.rpow_neg hx0, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0 (by norm_num)]
        norm_num
      rw [hrp]
      have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
      have hs3 : Real.sqrt (1 + 2 * x) ≤ 2 * Real.sqrt x := by
        rw [show 2 * Real.sqrt x = Real.sqrt (4 * x) by
          rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
      rw [div_le_iff₀ (by positivity)]
      rw [show 20 * (1 / (x * Real.sqrt x)) * (1 + x ^ 2) = 20 * (1 + x ^ 2) / (x * Real.sqrt x) by ring]
      rw [le_div_iff₀ (by positivity)]
      -- (1 + 2 log) * x √x ≤ (1 + 8 √x) x √x ≤ 20 (1 + x²)
      have h1 : (1 + 2 * Real.log (1 + 2 * x)) ≤ 1 + 8 * Real.sqrt x := by linarith
      have h2 : (1 + 8 * Real.sqrt x) * (x * Real.sqrt x) ≤ 20 * (1 + x ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt x - 1), mul_nonneg hx0 (sq_nonneg (Real.sqrt x - 1))]
      calc _ ≤ (1 + 8 * Real.sqrt x) * (x * Real.sqrt x) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := h2

/-- Zero count, summed: `∑_ρ m_ρ / (1 + (γ - t)²) ≪ log(|t| + 2)` uniformly in real `t`
(unconditional). Proved from the premise `ZeroWindowCount` by summing over windows of length 2. -/
theorem zeroSumBound (hZW : ZeroWindowCount) : ∃ Cz : ℝ, 0 < Cz ∧ ∀ t : ℝ,
    Summable (fun ρ : zetaZeros => (mult ρ : ℝ) / (1 + (ρ.1.im - t) ^ 2)) ∧
    ∑' ρ : zetaZeros, (mult ρ : ℝ) / (1 + (ρ.1.im - t) ^ 2) ≤ Cz * Real.log (|t| + 2) := by
  classical
  obtain ⟨C, hC, hW⟩ := hZW
  set G : ℤ → ℝ := fun j => (1 + 2 * Real.log (1 + 2 * |(j : ℝ)|)) / (1 + (j : ℝ) ^ 2) with hG
  have hG0 : ∀ j, 0 ≤ G j := fun j => by
    have : 0 ≤ Real.log (1 + 2 * |(j : ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (j : ℝ)])
    simp only [hG]; positivity
  have hGs : Summable G := summable_logWeight
  set S := ∑' j, G j
  have hS0 : 0 ≤ S := tsum_nonneg hG0
  refine ⟨C * S + 1, by positivity, fun t => ?_⟩
  have hlt : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hl2 := Real.log_two_gt_d9
  have hlt0 : 0 ≤ Real.log (|t| + 2) := by linarith
  set f : zetaZeros → ℝ := fun ρ => (mult ρ : ℝ) / (1 + (ρ.1.im - t) ^ 2) with hf
  have hf0 : 0 ≤ f := fun ρ => by simp only [hf]; positivity
  let jf : zetaZeros → ℤ := fun ρ => round ((ρ.1.im - t) / 2)
  have hfiber : ∀ (u : Finset zetaZeros) (j : ℤ),
      ∑ x ∈ u with jf x = j, f x ≤ C * Real.log (|t| + 2) * G j := by
    intro u j
    have hj2 : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
    -- each term is at most m / (1 + j²)
    have hterm : ∀ x ∈ u.filter (fun x => jf x = j), f x ≤ (mult x : ℝ) / (1 + (j : ℝ) ^ 2) := by
      intro x hx
      have hjx : jf x = j := (Finset.mem_filter.mp hx).2
      have hr := abs_sub_round ((x.1.im - t) / 2)
      rw [show round ((x.1.im - t) / 2) = j from hjx] at hr
      have hy : |x.1.im - t - 2 * j| ≤ 1 := by
        have : x.1.im - t - 2 * j = 2 * ((x.1.im - t) / 2 - j) := by ring
        rw [this, abs_mul]; norm_num; linarith
      have hsq : (j : ℝ) ^ 2 ≤ (x.1.im - t) ^ 2 := by
        apply sq_le_sq.mpr
        rcases eq_or_ne j 0 with h0 | h0
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          have h3 := abs_sub_abs_le_abs_sub (2 * (j : ℝ)) (x.1.im - t)
          rw [abs_mul, abs_two] at h3
          have : |2 * (j : ℝ) - (x.1.im - t)| ≤ 1 := by
            rw [abs_sub_comm]; convert hy using 2
          linarith
      simp only [hf]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj2 (by linarith)
    have hstep1 := Finset.sum_le_sum hterm
    rw [← Finset.sum_div] at hstep1
    -- the multiplicities in the fiber are at most the window count
    obtain ⟨hfin, hcount⟩ := hW (t + 2 * j)
    have hsub : (u.filter (fun x => jf x = j)).map (Function.Embedding.subtype _) ⊆
        hfin.toFinset := by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hjx : jf x = j := (Finset.mem_filter.mp hx).2
      have hr := abs_sub_round ((x.1.im - t) / 2)
      rw [show round ((x.1.im - t) / 2) = j from hjx] at hr
      rw [Set.Finite.mem_toFinset]
      obtain ⟨hζ, h0, h1⟩ := x.2
      refine ⟨h0, h1, ?_, hζ⟩
      have : x.1.im - (t + 2 * j) = 2 * ((x.1.im - t) / 2 - j) := by ring
      simp only [Function.Embedding.subtype_apply]
      rw [this, abs_mul]; norm_num; linarith
    have hmsum : ∑ x ∈ u with jf x = j, (mult x : ℝ) ≤ C * Real.log (|t + 2 * j| + 2) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount
      refine le_trans ?_ hcount
      have heq : ∑ x ∈ u with jf x = j, (mult x : ℝ) =
          ∑ z ∈ (u.filter (fun x => jf x = j)).map (Function.Embedding.subtype _),
            ((analyticOrderNatAt riemannZeta z : ℕ) : ℝ) := by
        rw [Finset.sum_map]; rfl
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hlog : Real.log (|t + 2 * j| + 2) ≤
        Real.log (|t| + 2) * (1 + 2 * Real.log (1 + 2 * |(j : ℝ)|)) := by
      have hj0 : 0 ≤ |(j : ℝ)| := abs_nonneg _
      have hprod : |t + 2 * j| + 2 ≤ (|t| + 2) * (1 + 2 * |(j : ℝ)|) := by
        have := abs_add_le t (2 * (j : ℝ))
        rw [abs_mul, abs_two] at this
        nlinarith [abs_nonneg t]
      have h1 := Real.log_le_log (by positivity) hprod
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have hl : 0 ≤ Real.log (1 + 2 * |(j : ℝ)|) := Real.log_nonneg (by linarith)
      nlinarith
    calc ∑ x ∈ u with jf x = j, f x ≤ (∑ x ∈ u with jf x = j, (mult x : ℝ)) / (1 + (j : ℝ) ^ 2) :=
          hstep1
      _ ≤ C * (Real.log (|t| + 2) * (1 + 2 * Real.log (1 + 2 * |(j : ℝ)|))) / (1 + (j : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hmsum.trans (mul_le_mul_of_nonneg_left hlog hC.le)) hj2.le
      _ = _ := by simp only [hG]; ring
  have hpart : ∀ u : Finset zetaZeros, ∑ x ∈ u, f x ≤ C * S * Real.log (|t| + 2) := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (t := u.image jf) (g := jf)
      (fun x hx => Finset.mem_image_of_mem jf hx)]
    calc _ ≤ ∑ j ∈ u.image jf, C * Real.log (|t| + 2) * G j :=
          Finset.sum_le_sum fun j _ => hfiber u j
      _ = C * Real.log (|t| + 2) * ∑ j ∈ u.image jf, G j := by rw [Finset.mul_sum]
      _ ≤ C * Real.log (|t| + 2) * S :=
          mul_le_mul_of_nonneg_left (hGs.sum_le_tsum _ fun j _ => hG0 j) (by positivity)
      _ = _ := by ring
  have hsum := summable_of_sum_le hf0 hpart
  refine ⟨hsum, (hsum.tsum_le_of_sum_le hpart).trans ?_⟩
  nlinarith

/-- **Smoothed explicit formula under RH, with the zero count.** For a real C² test `g` with
compact support in `[1, ∞)` and `h(u) = g(u) e^{-u/2}`, uniformly in the modulation `t`,
`|∑ Λ(n)/n · g(log n) n^{-it} - ∫ g(u) e^{-itu} du| ≤ C₀ log(|t|+2) (‖h‖₁ + ‖h''‖₁)`.
Proved from the premise `WeilExplicitFormula`, `zeroSumBound` and `osc_bound`. -/
theorem explicitFormulaRH (rh : RiemannHypothesis) (hWeil : WeilExplicitFormula)
    (hZW : ZeroWindowCount) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → HasCompactSupport g → tsupport g ⊆ Ici 1 → ∀ t : ℝ,
      ‖lamSum g t - ∫ u, (g u : ℂ) * phaseA t u‖ ≤
        C₀ * Real.log (|t| + 2) * ((∫ u, |wtd g u|) + ∫ u, |iteratedDeriv 2 (wtd g) u|) := by
  obtain ⟨Cz, hCz, hZ⟩ := zeroSumBound hZW
  refine ⟨40 * Cz + 2, by positivity, ?_⟩
  intro g hg hc hs t
  obtain ⟨-, -, hEq⟩ := hWeil hg hc hs t
  obtain ⟨hZs, hZb⟩ := hZ t
  set h := wtd g with hhdef
  have hexpc : ContDiff ℝ 2 (fun u : ℝ => Real.exp (-u / 2)) := by fun_prop
  have hh : ContDiff ℝ 2 h := hg.mul hexpc
  have hhc : HasCompactSupport h := hc.mul_right
  have hhint : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  set I0 := ∫ u, |h u| with hI0def
  set I := I0 + ∫ u, |iteratedDeriv 2 h u|
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => abs_nonneg _
  have hI : I0 ≤ I := le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)
  have hlt : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hl2 := Real.log_two_gt_d9
  have hmain : ∫ u, (g u : ℂ) * phaseA t u = lap g (-Complex.I * t) := rfl
  rw [hEq, hmain]
  set Z := ∑' ρ : zetaZeros, (mult ρ : ℂ) * lap g (ρ - 1 - Complex.I * t)
  set T := ∑' m : ℕ, lap g (-2 * ((m : ℂ) + 1) - 1 - Complex.I * t)
  have hsplit : lap g (-Complex.I * t) - Z - T - lap g (-Complex.I * t) = -(Z + T) := by ring
  rw [hsplit, norm_neg]
  -- zeros
  have hzero : ∀ ρ : zetaZeros, ‖(mult ρ : ℂ) * lap g (ρ - 1 - Complex.I * t)‖ ≤
      40 * I * ((mult ρ : ℝ) / (1 + (ρ.1.im - t) ^ 2)) := by
    rintro ⟨ρ, hζ, hre0, hre1⟩
    have hre : ρ.re = 1 / 2 := by
      apply rh ρ hζ
      · rintro ⟨n, rfl⟩
        simp at hre0
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      · rintro rfl; simp at hre1
    have hlap : lap g (ρ - 1 - Complex.I * t) =
        ∫ u, (h u : ℂ) * Complex.exp (Complex.I * ((ρ.im - t : ℝ) : ℂ) * u) := by
      unfold lap
      congr 1; funext u
      simp only [hhdef, wtd]
      push_cast
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [← Complex.re_add_im ρ, hre]
      push_cast
      ring
    rw [norm_mul, hlap, Complex.norm_natCast]
    have := osc_bound hh hhc (ρ.im - t)
    calc (mult ρ : ℝ) * _ ≤ (mult ρ : ℝ) * (40 * I / (1 + (ρ.im - t) ^ 2)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
  have hZn : Summable (fun ρ : zetaZeros => ‖(mult ρ : ℂ) * lap g (ρ - 1 - Complex.I * t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hzero (hZs.mul_left (40 * I))
  have hZle : ‖Z‖ ≤ 40 * I * (Cz * Real.log (|t| + 2)) := by
    refine (norm_tsum_le_tsum_norm hZn).trans ?_
    refine (Summable.tsum_le_tsum hzero hZn (hZs.mul_left (40 * I))).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hZb (by positivity)
  -- trivial zeros
  set r := Real.exp (-2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have := Real.add_one_le_exp 2
    show Real.exp (-2) ≤ 1 / 2
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have htriv : ∀ m : ℕ, ‖lap g (-2 * ((m : ℂ) + 1) - 1 - Complex.I * t)‖ ≤ I0 * r * r ^ m := by
    intro m
    unfold lap
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : ∀ u, ‖(g u : ℂ) * Complex.exp ((-2 * ((m : ℂ) + 1) - 1 - Complex.I * t) * u)‖ ≤
        |h u| * (r * r ^ m) := by
      intro u
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      by_cases hu : g u = 0
      · simp [hu, hhdef, wtd]
      have hu1 : 1 ≤ u := hs (subset_tsupport _ hu)
      simp only [hhdef, wtd, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [show r * r ^ m = Real.exp (-2 * ((m : ℝ) + 1)) by
        rw [← pow_succ', ← Real.exp_nat_mul]; push_cast; ring_nf]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
      norm_num
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hrhs : Integrable (fun u => |h u| * (r * r ^ m)) := hhint.abs.mul_const _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hrhs
      (Eventually.of_forall hdom)).trans ?_
    rw [integral_mul_const, hI0def]; apply le_of_eq; ring
  have hgeo : Summable (fun m : ℕ => I0 * r * r ^ m) :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hTn : Summable (fun m : ℕ => ‖lap g (-2 * ((m : ℂ) + 1) - 1 - Complex.I * t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htriv hgeo
  have hTle : ‖T‖ ≤ I0 := by
    refine (norm_tsum_le_tsum_norm hTn).trans ?_
    refine (Summable.tsum_le_tsum htriv hTn hgeo).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
    have : r * (1 - r)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    calc I0 * r * (1 - r)⁻¹ = I0 * (r * (1 - r)⁻¹) := by ring
      _ ≤ I0 * 1 := mul_le_mul_of_nonneg_left this hI0
      _ = I0 := mul_one _
  calc ‖Z + T‖ ≤ ‖Z‖ + ‖T‖ := norm_add_le _ _
    _ ≤ 40 * I * (Cz * Real.log (|t| + 2)) + I := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 40 * Cz) (le_trans hI0 hI)]

/-! ## Change of variables for `ν̂` -/

lemma nuHat_eq (f : ℝ → ℝ) {a w : ℝ} (hw : 0 < w) (t : ℝ) :
    phaseA t a * (∫ v, (f v : ℂ) * phaseA (w * t) v) =
      ∫ u, (bump f a w u : ℂ) * phaseA t u := by
  let G : ℝ → ℂ := fun v => ((f v / w : ℝ) : ℂ) * phaseA t (w * v + a)
  have hfun : (fun u => (bump f a w u : ℂ) * phaseA t u) = fun u => (fun x => G (x / w)) (u - a) := by
    funext u
    simp only [G, bump]
    congr 2
    field_simp
    ring
  rw [hfun, integral_sub_right_eq_self (fun x => G (x / w)) a, Measure.integral_comp_div G w,
    abs_of_pos hw]
  simp only [G, phaseA, ← integral_const_mul, Complex.real_smul, ← integral_const_mul]
  congr 1
  funext v
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hexp : Complex.exp (-Complex.I * (t : ℂ) * ((w * v + a : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (a : ℂ)) *
        Complex.exp (-Complex.I * ((w * t : ℝ) : ℂ) * (v : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hexp]
  push_cast
  field_simp

/-! ## Primes versus prime powers -/

/-- The von Mangoldt term at `n`. -/
def term (f : ℝ → ℝ) (a w t : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / n * bump f a w (Real.log n) : ℝ) : ℂ) *
    phaseA t (Real.log n)

lemma norm_phaseA (t u : ℝ) : ‖phaseA t u‖ = 1 := by
  rw [phaseA, Complex.norm_exp]
  simp

lemma norm_term (f : ℝ → ℝ) (a w t : ℝ) (n : ℕ) :
    ‖term f a w t n‖ = |ArithmeticFunction.vonMangoldt n / n * bump f a w (Real.log n)| := by
  rw [term, norm_mul, norm_phaseA, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma lamSum_eq_finite {f : ℝ → ℝ} (hsupp : tsupport f ⊆ Icc (-1) 1) {a w : ℝ} (hw : 0 < w)
    (t : ℝ) : lamSum (bump f a w) t =
      ∑ n ∈ Finset.range (⌊Real.exp (a + w)⌋₊ + 1), term f a w t n := by
  unfold lamSum
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  have h1 : Real.exp (a + w) < n := by
    have := Nat.lt_floor_add_one (Real.exp (a + w))
    have h2 : ((⌊Real.exp (a + w)⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hn0 : (0 : ℝ) < n := lt_trans (Real.exp_pos _) h1
  have hlog : a + w < Real.log n := by
    rw [← Real.log_exp (a + w)]; exact Real.log_lt_log (Real.exp_pos _) h1
  have hz : bump f a w (Real.log n) = 0 := by
    unfold bump
    rw [bump_eq_zero hsupp hw (fun h => by linarith [h.2]) f subset_rfl, zero_div]
  simp [hz]

lemma muSum_eq {f : ℝ → ℝ} (X lam t : ℝ) :
    (∑ p ∈ primesA X lam, (bpA f X lam p : ℂ) * phaseA t (Real.log p)) =
      ∑ n ∈ (Finset.range (⌊Real.exp (a X lam + w X lam)⌋₊ + 1)).filter Nat.Prime,
        term f (a X lam) (w X lam) t n := by
  have hset : primesA X lam =
      (Finset.range (⌊Real.exp (a X lam + w X lam)⌋₊ + 1)).filter Nat.Prime := by
    ext n
    simp only [primesA, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro n hn
  have hp := (Finset.mem_filter.mp hn).2
  simp only [term, bpA, bump, ArithmeticFunction.vonMangoldt_apply_prime hp]
  congr 2
  ring

/-- Count of the nonprime prime powers up to `N`. -/
lemma card_primePow_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      (Nat.sqrt N + 1) * Nat.log 2 N := by
  classical
  have hsub : (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      ((Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.Icc 1 (Nat.log 2 N))).image
        (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, ⟨p, j, hp, hj, rfl⟩, hnp⟩ := hn
    have hp' := hp.nat_prime
    have hj2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h | h
      · exfalso; apply hnp; have : j = 1 := by omega
        subst this; simpa using hp'
      · exact h
    rw [Finset.mem_image]
    refine ⟨(p, j), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    refine ⟨?_, by omega, ?_⟩
    · have : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right hp'.pos hj2) (by omega)
      exact Nat.lt_succ_of_le (Nat.le_sqrt'.mpr this)
    · exact Nat.le_log_of_pow_le (by norm_num)
        (le_trans (Nat.pow_le_pow_left hp'.two_le j) (by omega))
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp

lemma sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- Removing prime powers of exponent at least two. -/
lemma primePowers_bound {f : ℝ → ℝ} (hsupp : tsupport f ⊆ Icc (-1) 1) {M0 : ℝ}
    (hM0 : ∀ x, |f x| ≤ M0) {a w : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (t : ℝ) :
    ‖∑ n ∈ (Finset.range (⌊Real.exp (a + w)⌋₊ + 1)).filter (fun n => ¬ n.Prime),
        term f a w t n‖ ≤ 4 * (a + w) ^ 2 * (M0 / w) * Real.exp (-a / 2 + 3 * w / 2) := by
  classical
  set N := ⌊Real.exp (a + w)⌋₊
  have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
  set B := (a + w) * Real.exp (-(a - w)) * (M0 / w)
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime),
      ‖term f a w t n‖ ≤ if IsPrimePow n ∧ ¬ n.Prime then B else 0 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [norm_term]
    by_cases hL : ArithmeticFunction.vonMangoldt n = 0
    · simp only [hL, zero_div, zero_mul, abs_zero]; split_ifs <;> simp [hB]
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hL
    rw [if_pos ⟨hpp, hn.2⟩]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpp.one_lt.le
    have hn0 : (0 : ℝ) < n := by linarith
    by_cases hu : Real.log n ∈ Icc (a - w) (a + w)
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ a + w :=
        ArithmeticFunction.vonMangoldt_le_log.trans hu.2
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hinv : 1 / (n : ℝ) ≤ Real.exp (-(a - w)) := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (Real.exp_pos _)
        calc Real.exp (a - w) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hu.1
          _ = n := Real.exp_log hn0
      have hb : |bump f a w (Real.log n)| ≤ M0 / w := by
        rw [bump, abs_div, abs_of_pos hw]
        exact div_le_div_of_nonneg_right (hM0 _) hw.le
      rw [abs_mul, abs_div, abs_of_nonneg hΛ0, abs_of_pos hn0]
      calc ArithmeticFunction.vonMangoldt n / n * |bump f a w (Real.log n)|
          = ArithmeticFunction.vonMangoldt n * (1 / n) * |bump f a w (Real.log n)| := by ring
        _ ≤ (a + w) * Real.exp (-(a - w)) * (M0 / w) := by
          apply mul_le_mul (mul_le_mul hΛ hinv (by positivity) (by linarith)) hb
            (abs_nonneg _) (by positivity)
    · have hz : bump f a w (Real.log n) = 0 := by
        unfold bump; rw [bump_eq_zero hsupp hw hu f subset_rfl, zero_div]
      simp [hz, hB]
  have hsum := norm_sum_le_of_le _ hterm
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_filter] at hsum
  have hcard := card_primePow_le N
  have hfeq : ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ (IsPrimePow n ∧ ¬ n.Prime))) =
      (Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) := by
    apply Finset.filter_congr; intro n _; tauto
  rw [hfeq] at hsum
  have hcard' : (((Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      ((Nat.sqrt N : ℝ) + 1) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
  have hNe : (N : ℝ) ≤ Real.exp (a + w) := Nat.floor_le (Real.exp_pos _).le
  have hsq : (Nat.sqrt N : ℝ) + 1 ≤ 2 * Real.exp ((a + w) / 2) := by
    have h1 : (Nat.sqrt N : ℝ) ≤ Real.exp ((a + w) / 2) := by
      rw [← sqrt_exp]
      exact Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hNe)
    have h2 : 1 ≤ Real.exp ((a + w) / 2) := Real.one_le_exp (by linarith)
    linarith
  have hlg : (Nat.log 2 N : ℝ) ≤ 2 * (a + w) := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 N) with h | h
    · rw [h]; push_cast; linarith
    have hN0 : N ≠ 0 := by intro h0; rw [h0] at h; simp at h
    have hp : ((2 : ℝ)) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
    have hl := Real.log_le_log (by positivity) (hp.trans hNe)
    rw [Real.log_pow, Real.log_exp] at hl
    have := Real.log_two_gt_d9
    nlinarith
  calc _ ≤ _ := hsum
    _ ≤ (((Nat.sqrt N : ℝ) + 1) * (Nat.log 2 N : ℝ)) * B :=
        mul_le_mul_of_nonneg_right hcard' hB
    _ ≤ (2 * Real.exp ((a + w) / 2) * (2 * (a + w))) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsq hlg (by positivity) (by positivity)) hB
    _ = 4 * (a + w) ^ 2 * (M0 / w) * (Real.exp ((a + w) / 2) * Real.exp (-(a - w))) := by
        simp only [B]; ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ## Assembly -/

lemma bump_props {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ Icc (-1) 1)
    {a w : ℝ} (hw : 0 < w) :
    ContDiff ℝ 2 (bump f a w) ∧ tsupport (bump f a w) ⊆ Icc (a - w) (a + w) := by
  constructor
  · have h2 : ContDiff ℝ 2 f := hf.of_le (by simp)
    unfold bump
    fun_prop
  · apply closure_minimal _ isClosed_Icc
    intro u hu
    by_contra hn
    apply hu
    unfold bump
    rw [bump_eq_zero hsupp hw hn f subset_rfl, zero_div]

/-- (A.1) for a general smooth bump, with every `Six` definition unfolded. -/
theorem a1_generic (rh : RiemannHypothesis) (hWeil : WeilExplicitFormula)
    (hZW : ZeroWindowCount) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Icc (-1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∀ᶠ X : ℝ in atTop,
      ∀ lam ∈ Icc lo hi, ∀ t : ℝ, |t| ≤ X ^ 2 →
        ‖(∑ p ∈ primesA X lam, (bpA f X lam p : ℂ) * phaseA t (Real.log p)) -
            phaseA t (a X lam) * (∫ u, (f u : ℂ) * phaseA (w X lam * t) u)‖ ≤
          Real.exp (-a X lam / 2 + C * (w X lam + d X)) := by
  obtain ⟨C₀, hC₀, hEF⟩ := explicitFormulaRH rh hWeil hZW
  obtain ⟨K, hK, hnorm⟩ := bump_norms hf hsupp
  have hcpt : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  obtain ⟨M0, hM0⟩ := hcpt.exists_bound_of_continuous hf.continuous
  have hM0' : ∀ x, |f x| ≤ M0 := fun x => by simpa using hM0 x
  have hM0p : 0 ≤ M0 := (abs_nonneg _).trans (hM0' 0)
  set Q := 3 * C₀ * K + 4 * M0 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hlQ : 0 ≤ Real.log (Q + 1) := Real.log_nonneg (by linarith)
  refine ⟨5 / 2 + Real.log (Q + 1), by positivity, ?_⟩
  intro lo hi hlo _hr
  filter_upwards [params_eventually hlo] with X ⟨hX, hd, hpar⟩ lam hlam t ht
  obtain ⟨_hk, hw1⟩ := hpar lam hlam.1
  set A := a X lam with hA
  set W := w X lam with hW
  set D := d X with hD
  have hw0 : 0 < W := by linarith
  have hD0 : 0 < D := by linarith
  have haw : A = W * D := by rw [hW, w, ← hA, ← hD]; field_simp
  have hA0 : 0 ≤ A := by rw [haw]; positivity
  have hAW : 1 ≤ A - W := by rw [haw]; nlinarith
  obtain ⟨hcd, hts⟩ := bump_props hf hsupp (a := A) hw0
  have hcs : HasCompactSupport (bump f A W) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts
  have hts1 : tsupport (bump f A W) ⊆ Ici 1 := fun u hu => by
    have := hts hu; exact mem_Ici.mpr (by linarith [this.1])
  have hEF' := hEF (bump f A W) hcd hcs hts1 t
  have hbn := hnorm A W hw1
  -- split the sum
  set N := ⌊Real.exp (A + W)⌋₊
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Nat.Prime
    (term f A W t)
  have hmu := muSum_eq (f := f) X lam t
  have hlam := lamSum_eq_finite hsupp (a := A) hw0 t
  have hnu := nuHat_eq f (a := A) hw0 t
  set P := ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), term f A W t n
  have hpp := primePowers_bound hsupp hM0' hw0 hA0 t
  have hkey : (∑ p ∈ primesA X lam, (bpA f X lam p : ℂ) * phaseA t (Real.log p)) -
      phaseA t A * (∫ u, (f u : ℂ) * phaseA (W * t) u) =
      (lamSum (bump f A W) t - ∫ u, (bump f A W u : ℂ) * phaseA t u) - P := by
    rw [hnu, hmu, hlam, ← hsplit]; ring
  rw [hkey]
  -- log(|t|+2) ≤ 3 e^D
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlt : Real.log (|t| + 2) ≤ 3 * Real.exp D := by
    have h1 : |t| + 2 ≤ X ^ 3 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    rw [hD, d, Real.exp_log hlogX]; push_cast at h2; linarith
  have hlt0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hT2 : ‖lamSum (bump f A W) t - ∫ u, (bump f A W u : ℂ) * phaseA t u‖ ≤
      3 * C₀ * K * Real.exp (-A / 2 + 5 * W / 2 + 2 * D) := by
    refine hEF'.trans ?_
    calc C₀ * Real.log (|t| + 2) * ((∫ u, |wtd (bump f A W) u|) +
          ∫ u, |iteratedDeriv 2 (wtd (bump f A W)) u|)
        ≤ C₀ * (3 * Real.exp D) * (K * Real.exp (-(A - W) / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlt hC₀.le) hbn
          · exact add_nonneg (integral_nonneg fun _ => abs_nonneg _)
              (integral_nonneg fun _ => abs_nonneg _)
          · positivity
      _ = 3 * C₀ * K * Real.exp (-A / 2 + W / 2 + D) := by
          rw [show -A / 2 + W / 2 + D = D + (-(A - W) / 2) by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hT1 : ‖P‖ ≤ 4 * M0 * Real.exp (-A / 2 + 5 * W / 2 + 2 * D) := by
    refine hpp.trans ?_
    have hW' : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
    have hD' : D + 1 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
    have hsq : (D + 1) ^ 2 ≤ Real.exp (2 * D) := by
      rw [show 2 * D = D + D by ring, Real.exp_add]; nlinarith
    have heq : (A + W) ^ 2 * (M0 / W) = M0 * W * (D + 1) ^ 2 := by
      rw [haw]; field_simp
    calc 4 * (A + W) ^ 2 * (M0 / W) * Real.exp (-A / 2 + 3 * W / 2)
        = 4 * (M0 * W * (D + 1) ^ 2) * Real.exp (-A / 2 + 3 * W / 2) := by rw [← heq]; ring
      _ ≤ 4 * (M0 * Real.exp W * Real.exp (2 * D)) * Real.exp (-A / 2 + 3 * W / 2) := by
          gcongr
      _ = _ := by rw [mul_assoc M0, ← Real.exp_add, mul_assoc 4, mul_assoc M0,
          ← Real.exp_add]; ring_nf
  calc _ ≤ ‖lamSum (bump f A W) t - ∫ u, (bump f A W u : ℂ) * phaseA t u‖ + ‖P‖ :=
        norm_sub_le _ _
    _ ≤ Q * Real.exp (-A / 2 + 5 * W / 2 + 2 * D) := by rw [hQ]; linarith
    _ ≤ (Q + 1) * Real.exp (-A / 2 + 5 * W / 2 + 2 * D) := by
        gcongr; linarith
    _ = Real.exp (Real.log (Q + 1) + (-A / 2 + 5 * W / 2 + 2 * D)) := by
        rw [Real.exp_add (Real.log (Q + 1)), Real.exp_log (by linarith)]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ W + D by linarith) hlQ]

end SixA1
