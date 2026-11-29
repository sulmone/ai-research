import Mathlib
import CycleBound
import Parameters
import A1Explicit
import Asymp
import Repeat

/-! Appendix A, with the Fourier kernel exp(−itu). All eventual bounds quantify
over real X, uniformly in the whole closed interval of λ. -/
noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Topology ContDiff Classical

namespace Six

structure Phi where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  supp : tsupport f ⊆ Icc (-1) 1
  even : ∀ x, f (-x) = f x
  unimodal : AntitoneOn f (Ici 0)

structure Psi where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  supp : tsupport f ⊆ Ioo 1 2

/-- An even unimodal probability density obtained by normalizing an explicit bump. -/
def defaultPhi : Phi := by
  let g : ℝ → ℝ := fun x => expNegInvGlue (1 - x ^ 2)
  have harg : ContDiff ℝ ∞ (fun x : ℝ => 1 - x ^ 2) := by fun_prop
  have hdiff : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp harg
  have hg : tsupport g ⊆ Icc (-1) 1 := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    have hsq : 1 ≤ x ^ 2 := by
      simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
    exact hx (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hsq))
  have hcompact : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hg
  have hnonneg : ∀ x, 0 ≤ g x := fun _ => expNegInvGlue.nonneg _
  have hg0 : g 0 ≠ 0 := by
    apply (expNegInvGlue.pos_of_pos _).ne'
    norm_num
  have hmass : 0 < ∫ x, g x :=
    hdiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hcompact hnonneg hg0
  let c := ∫ x, g x
  refine ⟨fun x => g x / c, hdiff.div_const c, fun x => div_nonneg (hnonneg x) hmass.le,
    ?_, ?_, ?_, ?_⟩
  · rw [integral_div, div_self hmass.ne']
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    apply hg
    exact subset_closure (show x ∈ Function.support g from
      fun hx0 => hx (by simp [hx0]))
  · intro x
    simp [g]
  · intro u hu v hv huv
    apply div_le_div_of_nonneg_right _ hmass.le
    apply expNegInvGlue.monotone
    change 0 ≤ u at hu
    change 0 ≤ v at hv
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg hu hv)]

/-- A fixed nonnegative smooth mass-one bump strictly inside (1,2). -/
def defaultPsi : Psi := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, b.integral_normed, ?_⟩
  rw [b.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -(1 / 4 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 4 at hx
  constructor <;> linarith

def phase (t u : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))

def hat (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ u, (f u : ℂ) * phase t u

/-- The finite upper cut misses no weighted prime. The smooth factor vanishes
outside the log interval [a−w,a+w]. -/
def primes (X lam : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp (a X lam + w X lam)⌋₊).filter Nat.Prime

def bp (φ : Phi) (X lam : ℝ) (p : ℕ) : ℝ :=
  Real.log p / (w X lam * p) * φ.f ((Real.log p - a X lam) / w X lam)

theorem Phi.bdd (φ : Phi) : ∃ M : ℝ, 0 < M ∧ ∀ x, φ.f x ≤ M := by
  obtain ⟨M, hM⟩ := φ.smooth.continuous.bounded_above_of_compact_support
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) φ.supp)
  exact ⟨max M 1, by positivity, fun x => (le_abs_self _).trans ((hM x).trans (le_max_left _ _))⟩

theorem Psi.bdd (ψ : Psi) : ∃ M : ℝ, 0 < M ∧ ∀ x, ψ.f x ≤ M := by
  obtain ⟨M, hM⟩ := ψ.smooth.continuous.bounded_above_of_compact_support
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (ψ.supp.trans Ioo_subset_Icc_self))
  exact ⟨max M 1, by positivity, fun x => (le_abs_self _).trans ((hM x).trans (le_max_left _ _))⟩

theorem Phi.abs_le_of_ne (φ : Phi) {x : ℝ} (h : φ.f x ≠ 0) : |x| ≤ 1 :=
  abs_le.mpr (φ.supp (subset_tsupport _ h))

theorem Psi.mem_of_ne (ψ : Psi) {x : ℝ} (h : ψ.f x ≠ 0) : 1 < x ∧ x < 2 :=
  ψ.supp (subset_tsupport _ h)

theorem bp_nonneg (φ : Phi) {X lam : ℝ} (hw : 0 ≤ w X lam) (p : ℕ) : 0 ≤ bp φ X lam p :=
  mul_nonneg (div_nonneg (Real.log_natCast_nonneg p) (mul_nonneg hw (Nat.cast_nonneg p)))
    (φ.nonneg _)

/-- A nonzero prime weight forces log p into [a−w, a+w]. -/
theorem bp_band (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) {p : ℕ} (h : bp φ X lam p ≠ 0) :
    a X lam - w X lam ≤ Real.log p ∧ Real.log p ≤ a X lam + w X lam := by
  have hφ : φ.f ((Real.log p - a X lam) / w X lam) ≠ 0 := fun h0 => h (by simp [bp, h0])
  have := abs_le.mp (φ.abs_le_of_ne hφ)
  rw [le_div_iff₀ hw, div_le_iff₀ hw] at *
  constructor <;> linarith [this.1, this.2]

/-- On its band a prime weight is at most (d+1)M/p. -/
theorem bp_le (φ : Phi) {X lam M : ℝ} (hM : ∀ x, φ.f x ≤ M) (hw : 0 < w X lam)
    (hd : 0 < d X) {p : ℕ} (hp : 0 < p) :
    bp φ X lam p ≤ (d X + 1) * M / p := by
  by_cases h : bp φ X lam p = 0
  · rw [h]
    have : 0 ≤ M := (φ.nonneg 0).trans (hM 0)
    positivity
  have hb := (bp_band φ hw h).2
  have hpp : (0:ℝ) < p := by exact_mod_cast hp
  have haw : a X lam = d X * w X lam := by unfold w; field_simp
  have hlog : Real.log p / w X lam ≤ d X + 1 := by
    rw [div_le_iff₀ hw]; nlinarith
  unfold bp
  calc Real.log p / (w X lam * p) * φ.f ((Real.log p - a X lam) / w X lam)
      = (Real.log p / w X lam) * φ.f ((Real.log p - a X lam) / w X lam) / p := by
        field_simp
    _ ≤ (d X + 1) * M / p := by
        gcongr
        · exact φ.nonneg _
        · exact hM _

def muHat (φ : Phi) (X lam t : ℝ) : ℂ :=
  ∑ p ∈ primes X lam, (bp φ X lam p : ℂ) * phase t (Real.log p)

def nuHat (φ : Phi) (X lam t : ℝ) : ℂ :=
  phase t (a X lam) * hat φ.f (w X lam * t)

/-- Fourier weight at one prime. -/
def atomHat (φ : Phi) (X lam t : ℝ) (p : ↥(primes X lam)) : ℂ :=
  (bp φ X lam p : ℂ) * phase t (Real.log (p : ℕ))

/-- Fourier transform of the ordered distinct-prime convolution. -/
def distinctHat (φ : Phi) (X lam t : ℝ) : ℂ :=
  SixCycle.distinctSum (k X lam) (atomHat φ X lam t)

/-- The exact cycle expression with the Fourier prime weights used in (A.2). -/
theorem primeCycleExpansion (φ : Phi) (X lam t : ℝ) :
    distinctHat φ X lam t =
      ∑ σ : Equiv.Perm (Fin (k X lam)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ c : SixCycle.Cycle σ, ∑ p, atomHat φ X lam t p ^ SixCycle.cycleLength σ c :=
  SixCycle.cycleExpansion _ _

/-- Bounds on the individual cycle power sums imply the factorial-times-power bound. -/
theorem primeCycleNormBound (φ : Phi) (X lam t : ℝ) {b : ℝ}
    (h : ∀ j : ℕ, 0 < j → j ≤ k X lam → ‖∑ p, atomHat φ X lam t p ^ j‖ ≤ b ^ j) :
    ‖distinctHat φ X lam t‖ ≤ ((k X lam).factorial : ℝ) * b ^ k X lam :=
  SixCycle.norm_distinctSum_le _ _ h

/-- One ordered tuple's contribution, including the height of the smoothing kernel. -/
def tupleWeight (φ : Phi) (ψ : Psi) (X lam θ z : ℝ)
    (f : Fin (k X lam) → ↥(primes X lam)) : ℝ :=
  if Function.Injective f then
    (∏ i, bp φ X lam (f i)) / δ X θ *
      ψ.f (((∑ i, Real.log (f i : ℕ)) - z) / δ X θ)
  else 0

/-- Kernel smoothing directly in log-position space, with multiplicities of ordered tuples. -/
def discreteDensity (φ : Phi) (ψ : Psi) (X lam θ z : ℝ) : ℝ :=
  ∑ f, tupleWeight φ ψ X lam θ z f

def lowRegion (X lam : ℝ) : Set ℝ := {t | |t| ≤ T₀ X lam}
def midRegion (X lam : ℝ) : Set ℝ := {t | T₀ X lam ≤ |t| ∧ |t| ≤ X ^ 2}

def errorHat (φ : Phi) (X lam t : ℝ) : ℂ :=
  distinctHat φ X lam t - nuHat φ X lam t ^ k X lam

/-- Invert the error on S. The kernel is reflected because D uses ψ((u−z)/δ). -/
def freqPiece (φ : Phi) (ψ : Psi) (X lam θ : ℝ) (S : Set ℝ) (z : ℝ) : ℂ :=
  (∫ t in S, errorHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z)
    / ((2 * Real.pi : ℝ) : ℂ)

/-- Equation (A.1), spelling out the upper envelope hidden by O in the exponent. -/
def A1Bound (φ : Phi) (C lo hi : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi, ∀ t : ℝ, |t| ≤ X ^ 2 →
    ‖muHat φ X lam t - nuHat φ X lam t‖ ≤ Real.exp (-a X lam / 2 + C * (w X lam + d X))

def A1 (φ : Phi) (lo hi : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ A1Bound φ C lo hi

/-- Equation (A.2) bounds the sum of the two absolute values. -/
def A2 (φ : Phi) (lo hi : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi, ∀ t ∈ midRegion X lam,
    ‖distinctHat φ X lam t‖ + ‖nuHat φ X lam t‖ ^ k X lam ≤ X ^ (-(1 / 2 : ℝ) + ε)

/-- Unweighted low-frequency L¹ error and the resulting uniform pointwise estimate. -/
def Low (φ : Phi) (ψ : Psi) (lo hi θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
    IntegrableOn (errorHat φ X lam) (lowRegion X lam) ∧
    (∫ t in lowRegion X lam, ‖errorHat φ X lam t‖) ≤
      Real.exp ((-(3 / 8 : ℝ) + ε) * a X lam) ∧
    ∀ z : ℝ, ‖freqPiece φ ψ X lam θ (lowRegion X lam) z‖ ≤
      ε / (w X lam * Real.sqrt (k X lam))

/-- Squared L² norm in the log-centre variable, with finite integrals stated explicitly. -/
def Middle (φ : Phi) (ψ : Psi) (lo hi θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
    let M := freqPiece φ ψ X lam θ (midRegion X lam)
    Measurable M ∧ Integrable (fun z => ‖M z‖ ^ 2) ∧
    (∫ z, ‖M z‖ ^ 2) ≤ X ^ (-1 + ε) * (∫ t : ℝ, ‖hat ψ.f (δ X θ * t)‖ ^ 2) ∧
    (∫ z, ‖M z‖ ^ 2) ≤ X ^ (-θ + ε)

theorem smoothedExplicitFormula (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) (φ : Phi) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi : ℝ, 0 < lo → lo ≤ hi → A1Bound φ C lo hi :=
  -- All `Six` definitions used here have bodies identical to the `SixA1` copies.
  SixA1.a1_generic rh weil zwc φ.smooth φ.supp

theorem a1_on_interval (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) (φ : Phi)
    {lo hi : ℝ} (hlo : 0 < lo) (hrange : lo ≤ hi) : A1 φ lo hi := by
  obtain ⟨C, hC, h⟩ := smoothedExplicitFormula rh weil zwc φ
  exact ⟨C, hC, h lo hi hlo hrange⟩

open Real FourierTransform SchwartzMap
open scoped ComplexInnerProductSpace

/-- Agreement of the ordinary Fourier integral and the abstract L² transform.
Pair both transforms against smooth compact test functions to identify their representatives. -/
theorem fourierL1L2 {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2) := by
  let F : Lp (α := ℝ) ℂ 2 := 𝓕 (h₂.toLp f)
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro g hd hs
  let G : 𝓢(ℝ, ℂ) := (hs.comp_left (show (Complex.ofRealCLM : ℝ → ℂ) 0 = 0 from rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  have heval (x : ℝ) : G x = (g x : ℂ) := rfl
  have hpair := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G) (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  change Lp.toTemperedDistribution (h₂.toLp f) (𝓕 G) = Lp.toTemperedDistribution F G at hpair
  simp only [Lp.toTemperedDistribution_apply] at hpair
  calc
    _ = ∫ x, G x • 𝓕 f x := by simp [heval, Complex.real_smul]
    _ = ∫ x, 𝓕 (G : ℝ → ℂ) x • f x := by
      symm
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        continuous_fourierChar continuous_inner (G.integrable (μ := volume)) h₁
    _ = ∫ x, (𝓕 G) x • (h₂.toLp f) x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = _ := by simpa [heval, Complex.real_smul] using hpair

/-- Parseval for an L¹∩L² input, allowing a discontinuous frequency cutoff. -/
theorem fourierEnergy {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ z, ‖𝓕 f z‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  let F := h₂.toLp f
  have he := fourierL1L2 h₁ h₂
  refine ⟨(memLp_congr_ae he).mpr (Lp.memLp _), ?_⟩
  have h_energy (g : Lp (α := ℝ) ℂ 2) : (∫ x, ‖g x‖ ^ 2 : ℝ) = ‖g‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    calc
      _ = inner ℂ g g := by
        rw [L2.inner_def]
        apply integral_congr_ae
        exact .of_forall fun x => by simp
      _ = _ := by simp
  calc
    _ = ∫ z, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) z‖ ^ 2 := integral_congr_ae (he.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    _ = ‖𝓕 F‖ ^ 2 := h_energy _
    _ = ‖F‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ t, ‖F t‖ ^ 2 := (h_energy _).symm
    _ = ∫ t, ‖f t‖ ^ 2 := integral_congr_ae (h₂.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

/-- Angular-frequency inverse Fourier transform, expressed in Mathlib's cycles per unit. -/
def angularInv (f : ℝ → ℂ) (z : ℝ) : ℂ := 𝓕 f (z / -(2 * π)) / ((2 * π : ℝ) : ℂ)

theorem angularInvEnergy {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Continuous (angularInv f) ∧ Integrable (fun z => ‖angularInv f z‖ ^ 2) ∧
    (∫ z, ‖angularInv f z‖ ^ 2) = (∫ t, ‖f t‖ ^ 2) / (2 * π) := by
  obtain ⟨hFm, hE⟩ := fourierEnergy h₁ h₂
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  have hpos : 0 < 2 * π := by positivity
  have he (z : ℝ) : ‖angularInv f z‖ ^ 2 =
      ‖𝓕 f (z / -(2 * π))‖ ^ 2 / (2 * π) ^ 2 := by
    simp [angularInv, Complex.norm_real, div_pow]
  refine ⟨(hc.comp (continuous_id.div_const _)).div_const _, ?_, ?_⟩
  · simp_rw [he]
    exact ((hFm.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).comp_div (neg_ne_zero.mpr hpos.ne')).div_const _
  · simp_rw [he]
    rw [integral_div, Measure.integral_comp_div (fun z => ‖𝓕 f z‖ ^ 2), abs_neg,
      abs_of_pos hpos, smul_eq_mul, hE]
    field_simp

lemma hat_eq_fourier (g : ℝ → ℝ) (t : ℝ) :
    hat g t = 𝓕 (fun u => (g u : ℂ)) (t / (2 * π)) := by
  rw [hat, Real.fourier_eq']
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [phase, smul_eq_mul, Real.inner_apply]
  rw [mul_comm (g u : ℂ)]
  congr 2
  push_cast
  field_simp

lemma hat_continuous {g : ℝ → ℝ} (hg : Integrable g) : Continuous (hat g) := by
  have hc : Continuous (𝓕 fun u => (g u : ℂ)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg.ofReal
  change Continuous (fun t => hat g t)
  simp_rw [hat_eq_fourier]
  exact hc.comp (continuous_id.div_const (2 * π))

lemma phiIntegrable (φ : Phi) : Integrable φ.f :=
  φ.smooth.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) φ.supp)

lemma psiCompact (ψ : Psi) : HasCompactSupport ψ.f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (ψ.supp.trans Ioo_subset_Icc_self)

lemma psiIntegrable (ψ : Psi) : Integrable ψ.f :=
  ψ.smooth.continuous.integrable_of_hasCompactSupport (psiCompact ψ)

lemma errorHat_continuous (φ : Phi) (X lam : ℝ) : Continuous (errorHat φ X lam) := by
  have hφ := hat_continuous (phiIntegrable φ)
  unfold errorHat distinctHat SixCycle.distinctSum atomHat nuHat phase
  apply Continuous.sub
  · apply continuous_finsetSum
    intro f _
    by_cases hf : Function.Injective f <;> simp only [hf, ite_true, ite_false]
    · fun_prop
    · fun_prop
  · fun_prop

lemma freqPieceAngular (φ : Phi) (ψ : Psi) (X lam θ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    freqPiece φ ψ X lam θ S = angularInv (S.indicator
      (fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t)))) := by
  ext z
  rw [freqPiece, angularInv, Real.fourier_eq']
  congr 1
  rw [← integral_indicator hS]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  by_cases ht : t ∈ S <;> simp [ht, phase, smul_eq_mul]
  rw [mul_comm _ (Complex.exp _)]
  congr 2
  field_simp

lemma midRegion_compact (X lam : ℝ) : IsCompact (midRegion X lam) := by
  apply isCompact_Icc.of_isClosed_subset (s := Icc (-(X ^ 2)) (X ^ 2))
  · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
  · intro t ht
    exact abs_le.mp ht.2

/-- Exact cutoff Plancherel formula in the paper's angular-frequency convention. -/
theorem middleBandEnergy (φ : Phi) (ψ : Psi) (X lam θ : ℝ) :
    let M := freqPiece φ ψ X lam θ (midRegion X lam)
    let B := (midRegion X lam).indicator (fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t)))
    Continuous M ∧ Integrable (fun z => ‖M z‖ ^ 2) ∧
      (∫ z, ‖M z‖ ^ 2) = (∫ t, ‖B t‖ ^ 2) / (2 * π) := by
  dsimp only
  let g := fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t))
  have hc : Continuous g := (errorHat_continuous φ X lam).mul
    ((hat_continuous (psiIntegrable ψ)).comp (continuous_const.mul continuous_id).neg)
  have hS := midRegion_compact X lam
  have hSm := hS.measurableSet
  have h₁ : Integrable ((midRegion X lam).indicator g) := (hc.continuousOn.integrableOn_compact hS).integrable_indicator hSm
  have h₂ : MemLp ((midRegion X lam).indicator g) 2 := by
    apply (memLp_indicator_iff_restrict hSm.nullMeasurableSet).mpr
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ((hc.norm.pow 2).continuousOn.integrableOn_compact hS)
  rw [freqPieceAngular φ ψ X lam θ hSm]
  exact angularInvEnergy h₁ h₂

lemma kernelEnergyIntegrable (ψ : Psi) : Integrable (fun t => ‖hat ψ.f t‖ ^ 2) := by
  let f : ℝ → ℂ := fun u => (ψ.f u : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp ψ.smooth.continuous
  have hfc : HasCompactSupport f := (psiCompact ψ).comp_left (show (Complex.ofReal : ℝ → ℂ) 0 = 0 from rfl)
  have hfs : HasCompactSupport (fun u => ‖f u‖ ^ 2) :=
    hfc.norm.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have h₂ : MemLp f 2 (volume : Measure ℝ) := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).integrable_of_hasCompactSupport hfs)
  have hfint : Integrable f := (psiIntegrable ψ).ofReal
  have hf₂ : MemLp (𝓕 f) 2 := (fourierEnergy hfint h₂).1
  have hi : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := hf₂.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  simp_rw [hat_eq_fourier]
  exact hi.comp_div (by positivity : (2 * π : ℝ) ≠ 0)

/-- Apply the uniform envelope on a fixed sharp band before rescaling the kernel. -/
lemma middleBandBound (φ : Phi) (ψ : Psi) {X lam θ b : ℝ}
    (hδ : 0 < δ X θ)
    (h : ∀ t ∈ midRegion X lam, ‖errorHat φ X lam t‖ ≤ b) :
    (∫ z, ‖freqPiece φ ψ X lam θ (midRegion X lam) z‖ ^ 2) ≤
      b ^ 2 * (∫ t, ‖hat ψ.f (δ X θ * t)‖ ^ 2) := by
  let S := midRegion X lam
  let B := S.indicator (fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t)))
  let K := fun t => ‖hat ψ.f t‖ ^ 2
  have hK := kernelEnergyIntegrable ψ
  have hs : Integrable (fun t => b ^ 2 * K ((-δ X θ) * t)) :=
    (hK.comp_mul_left' (neg_ne_zero.mpr hδ.ne')).const_mul _
  have hle (t : ℝ) : ‖B t‖ ^ 2 ≤ b ^ 2 * K ((-δ X θ) * t) := by
    by_cases ht : t ∈ S
    · simp only [B, indicator_of_mem ht, norm_mul, mul_pow, K, neg_mul]
      gcongr
      exact h t ht
    · simp only [B, indicator_of_notMem ht, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = (∫ t, ‖B t‖ ^ 2) / (2 * π) := (middleBandEnergy φ ψ X lam θ).2.2
    _ ≤ (∫ t, ‖B t‖ ^ 2) := div_le_self (integral_nonneg (fun t => sq_nonneg _)) (by linarith [Real.pi_gt_three])
    _ ≤ ∫ t, b ^ 2 * K ((-δ X θ) * t) := integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) hs (ae_of_all _ hle)
    _ = b ^ 2 * (∫ t, K (δ X θ * t)) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left K, Measure.integral_comp_mul_left K]
      simp

theorem middlePlancherel (φ : Phi) (ψ : Psi) {lo hi θ : ℝ} (_hlo : 0 < lo) (_hrange : lo ≤ hi)
    (_hθ0 : 0 < θ) (_hθ1 : θ < 1) (h : A2 φ lo hi) : Middle φ ψ lo hi θ := by
  intro ε hε
  let C := 64 * ∫ t, ‖hat ψ.f t‖ ^ 2
  have grows : ∀ᶠ X : ℝ in atTop, C ≤ X ^ (ε / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).eventually_ge_atTop C
  filter_upwards [h (ε / 4) (by positivity), grows, eventually_ge_atTop (1 : ℝ)]
    with X ht hC hX lam hlam
  have hpos : 0 < X := by linarith
  have hd : 0 < δ X θ := by unfold δ; positivity
  let b := X ^ (-(1/2 : ℝ) + ε / 4)
  have herr (t : ℝ) (htm : t ∈ midRegion X lam) : ‖errorHat φ X lam t‖ ≤ b := by
    exact (norm_sub_le _ _).trans (by simpa [norm_pow, b] using ht lam hlam t htm)
  have he := middleBandBound φ ψ hd herr
  obtain ⟨hc, hint, -⟩ := middleBandEnergy φ ψ X lam θ
  refine ⟨hc.measurable, hint, ?_, ?_⟩
  · apply he.trans
    gcongr
    calc
      b ^ 2 = X ^ (-1 + ε / 2) := by
        rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hpos.le]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  · apply he.trans
    rw [Measure.integral_comp_mul_left (fun t => ‖hat ψ.f t‖ ^ 2), abs_of_pos (inv_pos.mpr hd), smul_eq_mul]
    calc
      b ^ 2 * ((δ X θ)⁻¹ * (∫ t, ‖hat ψ.f t‖ ^ 2)) = X ^ (-θ + ε / 2) * C := by
        dsimp [b, C, δ]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, inv_div,
          div_eq_mul_inv 64, ← Real.rpow_neg hpos.le]
        rw [show -θ + ε / 2 = (-(1 / 2 : ℝ) + ε / 4) * ↑(2:ℕ) + -(θ - 1) by push_cast; ring, Real.rpow_add hpos]
        ring
      _ ≤ X ^ (-θ + ε / 2) * X ^ (ε / 2) := by gcongr
      _ = X ^ (-θ + ε) := by rw [← Real.rpow_add hpos]; congr 1; ring

/-! ## Equation (A.2) and the low-frequency estimate -/

theorem norm_phase (t u : ℝ) : ‖phase t u‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem norm_hat_le (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1) (s : ℝ) :
    ‖hat f s‖ ≤ 1 := by
  unfold hat
  calc ‖∫ u, (f u : ℂ) * phase s u‖ ≤ ∫ u, ‖(f u : ℂ) * phase s u‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u, f u := by
        congr 1; ext u
        rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf u)]
    _ = 1 := hm

theorem hat_zero (f : ℝ → ℝ) (hm : (∫ x, f x) = 1) : hat f 0 = 1 := by
  unfold hat phase
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [integral_complex_ofReal, hm, Complex.ofReal_one]

theorem norm_nuHat (φ : Phi) (X lam t : ℝ) :
    ‖nuHat φ X lam t‖ = ‖hat φ.f (w X lam * t)‖ := by
  rw [nuHat, norm_mul, norm_phase, one_mul]

theorem nuHat_zero (φ : Phi) (X lam : ℝ) : nuHat φ X lam 0 = 1 := by
  rw [nuHat, mul_zero, hat_zero _ φ.mass]
  simp [phase]

theorem muHat_zero (φ : Phi) (X lam : ℝ) :
    muHat φ X lam 0 = ((∑ p ∈ primes X lam, bp φ X lam p : ℝ) : ℂ) := by
  rw [muHat]
  push_cast
  simp [phase]

theorem sum_atomHat (φ : Phi) (X lam t : ℝ) :
    ∑ p, atomHat φ X lam t p = muHat φ X lam t := by
  rw [muHat]
  exact Finset.sum_coe_sort (primes X lam) (fun p => (bp φ X lam p : ℂ) * phase t (Real.log p))

theorem norm_moment_le (φ : Phi) {X lam : ℝ} (hw : 0 ≤ w X lam) (t : ℝ) (j : ℕ) :
    ‖∑ p, atomHat φ X lam t p ^ j‖ ≤ ∑ p ∈ primes X lam, bp φ X lam p ^ j := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort (primes X lam) (fun p => bp φ X lam p ^ j)]
  apply Finset.sum_congr rfl
  intro p _
  rw [norm_pow, atomHat, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (bp_nonneg φ hw _)]

/-- Four integrations by parts: |s|⁴ |φ̂(s)| is bounded. -/
theorem phiHatDecay (φ : Phi) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ^ 4 * ‖hat φ.f s‖ ≤ C := by
  let g : ℝ → ℂ := fun u => (φ.f u : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp φ.smooth
  have hφc : HasCompactSupport φ.f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) φ.supp
  have hcs : HasCompactSupport g := hφc.comp_left (show (Complex.ofReal : ℝ → ℂ) 0 = 0 from rfl)
  have hint : ∀ j ≤ 4, Integrable (iteratedDeriv j g) := by
    intro j _
    apply (ContDiff.continuous_iteratedDeriv (𝕜 := ℝ) j hg (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    apply (hcs.iteratedFDeriv (𝕜 := ℝ) j).mono'
    intro x hx
    apply subset_tsupport
    intro h0
    apply hx
    rw [iteratedDeriv_eq_iteratedFDeriv, h0]
    rfl
  let B := (∫ v, ‖g v‖) + ((2 * Real.pi) ^ 4)⁻¹ * ∫ v, ‖iteratedDeriv 4 g v‖
  have hB : 0 ≤ B := by positivity
  refine ⟨(2 * Real.pi) ^ 4 * B + 1, by positivity, ?_⟩
  intro s
  have h := Real.one_add_pow_mul_norm_fourier_le (contDiff_infty.mp hg 4) hint (s / (2 * Real.pi))
  rw [hat_eq_fourier]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs : |s| ^ 4 = (2 * Real.pi) ^ 4 * |s / (2 * Real.pi)| ^ 4 := by
    rw [abs_div, abs_of_pos hpi, div_pow]; field_simp
  rw [hs, mul_assoc]
  have hn := norm_nonneg (FourierTransform.fourier g (s / (2 * Real.pi)))
  have : |s / (2 * Real.pi)| ^ 4 * ‖FourierTransform.fourier g (s / (2 * Real.pi))‖ ≤ B := by
    nlinarith only [h, hn]
  have := mul_le_mul_of_nonneg_left this (pow_pos hpi 4).le
  linarith only [this]


/-- Moments of order j ≥ 1 of a nonnegative family bounded by m. -/
theorem sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {m : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hm : ∀ i ∈ s, f i ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ s, f i ^ j ≤ m ^ (j - 1) * ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm 1 n, Nat.add_sub_cancel, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i hi) (hm i hi) n) (h0 i hi)

set_option maxHeartbeats 2000000 in
/-- Equation (A.2), from (A.1), four-fold decay of φ̂ and the cycle expansion. -/
theorem cycleMiddleBound (φ : Phi) {lo hi : ℝ} (hlo : 0 < lo) (hrange : lo ≤ hi)
    (h : A1 φ lo hi) : A2 φ lo hi := by
  obtain ⟨C, hC, hA1⟩ := h
  obtain ⟨C4, hC4, hdec⟩ := phiHatDecay φ
  obtain ⟨M, hM, hφM⟩ := φ.bdd
  obtain ⟨K, hK, hbasic⟩ := paramBasic hlo hrange
  intro ε hε
  have hD : Tendsto d atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let D := max (max (4 * (C + 1)) (2 * (C + 1) / ε)) (max (Real.log C4 / C) (2 * M))
  filter_upwards [hA1, hbasic, hD.eventually_ge_atTop D,
    eventually_logX (log_le_sqrt (1 / (8 * K * (C + 1))) (by positivity)),
    eventually_logX (log_le_sqrt (1 / (2 * K)) (by positivity)),
    eventually_logX (small_terms (Real.log 2 + Real.log 2 / 2) (K * |Real.log K|)
      (K + (C + 1) * K) (ε / 2) (by positivity))]
    with X hE hb hdD hl1 hl2 hsm lam hlam t ht
  obtain ⟨hX3, hd1, hk1, hkK, hL1, hL2, ha0, hscale⟩ := hb lam hlam
  have hD1 : 4 * (C + 1) ≤ d X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hdD
  have hD2 : 2 * (C + 1) / ε ≤ d X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hdD
  have hD3 : Real.log C4 / C ≤ d X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hdD
  have hD4 : 2 * M ≤ d X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hdD
  have hX0 : 0 < X := by linarith only [hX3]
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith only [hX3])
  have hdpos : 0 < d X := by linarith only [hd1]
  have hkpos : (0:ℝ) < k X lam := by exact_mod_cast hk1
  have hsqpos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX
  have ha : 0 < a X lam := lt_of_lt_of_le (by positivity) ha0
  have hw : 0 < w X lam := div_pos ha hdpos
  have haw : a X lam = d X * w X lam := by unfold w; field_simp
  have hka : (k X lam : ℝ) * a X lam = L X := by unfold a; field_simp
  have hdl : d X = Real.log (Real.log X) := rfl
  -- (C+1)(w+d) ≤ a/2
  have hCw : (C + 1) * w X lam ≤ a X lam / 4 := by
    rw [haw]
    have := mul_le_mul_of_nonneg_right hD1 hw.le
    linarith only [this]
  have hCd : (C + 1) * d X ≤ a X lam / 4 := by
    rw [hdl]
    have h8 := mul_le_mul_of_nonneg_left hl1 (by positivity : (0:ℝ) ≤ C + 1)
    have e : (C + 1) * (1 / (8 * K * (C + 1)) * Real.sqrt (Real.log X)) =
        Real.sqrt (Real.log X) / (2 * K) / 4 := by field_simp; ring
    linarith only [h8, e, ha0]
  have hw1 : 1 ≤ w X lam := by
    have e : 1 / (2 * K) * Real.sqrt (Real.log X) = Real.sqrt (Real.log X) / (2 * K) := by ring
    have hda : d X ≤ a X lam := by rw [hdl]; linarith only [hl2, e, ha0]
    rw [haw] at hda
    by_contra hlt
    push Not at hlt
    nlinarith only [hda, hlt, hdpos]
  -- the two envelopes
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-a X lam / 2 + C * (w X lam + d X)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = Real.exp (-a X lam / 2 + (C + 1) * (w X lam + d X)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; exact Real.exp_pos _
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hb1 : b ≤ 1 := by
    rw [hbdef]; apply Real.exp_le_one_iff.mpr
    linarith only [hCw, hCd]
  have hEb : 2 * E ≤ b := by
    have h2 : (2:ℝ) ≤ Real.exp (w X lam + d X) := by
      have := Real.add_one_le_exp (w X lam + d X)
      linarith only [this, hw1, hd1]
    have e : b = E * Real.exp (w X lam + d X) := by
      rw [hbdef, hEdef, ← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith only [h2, hE0]
  -- the continuous transform is tiny on the middle range
  have ht0 : Real.exp (a X lam / 8) ≤ |t| := ht.1
  have hν : ‖nuHat φ X lam t‖ ≤ E := by
    rw [norm_nuHat]
    have hwt : Real.exp (a X lam / 8) ≤ |w X lam * t| := by
      rw [abs_mul, abs_of_pos hw]
      nlinarith only [ht0, hw1, abs_nonneg t]
    have hpow : Real.exp (a X lam / 2) ≤ |w X lam * t| ^ 4 := by
      have e : Real.exp (a X lam / 2) = Real.exp (a X lam / 8) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hwt 4
    have hdc := hdec (w X lam * t)
    have hC4d : C4 ≤ Real.exp (C * d X) := by
      rw [← Real.exp_log hC4]
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hC] at hD3
      linarith only [hD3]
    have hn := norm_nonneg (hat φ.f (w X lam * t))
    have h1 : Real.exp (a X lam / 2) * ‖hat φ.f (w X lam * t)‖ ≤ C4 :=
      le_trans (mul_le_mul_of_nonneg_right hpow hn) hdc
    have e2 : E = Real.exp (C * d X) * Real.exp (C * w X lam) * Real.exp (-(a X lam / 2)) := by
      rw [hEdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp (C * w X lam) := Real.one_le_exp (by positivity)
    have h4 : Real.exp (a X lam / 2) * Real.exp (-(a X lam / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos (-(a X lam / 2))
    have : ‖hat φ.f (w X lam * t)‖ ≤ C4 * Real.exp (-(a X lam / 2)) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      nlinarith only [this, h4, hn]
    rw [e2]
    have h5 := mul_le_mul_of_nonneg_right hC4d hpos.le
    have h6 : Real.exp (C * d X) * Real.exp (-(a X lam / 2)) ≤
        Real.exp (C * d X) * Real.exp (C * w X lam) * Real.exp (-(a X lam / 2)) := by
      have hp2 : 0 ≤ Real.exp (C * d X) * Real.exp (-(a X lam / 2)) := by positivity
      nlinarith only [h3, hp2]
    linarith only [this, h5, h6]
  have hμ : ‖muHat φ X lam t‖ ≤ b := by
    have h1 := hE lam hlam t ht.2
    rw [← hEdef] at h1
    have := norm_sub_norm_le (muHat φ X lam t) (nuHat φ X lam t)
    linarith only [h1, this, hν, hEb]
  -- total mass
  have hsum : ∑ p ∈ primes X lam, bp φ X lam p ≤ 1 + E := by
    have h0 := hE lam hlam 0 (by simp; positivity)
    rw [← hEdef, muHat_zero, nuHat_zero] at h0
    have : ‖((∑ p ∈ primes X lam, bp φ X lam p : ℝ) : ℂ) - 1‖ =
        |∑ p ∈ primes X lam, bp φ X lam p - 1| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at h0
    linarith only [(abs_le.mp h0).2]
  -- largest weight
  obtain ⟨m, hmdef⟩ : ∃ m, m = (d X + 1) * M * Real.exp (-(a X lam - w X lam)) := ⟨_, rfl⟩
  have hm : ∀ p ∈ primes X lam, bp φ X lam p ≤ m := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpp : (0:ℝ) < p := by exact_mod_cast hpr.pos
    by_cases h0 : bp φ X lam p = 0
    · rw [h0, hmdef]; positivity
    have hband := (bp_band φ hw h0).1
    have h1 := bp_le φ hφM hw hdpos hpr.pos
    have h2 : 1 / (p : ℝ) ≤ Real.exp (-(a X lam - w X lam)) := by
      rw [div_le_iff₀ hpp, ← Real.exp_log hpp, ← Real.exp_add]
      apply Real.one_le_exp
      linarith only [hband]
    rw [hmdef]
    calc bp φ X lam p ≤ (d X + 1) * M / p := h1
      _ = (d X + 1) * M * (1 / p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmb : m ≤ b ^ 2 / 2 := by
    have hexp : 2 * (d X + 1) * M ≤ Real.exp (2 * d X) := by
      have h1 := Real.add_one_le_exp (d X)
      have e : Real.exp (2 * d X) = Real.exp (d X) * Real.exp (d X) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      nlinarith only [h1, hD4, hM, hd1]
    have e1 : b ^ 2 = Real.exp (-a X lam + 2 * (C + 1) * (w X lam + d X)) := by
      rw [hbdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-a X lam + 2 * (C + 1) * (w X lam + d X)) =
        Real.exp (-(a X lam - w X lam)) * Real.exp (2 * d X) *
        Real.exp ((2 * C + 1) * w X lam + 2 * C * d X) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp ((2 * C + 1) * w X lam + 2 * C * d X) := Real.one_le_exp (by positivity)
    rw [hmdef, e1, e2]
    have hp := Real.exp_pos (-(a X lam - w X lam))
    have h4 := mul_le_mul_of_nonneg_left hexp hp.le
    have h5 : 0 ≤ Real.exp (-(a X lam - w X lam)) * Real.exp (2 * d X) := by positivity
    nlinarith only [h4, h5, h3]
  have hm0 : 0 ≤ m := by rw [hmdef]; positivity
  -- moment bounds
  have hmom : ∀ j : ℕ, 0 < j → j ≤ k X lam → ‖∑ p, atomHat φ X lam t p ^ j‖ ≤ b ^ j := by
    intro j hj _
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have : j = 1 := by omega
      subst this
      simp only [pow_one]
      rw [sum_atomHat]
      exact hμ
    have h1 := norm_moment_le φ hw.le t j
    have h2 := sum_pow_le (primes X lam) (bp φ X lam) (fun p _ => bp_nonneg φ hw.le p) hm
      (show 1 ≤ j by omega)
    have hE1 : E ≤ 1 := by linarith only [hEb, hb1]
    have h3 : m ^ (j - 1) * ∑ p ∈ primes X lam, bp φ X lam p ≤ m ^ (j - 1) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hsum, hE1]) (pow_nonneg hm0 _)
    have h4 : m ^ (j - 1) ≤ (b ^ 2 / 2) ^ (j - 1) := pow_le_pow_left₀ hm0 hmb _
    have h5 : (b ^ 2 / 2) ^ (j - 1) * 2 ≤ b ^ j := by
      rw [div_pow, ← pow_mul]
      have h2j : (2:ℝ) ≤ 2 ^ (j - 1) := by
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hbj : b ^ (2 * (j - 1)) ≤ b ^ j := pow_le_pow_of_le_one hb0.le hb1 (by omega)
      have hp : 0 ≤ b ^ (2 * (j - 1)) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hbj, hp, h2j, pow_nonneg hb0.le j]
    have h6 := mul_le_mul_of_nonneg_right h4 (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h1, h2, h3, h5, h6]
  have hdist := primeCycleNormBound φ X lam t hmom
  have hνk : ‖nuHat φ X lam t‖ ^ k X lam ≤ b ^ k X lam :=
    pow_le_pow_left₀ (norm_nonneg _) (hν.trans (by linarith only [hEb, hE0])) _
  -- final count of the losses
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log X := ⟨_, rfl⟩
  rw [← hℓ] at hkK hsm hsqpos hlogX hdl
  have hLℓ : L X = ℓ - Real.log 2 := by rw [hℓ]; exact Real.log_div hX0.ne' (by norm_num)
  have hKs : 0 < K * Real.sqrt ℓ := by positivity
  have hk1' : (1:ℝ) ≤ k X lam := by exact_mod_cast hk1
  have hfac : ((k X lam).factorial : ℝ) ≤ (K * Real.sqrt ℓ) ^ k X lam := by
    have h1 : ((k X lam).factorial : ℝ) ≤ (k X lam : ℝ) ^ k X lam := by
      exact_mod_cast Nat.factorial_le_pow (k X lam)
    exact h1.trans (pow_le_pow_left₀ hkpos.le hkK _)
  have hfac1 : (1:ℝ) ≤ (k X lam).factorial := by exact_mod_cast (k X lam).factorial_pos
  have hbk0 : 0 ≤ b ^ k X lam := by positivity
  have hLHS : ‖distinctHat φ X lam t‖ + ‖nuHat φ X lam t‖ ^ k X lam ≤
      2 * (K * Real.sqrt ℓ) ^ k X lam * b ^ k X lam := by
    have := mul_le_mul_of_nonneg_right hfac hbk0
    nlinarith only [hdist, hνk, this, hfac1, hbk0]
  have hexpform : 2 * (K * Real.sqrt ℓ) ^ k X lam * b ^ k X lam =
      Real.exp (Real.log 2 + (k X lam : ℝ) * Real.log (K * Real.sqrt ℓ) +
        (k X lam : ℝ) * (-a X lam / 2 + (C + 1) * (w X lam + d X))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_nat_mul,
      Real.exp_log hKs, Real.exp_nat_mul, ← hbdef]
  rw [Real.rpow_def_of_pos hX0, ← hℓ]
  refine hLHS.trans (hexpform ▸ Real.exp_le_exp.mpr ?_)
  have hlogK : Real.log (K * Real.sqrt ℓ) ≤ |Real.log K| + Real.log ℓ := by
    rw [Real.log_mul hK.ne' hsqpos.ne', Real.log_sqrt hlogX.le]
    have : 0 ≤ Real.log ℓ := by rw [← hdl]; exact hdpos.le
    linarith only [le_abs_self (Real.log K), this]
  have hlogK0 : 0 ≤ Real.log (K * Real.sqrt ℓ) := Real.log_nonneg (hk1'.trans hkK)
  have t1 : (k X lam : ℝ) * Real.log (K * Real.sqrt ℓ) ≤
      K * Real.sqrt ℓ * (|Real.log K| + Real.log ℓ) := by
    have := mul_le_mul_of_nonneg_right hkK hlogK0
    have := mul_le_mul_of_nonneg_left hlogK hKs.le
    linarith
  have hkw : (k X lam : ℝ) * w X lam * d X = L X := by rw [← hka, haw]; ring
  have hkw0 : 0 ≤ (k X lam : ℝ) * w X lam := by positivity
  have t2 : 2 * (C + 1) * ((k X lam : ℝ) * w X lam) ≤ ε * ℓ := by
    rw [div_le_iff₀ hε] at hD2
    have := mul_le_mul_of_nonneg_right hD2 hkw0
    have hLle : L X ≤ ℓ := by rw [hLℓ]; linarith only [Real.log_pos (by norm_num : (1:ℝ) < 2)]
    nlinarith only [this, hkw, hLle, hε]
  have t3 : (C + 1) * ((k X lam : ℝ) * d X) ≤ (C + 1) * K * (Real.sqrt ℓ * Real.log ℓ) := by
    rw [← hdl]
    have := mul_le_mul_of_nonneg_right hkK hdpos.le
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ C + 1)
    linarith only [this]
  have e : (k X lam : ℝ) * (-a X lam / 2 + (C + 1) * (w X lam + d X)) =
      -(L X) / 2 + (C + 1) * ((k X lam : ℝ) * w X lam) + (C + 1) * ((k X lam : ℝ) * d X) := by
    rw [← hka]; ring
  rw [e, hLℓ]
  nlinarith only [t1, t2, t3, hsm]


/-- Telescoping ordinary powers. -/
theorem norm_pow_sub_pow_le (x y : ℂ) {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * R ^ (n - 1) * ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  calc ∑ i ∈ Finset.range n, ‖x ^ i * y ^ (n - 1 - i)‖
      ≤ ∑ i ∈ Finset.range n, R ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) ≤ R ^ i * R ^ (n - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
                (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
          _ = R ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    _ = n * R ^ (n - 1) := by simp

theorem lowRegion_eq (X lam : ℝ) : lowRegion X lam = Icc (-T₀ X lam) (T₀ X lam) := by
  ext t; simp [lowRegion, abs_le]

/-- The pointwise envelope of the error on a frequency set gives both the L¹ bound
and the bound for the inverse transform. -/
theorem lowFromPointwise (φ : Phi) (ψ : Psi) (X lam θ B : ℝ)
    (h : ∀ t ∈ lowRegion X lam, ‖errorHat φ X lam t‖ ≤ B) :
    IntegrableOn (errorHat φ X lam) (lowRegion X lam) ∧
    (∫ t in lowRegion X lam, ‖errorHat φ X lam t‖) ≤ B * (2 * T₀ X lam) ∧
    ∀ z : ℝ, ‖freqPiece φ ψ X lam θ (lowRegion X lam) z‖ ≤ B * (2 * T₀ X lam) := by
  have hT : 0 < T₀ X lam := Real.exp_pos _
  have hcomp : IsCompact (lowRegion X lam) := by rw [lowRegion_eq]; exact isCompact_Icc
  have hc := errorHat_continuous φ X lam
  have hint : IntegrableOn (errorHat φ X lam) (lowRegion X lam) :=
    hc.continuousOn.integrableOn_compact hcomp
  have hvol : volume.real (lowRegion X lam) = 2 * T₀ X lam := by
    rw [lowRegion_eq, Real.volume_real_Icc_of_le (by linarith)]; ring
  have hL1 : (∫ t in lowRegion X lam, ‖errorHat φ X lam t‖) ≤ B * (2 * T₀ X lam) := by
    have hfin : volume (lowRegion X lam) < ⊤ := by rw [lowRegion_eq]; exact measure_Icc_lt_top
    calc (∫ t in lowRegion X lam, ‖errorHat φ X lam t‖) ≤ ∫ _t in lowRegion X lam, B :=
          setIntegral_mono_on hint.norm (integrableOn_const hfin.ne) hcomp.measurableSet h
      _ = B * (2 * T₀ X lam) := by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
  refine ⟨hint, hL1, fun z => ?_⟩
  have hpi : (1:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  unfold freqPiece
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  have hB : 0 ≤ B * (2 * T₀ X lam) := by
    rcases (lowRegion X lam).eq_empty_or_nonempty with he | ⟨t, ht⟩
    · exfalso
      have : (0:ℝ) ∈ lowRegion X lam := by simp [lowRegion, hT.le]
      rw [he] at this; exact this
    · exact mul_nonneg ((norm_nonneg _).trans (h t ht)) (by positivity)
  have hk := norm_hat_le ψ.f ψ.nonneg ψ.mass
  calc ‖∫ t in lowRegion X lam, errorHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z‖
      ≤ ∫ t in lowRegion X lam, ‖errorHat φ X lam t‖ := by
        apply norm_integral_le_of_norm_le hint.norm
        refine ae_of_all _ fun t => ?_
        rw [norm_mul, norm_mul, norm_phase, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _) (hk _)
    _ ≤ B * (2 * T₀ X lam) := hL1
    _ ≤ B * (2 * T₀ X lam) * (2 * Real.pi) := le_mul_of_one_le_right hB hpi


/-- Largest prime weight. -/
theorem bp_le_max (φ : Phi) {X lam M : ℝ} (hM0 : 0 < M) (hφM : ∀ x, φ.f x ≤ M)
    (hw : 0 < w X lam) (hd : 0 < d X) {p : ℕ} (hp : p ∈ primes X lam) :
    bp φ X lam p ≤ (d X + 1) * M * Real.exp (-(a X lam - w X lam)) := by
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hpp : (0:ℝ) < p := by exact_mod_cast hpr.pos
  by_cases h0 : bp φ X lam p = 0
  · rw [h0]; positivity
  have hband := (bp_band φ hw h0).1
  have h1 := bp_le φ hφM hw hd hpr.pos
  have h2 : 1 / (p : ℝ) ≤ Real.exp (-(a X lam - w X lam)) := by
    rw [div_le_iff₀ hpp, ← Real.exp_log hpp, ← Real.exp_add]
    apply Real.one_le_exp
    linarith only [hband]
  calc bp φ X lam p ≤ (d X + 1) * M / p := h1
    _ = (d X + 1) * M * (1 / p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Total prime mass from (A.1) at t = 0. -/
theorem sum_bp_le (φ : Phi) {X lam E : ℝ}
    (h : ‖muHat φ X lam 0 - nuHat φ X lam 0‖ ≤ E) :
    ∑ p ∈ primes X lam, bp φ X lam p ≤ 1 + E := by
  rw [muHat_zero, nuHat_zero] at h
  have : ‖((∑ p ∈ primes X lam, bp φ X lam p : ℝ) : ℂ) - 1‖ =
      |∑ p ∈ primes X lam, bp φ X lam p - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [this] at h
  linarith only [(abs_le.mp h).2]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- The low-frequency L¹ bound and the uniform pointwise estimate, from (A.1). -/
theorem lowFrequencyL1 (φ : Phi) (ψ : Psi) {lo hi θ : ℝ} (hlo : 0 < lo) (hrange : lo ≤ hi)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : A1 φ lo hi) : Low φ ψ lo hi θ := by
  obtain ⟨C, hC, hA1⟩ := h
  obtain ⟨M, hM, hφM⟩ := φ.bdd
  obtain ⟨K, hK, hbasic⟩ := paramBasic hlo hrange
  intro ε hε
  obtain ⟨e, he⟩ : ∃ e, e = min ε (1 / 4) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have he4 : e ≤ 1 / 4 := by rw [he]; exact min_le_right _ _
  have hD : Tendsto d atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hA1, hbasic, hD.eventually_ge_atTop (max 8 (2 * C / e)),
    eventually_logX (log_small (Real.log (12 * K ^ 2 * M)) 2 (1 / (8 * K)) (by positivity)),
    eventually_logX (log_small (Real.log (12 * K)) (C + 1) (e / (4 * K)) (by positivity)),
    eventually_logX (Real.tendsto_sqrt_atTop.eventually_ge_atTop
      (2 * K * (16 * Real.log (1024 * K ^ 2 / ε))))]
    with X hE hb hdD hl1 hl2 hl3 lam hlam
  obtain ⟨hX3, hd1, hk1, hkK, hL1, hL2, ha0, hscale⟩ := hb lam hlam
  have hD1 : 8 ≤ d X := le_trans (le_max_left _ _) hdD
  have hD2 : 2 * C / e ≤ d X := le_trans (le_max_right _ _) hdD
  have hX0 : 0 < X := by linarith only [hX3]
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith only [hX3])
  have hdpos : 0 < d X := by linarith only [hd1]
  have hkpos : (0:ℝ) < k X lam := by exact_mod_cast hk1
  have hk1' : (1:ℝ) ≤ k X lam := by exact_mod_cast hk1
  have hsqpos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX
  have ha : 0 < a X lam := lt_of_lt_of_le (by positivity) ha0
  have hw : 0 < w X lam := div_pos ha hdpos
  have haw : a X lam = d X * w X lam := by unfold w; field_simp
  have hka : (k X lam : ℝ) * a X lam = L X := by unfold a; field_simp
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log X := ⟨_, rfl⟩
  have hdl : d X = Real.log ℓ := by rw [hℓ]; rfl
  rw [← hℓ] at hkK hsqpos hlogX hl1 hl2 hl3 ha0 hL1 hL2
  rw [← hdl] at hl1 hl2
  have hed : Real.exp (d X) = ℓ := by rw [hdl, Real.exp_log hlogX]
  have hℓ1 : 1 ≤ ℓ := by rw [← hed]; exact Real.one_le_exp hdpos.le
  have hsqℓ : Real.sqrt ℓ ≤ ℓ := Real.sqrt_le_self_iff.mpr (Or.inr hℓ1)
  have hsq2 : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hlogX.le
  -- parameter comparisons
  have hw8 : w X lam ≤ a X lam / 8 := by
    rw [haw]; have := mul_le_mul_of_nonneg_right hD1 hw.le; linarith only [this]
  have hCw : C * w X lam ≤ e * a X lam / 2 := by
    rw [haw]
    rw [div_le_iff₀ he0] at hD2
    have := mul_le_mul_of_nonneg_right hD2 hw.le
    nlinarith only [this, he0]
  have hsa : Real.sqrt ℓ ≤ 2 * K * a X lam := by
    rw [div_le_iff₀ (by positivity)] at ha0; linarith only [ha0]
  have hc1 : Real.log (12 * K ^ 2 * M) + 2 * d X ≤ a X lam / 4 := by
    have : 1 / (8 * K) * Real.sqrt ℓ = Real.sqrt ℓ / (2 * K) / 4 := by field_simp; ring
    linarith only [hl1, this, ha0]
  have hc2 : Real.log (12 * K) + (C + 1) * d X ≤ e * a X lam / 2 := by
    have : e / (4 * K) * Real.sqrt ℓ = e * (Real.sqrt ℓ / (2 * K)) / 2 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left ha0 he0.le
    linarith
  have hc3 : 16 * Real.log (1024 * K ^ 2 / ε) ≤ a X lam := by
    rw [div_le_iff₀ (by positivity)] at ha0
    nlinarith only [hl3, ha0, hK]
  -- polynomial factors
  have hkℓ : (k X lam : ℝ) ≤ K * Real.exp (d X) := by
    rw [hed]; exact hkK.trans (mul_le_mul_of_nonneg_left hsqℓ hK.le)
  have hk2 : (k X lam : ℝ) ^ 2 * (d X + 1) ≤ K ^ 2 * Real.exp (2 * d X) := by
    have h1 : (k X lam : ℝ) ^ 2 ≤ K ^ 2 * ℓ := by
      have := pow_le_pow_left₀ hkpos.le hkK 2
      rw [mul_pow, hsq2] at this; exact this
    have h2 : d X + 1 ≤ ℓ := by rw [← hed]; linarith only [Real.add_one_le_exp (d X)]
    have e2 : Real.exp (2 * d X) = ℓ * ℓ := by rw [← hed, ← Real.exp_add]; ring_nf
    rw [e2]
    have := mul_le_mul h1 h2 (by linarith only [hd1]) (by positivity)
    linarith only [this]
  -- envelopes
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-a X lam / 2 + C * (w X lam + d X)) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = (d X + 1) * M * Real.exp (-(a X lam - w X lam)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hm0 : 0 ≤ m := by rw [hmdef]; positivity
  have hT0 : T₀ X lam = Real.exp (a X lam / 8) := rfl
  have hTX : T₀ X lam ≤ X ^ 2 := by
    have hkL : a X lam ≤ L X := by
      rw [← hka]; exact le_mul_of_one_le_left ha.le hk1'
    have hX2 : X ^ 2 = Real.exp (2 * ℓ) := by
      rw [show (2:ℝ) * ℓ = ℓ + ℓ by ring, Real.exp_add, hℓ, Real.exp_log hX0]; ring
    rw [hT0, hX2]
    apply Real.exp_le_exp.mpr
    linarith only [hkL, hL2, ha, hlogX]
  have hkE : (k X lam : ℝ) * E ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hkℓ hE0.le
    have e1 : K * Real.exp (d X) * E = Real.exp (Real.log K + d X + (-a X lam / 2 + C * (w X lam + d X))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hK, hEdef]
    have hlK : Real.log K ≤ Real.log (12 * K) := Real.log_le_log hK (by linarith only [hK])
    have : Real.exp (Real.log K + d X + (-a X lam / 2 + C * (w X lam + d X))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith only [hlK, hc2, hCw, he4, ha]
    linarith only [h1, e1, this]
  -- total mass and the binomial factor
  have hsum : ∑ p ∈ primes X lam, bp φ X lam p ≤ 1 + E := by
    have h0 := hE lam hlam 0 (by simp; positivity)
    rw [← hEdef] at h0
    exact sum_bp_le φ h0
  have hS0 : 0 ≤ ∑ p ∈ primes X lam, bp φ X lam p :=
    Finset.sum_nonneg fun p _ => bp_nonneg φ hw.le p
  have h3 : (1 + E) ^ (k X lam - 1) ≤ 3 := by
    calc (1 + E) ^ (k X lam - 1) ≤ (1 + E) ^ k X lam :=
          pow_le_pow_right₀ (by linarith only [hE0]) (Nat.sub_le _ _)
      _ ≤ Real.exp E ^ k X lam := pow_le_pow_left₀ (by linarith only [hE0])
          (by linarith only [Real.add_one_le_exp E]) _
      _ = Real.exp ((k X lam : ℝ) * E) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hkE
      _ ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hpt : ∀ t ∈ lowRegion X lam, ‖errorHat φ X lam t‖ ≤
      3 * ((k X lam : ℝ) ^ 2 * m + (k X lam : ℝ) * E) := by
    intro t ht
    have htX : |t| ≤ X ^ 2 := le_trans ht hTX
    have hdiff := hE lam hlam t htX
    rw [← hEdef] at hdiff
    have hμ : ‖muHat φ X lam t‖ ≤ 1 + E := by
      have := norm_moment_le φ hw.le t 1
      simp only [pow_one] at this
      rw [sum_atomHat] at this
      exact this.trans hsum
    have hν : ‖nuHat φ X lam t‖ ≤ 1 + E := by
      rw [norm_nuHat]
      linarith only [norm_hat_le φ.f φ.nonneg φ.mass (w X lam * t), hE0]
    have hpow := norm_pow_sub_pow_le _ _ hμ hν (k X lam)
    have hrep := SixCycle.norm_pow_sum_sub_distinctSum_le (k X lam) (atomHat φ X lam t)
      (fun p => bp φ X lam p) (fun p => by
        rw [atomHat, norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (bp_nonneg φ hw.le _)])
    rw [sum_atomHat] at hrep
    have hrep2 := SixCycle.repeatMass_le (k X lam) (fun p : ↥(primes X lam) => bp φ X lam p)
      (fun p => bp_nonneg φ hw.le _) hm0 (fun p => by
        rw [hmdef]; exact bp_le_max φ hM hφM hw hdpos p.2)
    rw [Finset.sum_coe_sort (primes X lam) (fun p => bp φ X lam p)] at hrep2
    have hSk : (∑ p ∈ primes X lam, bp φ X lam p) ^ (k X lam - 1) ≤ 3 :=
      (pow_le_pow_left₀ hS0 hsum _).trans h3
    have hsplit : errorHat φ X lam t = (muHat φ X lam t ^ k X lam - nuHat φ X lam t ^ k X lam) -
        (muHat φ X lam t ^ k X lam - distinctHat φ X lam t) := by
      unfold errorHat; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    change _ + ‖muHat φ X lam t ^ k X lam - SixCycle.distinctSum (k X lam) (atomHat φ X lam t)‖ ≤ _
    have hk2 : (0:ℝ) ≤ (k X lam : ℝ) ^ 2 * m := by positivity
    have hpw : (1 + E) ^ (k X lam - 1) * ‖muHat φ X lam t - nuHat φ X lam t‖ ≤ 3 * E :=
      mul_le_mul h3 hdiff (norm_nonneg _) (by norm_num)
    have i1 : (k X lam : ℝ) * (1 + E) ^ (k X lam - 1) * ‖muHat φ X lam t - nuHat φ X lam t‖ ≤
        (k X lam : ℝ) * (3 * E) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpw hkpos.le
    have i2 := mul_le_mul_of_nonneg_left hSk hk2
    linarith only [hpow, hrep, hrep2, i1, i2]
  obtain ⟨hint, hL1b, hzb⟩ := lowFromPointwise φ ψ X lam θ _ hpt
  have hT0pos : 0 < T₀ X lam := Real.exp_pos _
  -- the two pieces of the envelope after integrating over [−T₀, T₀]
  have hsix (c u : ℝ) (hc : 0 < c) : 6 * c * Real.exp u = Real.exp (Real.log (12 * c) + u) / 2 := by
    rw [Real.exp_add, Real.exp_log (by positivity)]; ring
  have hP1 : 6 * ((k X lam : ℝ) ^ 2 * m) * T₀ X lam ≤
      Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) / 2 := by
    have e1 : (k X lam : ℝ) ^ 2 * m * T₀ X lam =
        (k X lam : ℝ) ^ 2 * (d X + 1) * M * Real.exp (-(a X lam - w X lam) + a X lam / 8) := by
      rw [hmdef, hT0, Real.exp_add]; ring
    have h1 : (k X lam : ℝ) ^ 2 * (d X + 1) * M * Real.exp (-(a X lam - w X lam) + a X lam / 8) ≤
        K ^ 2 * M * Real.exp (2 * d X + (-(a X lam - w X lam) + a X lam / 8)) := by
      rw [Real.exp_add (2 * d X)]
      have := mul_le_mul_of_nonneg_right hk2
        (by positivity : (0:ℝ) ≤ M * Real.exp (-(a X lam - w X lam) + a X lam / 8))
      linarith only [this]
    have h2 := hsix (K ^ 2 * M) (2 * d X + (-(a X lam - w X lam) + a X lam / 8)) (by positivity)
    have h3 : Real.exp (Real.log (12 * (K ^ 2 * M)) + (2 * d X + (-(a X lam - w X lam) + a X lam / 8)))
        ≤ Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) := by
      apply Real.exp_le_exp.mpr
      rw [show 12 * (K ^ 2 * M) = 12 * K ^ 2 * M by ring]
      nlinarith only [hc1, hw8, he0, ha]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 6)
    calc 6 * ((k X lam : ℝ) ^ 2 * m) * T₀ X lam = 6 * ((k X lam : ℝ) ^ 2 * m * T₀ X lam) := by ring
      _ ≤ 6 * (K ^ 2 * M * Real.exp (2 * d X + (-(a X lam - w X lam) + a X lam / 8))) := by
          rw [e1]; exact this
      _ = 6 * (K ^ 2 * M) * Real.exp (2 * d X + (-(a X lam - w X lam) + a X lam / 8)) := by ring
      _ ≤ _ := by rw [h2]; linarith only [h3]
  have hP2 : 6 * ((k X lam : ℝ) * E) * T₀ X lam ≤
      Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) / 2 := by
    have h1 : (k X lam : ℝ) * E * T₀ X lam ≤
        K * Real.exp (d X + (-a X lam / 2 + C * (w X lam + d X)) + a X lam / 8) := by
      rw [Real.exp_add, Real.exp_add, ← hEdef, ← hT0]
      have := mul_le_mul_of_nonneg_right hkℓ (by positivity : (0:ℝ) ≤ E * T₀ X lam)
      linarith only [this]
    have h2 := hsix K (d X + (-a X lam / 2 + C * (w X lam + d X)) + a X lam / 8) hK
    have h3 : Real.exp (Real.log (12 * K) + (d X + (-a X lam / 2 + C * (w X lam + d X)) + a X lam / 8))
        ≤ Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hc2, hCw, he0, ha]
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 6)
    calc 6 * ((k X lam : ℝ) * E) * T₀ X lam = 6 * ((k X lam : ℝ) * E * T₀ X lam) := by ring
      _ ≤ 6 * (K * Real.exp (d X + (-a X lam / 2 + C * (w X lam + d X)) + a X lam / 8)) := this
      _ = 6 * K * Real.exp (d X + (-a X lam / 2 + C * (w X lam + d X)) + a X lam / 8) := by ring
      _ ≤ _ := by rw [h2]; linarith only [h3]
  have hB : 3 * ((k X lam : ℝ) ^ 2 * m + (k X lam : ℝ) * E) * (2 * T₀ X lam) ≤
      Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) := by
    have : 3 * ((k X lam : ℝ) ^ 2 * m + (k X lam : ℝ) * E) * (2 * T₀ X lam) =
        6 * ((k X lam : ℝ) ^ 2 * m) * T₀ X lam + 6 * ((k X lam : ℝ) * E) * T₀ X lam := by ring
    linarith only [this, hP1, hP2]
  have hBε : Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) ≤ Real.exp ((-(3 / 8 : ℝ) + ε) * a X lam) :=
    Real.exp_le_exp.mpr (by nlinarith only [heε, ha])
  refine ⟨hint, hL1b.trans (hB.trans hBε), fun z => (hzb z).trans (hB.trans ?_)⟩
  -- the pointwise bound beats 1/(w√k)
  have hsk : 0 < Real.sqrt (k X lam) := Real.sqrt_pos.mpr hkpos
  rw [le_div_iff₀ (mul_pos hw hsk)]
  have hwa : w X lam ≤ a X lam := by
    rw [haw]; have := mul_le_mul_of_nonneg_right hd1 hw.le; linarith only [this]
  have hskk : Real.sqrt (k X lam) ≤ k X lam := Real.sqrt_le_self_iff.mpr (Or.inr hk1')
  have hk2a : (k X lam : ℝ) ≤ 2 * K ^ 2 * a X lam := by
    have := mul_le_mul_of_nonneg_left hsa hK.le
    nlinarith only [hkK, this]
  have hwk : w X lam * Real.sqrt (k X lam) ≤ 2 * K ^ 2 * a X lam ^ 2 := by
    have := mul_le_mul hwa (hskk.trans hk2a) hsk.le ha.le
    nlinarith only [this]
  have hsq : a X lam ^ 2 ≤ 512 * Real.exp (a X lam / 16) := by
    have := Real.pow_div_factorial_le_exp (a X lam / 16) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith only [this]
  have hex : Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) ≤ Real.exp (-(a X lam / 8)) :=
    Real.exp_le_exp.mpr (by nlinarith only [he4, ha])
  have hlog : 1024 * K ^ 2 / ε ≤ Real.exp (a X lam / 16) := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < 1024 * K ^ 2 / ε)]
    exact Real.exp_le_exp.mpr (by linarith only [hc3])
  have hsplit : Real.exp (-(a X lam / 8)) * Real.exp (a X lam / 16) * Real.exp (a X lam / 16) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp; ring_nf
  have he8 := Real.exp_pos (-(a X lam / 8))
  have he16 := Real.exp_pos (a X lam / 16)
  calc Real.exp ((-(3 / 8 : ℝ) + e) * a X lam) * (w X lam * Real.sqrt (k X lam))
      ≤ Real.exp (-(a X lam / 8)) * (2 * K ^ 2 * (512 * Real.exp (a X lam / 16))) := by
        apply mul_le_mul hex _ (by positivity) he8.le
        nlinarith only [hwk, hsq, hK]
    _ = 1024 * K ^ 2 * (Real.exp (-(a X lam / 8)) * Real.exp (a X lam / 16)) := by ring
    _ ≤ ε := by
        rw [div_le_iff₀ hε] at hlog
        have h1 : Real.exp (-(a X lam / 8)) * Real.exp (a X lam / 16) * (1024 * K ^ 2) ≤
            Real.exp (-(a X lam / 8)) * Real.exp (a X lam / 16) * (Real.exp (a X lam / 16) * ε) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        nlinarith only [h1, hsplit, hε]


end Six
