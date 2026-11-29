import AnalysisSix
import Conversion
import Floor

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal
namespace Six

def threshold (c X lam : ℝ) : ℝ := c / (w X lam * Real.sqrt (k X lam))

/-- Ordinary x-length of the set where the smoothed ordered-tuple density is too small. -/
def badReal (φ : Phi) (ψ : Psi) (X lam θ c : ℝ) : Set ℝ :=
  {x | x ∈ Icc X (2 * X + 1) ∧
    discreteDensity φ ψ X lam θ (Real.log (x / 2)) < threshold c X lam}

/-- Continuous main term and high-frequency tail. After removing low and tail
errors, twice the threshold is available before the middle error is charged.
The threshold squared costs only a subpower of X in Chebyshev. -/
def Margin (φ : Phi) (ψ : Psi) (lo hi θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
    let r := threshold c X lam
    0 < r ∧ 1 / r ^ 2 ≤ X ^ ε ∧ ∀ x ∈ Icc X (2 * X + 1),
      2 * r ≤ discreteDensity φ ψ X lam θ (Real.log (x / 2)) +
        ‖freqPiece φ ψ X lam θ (midRegion X lam) (Real.log (x / 2))‖

/-- Kernel D_ω after n independent draws from the continuous one-prime law.
At n = 0 the input law is a point mass at 0. -/
def continuousDensity (φ : Phi) (ψ : Psi) (X lam θ : ℝ) : ℕ → ℝ → ℝ
  | 0, z => ψ.f (-z / δ X θ) / δ X θ
  | n+1, z => ∫ u, (φ.f ((u - a X lam) / w X lam) / w X lam) *
      continuousDensity φ ψ X lam θ n (z - u)

section ReferenceAndTailHelpers
open scoped BigOperators Topology ContDiff Classical
open Real FourierTransform SchwartzMap

/-- The kernel as a complex Schwartz function. -/
def psiSchwartz (ψ : Psi) : 𝓢(ℝ, ℂ) :=
  ((psiCompact ψ).comp_left (show (Complex.ofRealCLM : ℝ → ℂ) 0 = 0 from rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ψ.smooth)

lemma psiSchwartz_apply (ψ : Psi) (x : ℝ) : psiSchwartz ψ x = (ψ.f x : ℂ) := rfl

lemma psiSchwartz_coe (ψ : Psi) : (psiSchwartz ψ : ℝ → ℂ) = fun u => (ψ.f u : ℂ) := rfl

lemma fourier_psi_integrable (ψ : Psi) : Integrable (𝓕 (fun u => (ψ.f u : ℂ))) := by
  rw [← psiSchwartz_coe, ← SchwartzMap.fourier_coe]
  exact (𝓕 (psiSchwartz ψ)).integrable

lemma hatPsi_integrable (ψ : Psi) : Integrable (hat ψ.f) := by
  have h := (fourier_psi_integrable ψ).comp_div (by positivity : (2 * π : ℝ) ≠ 0)
  have e : hat ψ.f = fun t => 𝓕 (fun u => (ψ.f u : ℂ)) (t / (2 * π)) :=
    funext (hat_eq_fourier _)
  rw [e]; exact h

/-- Rapid decay, power 7. -/
lemma hatPsi_decay (ψ : Psi) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ^ 7 * ‖hat ψ.f s‖ ≤ C := by
  let F := 𝓕 (psiSchwartz ψ)
  let C₀ := SchwartzMap.seminorm ℝ 7 0 F
  refine ⟨(2 * π) ^ 7 * C₀, by positivity, fun s => ?_⟩
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 7 (s / (2 * π))
  have hF : F (s / (2 * π)) = hat ψ.f s := by
    rw [hat_eq_fourier]; rfl
  rw [hF, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π), div_pow] at h
  have hp : (0 : ℝ) < (2 * π) ^ 7 := by positivity
  calc |s| ^ 7 * ‖hat ψ.f s‖ = (2 * π) ^ 7 * (|s| ^ 7 / (2 * π) ^ 7 * ‖hat ψ.f s‖) := by
        field_simp
    _ ≤ _ := by gcongr

/-- Fourier inversion for the kernel, angular frequency. -/
lemma psi_inversion (ψ : Psi) (v : ℝ) :
    (ψ.f v : ℂ) = (∫ t, hat ψ.f t * phase (-t) v) / ((2 * π : ℝ) : ℂ) := by
  have hc : Continuous (fun u => (ψ.f u : ℂ)) := Complex.continuous_ofReal.comp ψ.smooth.continuous
  have hinv := congrFun (hc.fourierInv_fourier_eq (psiIntegrable ψ).ofReal
    (fourier_psi_integrable ψ)) v
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv]
  have hsub := Measure.integral_comp_mul_left (fun t => hat ψ.f t * phase (-t) v) (2 * π)
  rw [abs_of_pos (by positivity : (0:ℝ) < (2 * π)⁻¹), Complex.real_smul] at hsub
  have key : (∫ t, hat ψ.f t * phase (-t) v) =
      ((2 * π : ℝ) : ℂ) * ∫ x, hat ψ.f (2 * π * x) * phase (-(2 * π * x)) v := by
    rw [hsub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
      one_mul]
  rw [key, mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0))]
  congr 1; ext ξ
  rw [hat_eq_fourier, show 2 * π * ξ / (2 * π) = ξ by field_simp]
  simp only [phase, smul_eq_mul, Real.inner_apply]
  rw [mul_comm]
  congr 2
  push_cast; ring

/-- Inversion for one translated, dilated kernel. This is the integrand shape of `freqPiece`. -/
lemma kernel_inversion (ψ : Psi) {δ : ℝ} (hδ : 0 < δ) (s z : ℝ) :
    ((ψ.f ((s - z) / δ) / δ : ℝ) : ℂ) =
      (∫ t, phase t s * hat ψ.f (-(δ * t)) * phase (-t) z) / ((2 * π : ℝ) : ℂ) := by
  set v := (s - z) / δ
  let H : ℝ → ℂ := fun t => hat ψ.f t * phase (-t) v
  have hsub := Measure.integral_comp_mul_left H (-δ)
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hδ), Complex.real_smul] at hsub
  have hpt : (fun τ => phase τ s * hat ψ.f (-(δ * τ)) * phase (-τ) z) = fun τ => H (-δ * τ) := by
    ext τ
    simp only [H, phase, v]
    rw [mul_comm (Complex.exp _) (hat ψ.f _), mul_assoc, ← Complex.exp_add, neg_mul]
    rw [show -(δ * τ) = -δ * τ by ring]
    congr 2
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    push_cast
    field_simp
    ring
  rw [hpt, hsub, Complex.ofReal_div, psi_inversion ψ v]
  push_cast
  field_simp
  rfl

-- `norm_phase` (same statement) is proved in AnalysisSix.lean.

lemma phase_continuous : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by
  unfold phase; fun_prop

lemma phase_add (t u v : ℝ) : phase t (u + v) = phase t u * phase t v := by
  simp only [phase, ← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_hat_phi_le (φ : Phi) (s : ℝ) : ‖hat φ.f s‖ ≤ 1 := by
  calc ‖hat φ.f s‖ ≤ ∫ u, ‖(φ.f u : ℂ) * phase s u‖ := norm_integral_le_integral_norm _
    _ = ∫ u, φ.f u := by
      congr 1; ext u; rw [norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (φ.nonneg u)]
    _ = 1 := φ.mass

lemma norm_nuHat_le (φ : Phi) (X lam t : ℝ) : ‖nuHat φ X lam t‖ ≤ 1 := by
  rw [nuHat, norm_mul, norm_phase, one_mul]; exact norm_hat_phi_le φ _

/-- The one-prime continuous law, uncentred. -/
def rhoA (φ : Phi) (X lam u : ℝ) : ℝ := φ.f ((u - a X lam) / w X lam) / w X lam

lemma nuHat_eq (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) (t : ℝ) :
    nuHat φ X lam t = ∫ u, (rhoA φ X lam u : ℂ) * phase t u := by
  set A := a X lam; set W := w X lam
  let F : ℝ → ℂ := fun u => (rhoA φ X lam u : ℂ) * phase t u
  rw [← integral_add_right_eq_self F A]
  let H : ℝ → ℂ := fun v => ((φ.f v / W : ℝ) : ℂ) * phase t (W * v + A)
  have e : (fun u => F (u + A)) = fun u => H (u / W) := by
    ext u
    simp only [F, H, rhoA]
    rw [mul_div_cancel₀ u hw.ne', show u + A - A = u by ring]
  rw [e, Measure.integral_comp_div H W, abs_of_pos hw, Complex.real_smul, ← integral_const_mul,
    nuHat, hat, ← integral_const_mul]
  congr 1; ext v
  simp only [H]
  rw [phase_add, show phase t (W * v) = phase (W * t) v by simp only [phase]; congr 1; push_cast; ring]
  have hW : (W : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast
  field_simp
  rw [mul_comm t W]
  ring

lemma phi_test (φ : Phi) : SixFloor.TestDensity φ.f where
  cont := φ.smooth.continuous
  nonneg := φ.nonneg
  mass := φ.mass
  supp := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => by
    have := abs_le.mpr (φ.supp h); linarith)
  sym := SixFloor.symUnimodal_of_even_antitone φ.even φ.unimodal

lemma rhoA_eq (φ : Phi) (X lam u : ℝ) :
    rhoA φ X lam u = SixFloor.rho0 φ.f (w X lam) (u - a X lam) := rfl

lemma rhoA_good (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) :
    SixFloor.Good (w X lam) (φ.f 0) 0 (SixFloor.rho0 φ.f (w X lam)) :=
  SixFloor.good_rho0 (phi_test φ) hw

lemma rhoA_integrable (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) : Integrable (rhoA φ X lam) := by
  have := (rhoA_good φ hw).integrable.comp_sub_right (a X lam)
  exact this

lemma rhoA_continuous (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) : Continuous (rhoA φ X lam) :=
  (rhoA_good φ hw).cont.comp (continuous_id.sub continuous_const)

lemma rhoA_nonneg (φ : Phi) {X lam : ℝ} (hw : 0 < w X lam) (u : ℝ) : 0 ≤ rhoA φ X lam u :=
  (rhoA_good φ hw).nonneg _

lemma kernelHat_integrable (ψ : Psi) (δ : ℝ) (hδ : δ ≠ 0) :
    Integrable (fun t => hat ψ.f (-(δ * t))) := by
  have := (hatPsi_integrable ψ).comp_mul_left' (neg_ne_zero.mpr hδ)
  simpa [neg_mul] using this

lemma nuHat_continuous (φ : Phi) (X lam : ℝ) : Continuous (nuHat φ X lam) := by
  have h := hat_continuous (phiIntegrable φ)
  unfold nuHat phase
  fun_prop

/-- The continuous reference has Fourier transform ν̂ᵏ times the reflected kernel. -/
lemma cD_fourier (φ : Phi) (ψ : Psi) {X lam θ : ℝ} (hw : 0 < w X lam) (hδ : 0 < δ X θ)
    (n : ℕ) (z : ℝ) :
    ((continuousDensity φ ψ X lam θ n z : ℝ) : ℂ) =
      (∫ t, nuHat φ X lam t ^ n * hat ψ.f (-(δ X θ * t)) * phase (-t) z) /
        ((2 * π : ℝ) : ℂ) := by
  induction n generalizing z with
  | zero =>
    rw [continuousDensity, show -z / δ X θ = (0 - z) / δ X θ by ring, kernel_inversion ψ hδ 0 z]
    congr 1; congr 1; ext t
    simp [phase]
  | succ n ih =>
    have e0 : continuousDensity φ ψ X lam θ (n + 1) z =
        ∫ u, rhoA φ X lam u * continuousDensity φ ψ X lam θ n (z - u) := rfl
    rw [e0, ← integral_complex_ofReal]
    push_cast
    simp only [ih]
    push_cast
    set N := nuHat φ X lam with hN
    set Kt := fun t => hat ψ.f (-(δ X θ * t)) with hKt
    have hK' : ∀ t, hat ψ.f (-(δ X θ * t)) = Kt t := fun t => rfl
    simp only [hK']
    have hKi := kernelHat_integrable ψ (δ X θ) hδ.ne'
    have hNc := nuHat_continuous φ X lam
    have hHc := hat_continuous (psiIntegrable ψ)
    have hRc := rhoA_continuous φ hw
    have hprod : Integrable (Function.uncurry fun u t =>
        (rhoA φ X lam u : ℂ) * (N t ^ n * Kt t * phase (-t) (z - u))) (volume.prod volume) := by
      refine Integrable.mono' ((rhoA_integrable φ hw).mul_prod hKi.norm) ?_ (ae_of_all _ ?_)
      · apply Continuous.aestronglyMeasurable
        change Continuous (fun p : ℝ × ℝ => (rhoA φ X lam p.1 : ℂ) *
          (nuHat φ X lam p.2 ^ n * hat ψ.f (-(δ X θ * p.2)) * phase (-p.2) (z - p.1)))
        unfold phase
        fun_prop
      · rintro ⟨u, t⟩
        simp only [Function.uncurry_apply_pair, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (rhoA_nonneg φ hw u), norm_phase, mul_one]
        apply mul_le_mul_of_nonneg_left _ (rhoA_nonneg φ hw u)
        have : ‖N t‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_nuHat_le φ X lam t)
        calc ‖N t‖ ^ n * ‖Kt t‖ ≤ 1 * ‖Kt t‖ := by gcongr
          _ = _ := one_mul _
    have hl : (∫ u, (rhoA φ X lam u : ℂ) *
        ((∫ t, N t ^ n * Kt t * phase (-t) (z - u)) / ((2 * π : ℝ) : ℂ))) =
        (∫ u, ∫ t, (rhoA φ X lam u : ℂ) * (N t ^ n * Kt t * phase (-t) (z - u))) /
          ((2 * π : ℝ) : ℂ) := by
      rw [← integral_div]; congr 1; ext u; rw [integral_const_mul]; ring
    have hinner (t : ℝ) : (∫ u, (rhoA φ X lam u : ℂ) * (N t ^ n * Kt t * phase (-t) (z - u))) =
        N t ^ (n + 1) * Kt t * phase (-t) z := by
      have hp (u : ℝ) : phase (-t) (z - u) = phase (-t) z * phase t u := by
        rw [sub_eq_add_neg, phase_add]; congr 1; simp only [phase]; congr 1; push_cast; ring
      simp_rw [hp]
      rw [show (fun u => (rhoA φ X lam u : ℂ) * (N t ^ n * Kt t * (phase (-t) z * phase t u))) =
          fun u => (N t ^ n * Kt t * phase (-t) z) * ((rhoA φ X lam u : ℂ) * phase t u) by
          ext u; ring, integral_const_mul, ← nuHat_eq φ hw t, pow_succ]
      ring
    push_cast at hl
    rw [hl, integral_integral_swap hprod]
    simp_rw [hinner]

lemma norm_distinctSum_le_pow {α : Type*} [Fintype α] (k : ℕ) (z : α → ℂ) :
    ‖SixCycle.distinctSum k z‖ ≤ (∑ x, ‖z x‖) ^ k := by
  unfold SixCycle.distinctSum
  calc _ ≤ ∑ f : Fin k → α, ‖if Function.Injective f then ∏ i, z (f i) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ f : Fin k → α, ∏ i, ‖z (f i)‖ := by
      apply Finset.sum_le_sum; intro f _
      split_ifs
      · rw [norm_prod]
      · rw [norm_zero]; positivity
    _ = (∑ x, ‖z x‖) ^ k := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma phase_sum {ι : Type*} (s : Finset ι) (t : ℝ) (u : ι → ℝ) :
    phase t (∑ i ∈ s, u i) = ∏ i ∈ s, phase t (u i) := by
  simp only [phase, ← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]

lemma integrable_kernel_mul (ψ : Psi) {δ : ℝ} (hδ : δ ≠ 0) {c : ℝ → ℂ} (hc : Continuous c)
    {B : ℝ} (hB : ∀ t, ‖c t‖ ≤ B) (z : ℝ) :
    Integrable (fun t => c t * hat ψ.f (-(δ * t)) * phase (-t) z) := by
  have h1 := (kernelHat_integrable ψ δ hδ).bdd_mul hc.aestronglyMeasurable (ae_of_all _ hB)
  refine h1.mul_bdd (c := 1) ?_ (ae_of_all _ fun t => (norm_phase _ _).le)
  apply Continuous.aestronglyMeasurable
  unfold phase; fun_prop

lemma norm_atomHat (φ : Phi) (X lam t : ℝ) (p : ↥(primes X lam)) :
    ‖atomHat φ X lam t p‖ = |bp φ X lam p| := by
  rw [atomHat, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma distinctHat_bound (φ : Phi) (X lam t : ℝ) :
    ‖distinctHat φ X lam t‖ ≤ (∑ p : ↥(primes X lam), |bp φ X lam p|) ^ k X lam := by
  have := norm_distinctSum_le_pow (k X lam) (atomHat φ X lam t)
  simp only [norm_atomHat] at this
  exact this

lemma distinctHat_continuous (φ : Phi) (X lam : ℝ) : Continuous (distinctHat φ X lam) := by
  unfold distinctHat SixCycle.distinctSum atomHat phase
  apply continuous_finsetSum
  intro f _
  by_cases hf : Function.Injective f <;> simp only [hf, ite_true, ite_false]
  · fun_prop
  · fun_prop

/-- The discrete density in Fourier form. -/
lemma discrete_fourier (φ : Phi) (ψ : Psi) {X lam θ : ℝ} (hδ : 0 < δ X θ) (z : ℝ) :
    ((discreteDensity φ ψ X lam θ z : ℝ) : ℂ) =
      (∫ t, distinctHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z) /
        ((2 * π : ℝ) : ℂ) := by
  let c : (Fin (k X lam) → ↥(primes X lam)) → ℝ → ℂ := fun f t =>
    if Function.Injective f then ∏ i, atomHat φ X lam t (f i) else 0
  have hcc (f) : Continuous (c f) := by
    simp only [c]
    by_cases hf : Function.Injective f <;> simp only [hf, ite_true, ite_false]
    · unfold atomHat phase; fun_prop
    · fun_prop
  have hcb (f) : ∀ t, ‖c f t‖ ≤ ∏ i, |bp φ X lam (f i)| := by
    intro t; simp only [c]
    split_ifs
    · rw [norm_prod]; simp only [norm_atomHat]; rfl
    · rw [norm_zero]; exact Finset.prod_nonneg fun i _ => abs_nonneg _
  have hint (f) := integrable_kernel_mul ψ hδ.ne' (hcc f) (hcb f) z
  have hterm (f) : ((tupleWeight φ ψ X lam θ z f : ℝ) : ℂ) =
      (∫ t, c f t * hat ψ.f (-(δ X θ * t)) * phase (-t) z) / ((2 * π : ℝ) : ℂ) := by
    simp only [tupleWeight, c]
    split_ifs with hf
    · have hk := kernel_inversion ψ hδ (∑ i, Real.log ((f i : ℕ) : ℝ)) z
      rw [show ((∏ i, bp φ X lam (f i)) / δ X θ * ψ.f ((∑ i, Real.log ((f i : ℕ) : ℝ) - z) / δ X θ))
          = (∏ i, bp φ X lam (f i)) * (ψ.f ((∑ i, Real.log ((f i : ℕ) : ℝ) - z) / δ X θ) / δ X θ)
          by ring, Complex.ofReal_mul, hk, mul_div_assoc', ← integral_const_mul]
      congr 1; congr 1; ext t
      simp only [atomHat, Finset.prod_mul_distrib, ← phase_sum, Complex.ofReal_prod]
      ring
    · simp
  rw [discreteDensity, Complex.ofReal_sum]
  simp only [hterm]
  rw [← Finset.sum_div, ← integral_finsetSum _ (fun f _ => hint f)]
  congr 1; congr 1; ext t
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  simp only [c, distinctHat, SixCycle.distinctSum]
  congr 1; ext f; congr

/-- Low, middle and tail bands cover the line; they meet only at |t| = T. -/
lemma three_split {g : ℝ → ℂ} (hg : Integrable g) {T Y : ℝ} (hT : T ≤ Y) :
    (∫ t, g t) = (∫ t in {t : ℝ | |t| ≤ T}, g t) + (∫ t in {t : ℝ | T ≤ |t| ∧ |t| ≤ Y}, g t) +
      ∫ t in {t : ℝ | Y < |t|}, g t := by
  have hS : MeasurableSet {t : ℝ | |t| ≤ Y} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hc : {t : ℝ | |t| ≤ Y}ᶜ = {t : ℝ | Y < |t|} := by ext t; simp
  rw [← integral_add_compl hS hg, hc]
  congr 1
  have hu : {t : ℝ | |t| ≤ Y} = {t : ℝ | |t| ≤ T} ∪ {t : ℝ | T ≤ |t| ∧ |t| ≤ Y} := by
    ext t; simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h; by_cases h' : |t| ≤ T
      · exact Or.inl h'
      · exact Or.inr ⟨by linarith [not_le.mp h'], h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hmid : MeasurableSet {t : ℝ | T ≤ |t| ∧ |t| ≤ Y} :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hdis : AEDisjoint volume {t : ℝ | |t| ≤ T} {t : ℝ | T ≤ |t| ∧ |t| ≤ Y} := by
    apply measure_mono_null (t := {T, -T}) _ ((Set.toFinite _).measure_zero _)
    rintro t ⟨h1, h2, -⟩
    have : |t| = T := le_antisymm h1 h2
    rcases abs_eq (by linarith [abs_nonneg t] : 0 ≤ T) |>.mp this with h | h
    · simp [h]
    · simp [h]
  rw [hu, setIntegral_union₀ hdis hmid.nullMeasurableSet hg.integrableOn hg.integrableOn]

/-- The k-fold reference is the kernel average of the centred k-fold density. -/
lemma cD_eq_Gs (φ : Phi) (ψ : Psi) {X lam θ : ℝ} (hw : 0 < w X lam) (hδ : 0 < δ X θ)
    (n : ℕ) (z : ℝ) :
    continuousDensity φ ψ X lam θ (n + 1) z =
      ∫ v, ψ.f v * SixFloor.Gs φ.f (w X lam) n (z + δ X θ * v - ((n : ℝ) + 1) * a X lam) := by
  induction n generalizing z with
  | zero =>
    have e0 : continuousDensity φ ψ X lam θ 1 z =
        ∫ u, rhoA φ X lam u * (ψ.f (-(z - u) / δ X θ) / δ X θ) := rfl
    rw [e0]
    let H : ℝ → ℝ := fun u => rhoA φ X lam u * (ψ.f (-(z - u) / δ X θ) / δ X θ)
    have hsub := Measure.integral_comp_mul_left (fun x => H (z + x)) (δ X θ)
    rw [integral_add_left_eq_self H z, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul] at hsub
    have hpt : (fun v => ψ.f v * SixFloor.Gs φ.f (w X lam) 0
        (z + δ X θ * v - (((0 : ℕ) : ℝ) + 1) * a X lam)) = fun v => δ X θ * H (z + δ X θ * v) := by
      ext v
      simp only [H, SixFloor.Gs, rhoA_eq]
      rw [show -(z - (z + δ X θ * v)) / δ X θ = v by field_simp; ring]
      push_cast
      field_simp
      ring_nf
    rw [hpt, integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  | succ n ih =>
    have e0 : continuousDensity φ ψ X lam θ (n + 1 + 1) z =
        ∫ u, rhoA φ X lam u * continuousDensity φ ψ X lam θ (n + 1) (z - u) := rfl
    rw [e0]
    simp only [ih]
    have hG := SixFloor.good_Gs (phi_test φ) hw n
    set G := SixFloor.Gs φ.f (w X lam) n
    have hRc := rhoA_continuous φ hw
    have hψc := ψ.smooth.continuous
    have hGc := hG.cont
    have hprod : Integrable (Function.uncurry fun u v => rhoA φ X lam u *
        (ψ.f v * G (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam))) (volume.prod volume) := by
      refine Integrable.mono' (((rhoA_integrable φ hw).mul_prod (psiIntegrable ψ)).const_mul
        (φ.f 0 / w X lam)) ?_ (ae_of_all _ ?_)
      · apply Continuous.aestronglyMeasurable
        change Continuous (fun p : ℝ × ℝ => rhoA φ X lam p.1 *
          (ψ.f p.2 * G (z - p.1 + δ X θ * p.2 - ((n : ℝ) + 1) * a X lam)))
        fun_prop
      · rintro ⟨u, v⟩
        simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (rhoA_nonneg φ hw u), abs_of_nonneg (ψ.nonneg v),
          abs_of_nonneg (hG.nonneg _)]
        have := hG.le (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam)
        have h1 := rhoA_nonneg φ hw u; have h2 := ψ.nonneg v
        calc rhoA φ X lam u * (ψ.f v * G _) ≤ rhoA φ X lam u * (ψ.f v * (φ.f 0 / w X lam)) := by
              gcongr
          _ = φ.f 0 / w X lam * (rhoA φ X lam u * ψ.f v) := by ring
    have hinner (v : ℝ) : (∫ u, rhoA φ X lam u *
        (ψ.f v * G (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam))) =
        ψ.f v * SixFloor.Gs φ.f (w X lam) (n + 1)
          (z + δ X θ * v - (((n + 1 : ℕ) : ℝ) + 1) * a X lam) := by
      rw [show (fun u => rhoA φ X lam u * (ψ.f v * G (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam)))
          = fun u => ψ.f v * (fun u' => SixFloor.rho0 φ.f (w X lam) u' *
            G ((z + δ X θ * v - (((n + 1 : ℕ) : ℝ) + 1) * a X lam) - u')) (u - a X lam) by
          ext u; simp only [rhoA_eq]; push_cast; ring_nf,
        integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun u' => SixFloor.rho0 φ.f (w X lam) u' *
            G ((z + δ X θ * v - (((n + 1 : ℕ) : ℝ) + 1) * a X lam) - u')) (a X lam)
    have hl : (∫ u, rhoA φ X lam u * ∫ v, ψ.f v * G (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam)) =
        ∫ u, ∫ v, rhoA φ X lam u * (ψ.f v * G (z - u + δ X θ * v - ((n : ℝ) + 1) * a X lam)) := by
      congr 1; ext u; rw [integral_const_mul]
    rw [hl, integral_integral_swap hprod]
    simp_rw [hinner]

/-- The floor transfers through the kernel average: every sampled point lies within 3. -/
lemma cD_floor (φ : Phi) (ψ : Psi) {X lam θ : ℝ} (hw : 0 < w X lam) (hδ : 0 < δ X θ)
    (hδ1 : δ X θ ≤ 1 / 2) (n : ℕ) (hM : 24 * φ.f 0 ≤ w X lam) {z : ℝ}
    (hz0 : 0 ≤ z - ((n : ℝ) + 1) * a X lam) (hz2 : z - ((n : ℝ) + 1) * a X lam ≤ 2) :
    1 / (8 * w X lam * Real.sqrt ((n : ℝ) + 1)) ≤ continuousDensity φ ψ X lam θ (n + 1) z := by
  have hG := SixFloor.good_Gs (phi_test φ) hw n
  set c₀ := 1 / (8 * w X lam * Real.sqrt ((n : ℝ) + 1))
  rw [cD_eq_Gs φ ψ hw hδ]
  have hint : Integrable (fun v => ψ.f v *
      SixFloor.Gs φ.f (w X lam) n (z + δ X θ * v - ((n : ℝ) + 1) * a X lam)) :=
    (psiIntegrable ψ).mul_bdd (c := φ.f 0 / w X lam)
      ((hG.cont.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg _)]; exact hG.le _)
  calc c₀ = ∫ v, ψ.f v * c₀ := by rw [integral_mul_const, ψ.mass, one_mul]
    _ ≤ _ := by
      apply integral_mono ((psiIntegrable ψ).mul_const _) hint
      intro v
      by_cases hv : ψ.f v = 0
      · simp [hv]
      · have hvs : v ∈ Ioo (1 : ℝ) 2 := ψ.supp (subset_tsupport _ hv)
        apply mul_le_mul_of_nonneg_left _ (ψ.nonneg v)
        apply SixFloor.floor_of_good hw hG hM
        rw [abs_le]
        constructor <;> nlinarith [hvs.1, hvs.2]

/-- Uniform bound on the error transform from the crude prime count. -/
lemma errorHat_bound (φ : Phi) {X lam : ℝ} (hX : 1 ≤ X) (hw : φ.f 0 ≤ w X lam) (hw0 : 0 < w X lam)
    (hk : 1 ≤ k X lam) (hd : 1 ≤ d X) (hL : 0 ≤ L X) (t : ℝ) :
    ‖errorHat φ X lam t‖ ≤ X ^ 2 + 1 := by
  have hbp : ∀ p : ↥(primes X lam), |bp φ X lam p| ≤ 1 := by
    intro p
    have hp : 2 ≤ (p : ℕ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).1
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 0 < (p : ℕ))
    have hlog0 : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (p : ℕ)))
    have hlog : Real.log ((p : ℕ) : ℝ) ≤ (p : ℕ) := (Real.log_le_sub_one_of_pos hp0).trans (by linarith)
    have hφ : φ.f ((Real.log ((p : ℕ) : ℝ) - a X lam) / w X lam) ≤ φ.f 0 :=
      (phi_test φ).sym _ _ (by simp)
    have hφ0 := φ.nonneg ((Real.log ((p : ℕ) : ℝ) - a X lam) / w X lam)
    have hq : Real.log ((p : ℕ) : ℝ) / (w X lam * (p : ℕ)) ≤ 1 / w X lam := by
      rw [div_le_div_iff₀ (by positivity) hw0]; nlinarith
    rw [bp, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 / w X lam * φ.f 0 := mul_le_mul hq hφ hφ0 (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hw0]; exact hw
  have hcard : ((primes X lam).card : ℝ) ≤ Real.exp (a X lam + w X lam) := by
    have h1 : (primes X lam).card ≤ ⌊Real.exp (a X lam + w X lam)⌋₊ := by
      unfold primes
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]; omega
    calc ((primes X lam).card : ℝ) ≤ (⌊Real.exp (a X lam + w X lam)⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ _ := Nat.floor_le (Real.exp_pos _).le
  have hsum : (∑ p : ↥(primes X lam), |bp φ X lam p|) ≤ Real.exp (a X lam + w X lam) := by
    calc _ ≤ ∑ _p : ↥(primes X lam), (1 : ℝ) := Finset.sum_le_sum fun p _ => hbp p
      _ = ((primes X lam).card : ℝ) := by simp
      _ ≤ _ := hcard
  have hk0 : (k X lam : ℝ) ≠ 0 := by exact_mod_cast (by omega : k X lam ≠ 0)
  have hka : (k X lam : ℝ) * a X lam = L X := by unfold a; field_simp
  have hkw : (k X lam : ℝ) * w X lam ≤ L X := by
    unfold w; rw [mul_div_assoc', hka, div_le_iff₀ (by linarith)]; nlinarith
  have hpow : (∑ p : ↥(primes X lam), |bp φ X lam p|) ^ k X lam ≤ X ^ 2 := by
    calc _ ≤ Real.exp (a X lam + w X lam) ^ k X lam :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum _
      _ = Real.exp ((k X lam : ℝ) * (a X lam + w X lam)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * L X) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (X / 2) ^ 2 := by
        rw [show 2 * L X = L X + L X by ring, Real.exp_add, L, Real.exp_log (by positivity)]; ring
      _ ≤ X ^ 2 := by nlinarith
  calc ‖errorHat φ X lam t‖ ≤ ‖distinctHat φ X lam t‖ + ‖nuHat φ X lam t ^ k X lam‖ :=
        norm_sub_le _ _
    _ ≤ X ^ 2 + 1 := by
      gcongr
      · exact (distinctHat_bound φ X lam t).trans hpow
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_nuHat_le φ X lam t)

/-- The band beyond X² is O(1/X) once the error transform is O(X²). -/
lemma tail_bound (φ : Phi) (ψ : Psi) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : ℝ, |s| ^ 7 * ‖hat ψ.f s‖ ≤ C) {X lam θ : ℝ} (hX : 1 ≤ X)
    (hδ : 1 / (64 * X) ≤ δ X θ) (hE : ∀ t, ‖errorHat φ X lam t‖ ≤ X ^ 2 + 1) (z : ℝ) :
    ‖freqPiece φ ψ X lam θ {t | X ^ 2 < |t|} z‖ ≤ 2 * C * 64 ^ 7 / X := by
  set S := {t : ℝ | X ^ 2 < |t|}
  have hX0 : 0 < X := by linarith
  have hδ0 : 0 < δ X θ := lt_of_lt_of_le (by positivity) hδ
  set Q := (X ^ 2 + 1) * (2 * C * 64 ^ 7 / X ^ 3)
  have hQ : 0 ≤ Q := by positivity
  let g := fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z
  have hpt : ∀ t ∈ S, ‖g t‖ ≤ Q * (1 + t ^ 2)⁻¹ := by
    intro t ht
    change X ^ 2 < |t| at ht
    have ht1 : 1 ≤ |t| := by nlinarith
    have hts : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    have hs := hC (-(δ X θ * t))
    rw [abs_neg, abs_mul, abs_of_pos hδ0, mul_pow] at hs
    -- |t|^7 ≥ X^10 (1+t^2)/2
    have h5 : X ^ 10 ≤ |t| ^ 5 := by
      calc X ^ 10 = (X ^ 2) ^ 5 := by ring
        _ ≤ |t| ^ 5 := pow_le_pow_left₀ (by positivity) ht.le 5
    have h7 : X ^ 10 * (1 + t ^ 2) / 2 ≤ |t| ^ 7 := by
      have : |t| ^ 7 = |t| ^ 5 * t ^ 2 := by rw [← sq_abs t]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg t)
      have hX10 : 0 < X ^ 10 := by positivity
      nlinarith
    have hd7 : 1 / (64 ^ 7 * X ^ 7) ≤ δ X θ ^ 7 := by
      calc 1 / (64 ^ 7 * X ^ 7) = (1 / (64 * X)) ^ 7 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hδ 7
    have hden : X ^ 3 * (1 + t ^ 2) / (2 * 64 ^ 7) ≤ δ X θ ^ 7 * |t| ^ 7 := by
      calc X ^ 3 * (1 + t ^ 2) / (2 * 64 ^ 7) = 1 / (64 ^ 7 * X ^ 7) * (X ^ 10 * (1 + t ^ 2) / 2) := by
            field_simp
        _ ≤ _ := mul_le_mul hd7 h7 (by positivity) (by positivity)
    have hK : ‖hat ψ.f (-(δ X θ * t))‖ ≤ 2 * C * 64 ^ 7 / X ^ 3 * (1 + t ^ 2)⁻¹ := by
      have hpos : 0 < X ^ 3 * (1 + t ^ 2) / (2 * 64 ^ 7) := by positivity
      have : ‖hat ψ.f (-(δ X θ * t))‖ * (X ^ 3 * (1 + t ^ 2) / (2 * 64 ^ 7)) ≤ C :=
        (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (by linarith [hs])
      rw [← le_div_iff₀ hpos] at this
      calc _ ≤ C / (X ^ 3 * (1 + t ^ 2) / (2 * 64 ^ 7)) := this
        _ = _ := by field_simp
    simp only [g, norm_mul, norm_phase, mul_one]
    calc ‖errorHat φ X lam t‖ * ‖hat ψ.f (-(δ X θ * t))‖ ≤
        (X ^ 2 + 1) * (2 * C * 64 ^ 7 / X ^ 3 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul (hE t) hK (norm_nonneg _) (by positivity)
      _ = Q * (1 + t ^ 2)⁻¹ := by ring
  have hmaj : Integrable (fun t : ℝ => Q * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hI : ‖∫ t in S, g t‖ ≤ Q * π := by
    calc ‖∫ t in S, g t‖ ≤ ∫ t in S, Q * (1 + t ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le hmaj.integrableOn
            ((ae_restrict_iff' hSm).mpr (ae_of_all _ hpt))
      _ ≤ ∫ t, Q * (1 + t ^ 2)⁻¹ := setIntegral_le_integral hmaj (ae_of_all _ fun t => by positivity)
      _ = Q * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hfp : freqPiece φ ψ X lam θ S z = (∫ t in S, g t) / ((2 * π : ℝ) : ℂ) := rfl
  rw [hfp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Q * π := hI
    _ ≤ 2 * C * 64 ^ 7 / X * (2 * π) := by
      have hQ' : Q ≤ 2 * (2 * C * 64 ^ 7 / X) := by
        simp only [Q]
        rw [show (X ^ 2 + 1) * (2 * C * 64 ^ 7 / X ^ 3) = (2 * C * 64 ^ 7 / X) * ((X ^ 2 + 1) / X ^ 2) by
          field_simp]
        have : (X ^ 2 + 1) / X ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have : 0 ≤ 2 * C * 64 ^ 7 / X := by positivity
        nlinarith
      nlinarith [Real.pi_pos]

lemma loglog_small {c : ℝ} (hc : 0 < c) : ∀ᶠ X : ℝ in atTop, d X ≤ c * Real.log X := by
  have h := Real.tendsto_log_atTop.eventually (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with X h1 h2
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log X)] at h1
  exact (le_abs_self _).trans h1

/-- Sizes of the parameters, uniformly on a positive compact λ range. -/
lemma scale_facts {lo hi A : ℝ} (hlo : 0 < lo) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ 1 ≤ d X ∧ 0 < L X ∧ L X ≤ Real.log X ∧
      ∀ lam ∈ Icc lo hi, 1 ≤ k X lam ∧ A ≤ w X lam := by
  have hd1 : ∀ᶠ X : ℝ in atTop, 1 ≤ d X :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  have hm2 : ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X := Real.tendsto_log_atTop.eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (3 : ℝ), hd1, hm2,
    loglog_small (by positivity : 0 < lo ^ 2 / (36 * A ^ 2)),
    loglog_small (by positivity : 0 < 1 / (8 * A))] with X hX hd hm hE3 hE4
  set m := Real.log X
  have hX0 : 0 < X := by linarith
  have hLeq : L X = m - Real.log 2 := by
    unfold L; rw [Real.log_div hX0.ne' (by norm_num)]
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLm2 : m / 2 ≤ L X := by rw [hLeq]; linarith
  refine ⟨hX, hd, by linarith, by rw [hLeq]; linarith, fun lam hlam => ?_⟩
  have hlam : lo ≤ lam := hlam.1
  have hlam0 : 0 < lam := by linarith
  set s := scale X
  have hd0 : 0 < d X := by linarith
  have hmd : 0 < m * d X := mul_pos (by linarith) hd0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hmd
  have hs2 : s ^ 2 = m * d X := Real.sq_sqrt hmd.le
  have hly : Real.log (y X lam) = lam * s := by unfold y; rw [Real.log_exp]
  set v := (1 + 2 / d X) * L X / Real.log (y X lam) with hv
  have hv0 : 0 < v := by rw [hv, hly]; have : 0 < L X := by linarith
                         positivity
  have hk1 : 1 ≤ k X lam := by unfold k; rw [← hv]; exact Nat.one_le_ceil_iff.mpr hv0
  refine ⟨hk1, ?_⟩
  have hklt : (k X lam : ℝ) < v + 1 := by unfold k; rw [← hv]; exact Nat.ceil_lt_add_one hv0.le
  have hcoef : 1 + 2 / d X ≤ 3 := by
    have : 2 / d X ≤ 2 := by rw [div_le_iff₀ hd0]; linarith
    linarith
  have hLpos : 0 < L X := by linarith
  have hvle : v ≤ 3 * L X / (lo * s) := by
    rw [hv, hly]
    apply div_le_div₀ (by positivity) (by nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hlam hs0.le
  have h6 : 6 * A * d X ≤ lo * s := by
    have hsq : (6 * A * d X) ^ 2 ≤ (lo * s) ^ 2 := by
      rw [mul_pow lo, hs2]
      have := mul_le_mul_of_nonneg_left hE3 (by positivity : (0:ℝ) ≤ 36 * A ^ 2 * d X)
      field_simp at this
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
  have hAdv : A * d X * v ≤ L X / 2 := by
    calc A * d X * v ≤ A * d X * (3 * L X / (lo * s)) := by gcongr
      _ = L X * (3 * A * d X / (lo * s)) := by ring
      _ ≤ L X * (1 / 2) := by
        apply mul_le_mul_of_nonneg_left _ hLpos.le
        rw [div_le_iff₀ (by positivity)]; linarith
      _ = L X / 2 := by ring
  have hAd : A * d X ≤ L X / 2 := by
    have := mul_le_mul_of_nonneg_left hE4 hA.le
    field_simp at this
    nlinarith
  have hkd : A * ((k X lam : ℝ) * d X) ≤ L X := by
    have : A * ((k X lam : ℝ) * d X) ≤ A * ((v + 1) * d X) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul_of_nonneg_right hklt.le hd0.le
    nlinarith
  have hk0 : (0 : ℝ) < k X lam := by exact_mod_cast hk1
  unfold w a
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith

end ReferenceAndTailHelpers

/-- The three-cutoff inversion, positive continuous reference, and rapidly
decreasing tail beyond X². All estimates hold on the closed real centre window. -/
theorem referenceAndTail (φ : Phi) (ψ : Psi) {lo hi θ : ℝ}
    (hlo : 0 < lo) (hrange : lo ≤ hi) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h1 : A1 φ lo hi) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
      let r := threshold c X lam
      let tail := freqPiece φ ψ X lam θ {t | X ^ 2 < |t|}
      0 < r ∧ 1 / r ^ 2 ≤ X ^ ε ∧ ∀ x ∈ Icc X (2 * X + 1),
        let z := Real.log (x / 2)
        let ref := continuousDensity φ ψ X lam θ (k X lam) z
        4 * r ≤ ref ∧ ‖tail z‖ ≤ threshold ε X lam ∧
        ((discreteDensity φ ψ X lam θ z - ref : ℝ) : ℂ) =
          freqPiece φ ψ X lam θ (lowRegion X lam) z +
          freqPiece φ ψ X lam θ (midRegion X lam) z + tail z := by
  obtain ⟨Cψ, hC0, hC⟩ := hatPsi_decay ψ
  set M := φ.f 0
  have hM0 : 0 ≤ M := φ.nonneg 0
  refine ⟨1 / 32, by norm_num, fun ε hε => ?_⟩
  set K := 2 * Cψ * 64 ^ 7
  have hK0 : 0 ≤ K := by positivity
  -- (log X)² ≤ (1/32)² X^ε
  have hP3 : ∀ᶠ X : ℝ in atTop, Real.log X ≤ (1 / 32) * X ^ (ε / 2) := by
    have := (isLittleO_log_rpow_atTop (by positivity : 0 < ε / 2)).bound
      (by norm_num : (0:ℝ) < 1 / 32)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with X h hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ X ^ (ε / 2))] at h
    exact (le_abs_self _).trans h
  have hP5 : ∀ᶠ X : ℝ in atTop, K * Real.log X ≤ ε * X := by
    have := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < ε / (K + 1))
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with X h hX
    simp only [Real.norm_eq_abs, id] at h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ X), abs_of_nonneg (Real.log_nonneg hX)] at h
    have hlog := Real.log_nonneg hX
    calc K * Real.log X ≤ (K + 1) * Real.log X := by nlinarith
      _ ≤ (K + 1) * (ε / (K + 1) * X) := by gcongr
      _ = ε * X := by field_simp
  filter_upwards [scale_facts (A := max (24 * M) 1) (hi := hi) hlo (by positivity), hP3, hP5]
    with X ⟨hX3, hd, hL0, hLm, hkw⟩ hP3 hP5 lam hlam
  obtain ⟨hk1, hwA⟩ := hkw lam hlam
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hw24 : 24 * M ≤ w X lam := (le_max_left _ _).trans hwA
  have hw0 : 0 < w X lam := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hwA)
  have hMw : M ≤ w X lam := by linarith
  -- kernel width
  have hδ0 : 0 < δ X θ := by unfold δ; positivity
  have hδ1 : δ X θ ≤ 1 / 2 := by
    unfold δ
    have : X ^ (θ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    linarith
  have hδX : 1 / (64 * X) ≤ δ X θ := by
    unfold δ
    have : X ^ (-1 : ℝ) ≤ X ^ (θ - 1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_neg_one] at this
    rw [one_div, mul_inv, show (64 : ℝ)⁻¹ * X⁻¹ = X⁻¹ / 64 by ring]
    linarith
  -- parameter identities
  obtain ⟨n, hn⟩ : ∃ n, k X lam = n + 1 := ⟨k X lam - 1, by omega⟩
  have hk0 : (k X lam : ℝ) ≠ 0 := by exact_mod_cast (by omega : k X lam ≠ 0)
  have hka : (k X lam : ℝ) * a X lam = L X := by unfold a; field_simp
  have hsk : 1 ≤ Real.sqrt (k X lam : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hk1
  have hwk : w X lam * Real.sqrt (k X lam) ≤ L X := by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ k X lam by positivity)
    have : w X lam * Real.sqrt (k X lam) * (d X * Real.sqrt (k X lam)) = L X := by
      unfold w; rw [← hka]; field_simp; rw [hsq]
    have hpos : 0 < w X lam * Real.sqrt (k X lam) := by positivity
    nlinarith [mul_le_mul hd hsk zero_le_one (by linarith)]
  have hwk0 : 0 < w X lam * Real.sqrt (k X lam) := by positivity
  have hT : T₀ X lam ≤ X ^ 2 := by
    unfold T₀
    have ha : a X lam ≤ Real.log X := by
      unfold a; rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ k X lam := by exact_mod_cast hk1
      nlinarith
    have ha0 : 0 ≤ a X lam := by unfold a; positivity
    calc Real.exp (a X lam / 8) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
      _ = X := Real.exp_log hX0
      _ ≤ X ^ 2 := by nlinarith
  have hE := errorHat_bound φ hX1 hMw hw0 hk1 hd hL0.le
  refine ⟨by unfold threshold; positivity, ?_, fun x hx => ?_⟩
  · -- subpower cost of the threshold
    unfold threshold
    rw [div_pow, one_div_div, div_le_iff₀ (by norm_num)]
    have h1 : (w X lam * Real.sqrt (k X lam)) ^ 2 ≤ Real.log X ^ 2 :=
      pow_le_pow_left₀ hwk0.le (hwk.trans hLm) 2
    have h2 : Real.log X ^ 2 ≤ ((1 / 32) * X ^ (ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hX1) hP3 2
    have h3 : ((1 / 32 : ℝ) * X ^ (ε / 2)) ^ 2 = X ^ ε * (1 / 32) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (ε / 2)), ← Real.rpow_mul hX0.le]; norm_num; ring
    linarith
  · intro z ref
    have hz : z - L X ∈ Icc (0 : ℝ) 2 := by
      have hx1 : X ≤ x := hx.1
      have hx2 : x ≤ 2 * X + 1 := hx.2
      have hx0 : 0 < x := by linarith
      have e : z - L X = Real.log (x / X) := by
        simp only [z, L]
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      rw [e]
      constructor
      · exact Real.log_nonneg ((one_le_div hX0).mpr hx1)
      · have : x / X ≤ 3 := by rw [div_le_iff₀ hX0]; linarith
        calc Real.log (x / X) ≤ x / X - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ ≤ 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · -- the continuous floor
      have hfl := cD_floor φ ψ hw0 hδ0 hδ1 n hw24 (z := z)
        (by rw [show ((n : ℝ) + 1) = k X lam by rw [hn]; push_cast; ring, hka]; exact hz.1)
        (by rw [show ((n : ℝ) + 1) = k X lam by rw [hn]; push_cast; ring, hka]; exact hz.2)
      simp only [ref, hn, threshold] at hfl ⊢
      push_cast at hfl ⊢
      calc 4 * (1 / 32 / (w X lam * Real.sqrt ((n : ℝ) + 1))) =
          1 / (8 * w X lam * Real.sqrt ((n : ℝ) + 1)) := by
            field_simp; ring
        _ ≤ _ := hfl
    · -- the tail beyond X²
      have htb := tail_bound φ ψ hC0 hC hX1 hδX hE z
      refine htb.trans ?_
      unfold threshold
      rw [div_le_div_iff₀ hX0 hwk0]
      calc K * (w X lam * Real.sqrt (k X lam)) ≤ K * Real.log X :=
            mul_le_mul_of_nonneg_left (hwk.trans hLm) hK0
        _ ≤ ε * X := hP5
    · -- Fourier inversion and the three bands
      have hA := integrable_kernel_mul ψ hδ0.ne' (distinctHat_continuous φ X lam)
        (distinctHat_bound φ X lam) z
      have hB := integrable_kernel_mul ψ hδ0.ne' (c := fun t => nuHat φ X lam t ^ k X lam)
        ((nuHat_continuous φ X lam).pow (k X lam))
        (fun t => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_nuHat_le φ X lam t)) z
      have hEi := hA.sub hB
      have hsplit := three_split hEi (T := T₀ X lam) (Y := X ^ 2) hT
      simp only [ref]
      rw [Complex.ofReal_sub, discrete_fourier φ ψ hδ0, cD_fourier φ ψ hw0 hδ0, ← sub_div,
        ← integral_sub hA hB]
      simp only [freqPiece, lowRegion, midRegion]
      rw [← add_div, ← add_div]
      congr 1
      have e : (fun t => distinctHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z -
          nuHat φ X lam t ^ k X lam * hat ψ.f (-(δ X θ * t)) * phase (-t) z) =
          fun t => errorHat φ X lam t * hat ψ.f (-(δ X θ * t)) * phase (-t) z := by
        ext t; simp only [errorHat]; ring
      simp only [Pi.sub_apply] at hsplit
      rw [e] at hsplit ⊢
      exact hsplit


theorem mainTermAndTails (φ : Phi) (ψ : Psi) {lo hi θ : ℝ}
    (hlo : 0 < lo) (hrange : lo ≤ hi) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h1 : A1 φ lo hi) (hlow : Low φ ψ lo hi θ) : Margin φ ψ lo hi θ := by
  obtain ⟨c, hc, href⟩ := referenceAndTail φ ψ hlo hrange hθ0 hθ1 h1
  refine ⟨c, hc, ?_⟩
  intro ε hε
  filter_upwards [href ε hε, href c hc, hlow c hc] with X hεX hcX hlX lam hlam
  obtain ⟨hpos, hcost, _⟩ := hεX lam hlam
  refine ⟨hpos, hcost, ?_⟩
  intro x hx
  let z := Real.log (x / 2)
  obtain ⟨hmain, htail, heq⟩ := (hcX lam hlam).2.2 x hx
  let loErr := freqPiece φ ψ X lam θ (lowRegion X lam) z
  let midErr := freqPiece φ ψ X lam θ (midRegion X lam) z
  let hiErr := freqPiece φ ψ X lam θ {t | X ^ 2 < |t|} z
  have hl : ‖loErr‖ ≤ threshold c X lam := (hlX lam hlam).2.2 z
  have hnorm := (norm_add_le (loErr + midErr) hiErr).trans
    (add_le_add_left (norm_add_le loErr midErr) _)
  change ‖loErr + midErr + hiErr‖ ≤ _ at hnorm
  have he := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs] at he
  change |discreteDensity φ ψ X lam θ z - continuousDensity φ ψ X lam θ (k X lam) z| =
    ‖loErr + midErr + hiErr‖ at he
  change 4 * threshold c X lam ≤ continuousDensity φ ψ X lam θ (k X lam) z at hmain
  change ‖hiErr‖ ≤ threshold c X lam at htail
  change 2 * threshold c X lam ≤ discreteDensity φ ψ X lam θ z + ‖midErr‖
  linarith [neg_le_abs (discreteDensity φ ψ X lam θ z - continuousDensity φ ψ X lam θ (k X lam) z)]

def RealExceptions (φ : Phi) (ψ : Psi) (lo hi θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ lam ∈ Icc lo hi,
    volume (badReal φ ψ X lam θ c) ≤ ENNReal.ofReal (X ^ (1 - θ + ε))

/-- Finite-scale exception bound with both the positive threshold and the
dx/dz loss. Works for a general discrete density once the middle term is isolated. -/
theorem densityExceptionBound {X r : ℝ} (hX : 0 < X) (hr : 0 < r)
    {D : ℝ → ℝ} {F : ℝ → ℂ} (hm : Measurable F)
    (hI : Integrable (fun z => ‖F z‖ ^ 2))
    (hg : ∀ x ∈ Icc X (2 * X + 1), 2 * r ≤ D x + ‖F (Real.log (x / 2))‖) :
    volume {x : ℝ | x ∈ Icc X (2 * X + 1) ∧ D x < r} ≤
      ENNReal.ofReal ((2 * X + 1) * (∫ z, ‖F z‖ ^ 2) * (1 / r ^ 2)) := by
  calc
    _ ≤ volume {x : ℝ | x ∈ Icc X (2 * X + 1) ∧ r ≤ ‖F (Real.log (x / 2))‖} := by
      apply measure_mono
      rintro x ⟨hx, hsmall⟩
      exact ⟨hx, by linarith [hg x hx]⟩
    _ ≤ _ := chebyshevLogCentre hX hr hm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z => sq_nonneg _))]
      have hI0 : 0 ≤ ∫ z, ‖F z‖ ^ 2 := integral_nonneg (fun z => sq_nonneg _)
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * X + 1) * (∫ z, ‖F z‖ ^ 2)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * X + 1),
        ENNReal.ofReal_div_of_pos (sq_pos_of_pos hr), ENNReal.ofReal_one]
      simp [div_eq_mul_inv, mul_assoc]

/-- Spend one third of the exponent slack each on energy, threshold, and the
bounded Jacobian factor. The threshold is fixed before choosing any slack. -/
theorem chebyshevMeasure (φ : Phi) (ψ : Psi) {lo hi θ : ℝ}
    (margin : Margin φ ψ lo hi θ) (middle : Middle φ ψ lo hi θ) :
    RealExceptions φ ψ lo hi θ := by
  obtain ⟨c, hc, h⟩ := margin
  refine ⟨c, hc, ?_⟩
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have grows : ∀ᶠ X : ℝ in atTop, 3 ≤ X ^ e :=
    (tendsto_rpow_atTop he).eventually_ge_atTop 3
  filter_upwards [h e he, middle e he, grows, eventually_ge_atTop (1 : ℝ)]
    with X hparm hmiddle h3 hX lam hlam
  obtain ⟨hr, hthresh, hpoint⟩ := hparm lam hlam
  obtain ⟨hmeas, hint, _, hbound⟩ := hmiddle lam hlam
  have hpos : 0 < X := by linarith
  apply (densityExceptionBound hpos hr hmeas hint hpoint).trans
  apply ENNReal.ofReal_le_ofReal
  have hjac : 2 * X + 1 ≤ X ^ (1 + e) := by
    rw [Real.rpow_add hpos, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le]
  calc
    _ ≤ X ^ (1 + e) * X ^ (-θ + e) * X ^ e := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1
      dsimp [e]
      ring

end Six
