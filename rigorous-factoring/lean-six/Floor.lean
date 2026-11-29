import Mathlib

/-! The density floor of Appendix A (../six-unimodality-check/PROOF.md), for the
centred k-fold convolution of the scaled test density. -/
noncomputable section
open MeasureTheory Set Filter

namespace SixFloor

/-- Even and weakly decreasing in |t|. -/
def SymUnimodal (g : ℝ → ℝ) : Prop := ∀ x y : ℝ, |x| ≤ |y| → g y ≤ g x

lemma SymUnimodal.even {g : ℝ → ℝ} (h : SymUnimodal g) (x : ℝ) : g (-x) = g x :=
  le_antisymm (h _ _ (by rw [abs_neg])) (h _ _ (by rw [abs_neg]))

lemma symUnimodal_of_even_antitone {g : ℝ → ℝ} (he : ∀ x, g (-x) = g x)
    (ha : AntitoneOn g (Ici 0)) : SymUnimodal g := by
  have habs (x : ℝ) : g |x| = g x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, he]
  intro x y hxy
  rw [← habs x, ← habs y]
  exact ha (abs_nonneg x) (abs_nonneg y) hxy

/-- Reflection proof that the convolution of two symmetric unimodal functions is
symmetric unimodal. `f` is integrable, `g` bounded. -/
theorem conv_symUnimodal {f g : ℝ → ℝ} (hf : SymUnimodal f) (hg : SymUnimodal g)
    (hfi : Integrable f) (hgc : Continuous g) {C : ℝ}
    (hgb : ∀ x, |g x| ≤ C) :
    SymUnimodal (fun t => ∫ u, f u * g (t - u)) := by
  have hint (t : ℝ) : Integrable (fun s => g s * f (t - s)) :=
    (hfi.comp_sub_left t).bdd_mul hgc.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hgb x)
  have hrep (t : ℝ) : (∫ u, f u * g (t - u)) = ∫ s, g s * f (t - s) := by
    rw [← integral_sub_left_eq_self (fun s => g s * f (t - s)) volume t]
    simp [mul_comm]
  -- monotone on the positive half-line
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      (∫ s, g s * f (y - s)) ≤ ∫ s, g s * f (x - s) := by
    intro x y hx hxy
    set m := (x + y) / 2 with hm
    let F : ℝ → ℝ := fun s => g s * (f (x - s) - f (y - s))
    have hFi : Integrable F := by
      have := (hint x).sub (hint y)
      refine this.congr (ae_of_all _ fun s => ?_)
      simp only [F, Pi.sub_apply]; ring
    have hrefl : (∫ s, F s) = ∫ s, F (2 * m - s) :=
      (integral_sub_left_eq_self F volume (2 * m)).symm
    have hpt (s : ℝ) : F s + F (2 * m - s) = (g s - g (2 * m - s)) * (f (x - s) - f (y - s)) := by
      have e1 : f (x - (2 * m - s)) = f (y - s) := by
        rw [show x - (2 * m - s) = -(y - s) by rw [hm]; ring, hf.even]
      have e2 : f (y - (2 * m - s)) = f (x - s) := by
        rw [show y - (2 * m - s) = -(x - s) by rw [hm]; ring, hf.even]
      simp only [F, e1, e2]; ring
    have hnn : 0 ≤ ∫ s, (F s + F (2 * m - s)) := by
      apply integral_nonneg
      intro s
      simp only [Pi.zero_apply]
      rw [hpt]
      have hm0 : 0 ≤ m := by rw [hm]; linarith
      rcases le_total s m with hs | hs
      · have h1 : g (2 * m - s) ≤ g s := hg _ _ (sq_le_sq.mp (by nlinarith))
        have h2 : f (y - s) ≤ f (x - s) := hf _ _ (sq_le_sq.mp (by nlinarith))
        exact mul_nonneg (by linarith) (by linarith)
      · have h1 : g s ≤ g (2 * m - s) := hg _ _ (sq_le_sq.mp (by nlinarith))
        have h2 : f (x - s) ≤ f (y - s) := hf _ _ (sq_le_sq.mp (by nlinarith))
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hFi' : Integrable (fun s => F (2 * m - s)) := hFi.comp_sub_left _
    rw [integral_add hFi hFi', ← hrefl] at hnn
    have hsub : (∫ s, F s) = (∫ s, g s * f (x - s)) - ∫ s, g s * f (y - s) := by
      rw [← integral_sub (hint x) (hint y)]
      congr 1; ext s; simp only [F]; ring
    linarith
  -- evenness of the convolution
  have heven (t : ℝ) : (∫ s, g s * f (-t - s)) = ∫ s, g s * f (t - s) := by
    rw [← integral_neg_eq_self (fun s => g s * f (-t - s)) volume]
    congr 1; ext s
    rw [hg.even, show -t - -s = -(t - s) by ring, hf.even]
  have habs (t : ℝ) : (∫ s, g s * f (|t| - s)) = ∫ s, g s * f (t - s) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven]
  intro x y hxy
  simp only [hrep]
  rw [← habs x, ← habs y]
  exact hmono _ _ (abs_nonneg x) hxy


/-- Invariants of the centred density of n+1 independent scaled draws. -/
structure Good (w M : ℝ) (n : ℕ) (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  nonneg : ∀ t, 0 ≤ G t
  supp : ∀ t, ((n : ℝ) + 1) * w < |t| → G t = 0
  mass : ∫ t, G t = 1
  sym : SymUnimodal G
  le : ∀ t, G t ≤ M / w
  m2 : ∫ t, t ^ 2 * G t ≤ ((n : ℝ) + 1) * w ^ 2

namespace Good
variable {w M : ℝ} {n : ℕ} {G : ℝ → ℝ}

lemma hcs (h : Good w M n G) : HasCompactSupport G :=
  HasCompactSupport.intro (K := Icc (-(((n : ℝ) + 1) * w)) (((n : ℝ) + 1) * w)) isCompact_Icc
    (fun t ht => h.supp t (by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · have := neg_le_abs t; linarith
      · exact lt_of_lt_of_le ht (le_abs_self t)))

lemma integrable (h : Good w M n G) : Integrable G :=
  h.cont.integrable_of_hasCompactSupport h.hcs

lemma integrable_pow (h : Good w M n G) (j : ℕ) : Integrable (fun t => t ^ j * G t) :=
  ((continuous_pow j).mul h.cont).integrable_of_hasCompactSupport (h.hcs.mul_left)

lemma moment_one (h : Good w M n G) : ∫ t, t * G t = 0 := by
  have e : (∫ t, t * G t) = ∫ t, (-t) * G (-t) :=
    (integral_neg_eq_self (fun t => t * G t) volume).symm
  have e2 : (∫ t, (-t) * G (-t)) = -∫ t, t * G t := by
    rw [← integral_neg]; congr 1; ext t; rw [h.sym.even]; ring
  linarith

end Good

/-- One scaled draw, centred at 0. -/
def rho0 (φf : ℝ → ℝ) (w u : ℝ) : ℝ := φf (u / w) / w

/-- Density of n+1 independent centred scaled draws. -/
def Gs (φf : ℝ → ℝ) (w : ℝ) : ℕ → ℝ → ℝ
  | 0 => rho0 φf w
  | n + 1 => fun t => ∫ u, rho0 φf w u * Gs φf w n (t - u)

/-- Hypotheses on the test density used by the floor. -/
structure TestDensity (φf : ℝ → ℝ) : Prop where
  cont : Continuous φf
  nonneg : ∀ x, 0 ≤ φf x
  mass : ∫ x, φf x = 1
  supp : ∀ x, 1 < |x| → φf x = 0
  sym : SymUnimodal φf

theorem good_rho0 {φf : ℝ → ℝ} (hφ : TestDensity φf) {w : ℝ} (hw : 0 < w) :
    Good w (φf 0) 0 (rho0 φf w) := by
  have hc : Continuous (rho0 φf w) := (hφ.cont.comp (continuous_id.div_const w)).div_const w
  have hsupp : ∀ t, ((0 : ℕ) + 1 : ℝ) * w < |t| → rho0 φf w t = 0 := by
    intro t ht
    simp only [Nat.cast_zero, zero_add, one_mul] at ht
    simp only [rho0]
    rw [hφ.supp, zero_div]
    rw [abs_div, abs_of_pos hw, lt_div_iff₀ hw, one_mul]; exact ht
  have hφi : Integrable φf := hφ.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc (fun x hx => hφ.supp x (by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hx)))
  refine ⟨hc, fun t => div_nonneg (hφ.nonneg _) hw.le, hsupp, ?_, ?_, ?_, ?_⟩
  · simp only [rho0]
    rw [integral_div, Measure.integral_comp_div (fun x => φf x) w, abs_of_pos hw, smul_eq_mul,
      hφ.mass]
    field_simp
  · intro x y hxy
    simp only [rho0]
    apply div_le_div_of_nonneg_right _ hw.le
    apply hφ.sym
    rw [abs_div, abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right hxy hw.le
  · intro t
    simp only [rho0]
    apply div_le_div_of_nonneg_right _ hw.le
    exact hφ.sym _ _ (by simp)
  · have hpt : ∀ v, v ^ 2 * φf v ≤ φf v := by
      intro v
      by_cases hv : 1 < |v|
      · rw [hφ.supp v hv]; simp
      · push Not at hv
        have : v ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg v]
        nlinarith [hφ.nonneg v]
    have hvi : Integrable (fun v => v ^ 2 * φf v) :=
      ((continuous_pow 2).mul hφ.cont).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc (fun x hx => by
          show x ^ 2 * φf x = 0
          rw [hφ.supp x (by
            simp only [mem_Icc, not_and_or, not_le] at hx
            rcases hx with hx | hx
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact hx)]
          simp))
    have hb : ∫ v, v ^ 2 * φf v ≤ 1 := by
      rw [← hφ.mass]; exact integral_mono hvi hφi hpt
    have e : (∫ t, t ^ 2 * rho0 φf w t) = w ^ 2 * ∫ v, v ^ 2 * φf v := by
      have : (fun t => t ^ 2 * rho0 φf w t) = fun t => (fun v => w * (v ^ 2 * φf v)) (t / w) := by
        ext t; simp only [rho0]; field_simp
      rw [this, Measure.integral_comp_div (fun v => w * (v ^ 2 * φf v)) w, abs_of_pos hw,
        smul_eq_mul, integral_const_mul]
      ring
    rw [e]
    simp only [Nat.cast_zero, zero_add, one_mul]
    nlinarith [sq_nonneg w]

theorem good_step {w M : ℝ} {n : ℕ} {ρ G : ℝ → ℝ} (hρ : Good w M 0 ρ)
    (hG : Good w M n G) : Good w M (n + 1) (fun t => ∫ u, ρ u * G (t - u)) := by
  have hρb : ∀ u, ‖ρ u‖ ≤ M / w := fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg u)]; exact hρ.le u
  have hGb : ∀ u, |G u| ≤ M / w := fun u => by
    rw [abs_of_nonneg (hG.nonneg u)]; exact hG.le u
  have hint (t : ℝ) : Integrable (fun u => ρ u * G (t - u)) :=
    (hG.integrable.comp_sub_left t).bdd_mul hρ.cont.aestronglyMeasurable (ae_of_all _ hρb)
  have hconv : (fun t => ∫ u, ρ u * G (t - u)) =
      convolution ρ G (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext t; simp [convolution]
  have hsupp : ∀ t, (((n + 1 : ℕ) : ℝ) + 1) * w < |t| → (∫ u, ρ u * G (t - u)) = 0 := by
    intro t ht
    rw [← integral_zero ℝ ℝ]
    congr 1; ext u
    by_cases hu : w < |u|
    · rw [hρ.supp u (by simpa using hu), zero_mul]
    · push Not at hu
      rw [hG.supp (t - u) (by
        have := abs_sub_abs_le_abs_sub t u
        push_cast at ht; linarith), mul_zero]
  refine ⟨?_, fun t => integral_nonneg fun u => mul_nonneg (hρ.nonneg u) (hG.nonneg _), hsupp,
    ?_, ?_, ?_, ?_⟩
  · rw [hconv]
    exact hρ.hcs.continuous_convolution_left _ hρ.cont hG.cont.locallyIntegrable
  · rw [hconv, integral_convolution _ hρ.integrable hG.integrable, hρ.mass, hG.mass]
    simp
  · have hGb' : ∀ x, |G x| ≤ M / w := hGb
    exact conv_symUnimodal hρ.sym hG.sym hρ.integrable hG.cont hGb'
  · intro t
    calc (∫ u, ρ u * G (t - u)) ≤ ∫ u, M / w * G (t - u) :=
          integral_mono (hint t) ((hG.integrable.comp_sub_left t).const_mul _)
            (fun u => mul_le_mul_of_nonneg_right (hρ.le u) (hG.nonneg _))
      _ = M / w := by
        rw [integral_const_mul, integral_sub_left_eq_self G volume t, hG.mass, mul_one]
  · -- second moment: Fubini, then translate
    have hK : IsCompact (Icc (-((((n : ℝ) + 1) + 1) * w)) ((((n : ℝ) + 1) + 1) * w) ×ˢ Icc (-w) w) :=
      isCompact_Icc.prod isCompact_Icc
    have hprod : Integrable (Function.uncurry fun t u => t ^ 2 * (ρ u * G (t - u)))
        (volume.prod volume) := by
      apply Continuous.integrable_of_hasCompactSupport
      · have := hρ.cont; have := hG.cont
        change Continuous (fun p : ℝ × ℝ => p.1 ^ 2 * (ρ p.2 * G (p.1 - p.2)))
        fun_prop
      · apply HasCompactSupport.intro hK
        rintro ⟨t, u⟩ hp
        change t ^ 2 * (ρ u * G (t - u)) = 0
        by_cases hu : w < |u|
        · rw [hρ.supp u (by simpa using hu)]; simp
        · push Not at hu
          have ht : ((n : ℝ) + 1 + 1) * w < |t| := by
            by_contra hc
            push Not at hc
            apply hp
            refine ⟨abs_le.mp hc, abs_le.mp hu⟩
          rw [hG.supp (t - u) (by have := abs_sub_abs_le_abs_sub t u; linarith)]; simp
    have hinner (u : ℝ) : (∫ t, t ^ 2 * (ρ u * G (t - u))) =
        ρ u * ((∫ s, s ^ 2 * G s) + u ^ 2) := by
      have e1 : (∫ t, t ^ 2 * (ρ u * G (t - u))) = ρ u * ∫ t, t ^ 2 * G (t - u) := by
        rw [← integral_const_mul]; congr 1; ext t; ring
      have e2 : (∫ t, t ^ 2 * G (t - u)) = ∫ s, (s + u) ^ 2 * G s := by
        rw [← integral_add_right_eq_self (fun t => t ^ 2 * G (t - u)) u]
        simp
      have e3 : (∫ s, (s + u) ^ 2 * G s) =
          (∫ s, s ^ 2 * G s) + 2 * u * (∫ s, s ^ 1 * G s) + u ^ 2 * ∫ s, s ^ 0 * G s := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hG.integrable_pow 2)
          ((hG.integrable_pow 1).const_mul _), ← integral_add _ ((hG.integrable_pow 0).const_mul _)]
        · congr 1; ext s; ring
        · exact (hG.integrable_pow 2).add ((hG.integrable_pow 1).const_mul _)
      have m1 : (∫ s, s ^ 1 * G s) = 0 := by simpa using hG.moment_one
      have m0 : (∫ s, s ^ 0 * G s) = 1 := by simpa using hG.mass
      rw [e1, e2, e3, m1, m0]; ring
    have hswap := integral_integral_swap hprod
    have hl : (∫ t, t ^ 2 * ∫ u, ρ u * G (t - u)) = ∫ t, ∫ u, t ^ 2 * (ρ u * G (t - u)) := by
      congr 1; ext t; rw [integral_const_mul]
    rw [hl, hswap]
    simp_rw [hinner]
    have hρ2 := hρ.integrable_pow 2
    rw [show (fun u => ρ u * ((∫ s, s ^ 2 * G s) + u ^ 2)) =
        fun u => (∫ s, s ^ 2 * G s) * ρ u + u ^ 2 * ρ u by ext u; ring,
      integral_add (hρ.integrable.const_mul _) hρ2, integral_const_mul, hρ.mass]
    have := hρ.m2; have := hG.m2
    push_cast at *
    nlinarith

/-- All invariants for the (n+1)-fold density. -/
theorem good_Gs {φf : ℝ → ℝ} (hφ : TestDensity φf) {w : ℝ} (hw : 0 < w) (n : ℕ) :
    Good w (φf 0) n (Gs φf w n) := by
  induction n with
  | zero => exact good_rho0 hφ hw
  | succ n ih => exact good_step (good_rho0 hφ hw) ih

/-- The floor of PROOF.md: at least half the mass lies between radius 3 and
R = 2w√(n+1) once w ≥ 24M, so the density at radius 3 is at least 1/(4R). -/
theorem floor_of_good {w M : ℝ} (hw : 0 < w) {n : ℕ} {G : ℝ → ℝ} (h : Good w M n G)
    (hM : 24 * M ≤ w) {t : ℝ} (ht : |t| ≤ 3) :
    1 / (8 * w * Real.sqrt ((n : ℝ) + 1)) ≤ G t := by
  set K : ℝ := (n : ℝ) + 1 with hKdef
  have hK : 0 < K := by positivity
  set R := 2 * w * Real.sqrt K with hR
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  have hRpos : 0 < R := by positivity
  have hR2 : R ^ 2 = 4 * w ^ 2 * K := by rw [hR, mul_pow, hsq]; ring
  have hg3 := h.nonneg 3
  -- pointwise envelope
  have henv : ∀ s, G s ≤ (Icc (-3 : ℝ) 3).indicator (fun _ => M / w) s +
      (Icc (-R) R).indicator (fun _ => G 3) s + s ^ 2 * G s / R ^ 2 := by
    intro s
    have h3 : 0 ≤ s ^ 2 * G s / R ^ 2 := by have := h.nonneg s; positivity
    by_cases hs : |s| ≤ 3
    · rw [indicator_of_mem (show s ∈ Icc (-3:ℝ) 3 from abs_le.mp hs)]
      have := indicator_nonneg (s := Icc (-R) R) (f := fun _ => G 3) (fun _ _ => hg3) s
      linarith [h.le s]
    · by_cases hsR : |s| ≤ R
      · rw [indicator_of_mem (show s ∈ Icc (-R) R from abs_le.mp hsR)]
        have := indicator_nonneg (s := Icc (-3 : ℝ) 3) (f := fun _ => M / w)
          (fun _ _ => (le_trans (h.nonneg 0) (h.le 0))) s
        have := h.sym 3 s (by rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith)
        linarith
      · push Not at hsR
        have h1 := indicator_nonneg (s := Icc (-3 : ℝ) 3) (f := fun _ => M / w)
          (fun _ _ => (le_trans (h.nonneg 0) (h.le 0))) s
        have h2 := indicator_nonneg (s := Icc (-R) R) (f := fun _ => G 3) (fun _ _ => hg3) s
        have : G s ≤ s ^ 2 * G s / R ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have : R ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith
          nlinarith [h.nonneg s]
        linarith
  have hi1 : Integrable ((Icc (-3 : ℝ) 3).indicator (fun _ => M / w)) :=
    (integrableOn_const (by simp) ).integrable_indicator measurableSet_Icc
  have hi2 : Integrable ((Icc (-R) R).indicator (fun _ => G 3)) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hi3 : Integrable (fun s => s ^ 2 * G s / R ^ 2) := (h.integrable_pow 2).div_const _
  have hint := integral_mono h.integrable ((hi1.add hi2).add hi3) henv
  have e1 := integral_add (hi1.add hi2) hi3
  have e2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at hint e1 e2
  rw [e1, e2, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, integral_div, h.mass] at hint
  simp only [Real.volume_real_Icc, smul_eq_mul] at hint
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hint
  have hm2 : (∫ s, s ^ 2 * G s) / R ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), hR2]; have := h.m2; linarith
  have hMw : (3 - -3) * (M / w) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hw]; linarith
  have hfl : 1 / (4 * R) ≤ G 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfin : 1 / (8 * w * Real.sqrt K) = 1 / (4 * R) := by rw [hR]; ring
  rw [hfin]
  exact hfl.trans (h.sym t 3 (by rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]; exact ht))

end SixFloor
