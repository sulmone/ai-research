module

public import Mathlib

@[expose] public section

/-!
# Lemma 3.2 (bound 373/336) and the 7/8 coverage step (IACR ePrint 2026/3020, Section 3.2)
-/

open Finset BigOperators

namespace Eprint3020.Coverage

/-! ## (a) Deterministic coverage -/

section Deterministic

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The support `D = {g | d g ≠ 0}`. -/
def supp (d : G → ℕ) : Finset G := univ.filter (fun g => d g ≠ 0)

/-- The collision potential `Φ = (|G|·C + 64(W − µ)²)/µ²`. -/
noncomputable def Phi (d : G → ℕ) (μ : ℝ) : ℝ :=
  ((Fintype.card G : ℝ) * (∑ g, ((d g : ℝ)) ^ 2) + 64 * ((∑ g, (d g : ℝ)) - μ) ^ 2) / μ ^ 2

omit [AddCommGroup G] [DecidableEq G] in
/-- Cauchy–Schwarz: `W² ≤ |D| · C`. -/
lemma W_sq_le (d : G → ℕ) :
    (∑ g, (d g : ℝ)) ^ 2 ≤ ((supp d).card : ℝ) * ∑ g, ((d g : ℝ)) ^ 2 := by
  have h1 : (∑ g, (d g : ℝ)) = ∑ g ∈ supp d, (d g : ℝ) := by
    unfold supp
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have h2 : (∑ g, ((d g : ℝ)) ^ 2) = ∑ g ∈ supp d, ((d g : ℝ)) ^ 2 := by
    unfold supp
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

omit [AddCommGroup G] [DecidableEq G] in
/-- Density step: `Φ < 64/57` forces `|D| > (7/8)|G|`. -/
theorem density_of_Phi_lt (d : G → ℕ) (μ : ℝ) (hμ : 0 < μ) (hΦ : Phi d μ < 64 / 57) :
    (7 / 8 : ℝ) * Fintype.card G < (supp d).card := by
  by_contra hcon
  push Not at hcon
  set N : ℝ := (Fintype.card G : ℝ)
  set k : ℝ := ((supp d).card : ℝ)
  set W : ℝ := ∑ g, (d g : ℝ)
  set C : ℝ := ∑ g, ((d g : ℝ)) ^ 2
  have hCS : W ^ 2 ≤ k * C := W_sq_le d
  have hC : 0 ≤ C := Finset.sum_nonneg fun g _ => sq_nonneg _
  have hkC : 8 * (k * C) ≤ 7 * (N * C) := by nlinarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hmain : (64 / 57) * μ ^ 2 ≤ N * C + 64 * (W - μ) ^ 2 := by
    nlinarith [sq_nonneg (456 * W - 448 * μ)]
  have : (64 / 57 : ℝ) ≤ Phi d μ := by
    unfold Phi
    rw [le_div_iff₀ hμ2]
    exact hmain
  linarith

/-- If `|D| > |G|/2` then every `X ∈ G` is `a + b` with `a, b ∈ D`. -/
theorem add_cover_of_half (D : Finset G) (hD : (Fintype.card G : ℝ) < 2 * D.card) (X : G) :
    ∃ a ∈ D, ∃ b ∈ D, a + b = X := by
  have hinj : (D.image (fun b => X - b)).card = D.card :=
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  have hlt : (univ : Finset G).card < D.card + (D.image (fun b => X - b)).card := by
    rw [hinj, Finset.card_univ]
    have : (Fintype.card G : ℝ) < (D.card + D.card : ℕ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) hlt
  rw [Finset.mem_inter, Finset.mem_image] at ha
  obtain ⟨haD, b, hbD, hb⟩ := ha
  exact ⟨a, haD, b, hbD, by rw [← hb]; abel⟩

/-- **Coverage (deterministic part).** If `Φ < 64/57` then `|D| > (7/8)|G|` and `D + D = G`. -/
theorem coverage_of_Phi_lt (d : G → ℕ) (μ : ℝ) (hμ : 0 < μ) (hΦ : Phi d μ < 64 / 57) :
    (7 / 8 : ℝ) * Fintype.card G < (supp d).card ∧
      ∀ X : G, ∃ a ∈ supp d, ∃ b ∈ supp d, a + b = X := by
  have h := density_of_Phi_lt d μ hμ hΦ
  refine ⟨h, fun X => add_cover_of_half _ ?_ X⟩
  have : (0 : ℝ) ≤ Fintype.card G := by positivity
  linarith

/-! ### The paper's setting: `d(g)` counts `m`-tuples from `F_1, …, F_m` summing to `g`. -/

variable {m : ℕ}

/-- `d_F(g) = #{(A_1..A_m) ∈ Π F_i : Σ A_i = g}`. -/
def dF (F : Fin m → Finset G) (g : G) : ℕ :=
  ((Fintype.piFinset F).filter (fun A => ∑ i, A i = g)).card

/-- The support of `d_F` is the sumset `F_1 + ⋯ + F_m` (as the image of the tuple-sum map). -/
theorem supp_dF (F : Fin m → Finset G) :
    supp (dF F) = (Fintype.piFinset F).image (fun A => ∑ i, A i) := by
  ext g
  simp only [supp, dF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ne_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall, not_not]
  constructor
  · rintro ⟨A, hA, h⟩; exact ⟨A, hA, h⟩
  · rintro ⟨A, hA, h⟩; exact ⟨A, hA, h⟩

/-- **Coverage, tuple form.** If `Φ < 64/57` for `d_F`, then `|F_1+⋯+F_m| > (7/8)|G|` and every
`X ∈ G` is a sum of `2m` elements, two from each `F_i`. -/
theorem coverage_tuples (F : Fin m → Finset G) (μ : ℝ) (hμ : 0 < μ)
    (hΦ : Phi (dF F) μ < 64 / 57) :
    (7 / 8 : ℝ) * Fintype.card G < ((Fintype.piFinset F).image (fun A => ∑ i, A i)).card ∧
      ∀ X : G, ∃ A ∈ Fintype.piFinset F, ∃ B ∈ Fintype.piFinset F, ∑ i, (A i + B i) = X := by
  obtain ⟨h1, h2⟩ := coverage_of_Phi_lt (dF F) μ hμ hΦ
  rw [supp_dF] at h1 h2
  refine ⟨h1, fun X => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h2 X
  rw [Finset.mem_image] at ha hb
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  exact ⟨A, hA, B, hB, by rw [Finset.sum_add_distrib]; exact hab⟩

end Deterministic

/-! ## (b) The 373/336 arithmetic and averaging -/

section Averaging

/-- Uniform expectation over a finite seed space. -/
noncomputable def avg {S : Type*} [Fintype S] (f : S → ℝ) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ s, f s

variable {S : Type*} [Fintype S]

lemma avg_add (f g : S → ℝ) : avg (fun s => f s + g s) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib]; ring

lemma avg_const_mul (c : ℝ) (f : S → ℝ) : avg (fun s => c * f s) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum]; ring

lemma avg_div_const (c : ℝ) (f : S → ℝ) : avg (fun s => f s / c) = avg f / c := by
  unfold avg; rw [← Finset.sum_div]; ring

lemma avg_sum {ι : Type*} (t : Finset ι) (f : ι → S → ℝ) :
    avg (fun s => ∑ x ∈ t, f x s) = ∑ x ∈ t, avg (f x) := by
  unfold avg; rw [Finset.sum_comm, Finset.mul_sum]

lemma avg_const [Nonempty S] (c : ℝ) : avg (fun _ : S => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card S : ℝ) ≠ 0 := by positivity
  field_simp

lemma avg_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g := by
  unfold avg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h s) (by positivity)

/-- Averaging: some seed is at most the mean. -/
theorem exists_le_avg [Nonempty S] (f : S → ℝ) : ∃ s, f s ≤ avg f := by
  by_contra h
  push Not at h
  have h2 : avg (fun _ : S => avg f) < avg f := by
    unfold avg
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => h s
  rw [avg_const] at h2
  exact lt_irrefl _ h2

/-- The arithmetic `373/336 < 64/57`. -/
theorem bound_lt : (373 / 336 : ℝ) < 64 / 57 := by norm_num

/-- **Lemma 3.2, arithmetic core.** Given `Var(W) = E[(W−µ)²] ≤ µ²/2048`,
`E[C] ≤ µ + (µ²/n)(1+1/2048)`, `µ ≥ 16·gord` and `gord/n ≤ 64/63`, the expectation of
`Φ = (gord·C + 64(W−µ)²)/µ²` is at most `373/336`. -/
theorem expect_Phi_le (W C : S → ℝ) (μ gord n : ℝ) (hμ : 0 < μ) (hn : 0 < n) (hgord : 0 ≤ gord)
    (hVar : avg (fun s => (W s - μ) ^ 2) ≤ μ ^ 2 / 2048)
    (hEC : avg C ≤ μ + μ ^ 2 / n * (1 + 1 / 2048))
    (hμg : 16 * gord ≤ μ) (hgn : gord / n ≤ 64 / 63) :
    avg (fun s => (gord * C s + 64 * (W s - μ) ^ 2) / μ ^ 2) ≤ 373 / 336 := by
  rw [avg_div_const, avg_add, avg_const_mul, avg_const_mul]
  have hμ2 : 0 < μ ^ 2 := by positivity
  rw [div_le_iff₀ hμ2]
  have hg' : gord ≤ 64 / 63 * n := by rwa [div_le_iff₀ hn] at hgn
  have h1 : gord * avg C ≤ gord * (μ + μ ^ 2 / n * (1 + 1 / 2048)) :=
    mul_le_mul_of_nonneg_left hEC hgord
  have h2 : gord * (μ ^ 2 / n) ≤ 64 / 63 * μ ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
  have h3 : gord * μ ≤ μ ^ 2 / 16 := by nlinarith
  nlinarith

end Averaging

/-! ## (c) Moments of `W` from the hash hypotheses -/

section Hash

variable {B : Type*} [Fintype B] [Nonempty B]

lemma avg_nonneg {S : Type*} [Fintype S] {f : S → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg f := by
  unfold avg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => h s)

omit [Nonempty B] in
/-- Block independence: averaging over `s : Fin m → B` a product of per-block functions gives the
product of the per-block averages. -/
lemma avg_prod {m : ℕ} (f : Fin m → B → ℝ) :
    avg (fun s : Fin m → B => ∏ i, f i (s i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum, Fintype.card_fun, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Pair-inclusion probability `Pr_b[a ∈ F b ∧ a' ∈ F b]`. -/
noncomputable def pr (F : B → Finset G) (a a' : G) : ℝ :=
  avg (fun b => if a ∈ F b ∧ a' ∈ F b then (1 : ℝ) else 0)

omit [Nonempty B] [AddCommGroup G] in
lemma pr_nonneg (F : B → Finset G) (a a' : G) : 0 ≤ pr F a a' :=
  avg_nonneg fun b => by split_ifs <;> norm_num

omit [Nonempty B] [AddCommGroup G] in
/-- `Pr[a, a' ∈ F] ≤ θ·[a = a'] + θ²`. -/
lemma pr_le (Ω : Finset G) (F : B → Finset G) (θ : ℝ)
    (h1 : ∀ a ∈ Ω, avg (fun b => if a ∈ F b then (1 : ℝ) else 0) = θ)
    (h2 : ∀ a ∈ Ω, ∀ a' ∈ Ω, a ≠ a' → pr F a a' ≤ θ ^ 2)
    {a a' : G} (ha : a ∈ Ω) (ha' : a' ∈ Ω) :
    pr F a a' ≤ θ * (if a = a' then 1 else 0) + θ ^ 2 := by
  by_cases h : a = a'
  · subst h
    have : pr F a a = θ := by unfold pr; simp only [and_self]; exact h1 a ha
    rw [this, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; nlinarith [sq_nonneg θ]
  · rw [ite_eq_right h, mul_zero, zero_add]; exact h2 a ha a' ha' h

omit [AddCommGroup G] in
lemma card_eq_sum_ind (Ω t : Finset G) (ht : t ⊆ Ω) :
    (t.card : ℝ) = ∑ a ∈ Ω, if a ∈ t then (1 : ℝ) else 0 := by
  rw [← Finset.natCast_card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht]

omit [Nonempty B] [AddCommGroup G] in
/-- `E|F| = nθ`. -/
lemma avg_card (Ω : Finset G) (F : B → Finset G) (θ : ℝ) (hsub : ∀ b, F b ⊆ Ω)
    (h1 : ∀ a ∈ Ω, avg (fun b => if a ∈ F b then (1 : ℝ) else 0) = θ) :
    avg (fun b => ((F b).card : ℝ)) = Ω.card * θ := by
  simp_rw [card_eq_sum_ind Ω _ (hsub _)]
  rw [avg_sum, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]

omit [Nonempty B] [AddCommGroup G] in
/-- `E|F|² ≤ q + q²` with `q = nθ`. -/
lemma avg_card_sq_le (Ω : Finset G) (F : B → Finset G) (θ : ℝ) (hsub : ∀ b, F b ⊆ Ω)
    (h1 : ∀ a ∈ Ω, avg (fun b => if a ∈ F b then (1 : ℝ) else 0) = θ)
    (h2 : ∀ a ∈ Ω, ∀ a' ∈ Ω, a ≠ a' → pr F a a' ≤ θ ^ 2) :
    avg (fun b => ((F b).card : ℝ) ^ 2) ≤ Ω.card * θ + (Ω.card * θ) ^ 2 := by
  have hexp : ∀ b, ((F b).card : ℝ) ^ 2 =
      ∑ a ∈ Ω, ∑ a' ∈ Ω, if a ∈ F b ∧ a' ∈ F b then (1 : ℝ) else 0 := by
    intro b
    rw [card_eq_sum_ind Ω _ (hsub _), sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a ∈ F b <;> by_cases ha' : a' ∈ F b <;> simp [ha, ha']
  simp_rw [hexp]
  rw [avg_sum]
  simp_rw [avg_sum]
  calc ∑ a ∈ Ω, ∑ a' ∈ Ω, avg (fun b => if a ∈ F b ∧ a' ∈ F b then (1 : ℝ) else 0)
      ≤ ∑ a ∈ Ω, ∑ a' ∈ Ω, (θ * (if a = a' then 1 else 0) + θ ^ 2) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => pr_le Ω F θ h1 h2 ha ha'
    _ = Ω.card * θ + (Ω.card * θ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_const,
          nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul]
        ring

lemma one_add_pow_le (x : ℝ) (hx : 0 ≤ x) : ∀ k : ℕ, 2 * k * x ≤ 1 → (1 + x) ^ k ≤ 1 + 2 * k * x
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : 2 * (k : ℝ) * x ≤ 1 := by push_cast at hk; nlinarith
    have ih := one_add_pow_le x hx k hk'
    rw [pow_succ]
    push_cast at hk ⊢
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + x)]

/-! ### Seeds are vectors of per-block seeds; `F_i` depends on block `i` only. -/

variable {m : ℕ}

/-- `W_S = ∏ |F_i(S_i)|`. -/
noncomputable def Wf (F : Fin m → B → Finset G) (s : Fin m → B) : ℝ := ∏ i, ((F i (s i)).card : ℝ)

/-- The hash hypotheses on a block family over the universe `Ω`. -/
structure HashHyp (Ω : Finset G) (F : Fin m → B → Finset G) (θ : ℝ) : Prop where
  sub : ∀ i b, F i b ⊆ Ω
  single : ∀ i, ∀ a ∈ Ω, avg (fun b => if a ∈ F i b then (1 : ℝ) else 0) = θ
  pair : ∀ i, ∀ a ∈ Ω, ∀ a' ∈ Ω, a ≠ a' → pr (F i) a a' ≤ θ ^ 2

variable {Ω : Finset G} {F : Fin m → B → Finset G} {θ : ℝ}

omit [Nonempty B] [AddCommGroup G] in
/-- `E[W] = q^m`. -/
theorem avg_W (h : HashHyp Ω F θ) : avg (Wf F) = (Ω.card * θ) ^ m := by
  unfold Wf
  rw [avg_prod (fun i b => ((F i b).card : ℝ))]
  rw [Finset.prod_congr rfl fun i _ => avg_card Ω (F i) θ (h.sub i) (h.single i)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Nonempty B] [AddCommGroup G] in
/-- `E[W²] ≤ (q + q²)^m`. -/
theorem avg_W_sq_le (h : HashHyp Ω F θ) :
    avg (fun s => Wf F s ^ 2) ≤ (Ω.card * θ + (Ω.card * θ) ^ 2) ^ m := by
  unfold Wf
  simp_rw [← Finset.prod_pow]
  rw [avg_prod (fun i b => ((F i b).card : ℝ) ^ 2)]
  calc ∏ i, avg (fun b => ((F i b).card : ℝ) ^ 2)
      ≤ ∏ _i : Fin m, (Ω.card * θ + (Ω.card * θ) ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => avg_nonneg fun b => sq_nonneg _)
          (fun i _ => avg_card_sq_le Ω (F i) θ (h.sub i) (h.single i) (h.pair i))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `(1 + 1/q)^m ≤ 1 + 1/2048` when `4096 m ≤ q`. -/
lemma one_add_inv_pow_le {q : ℝ} (hq : 0 < q) (hmq : 4096 * (m : ℝ) ≤ q) :
    (1 + 1 / q) ^ m ≤ 1 + 1 / 2048 := by
  have hx : 0 ≤ 1 / q := by positivity
  have hmx : (m : ℝ) * (1 / q) ≤ 1 / 4096 := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hq (by norm_num)]; linarith
  have := one_add_pow_le (1 / q) hx m (by linarith)
  linarith

omit [AddCommGroup G] in
/-- **(3.3)**: `Var(W) = E[(W − µ)²] ≤ µ²((1+1/q)^m − 1) ≤ µ²/2048` when `4096 m ≤ q`. -/
theorem var_W_le (h : HashHyp Ω F θ) (hθ : 0 < θ) (hΩ : Ω.Nonempty)
    (hmq : 4096 * (m : ℝ) ≤ Ω.card * θ) :
    avg (fun s => (Wf F s - (Ω.card * θ) ^ m) ^ 2) ≤ ((Ω.card * θ) ^ m) ^ 2 / 2048 := by
  set q : ℝ := Ω.card * θ with hqdef
  have hn : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hq : 0 < q := mul_pos hn hθ
  have hexp : (fun s => (Wf F s - q ^ m) ^ 2) =
      fun s => Wf F s ^ 2 + ((-2 * q ^ m) * Wf F s + (q ^ m) ^ 2) := by
    funext s; ring
  rw [hexp, avg_add, avg_add, avg_const_mul, avg_const, avg_W h]
  have h2 := avg_W_sq_le h
  have hpow : (q + q ^ 2) ^ m = (q ^ m) ^ 2 * (1 + 1 / q) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
    congr 1; field_simp; ring
  have h3 := one_add_inv_pow_le hq hmq
  have hμ2 : 0 ≤ (q ^ m) ^ 2 := sq_nonneg _
  rw [hpow] at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hμ2]

/-! ## (d) The collision moment (3.4) -/

section Collision

variable [Fintype G]

omit [Nonempty B] [Fintype G] in
lemma dF_cast (Ω : Finset G) (F' : Fin m → Finset G) (hF' : ∀ i, F' i ⊆ Ω) (g : G) :
    (dF F' g : ℝ) = ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω),
      (∏ i, if A i ∈ F' i then (1 : ℝ) else 0) * (if ∑ i, A i = g then 1 else 0) := by
  unfold dF
  have hset : (Fintype.piFinset F').filter (fun A => ∑ i, A i = g) =
      (Fintype.piFinset (fun _ : Fin m => Ω)).filter
        (fun A => (∀ i, A i ∈ F' i) ∧ ∑ i, A i = g) := by
    ext A
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => ⟨fun i => hF' i (h.1 i), h⟩, fun h => h.2⟩
  rw [hset, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Fintype.prod_boole]
  by_cases h1 : ∀ i, A i ∈ F' i <;> by_cases h2 : ∑ i, A i = g <;> simp [h1, h2]

omit [Nonempty B] in
lemma C_cast (Ω : Finset G) (F' : Fin m → Finset G) (hF' : ∀ i, F' i ⊆ Ω) :
    (∑ g, (dF F' g : ℝ) ^ 2) = ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω),
      ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
      (∏ i, if A i ∈ F' i ∧ A' i ∈ F' i then (1 : ℝ) else 0) *
        (if ∑ i, A i = ∑ i, A' i then 1 else 0) := by
  simp_rw [dF_cast Ω F' hF', sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A' _ => ?_
  have hp : (∏ i, if A i ∈ F' i ∧ A' i ∈ F' i then (1 : ℝ) else 0) =
      (∏ i, if A i ∈ F' i then (1 : ℝ) else 0) * ∏ i, if A' i ∈ F' i then (1 : ℝ) else 0 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h1 : A i ∈ F' i <;> by_cases h2 : A' i ∈ F' i <;> simp [h1, h2]
  rw [hp]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

omit [Nonempty B] in
/-- `E[C] = Σ_{ΣA = ΣA'} ∏_i Pr[A_i, A'_i ∈ F_i]`. -/
lemma avg_C (h : HashHyp Ω F θ) :
    avg (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) =
      ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω), ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
        (∏ i, pr (F i) (A i) (A' i)) * (if ∑ i, A i = ∑ i, A' i then 1 else 0) := by
  have : (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) = fun s =>
      ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω), ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
      (if ∑ i, A i = ∑ i, A' i then (1 : ℝ) else 0) *
        (∏ i, if A i ∈ F i (s i) ∧ A' i ∈ F i (s i) then (1 : ℝ) else 0) := by
    funext s
    rw [C_cast Ω _ (fun i => h.sub i (s i))]
    simp_rw [mul_comm]
  rw [this, avg_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [avg_sum]
  refine Finset.sum_congr rfl fun A' _ => ?_
  rw [avg_const_mul, avg_prod (fun i b => if A i ∈ F i b ∧ A' i ∈ F i b then (1 : ℝ) else 0),
    mul_comm]
  rfl

omit [Fintype G] in
/-- Counting for `J ⊊ [m]`: at most `n^m · n^{m−|J|−1}` pairs agree on `J` and have equal sums. -/
lemma count_le (Ω : Finset G) (J : Finset (Fin m)) (hJ : J ≠ univ) :
    (((Fintype.piFinset (fun _ : Fin m => Ω)) ×ˢ (Fintype.piFinset (fun _ : Fin m => Ω))).filter
      (fun x => (∀ i ∈ J, x.1 i = x.2 i) ∧ ∑ i, x.1 i = ∑ i, x.2 i)).card ≤
      Ω.card ^ m * Ω.card ^ (m - J.card - 1) := by
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ J := by
    by_contra hc; push Not at hc; exact hJ (Finset.eq_univ_iff_forall.mpr hc)
  let φ : (Fin m → G) × (Fin m → G) → (Fin m → G) × (Fin m → G) :=
    fun x => (x.1, fun i => if i ∈ J ∨ i = i0 then 0 else x.2 i)
  let T := (Fintype.piFinset (fun _ : Fin m => Ω)) ×ˢ
    (Fintype.piFinset (fun i : Fin m => if i ∈ J ∨ i = i0 then ({0} : Finset G) else Ω))
  have hcardT : T.card = Ω.card ^ m * Ω.card ^ (m - J.card - 1) := by
    simp only [T, Finset.card_product, Fintype.card_piFinset_const]
    congr 1
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin m, (if i ∈ J ∨ i = i0 then ({0} : Finset G) else Ω).card =
        if i ∈ (insert i0 J)ᶜ then Ω.card else 1 := by
      intro i
      by_cases hi : i ∈ J ∨ i = i0
      · rw [ite_eq_left hi, ite_eq_right (by simp [Finset.mem_compl]; tauto)]; simp
      · rw [ite_eq_right hi, ite_eq_left (by simp [Finset.mem_compl]; tauto)]
    simp_rw [this]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl,
      Finset.card_insert_of_notMem hi0, Fintype.card_fin, Nat.sub_sub]
  rw [← hcardT]
  apply Finset.card_le_card_of_injOn φ
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx
    simp only [T, φ, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset]
    refine ⟨Fintype.mem_piFinset.mp hx.1.1, fun i => ?_⟩
    split_ifs with hi
    · simp
    · exact (Fintype.mem_piFinset.mp hx.1.2) i
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx hy
    simp only [φ, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hother : ∀ i, i ≠ i0 → x.2 i = y.2 i := by
      intro i hi
      by_cases hiJ : i ∈ J
      · rw [← hx.2.1 i hiJ, ← hy.2.1 i hiJ, h1]
      · have := congrFun h2 i
        simp only [hiJ, hi, or_self, ite_false] at this
        exact this
    refine Prod.ext h1 (funext fun i => ?_)
    by_cases hi : i = i0
    · subst hi
      have hs : ∑ j, x.2 j = ∑ j, y.2 j := by rw [← hx.2.2, ← hy.2.2, h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i), Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)]
        at hs
      exact add_right_cancel hs
    · exact hother i hi

omit [Fintype G] in
/-- Counting for `J = [m]`: at most `n^m` diagonal pairs. -/
lemma count_le_univ (Ω : Finset G) :
    (((Fintype.piFinset (fun _ : Fin m => Ω)) ×ˢ (Fintype.piFinset (fun _ : Fin m => Ω))).filter
      (fun x => (∀ i ∈ (univ : Finset (Fin m)), x.1 i = x.2 i) ∧ ∑ i, x.1 i = ∑ i, x.2 i)).card ≤
      Ω.card ^ m := by
  rw [← Fintype.card_piFinset_const Ω m]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx
    exact hx.1.1
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx hy
    refine Prod.ext hxy (funext fun i => ?_)
    rw [← hx.2.1 i (Finset.mem_univ i), ← hy.2.1 i (Finset.mem_univ i)]
    exact congrFun hxy i

omit [Fintype G] [AddCommGroup G] in
lemma prod_expand (A A' : Fin m → G) :
    ∏ i : Fin m, (θ * (if A i = A' i then (1 : ℝ) else 0) + θ ^ 2) =
      ∑ J : Finset (Fin m), θ ^ J.card * (θ ^ 2) ^ (m - J.card) *
        (if ∀ i ∈ J, A i = A' i then 1 else 0) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]
  ring_nf

/-- Pairs of `Ω`-tuples agreeing on `J` with equal sums. -/
def pairsJ (Ω : Finset G) (J : Finset (Fin m)) : Finset ((Fin m → G) × (Fin m → G)) :=
  ((Fintype.piFinset (fun _ : Fin m => Ω)) ×ˢ (Fintype.piFinset (fun _ : Fin m => Ω))).filter
      (fun x => (∀ i ∈ J, x.1 i = x.2 i) ∧ ∑ i, x.1 i = ∑ i, x.2 i)

omit [Nonempty B] in
/-- `E[C] ≤ Σ_J θ^{|J|} θ^{2(m−|J|)} · #pairs_J`. -/
lemma avg_C_le_sum (h : HashHyp Ω F θ) :
    avg (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) ≤
      ∑ J : Finset (Fin m), θ ^ J.card * (θ ^ 2) ^ (m - J.card) * ((pairsJ Ω J).card : ℝ) := by
  rw [avg_C h]
  calc _ ≤ ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω), ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
        (∑ J : Finset (Fin m), θ ^ J.card * (θ ^ 2) ^ (m - J.card) *
          (if ∀ i ∈ J, A i = A' i then (1 : ℝ) else 0)) *
          (if ∑ i, A i = ∑ i, A' i then 1 else 0) := by
        refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun A' hA' => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
        rw [← prod_expand]
        exact Finset.prod_le_prod₀ (fun i _ => pr_nonneg _ _ _) fun i _ =>
          pr_le Ω (F i) θ (h.single i) (h.pair i) (Fintype.mem_piFinset.mp hA i)
            (Fintype.mem_piFinset.mp hA' i)
    _ = ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω), ∑ J : Finset (Fin m),
        ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
          θ ^ J.card * (θ ^ 2) ^ (m - J.card) * ((if ∀ i ∈ J, A i = A' i then (1 : ℝ) else 0) *
          (if ∑ i, A i = ∑ i, A' i then 1 else 0)) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun A' _ => by ring
    _ = ∑ J : Finset (Fin m), ∑ A ∈ Fintype.piFinset (fun _ : Fin m => Ω),
        ∑ A' ∈ Fintype.piFinset (fun _ : Fin m => Ω),
          θ ^ J.card * (θ ^ 2) ^ (m - J.card) * ((if ∀ i ∈ J, A i = A' i then (1 : ℝ) else 0) *
          (if ∑ i, A i = ∑ i, A' i then 1 else 0)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun J _ => ?_
        unfold pairsJ
        rw [Finset.natCast_card_filter, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A' _ => ?_
        congr 1
        by_cases h1 : ∀ i ∈ J, A i = A' i <;> by_cases h2 : ∑ i, A i = ∑ i, A' i <;>
          simp [h1, h2]

lemma pow_aux (n θ : ℝ) (hn : n ≠ 0) (j m : ℕ) (h : j < m) :
    (n * θ) ^ j * ((n * θ) ^ 2) ^ (m - j) / n = θ ^ j * (θ ^ 2) ^ (m - j) * (n ^ m * n ^ (m - j - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = j + k + 1 := ⟨m - j - 1, by omega⟩
  have e1 : j + k + 1 - j = k + 1 := by omega
  have e2 : j + k + 1 - j - 1 = k := by omega
  rw [e1, Nat.add_sub_cancel]
  field_simp
  ring

omit [Nonempty B] in
/-- **(3.4), sharp form**: `E[C] ≤ q^m + (q + q²)^m / n`. -/
theorem avg_C_le (h : HashHyp Ω F θ) (hθ : 0 ≤ θ) (hΩ : Ω.Nonempty) :
    avg (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) ≤
      (Ω.card * θ) ^ m + (Ω.card * θ + (Ω.card * θ) ^ 2) ^ m / Ω.card := by
  have hn : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hbinom : ∑ J : Finset (Fin m), (Ω.card * θ) ^ J.card * ((Ω.card * θ) ^ 2) ^ (m - J.card) =
      (Ω.card * θ + (Ω.card * θ) ^ 2) ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow ((Ω.card : ℝ) * θ) ((Ω.card * θ) ^ 2)
      (univ : Finset (Fin m))
    rwa [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  calc _ ≤ _ := avg_C_le_sum h
    _ ≤ ∑ J : Finset (Fin m), ((if J = univ then (Ω.card * θ) ^ m else 0) +
          (Ω.card * θ) ^ J.card * ((Ω.card * θ) ^ 2) ^ (m - J.card) / Ω.card) := by
        refine Finset.sum_le_sum fun J _ => ?_
        have hw : 0 ≤ θ ^ J.card * (θ ^ 2) ^ (m - J.card) := by positivity
        by_cases hJ : J = univ
        · subst hJ
          rw [ite_eq_left rfl]
          have hN : ((pairsJ Ω (univ : Finset (Fin m))).card : ℝ) ≤ (Ω.card : ℝ) ^ m := by
            exact_mod_cast count_le_univ Ω
          rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, pow_zero, mul_one,
            mul_one]
          have h0 : 0 ≤ (Ω.card * θ) ^ m / (Ω.card : ℝ) := by positivity
          have : θ ^ m * ((pairsJ Ω (univ : Finset (Fin m))).card : ℝ) ≤ (Ω.card * θ) ^ m := by
            rw [mul_pow, mul_comm ((Ω.card : ℝ) ^ m)]
            exact mul_le_mul_of_nonneg_left hN (by positivity)
          linarith
        · rw [ite_eq_right hJ, zero_add]
          have hj : J.card < m := by
            have := (Finset.card_lt_iff_ne_univ J).mpr hJ
            rwa [Fintype.card_fin] at this
          rw [pow_aux _ _ hn.ne' _ _ hj]
          have hN : ((pairsJ Ω J).card : ℝ) ≤ (Ω.card : ℝ) ^ m * (Ω.card : ℝ) ^ (m - J.card - 1) := by
            exact_mod_cast count_le Ω J hJ
          exact mul_le_mul_of_nonneg_left hN hw
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
          ← Finset.sum_div, hbinom]

omit [Nonempty B] in
/-- **(3.4)**: `E[C] ≤ µ + (µ²/n)(1 + 1/q)^m`. -/
theorem avg_C_le_paper (h : HashHyp Ω F θ) (hθ : 0 < θ) (hΩ : Ω.Nonempty) :
    avg (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) ≤
      (Ω.card * θ) ^ m + ((Ω.card * θ) ^ m) ^ 2 / Ω.card * (1 + 1 / (Ω.card * θ)) ^ m := by
  have hn : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hq : (0 : ℝ) < Ω.card * θ := mul_pos hn hθ
  have hpow : ((Ω.card : ℝ) * θ + (Ω.card * θ) ^ 2) ^ m =
      ((Ω.card * θ) ^ m) ^ 2 * (1 + 1 / (Ω.card * θ)) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
    congr 1; field_simp; ring
  have := avg_C_le h hθ.le hΩ
  rw [hpow] at this
  calc _ ≤ _ := this
    _ = _ := by ring

omit [Nonempty B] in
/-- **(3.4) with `m/q ≤ 1/4096`**: `E[C] ≤ µ + (µ²/n)(1 + 1/2048)`. -/
theorem avg_C_le_2048 (h : HashHyp Ω F θ) (hθ : 0 < θ) (hΩ : Ω.Nonempty)
    (hmq : 4096 * (m : ℝ) ≤ Ω.card * θ) :
    avg (fun s : Fin m → B => ∑ g, (dF (fun i => F i (s i)) g : ℝ) ^ 2) ≤
      (Ω.card * θ) ^ m + ((Ω.card * θ) ^ m) ^ 2 / Ω.card * (1 + 1 / 2048) := by
  have hn : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hq : (0 : ℝ) < Ω.card * θ := mul_pos hn hθ
  have h1 := avg_C_le_paper h hθ hΩ
  have h2 := one_add_inv_pow_le hq hmq
  have h3 : 0 ≤ ((Ω.card * θ : ℝ) ^ m) ^ 2 / Ω.card := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end Collision

end Hash

/-! ## Combining (a)–(d) -/

section Main

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

/-- `W = Σ_g d_F(g) = ∏ |F_i|`. -/
lemma sum_dF (F' : Fin m → Finset G) : (∑ g, (dF F' g : ℝ)) = ∏ i, ((F' i).card : ℝ) := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun A : Fin m → G => ∑ i, A i)
    (s := Fintype.piFinset F') (t := univ) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.card_piFinset] at this
  unfold dF
  exact_mod_cast this.symm

/-- **Existence of a good seed from the moment bounds (3.3), (3.4)** (abstract seed space; the
moment bounds are hypotheses here). Some seed has `Φ(S) ≤ 373/336 < 64/57`, hence 7/8 coverage and
every `X` is a sum of `2m` elements, two from each `F_i(S)`. -/
theorem exists_good_seed_of_moments {S : Type*} [Fintype S] [Nonempty S]
    (F : S → Fin m → Finset G) (μ n : ℝ) (hμ : 0 < μ) (hn : 0 < n)
    (hVar : avg (fun s => (∑ g, (dF (F s) g : ℝ) - μ) ^ 2) ≤ μ ^ 2 / 2048)
    (hEC : avg (fun s => ∑ g, (dF (F s) g : ℝ) ^ 2) ≤ μ + μ ^ 2 / n * (1 + 1 / 2048))
    (hμg : 16 * (Fintype.card G : ℝ) ≤ μ) (hgn : (Fintype.card G : ℝ) / n ≤ 64 / 63) :
    avg (fun s => Phi (dF (F s)) μ) ≤ 373 / 336 ∧
    ∃ s, Phi (dF (F s)) μ ≤ 373 / 336 ∧
      (7 / 8 : ℝ) * Fintype.card G < ((Fintype.piFinset (F s)).image (fun A => ∑ i, A i)).card ∧
      ∀ X : G, ∃ A ∈ Fintype.piFinset (F s), ∃ A' ∈ Fintype.piFinset (F s),
        ∑ i, (A i + A' i) = X := by
  have hE : avg (fun s => Phi (dF (F s)) μ) ≤ 373 / 336 :=
    expect_Phi_le (fun s => ∑ g, (dF (F s) g : ℝ)) (fun s => ∑ g, (dF (F s) g : ℝ) ^ 2) μ
      (Fintype.card G) n hμ hn (by positivity) hVar hEC hμg hgn
  refine ⟨hE, ?_⟩
  obtain ⟨s, hs⟩ := exists_le_avg (fun s => Phi (dF (F s)) μ)
  have hs' : Phi (dF (F s)) μ ≤ 373 / 336 := hs.trans hE
  have hlt : Phi (dF (F s)) μ < 64 / 57 := lt_of_le_of_lt hs' bound_lt
  obtain ⟨h1, h2⟩ := coverage_tuples (F s) μ hμ hlt
  exact ⟨s, hs', h1, h2⟩

variable {B : Type*} [Fintype B] [Nonempty B]

/-- **Lemma 3.2** from the hash hypotheses: with `n = |Ω|`, `q = nθ`, `µ = q^m`,
`4096 m ≤ q`, `µ ≥ 16|G|`, `|G|/n ≤ 64/63`, we get `E[Φ(S)] ≤ 373/336 < 64/57`, and some seed
gives 7/8 coverage with every `X` a sum of `2m` elements, two from each `F_i(S)`. -/
theorem lemma_3_2 (Ω : Finset G) (F : Fin m → B → Finset G) (θ : ℝ)
    (h : HashHyp Ω F θ) (hθ : 0 < θ) (hΩ : Ω.Nonempty)
    (hmq : 4096 * (m : ℝ) ≤ Ω.card * θ)
    (hμg : 16 * (Fintype.card G : ℝ) ≤ (Ω.card * θ) ^ m)
    (hgn : (Fintype.card G : ℝ) / Ω.card ≤ 64 / 63) :
    avg (fun s : Fin m → B => Phi (dF (fun i => F i (s i))) ((Ω.card * θ) ^ m)) ≤ 373 / 336 ∧
    (373 / 336 : ℝ) < 64 / 57 ∧
    ∃ s : Fin m → B, Phi (dF (fun i => F i (s i))) ((Ω.card * θ) ^ m) ≤ 373 / 336 ∧
      (7 / 8 : ℝ) * Fintype.card G <
        ((Fintype.piFinset (fun i => F i (s i))).image (fun A => ∑ i, A i)).card ∧
      ∀ X : G, ∃ A ∈ Fintype.piFinset (fun i => F i (s i)),
        ∃ A' ∈ Fintype.piFinset (fun i => F i (s i)), ∑ i, (A i + A' i) = X := by
  have hn : (0 : ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  have hq : (0 : ℝ) < Ω.card * θ := mul_pos hn hθ
  have hμ : (0 : ℝ) < (Ω.card * θ) ^ m := pow_pos hq m
  have hVar : avg (fun s : Fin m → B =>
      (∑ g, (dF (fun i => F i (s i)) g : ℝ) - (Ω.card * θ) ^ m) ^ 2) ≤
      ((Ω.card * θ) ^ m) ^ 2 / 2048 := by
    simp_rw [sum_dF]
    exact var_W_le h hθ hΩ hmq
  obtain ⟨hE, hex⟩ := exists_good_seed_of_moments (fun s : Fin m → B => fun i => F i (s i))
    ((Ω.card * θ) ^ m) Ω.card hμ hn hVar (avg_C_le_2048 h hθ hΩ hmq) hμg hgn
  exact ⟨hE, bound_lt, hex⟩

end Main

end Eprint3020.Coverage

