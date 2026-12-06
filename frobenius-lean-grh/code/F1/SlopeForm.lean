/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This file depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`, modules `New.Reduction.Lattices.TwistedLattice` and
`New.Reduction.Lattices.Heights` (the product formula `New.log_product_formula`).

Adapted from that repository, with changes (Copyright 2026 Anthropic, PBC; Apache-2.0). The proof
of `F1.norm_map_det_gram_sq_le` follows the proof of
`New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`. The first step of the proofs of
`F1.two_mul_log_le_sum_log_metricDet` and `F1.log_padicNorm_le_sum` is a line of the proof of
`New.TwistedLattice.covolume_add_index_nonneg`. Both are in `TwistedLattice.lean`. Some lines are
verbatim.
-/
import F1.LocalGram

/-!
# The sum form of the family-twisted evaluation inequality

Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`, all injective, and let `y` be a
basis of `V`. The theorem `New.TwistedLattice.covolume_add_index_nonneg` bounds suprema over the
places. This file proves the form with sums over the places. It is the core of the slope form
(Proposition T.12 of the Stage 3 text).

The data are the following.

* For every `ι`, a twist `θ ι` that is allowed at the prime of `ι`.
* For every `ι`, a family `B ι` of vectors that are integral at `ι`, and a matrix `A ι` with
  `y = A ι • B ι`. The number `‖ι (det (A ι))‖` is the local index of `y` at `ι`.
* A finite set `Γ` of automorphisms of `ℂ` such that the product of the conjugates `γ Gram₁(y)`,
  `γ ∈ Γ`, is a rational number `q`. Here `Gram₁(y) = det ⟨Θ₁ y_i, Θ₁ y_k⟩`. Example: `Γ` holds one
  extension of each embedding of a number field that contains `Gram₁(y)`, and `q` is the norm.
  The set `Γ` gives the infinite places.
* For every prime `l`, one place `ι₀ l` above `l` and a finite set `Γf l` of automorphisms of `ℂ`
  with the same product `q`. The places above `l` in the sums are the `(ι₀ l).precomp γ`,
  `γ ∈ Γf l`, with `((ι₀ l).precomp γ) z = (ι₀ l) (γ z)`. The set may change with `l`. So every
  choice of one place above each embedding of a number field into `ℚ̄_l` has this form: a place `ι`
  above `l` is `(ι₀ l).precomp γ` for `γ = (ι₀ l)⁻¹ ∘ ι`.

Main statements.

* `F1.metricDet L y σ`: the norm of the determinant `det ⟨σ Θ₁ y_i, σ Θ₁ y_k⟩` in the metric at
  `σ`. (The matrix is positive semidefinite, so the determinant is a real number `≥ 0`. The
  definition takes the norm, as `New.TwistedLattice.CovolumeLe` does.)
* `F1.norm_map_det_gram_sq_le`: `|σ Gram₁(y)|² ≤ metricDet (σ') · metricDet σ`, with
  `σ' = conj ∘ σ ∘ conj`.
* `F1.two_mul_log_le_sum_log_metricDet`: the infinite places, `2 log |q| ≤ ∑ (log D(γ') + log D(γ))`.
* `F1.log_padicNorm_le_sum`: the finite places, one prime `l`: `log |q|_l` is at most the sum over
  `γ` of `log ‖ι (Z(1) / Z(θ ι))‖` and the logarithms of the local indices at `ῑ` and at `ι`.
* `F1.sum_form`: minus the half sum of the logarithms of the local indices, at `ι` and at `ῑ`,
  minus the quarter sum of the logarithms of `metricDet` at `γ'` and at `γ`, is at most the half
  sum of `log ‖ι (Z(1) / Z(θ ι))‖`. The set of the places above a prime may change with the prime.

Under the conditions of Proposition T.12 the left side of `F1.sum_form` is the Arakelov degree of
the lattice. This last identification is not in this file.
-/

noncomputable section

namespace New.PrimePadicIso

/-- The place `ι ∘ γ`: the prime of `ι`, with the isomorphism `z ↦ ι (γ z)`. -/
abbrev precomp (ι : PrimePadicIso) (γ : ℂ ≃+* ℂ) : PrimePadicIso := ⟨ι.prime, γ.trans ι.iso⟩

lemma precomp_iso_apply (ι : PrimePadicIso) (γ : ℂ ≃+* ℂ) (z : ℂ) :
    (ι.precomp γ).iso z = ι.iso (γ z) := rfl

end New.PrimePadicIso

namespace F1

open New Matrix InnerProductSpace Real Finset

open scoped ComplexOrder

section MetricDet

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] [Fintype S] [DecidableEq S]

/-- The norm of the determinant of the products `⟨σ Θ₁ y_i, σ Θ₁ y_k⟩` of a family `y`, in the
metric at the automorphism `σ` of `ℂ`: the coordinates of `Θ₁ y_i` are conjugated by `σ` and paired
by the rational Gram matrix. -/
def metricDet (L : TwistedLattice V T) (y : S → V) (σ : ℂ ≃+* ℂ) : ℝ :=
  ‖(formGram (L.gramMatrix.map (↑) : Matrix L.Coord L.Coord ℂ) (L.conjCoord σ ∘ y)).det‖

variable {L : TwistedLattice V T}

lemma metricDet_nonneg (y : S → V) (σ : ℂ ≃+* ℂ) : 0 ≤ metricDet L y σ := norm_nonneg _

/-- A family has covolume at most `c` if and only if all its determinants `metricDet` are at most
`exp c`. -/
lemma covolumeLe_iff {y : S → V} {c : ℝ} :
    L.CovolumeLe y c ↔ ∀ σ : ℂ ≃+* ℂ, metricDet L y σ ≤ exp c := Iff.rfl

/-- The inequality of Cauchy–Schwarz for the conjugates of the Gram determinant:
`|σ Gram₁(y)|² ≤ metricDet (σ') · metricDet σ`, where `σ' z = conj (σ (conj z))`. -/
lemma norm_map_det_gram_sq_le (σ : ℂ ≃+* ℂ) (y : S → V) :
    ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ^ 2 ≤ metricDet L y (conjAut σ) * metricDet L y σ := by
  let G : Matrix L.Coord L.Coord ℂ := L.gramMatrix.map (↑)
  let v : S → L.Coord → ℂ := L.conjCoord (conjAut σ) ∘ y
  let w : S → L.Coord → ℂ := L.conjCoord σ ∘ y
  have h_pair :
      σ (gram ℂ (L.lift 1 ∘ y)).det = (of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det := by
    rw [σ.map_det]
    exact congrArg det (Matrix.ext fun i k ↦ TwistedLattice.map_inner_lift_one σ (y i) (y k))
  rw [h_pair]
  exact norm_det_pairing_sq_le L.posDef_gramMatrix.posSemidef v w

end MetricDet

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

omit [Module.Finite ℂ V] in
/-- **The infinite places.** Let `Θ₁` be injective and `y` linearly independent, and let the
product of the conjugates `γ Gram₁(y)`, `γ ∈ Γ`, be the rational number `q`. Then
`2 log |q| ≤ ∑_γ (log D(γ') + log D(γ))`, with `D = metricDet L y` and `γ' = conj ∘ γ ∘ conj`. -/
theorem two_mul_log_le_sum_log_metricDet {d : ℕ} {y : Fin d → V}
    (h_inj : Function.Injective (L.lift 1)) (h_indep : LinearIndependent ℂ y)
    {Γ : Finset (ℂ ≃+* ℂ)} {q : ℚ}
    (hq : ∏ γ ∈ Γ, γ (gram ℂ (L.lift 1 ∘ y)).det = (q : ℂ)) :
    2 * log (q : ℝ) ≤
      ∑ γ ∈ Γ, (log (metricDet L y (conjAut γ)) + log (metricDet L y γ)) := by
  set g : ℂ := (gram ℂ (L.lift 1 ∘ y)).det with hg_def
  have hg : g ≠ 0 := det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ h_inj.injOn)
  have hγg (γ : ℂ ≃+* ℂ) : γ g ≠ 0 := (map_ne_zero γ).2 hg
  have h_abs : |(q : ℝ)| = ∏ γ ∈ Γ, ‖γ g‖ := by
    rw [← norm_prod, hq]
    simp
  have h_ne : ∀ γ ∈ Γ, ‖γ g‖ ≠ 0 := fun γ _ ↦ (norm_pos_iff.2 (hγg γ)).ne'
  rw [← log_abs, h_abs, log_prod h_ne, mul_sum]
  refine sum_le_sum fun γ _ ↦ ?_
  have h_sq : ‖γ g‖ ^ 2 ≤ metricDet L y (conjAut γ) * metricDet L y γ :=
    norm_map_det_gram_sq_le γ y
  have h_pos : 0 < ‖γ g‖ ^ 2 := pow_pos (norm_pos_iff.2 (hγg γ)) 2
  have hD : 0 < metricDet L y (conjAut γ) * metricDet L y γ := h_pos.trans_le h_sq
  have hD₁ : 0 < metricDet L y (conjAut γ) :=
    (metricDet_nonneg y _).lt_of_ne fun h ↦ by
      rw [← h, zero_mul] at hD
      exact lt_irrefl _ hD
  have hD₂ : 0 < metricDet L y γ :=
    (metricDet_nonneg y _).lt_of_ne fun h ↦ by
      rw [← h, mul_zero] at hD
      exact lt_irrefl _ hD
  calc 2 * log ‖γ g‖ = log (‖γ g‖ ^ 2) := by
        rw [log_pow]
        norm_num
    _ ≤ log (metricDet L y (conjAut γ) * metricDet L y γ) := log_le_log h_pos h_sq
    _ = log (metricDet L y (conjAut γ)) + log (metricDet L y γ) := log_mul hD₁.ne' hD₂.ne'

/-- **The finite places: one prime.** Let all maps `Θ_ξ` of a twisted lattice be injective and
let `y` be a basis of `V`. For every `ι` let `θ ι` be allowed at the prime of `ι`, let the vectors
`B ι k` be integral at `ι`, and let `y i = ∑ k, A ι i k • B ι k`. Let the product of the
conjugates `γ Gram₁(y)`, `γ ∈ Γ`, be the rational number `q`. Then for every place `ι₀`, of prime
`l`, with `ι = ι₀.precomp γ`:

`log |q|_l ≤ ∑_γ (log ‖ι (Z(1) / Z(θ ι))‖ + log ‖ῑ det (A ῑ)‖ + log ‖ι det (A ι)‖)`. -/
theorem log_padicNorm_le_sum {d : ℕ} {y : Fin d → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ y) (h_card : Module.finrank ℂ V = d)
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {B : PrimePadicIso → Fin d → V} {A : PrimePadicIso → Matrix (Fin d) (Fin d) ℂ}
    (hB : ∀ (ι : PrimePadicIso) (i : Fin d), B ι i ∈ L.integralVectors ι)
    (hA : ∀ (ι : PrimePadicIso) (i : Fin d), y i = ∑ k : Fin d, A ι i k • B ι k)
    {Γ : Finset (ℂ ≃+* ℂ)} {q : ℚ}
    (hq : ∏ γ ∈ Γ, γ (gram ℂ (L.lift 1 ∘ y)).det = (q : ℂ)) (ι₀ : PrimePadicIso) :
    log (padicNorm ι₀.prime q) ≤ ∑ γ ∈ Γ,
      (log ‖(ι₀.precomp γ).iso (L.volume 1 / L.volume (θ (ι₀.precomp γ)))‖ +
        (log ‖(ι₀.precomp γ).conj.iso (A (ι₀.precomp γ).conj).det‖ +
          log ‖(ι₀.precomp γ).iso (A (ι₀.precomp γ)).det‖)) := by
  set g : ℂ := (gram ℂ (L.lift 1 ∘ y)).det with hg_def
  have hg : g ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (h_inj 1).injOn)
  have hγg (γ : ℂ ≃+* ℂ) : γ g ≠ 0 := (map_ne_zero γ).2 hg
  have h_norm_q : ‖ι₀.iso (q : ℂ)‖ = padicNorm ι₀.prime q := by
    rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[(ι₀.prime : ℕ)] (PadicAlgCl ι₀.prime)),
      PadicAlgCl.norm_extends, Padic.eq_padicNorm]
  have h_ne : ∀ γ ∈ Γ, ‖ι₀.iso (γ g)‖ ≠ 0 := fun γ _ ↦
    (norm_pos_iff.2 ((map_ne_zero _).2 (hγg γ))).ne'
  rw [← h_norm_q, ← hq, map_prod, norm_prod, log_prod h_ne]
  refine sum_le_sum fun γ _ ↦ ?_
  have h_loc : ‖ι₀.iso (γ g)‖ ≤
      ‖(ι₀.precomp γ).iso (L.volume 1 / L.volume (θ (ι₀.precomp γ)))‖ *
        (‖(ι₀.precomp γ).conj.iso (A (ι₀.precomp γ).conj).det‖ *
          ‖(ι₀.precomp γ).iso (A (ι₀.precomp γ)).det‖) :=
    norm_det_gram_lift_one_le (hθ (ι₀.precomp γ)) (h_inj (θ (ι₀.precomp γ)))
      (by simpa using h_card) (hB (ι₀.precomp γ)) (hB (ι₀.precomp γ).conj)
      (hA (ι₀.precomp γ)) (hA (ι₀.precomp γ).conj)
  have h_pos : 0 < ‖ι₀.iso (γ g)‖ := norm_pos_iff.2 ((map_ne_zero _).2 (hγg γ))
  have h_prod := h_pos.trans_le h_loc
  have hZ : 0 < ‖(ι₀.precomp γ).iso (L.volume 1 / L.volume (θ (ι₀.precomp γ)))‖ :=
    (norm_nonneg _).lt_of_ne fun h ↦ by
      rw [← h, zero_mul] at h_prod
      exact lt_irrefl _ h_prod
  have h_two : 0 < ‖(ι₀.precomp γ).conj.iso (A (ι₀.precomp γ).conj).det‖ *
      ‖(ι₀.precomp γ).iso (A (ι₀.precomp γ)).det‖ :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne fun h ↦ by
      rw [← h, mul_zero] at h_prod
      exact lt_irrefl _ h_prod
  have ha' : 0 < ‖(ι₀.precomp γ).conj.iso (A (ι₀.precomp γ).conj).det‖ :=
    (norm_nonneg _).lt_of_ne fun h ↦ by
      rw [← h, zero_mul] at h_two
      exact lt_irrefl _ h_two
  have ha : 0 < ‖(ι₀.precomp γ).iso (A (ι₀.precomp γ)).det‖ :=
    (norm_nonneg _).lt_of_ne fun h ↦ by
      rw [← h, mul_zero] at h_two
      exact lt_irrefl _ h_two
  calc log ‖ι₀.iso (γ g)‖ ≤ log _ := log_le_log h_pos h_loc
    _ = _ := by rw [log_mul hZ.ne' h_two.ne', log_mul ha'.ne' ha.ne']

/-- **The sum form.** Let all maps `Θ_ξ` of a twisted lattice be injective and let `y` be a basis
of `V`. For every `ι` let `θ ι` be allowed at the prime of `ι`, let the vectors `B ι k` be integral
at `ι`, and let `y i = ∑ k, A ι i k • B ι k`. Let `q` be a rational number, and let `M` exceed its
numerator and its denominator. Let `Γ` be a finite set of automorphisms of `ℂ` such that the
product of the `γ Gram₁(y)`, `γ ∈ Γ`, is `q` (the infinite places). For every prime `l` let
`Γf l` be a finite set of automorphisms with the same product `q`, and let `ι₀ l` be a place above
`l` (the finite places: `ι = (ι₀ l).precomp γ`, `γ ∈ Γf l`). Then

`-(1/2) ∑_l ∑_{γ ∈ Γf l} (log ‖ῑ det (A ῑ)‖ + log ‖ι det (A ι)‖)`
`  - (1/4) ∑_{γ ∈ Γ} (log D(γ') + log D(γ)) ≤ (1/2) ∑_l ∑_{γ ∈ Γf l} log ‖ι (Z(1) / Z(θ ι))‖`,

with `D = metricDet L y` and the sums over the primes `l < M`. The case of one set for all places
is `Γf = fun _ ↦ Γ`. -/
theorem sum_form {d : ℕ} {y : Fin d → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ y) (h_card : Module.finrank ℂ V = d)
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {B : PrimePadicIso → Fin d → V} {A : PrimePadicIso → Matrix (Fin d) (Fin d) ℂ}
    (hB : ∀ (ι : PrimePadicIso) (i : Fin d), B ι i ∈ L.integralVectors ι)
    (hA : ∀ (ι : PrimePadicIso) (i : Fin d), y i = ∑ k : Fin d, A ι i k • B ι k)
    {q : ℚ} {Γ : Finset (ℂ ≃+* ℂ)}
    (hq : ∏ γ ∈ Γ, γ (gram ℂ (L.lift 1 ∘ y)).det = (q : ℂ))
    {Γf : ℕ → Finset (ℂ ≃+* ℂ)}
    (hqf : ∀ l : ℕ, l.Prime → ∏ γ ∈ Γf l, γ (gram ℂ (L.lift 1 ∘ y)).det = (q : ℂ))
    {M : ℕ} (h_num : q.num.natAbs < M) (h_den : q.den < M)
    {ι₀ : ℕ → PrimePadicIso} (hι₀ : ∀ l : ℕ, l.Prime → ((ι₀ l).prime : ℕ) = l) :
    -(∑ l ∈ range M with l.Prime, ∑ γ ∈ Γf l,
          (log ‖((ι₀ l).precomp γ).conj.iso (A ((ι₀ l).precomp γ).conj).det‖ +
            log ‖((ι₀ l).precomp γ).iso (A ((ι₀ l).precomp γ)).det‖)) / 2 -
        (∑ γ ∈ Γ, (log (metricDet L y (conjAut γ)) + log (metricDet L y γ))) / 4 ≤
      (∑ l ∈ range M with l.Prime, ∑ γ ∈ Γf l,
          log ‖((ι₀ l).precomp γ).iso (L.volume 1 / L.volume (θ ((ι₀ l).precomp γ)))‖) / 2 := by
  have h_inf := two_mul_log_le_sum_log_metricDet (h_inj 1) h_indep hq
  have h_fin (l : ℕ) (hl : l.Prime) : log (padicNorm l q) ≤ ∑ γ ∈ Γf l,
      (log ‖((ι₀ l).precomp γ).iso (L.volume 1 / L.volume (θ ((ι₀ l).precomp γ)))‖ +
        (log ‖((ι₀ l).precomp γ).conj.iso (A ((ι₀ l).precomp γ).conj).det‖ +
          log ‖((ι₀ l).precomp γ).iso (A ((ι₀ l).precomp γ)).det‖)) := by
    have h_eq : log (padicNorm l q) = log (padicNorm (ι₀ l).prime q) := by rw [hι₀ l hl]
    exact h_eq.trans_le (log_padicNorm_le_sum h_inj h_indep h_card hθ hB hA (hqf l hl) (ι₀ l))
  -- The product formula for `q`.
  have h_pf := log_product_formula h_num h_den
  have h_sum := sum_le_sum (s := (range M).filter Nat.Prime) fun l hl ↦
    h_fin l (mem_filter.1 hl).2
  simp only [sum_add_distrib] at h_inf h_sum ⊢
  linarith

end F1

end
