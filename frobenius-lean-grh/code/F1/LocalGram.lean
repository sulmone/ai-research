/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This file depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`, module `New.Reduction.Lattices.TwistedLattice`.

Adapted from that repository, with changes (Copyright 2026 Anthropic, PBC; Apache-2.0). The proof
of `F1.norm_iso_det_le_one` follows the proof of `norm_det_mul_det_gram_mul_det_le_one` in
`Lib/General/LinearAlgebra/GramDeterminant.lean`. The proof of `F1.norm_det_gram_lift_one_le` uses
the step `det_gram_comp` as the proof of `New.TwistedLattice.covolume_add_index_nonneg` does
(`TwistedLattice.lean`). Some lines are verbatim.
-/
import New.Reduction.Lattices.TwistedLattice

/-!
# The local step of the slope form: two bases at one finite place

Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`. Let `ι` consist of a prime `l` and
an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`, and let `ῑ z = ι z̄`. Let the twist `ξ` be allowed at `l`.

Let `B` be a family of vectors of `V` that are integral at `ι`, and `B'` a family of vectors that
are integral at `ῑ`. Let `y = A B = A' B'` for two complex matrices `A`, `A'`. This file proves the
step (iii) of the proof of the slope form (Proposition T.12 of the Stage 3 text).

* `F1.norm_iso_det_le_one`: the determinant of a matrix with entries integral at `ι` is integral
  at `ι`.
* `F1.norm_det_gram_lift_le`: `‖ι Gram_ξ(y)‖ ≤ ‖ῑ (det A')‖ ‖ι (det A)‖`, where
  `Gram_ξ(y) = det ⟨Θ_ξ y_i, Θ_ξ y_k⟩`. The matrices need not be invertible.
* `F1.norm_det_gram_lift_one_le`: if `Θ_ξ` is injective and `y` has as many members as the
  dimension of `V`, then `‖ι Gram_1(y)‖ ≤ ‖ι (Z(1) / Z(ξ))‖ ‖ῑ (det A')‖ ‖ι (det A)‖`.

The first variable of the inner product is conjugate-linear. So the basis in the first variable
must be integral at `ῑ`, and its matrix is measured at `ῑ`.
-/

namespace F1

open New Matrix InnerProductSpace

/-- The determinant of a square matrix whose entries are integral at `ι` is integral at `ι`. -/
lemma norm_iso_det_le_one (ι : PrimePadicIso) {S : Type} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℂ} (hP : ∀ j m : S, ‖ι.iso (P j m)‖ ≤ 1) : ‖ι.iso P.det‖ ≤ 1 := by
  have h_mem (z : PadicAlgCl ι.prime) :
      z ∈ (NormedField.valuation (K := PadicAlgCl ι.prime)).integer ↔ ‖z‖ ≤ 1 := .rfl
  have h_int : ι.iso P.det ∈ (NormedField.valuation (K := PadicAlgCl ι.prime)).integer := by
    rw [RingEquiv.map_det, Matrix.det_apply']
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun b _ ↦ ?_)
    simpa [h_mem] using hP (σ b) b
  exact (h_mem _).1 h_int

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [One T]
  {L : TwistedLattice V T}

/-- **Two bases at one place.** Let the twist `ξ` be allowed at the prime of `ι`. Let the vectors
`B k` be integral at `ι` and the vectors `B' k` be integral at `ῑ`, and let
`y i = ∑ k, A i k • B k = ∑ k, A' i k • B' k`. Then the Gram determinant of the images `Θ_ξ y_i`
has `‖ι Gram_ξ(y)‖ ≤ ‖ῑ (det A')‖ ‖ι (det A)‖`. -/
theorem norm_det_gram_lift_le {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {y B B' : S → V} {A A' : Matrix S S ℂ}
    (hB : ∀ i : S, B i ∈ L.integralVectors ι) (hB' : ∀ i : S, B' i ∈ L.integralVectors ι.conj)
    (hA : ∀ i : S, y i = ∑ k : S, A i k • B k) (hA' : ∀ i : S, y i = ∑ k : S, A' i k • B' k) :
    ‖ι.iso (gram ℂ (L.lift ξ ∘ y)).det‖ ≤ ‖ι.conj.iso A'.det‖ * ‖ι.iso A.det‖ := by
  -- The matrix of the products of the two integral families has integral entries.
  let P : Matrix S S ℂ := of fun j m ↦ ⟪L.lift ξ (B' j), L.lift ξ (B m)⟫_ℂ
  have hP (j m : S) : ‖ι.iso (P j m)‖ ≤ 1 :=
    L.norm_inner_le_one ι hξ _ (TwistedLattice.mem_integralVectors.1 (hB' j) ξ hξ) _
      (TwistedLattice.mem_integralVectors.1 (hB m) ξ hξ)
  -- The Gram matrix of `Θ_ξ y` is `conj A' * P * Aᵀ`.
  have h_gram : gram ℂ (L.lift ξ ∘ y) = A'.map (starRingEnd ℂ) * P * Aᵀ := by
    ext i k
    have h_entry : ⟪L.lift ξ (y i), L.lift ξ (y k)⟫_ℂ =
        ∑ m : S, (∑ j : S, starRingEnd ℂ (A' i j) * P j m) * A k m := by
      conv_lhs => rw [hA' i, hA k]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Finset.sum_mul, Finset.mul_sum, P, Matrix.of_apply]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Matrix.gram_apply, Function.comp_apply, h_entry, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply]
  have h_det : (gram ℂ (L.lift ξ ∘ y)).det = starRingEnd ℂ A'.det * P.det * A.det := by
    rw [h_gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, RingHom.map_det,
      RingHom.mapMatrix_apply]
  calc ‖ι.iso (gram ℂ (L.lift ξ ∘ y)).det‖
      = ‖ι.conj.iso A'.det‖ * ‖ι.iso P.det‖ * ‖ι.iso A.det‖ := by
        rw [h_det, map_mul, map_mul, norm_mul, norm_mul, ι.conj_snd_apply]
    _ ≤ ‖ι.conj.iso A'.det‖ * 1 * ‖ι.iso A.det‖ := by
        gcongr
        exact norm_iso_det_le_one ι hP
    _ = ‖ι.conj.iso A'.det‖ * ‖ι.iso A.det‖ := by rw [mul_one]

/-- **Two bases at one place, for the trivial twist.** Let `V` have finite dimension, let the twist
`ξ` be allowed at the prime of `ι`, and let `Θ_ξ` be injective. Let `y` be a family of as many
vectors as the dimension of `V`, with `y = A B = A' B'` for a family `B` integral at `ι` and a
family `B'` integral at `ῑ`. Then the Gram determinant of the images `Θ_1 y_i` for the trivial
twist has `‖ι Gram_1(y)‖ ≤ ‖ι (Z(1) / Z(ξ))‖ ‖ῑ (det A')‖ ‖ι (det A)‖`. -/
theorem norm_det_gram_lift_one_le [Module.Finite ℂ V] {ι : PrimePadicIso} {ξ : T}
    (hξ : L.IsAllowed ι.prime ξ) (h_inj : Function.Injective (L.lift ξ))
    {S : Type} [Fintype S] [DecidableEq S] (h_card : Module.finrank ℂ V = Fintype.card S)
    {y B B' : S → V} {A A' : Matrix S S ℂ}
    (hB : ∀ i : S, B i ∈ L.integralVectors ι) (hB' : ∀ i : S, B' i ∈ L.integralVectors ι.conj)
    (hA : ∀ i : S, y i = ∑ k : S, A i k • B k) (hA' : ∀ i : S, y i = ∑ k : S, A' i k • B' k) :
    ‖ι.iso (gram ℂ (L.lift 1 ∘ y)).det‖ ≤
      ‖ι.iso (L.volume 1 / L.volume ξ)‖ * (‖ι.conj.iso A'.det‖ * ‖ι.iso A.det‖) := by
  have hZ : L.volume ξ ≠ 0 := TwistedLattice.volume_ne_zero h_inj
  have h_gram (η : T) : (gram ℂ (L.lift η ∘ y)).det = L.volume η * (gram ℂ y).det :=
    det_gram_comp (L.lift η) y h_card
  have h_eq : (gram ℂ (L.lift 1 ∘ y)).det =
      L.volume 1 / L.volume ξ * (gram ℂ (L.lift ξ ∘ y)).det := by
    rw [h_gram 1, h_gram ξ, div_mul_eq_mul_div, eq_div_iff hZ]
    ring
  rw [h_eq, map_mul, norm_mul]
  gcongr
  exact norm_det_gram_lift_le hξ hB hB' hA hA'

end F1
