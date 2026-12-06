/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This file depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`, module `New.Reduction.Lattices.TwistedLattice`.
-/
import New.Reduction.Lattices.TwistedLattice

/-!
# The family-twisted evaluation inequality: the evaluation form and the case of one twist

`New.TwistedLattice.covolume_add_index_nonneg` is an inequality for a twisted lattice: one
complex space `V`, the metric of the trivial twist at infinity, and at each finite place the
lattice of the vectors that every allowed twist maps to integral vectors.

This file derives the two special cases that the Stage 3 text calls Corollary T.10 and
Corollary T.11.

* `F1.neg_le_covolume_add_index`: the evaluation form. No completion of the family is needed
  (`n' = 0`). If the family `Z(1) / Z(θ_ι)` has height at most `b`, then `-b ≤ c + 2 δ` for every
  basis `y` of covolume at most `c` and index at most `δ`.
* `F1.neg_le_covolume_add_index_of_allowed`: one twist `ξ` that is allowed at every prime. If
  every conjugate of `Z(ξ) / Z(1)` has absolute value at most `exp b`, then `-b ≤ c + 2 δ`.
* `F1.covolume_add_index_nonneg_of_one_allowed`: the trivial twist. Let all maps `Θ_ξ` be
  injective and let the trivial twist be allowed at every prime. Then a basis `y` of `V` of
  covolume at most `c` and index at most `δ` has `0 ≤ c + 2 δ`.

All three statements need that every map `Θ_ξ` is injective (for all twists `ξ`), because the
theorem of `grh-lean` needs it.
-/

namespace F1

open New Module Real

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

/-- The constant family `1` has height at most `0`. -/
lemma heightLe_zero_one : HeightLe 0 (fun _ : PrimePadicIso ↦ (1 : ℂ)) :=
  HeightLe.of_le (e := 0) (by simp) (by simp)

/-- **The evaluation form.** Let all maps `Θ_ξ` of a twisted lattice be injective, and let `y` be
a basis of `V` with covolume at most `c` and index at most `δ`. Let `θ ι` be a twist that is
allowed at the prime of `ι`, for every `ι`. If the family `Z(1) / Z(θ ι)` has height at most `b`,
then `-b ≤ c + 2 δ`. -/
theorem neg_le_covolume_add_index {n : ℕ} {y : Fin n → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ y) (h_card : finrank ℂ V = n)
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    (hZ : HeightLe b fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    -b ≤ c + 2 * δ := by
  -- Complete `y` by the empty family.
  have h_indep' : LinearIndependent ℂ (Sum.elim y (Fin.elim0 : Fin 0 → V)) :=
    (linearIndependent_equiv (Equiv.sumEmpty (Fin n) (Fin 0)).symm).1 h_indep
  have h := TwistedLattice.covolume_add_index_nonneg (L := L) (z := (Fin.elim0 : Fin 0 → V))
    h_inj h_indep' (by simpa using h_card) hθ hc hδ (γ := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (b_short := 0) (b_denom := 0)
    (by simpa using heightLe_zero_one) hZ
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  linarith

/-- **One twist.** Let all maps `Θ_ξ` be injective, and let `y` be a basis of `V` with covolume at
most `c` and index at most `δ`. Let the twist `ξ` be allowed at every prime. If every conjugate of
`Z(ξ) / Z(1)` has absolute value at most `exp b`, then `-b ≤ c + 2 δ`. -/
theorem neg_le_covolume_add_index_of_allowed {n : ℕ} {y : Fin n → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ y) (h_card : finrank ℂ V = n)
    {ξ : T} (hξ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime ξ)
    {c δ b : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ (L.volume ξ / L.volume 1)‖ ≤ exp b) :
    -b ≤ c + 2 * δ := by
  have h_ne : L.volume ξ / L.volume 1 ≠ 0 :=
    div_ne_zero (TwistedLattice.volume_ne_zero (h_inj ξ)) (TwistedLattice.volume_ne_zero (h_inj 1))
  have hZ : HeightLe b fun _ : PrimePadicIso ↦ L.volume 1 / L.volume ξ := by
    simpa only [inv_div] using HeightLe.inv_const h_ne h_conj
  exact neg_le_covolume_add_index h_inj h_indep h_card (θ := fun _ ↦ ξ) hξ hc hδ hZ

/-- **The trivial twist.** Let all maps `Θ_ξ` be injective. If the trivial twist is allowed at
every prime, then a basis `y` of `V` of covolume at most `c` and index at most `δ` has
`0 ≤ c + 2 δ`. -/
theorem covolume_add_index_nonneg_of_one_allowed {n : ℕ} {y : Fin n → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ y) (h_card : finrank ℂ V = n)
    (h_one : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime 1)
    {c δ : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ) :
    0 ≤ c + 2 * δ := by
  have h := neg_le_covolume_add_index_of_allowed h_inj h_indep h_card (ξ := 1) h_one hc hδ (b := 0)
    (fun σ ↦ by simp [div_self (TwistedLattice.volume_ne_zero (h_inj 1))])
  linarith

end F1
