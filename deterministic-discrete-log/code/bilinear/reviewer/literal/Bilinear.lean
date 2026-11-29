import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped BigOperators

namespace PrimeFieldBilinear

theorem orthogonal {p : ℕ} [Fact p.Prime] (a h : ZMod p) (ha : a ≠ 0) (hh : h ≠ 0) (i : ℕ) :
    (∑ j ∈ range (p - 1), h ^ j * (a⁻¹) ^ (i * j)) =
        if a ^ i = h then ((p - 1 : ℕ) : ZMod p) else 0 := by
  have eqn (j : ℕ) : h ^ j * (a⁻¹) ^ (i * j) = (h / a ^ i) ^ j := by
    simp [div_eq_mul_inv, mul_pow, pow_mul]
  simp only [eqn]
  by_cases hit : a ^ i = h
  · simp [← hit, pow_ne_zero _ ha]
  · have neq : h / a ^ i ≠ 1 := by
      intro bad
      exact hit ((div_eq_one_iff_eq (pow_ne_zero _ ha)).mp bad).symm
    rw [if_neg hit, geom_sum_eq neq, ZMod.pow_card_sub_one_eq_one (div_ne_zero hh (pow_ne_zero _ ha))]
    simp

theorem filtered_sum {p : ℕ} [Fact p.Prime] (a h : ZMod p) (ha : a ≠ 0) (hh : h ≠ 0)
    (I : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ range (p - 1), h ^ j * (a⁻¹) ^ (i * j)) =
      ((p - 1 : ℕ) : ZMod p) * ((I.filter (fun i => a ^ i = h)).card : ZMod p) := by
  classical
  simp only [orthogonal a h ha hh]
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem recover_count {p : ℕ} [Fact p.Prime] (a h : ZMod p) (ha : a ≠ 0) (hh : h ≠ 0)
    (I : Finset ℕ) (size : I.card < p) :
    (((((p - 1 : ℕ) : ZMod p)⁻¹) *
      (∑ i ∈ I, ∑ j ∈ range (p - 1), h ^ j * (a⁻¹) ^ (i * j))).val) =
      (I.filter (fun i => a ^ i = h)).card := by
  have hp : p.Prime := Fact.out
  have nonzero : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
    have hp1 : 1 ≤ p := hp.one_le
    rw [Nat.cast_sub hp1]
    simp
  rw [filtered_sum a h ha hh, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  apply ZMod.val_natCast_of_lt
  exact lt_of_le_of_lt (Finset.card_filter_le ..) size

#print axioms orthogonal
#print axioms filtered_sum
#print axioms recover_count
/-- Exact integer binary expansion before doing any reduction modulo the field prime. -/
theorem bit_sum (b w : ℕ) (bound : w < 2 ^ b) :
    (∑ k : Fin b, if (k : ℕ) ∈ w.bitIndices then 2 ^ (k : ℕ) else 0) = w := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ∈ w.bitIndices then 2 ^ k else 0)]
  rw [← Finset.sum_filter]
  have sets : (range b).filter (fun k => k ∈ w.bitIndices) = w.bitIndices.toFinset := by
    ext k
    simp only [mem_filter, mem_range, List.mem_toFinset]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra! bad
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
      (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices h) bound)
  rw [sets]
  simp

/-- One Boolean count per tuple of selected weight bits, with an arbitrary finite
set of already admissible arithmetic witnesses. -/
theorem bit_counts {X : Type*} [DecidableEq X] (A : Finset X) (r b : ℕ)
    (w : X → Fin r → ℕ) (bound : ∀ x ∈ A, ∀ i, w x i < 2 ^ b) :
    (∑ x ∈ A, ∏ i, w x i) =
      ∑ t : Fin r → Fin b, (∏ i, 2 ^ ((t i : Fin b) : ℕ)) *
        (A.filter (fun x => ∀ i, ((t i : Fin b) : ℕ) ∈ (w x i).bitIndices)).card := by
  classical
  calc
    _ = ∑ x ∈ A, ∏ i, ∑ k : Fin b,
          if (k : ℕ) ∈ (w x i).bitIndices then 2 ^ (k : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.prod_congr rfl
        intro i _
        exact (bit_sum b (w x i) (bound x hx i)).symm
    _ = ∑ x ∈ A, ∑ t : Fin r → Fin b, ∏ i,
          if ((t i : Fin b) : ℕ) ∈ (w x i).bitIndices then 2 ^ ((t i : Fin b) : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact Fintype.prod_sum _
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
        rw [← Finset.sum_filter]
        simp [mul_comm]

#print axioms bit_sum
#print axioms bit_counts
theorem two_adic_outer {X : Type*} [DecidableEq X] (A : Finset X) (r b P : ℕ)
    (w : X → Fin r → ℕ) (bound : ∀ x ∈ A, ∀ i, w x i < 2 ^ b)
    (cap : A.card < 2 ^ P) :
    (∑ x ∈ A, ∏ i, w x i) =
      ∑ t : Fin r → Fin b, (∏ i, 2 ^ ((t i : Fin b) : ℕ)) *
        (((A.filter (fun x => ∀ i, ((t i : Fin b) : ℕ) ∈ (w x i).bitIndices)).card :
            ZMod (2 ^ P)).val) := by
  classical
  rw [bit_counts A r b w bound]
  apply Finset.sum_congr rfl
  intro t _
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.card_filter_le ..) cap)]

theorem block_powers {p : ℕ} [Fact p.Prime] (a : ZMod p) (r : ℕ) (widthPart : Fin r → ℕ) :
    (∏ i, ((a ^ widthPart i).val : ZMod p)) = a ^ (∑ i, widthPart i) := by
  simp only [ZMod.natCast_zmod_val]
  exact Finset.prod_pow_eq_pow_sum Finset.univ widthPart a

#print axioms two_adic_outer
#print axioms block_powers
end PrimeFieldBilinear
