module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.GeomSum
public import DLP.Field

@[expose] public section

/-!
# DLP Module M2: the general orthogonal filter

Generalization of the prime-field bilinear filter (`Bilinear.orthogonal`) to an
arbitrary finite field `F`: with the sign convention of `bilinear.tex` Lemma
`lem:filter` (the `(a⁻¹) ^ (i * j)` exponent),

* `orthogonal`: `∑_{j < M} h^j (a⁻¹)^{ij} = if a^i = h then M·1 else 0`, where
  `M = card F - 1`;
* `filtered_sum`: `S(I) = M · c(I)`;
* `filter_identity`: in `F = AdjoinRoot f`, `M·1 = -1`, so `S(I) = -c(I)·1`;
* `membership_count`, `membership_iff`: single-query membership
  (bilinear.tex Lemma `lem:member`).
-/

open Finset
open scoped BigOperators Classical

namespace DLP

/-! ### The filter in an arbitrary finite field -/

/-- Bilinear orthogonality in an arbitrary finite field, with the sign
convention of `bilinear.tex` Lemma `lem:filter`: the exponent is
`(a⁻¹) ^ (i * j)`, so the filter counts `i` with `a ^ i = h`. -/
theorem orthogonal {F : Type*} [Field F] [Fintype F] (a h : F) (ha : a ≠ 0) (hh : h ≠ 0)
    (i : ℕ) :
    (∑ j ∈ range (Fintype.card F - 1), h ^ j * (a⁻¹) ^ (i * j)) =
        if a ^ i = h then ((Fintype.card F - 1 : ℕ) : F) else 0 := by
  have eqn (j : ℕ) : h ^ j * (a⁻¹) ^ (i * j) = (h / a ^ i) ^ j := by
    simp [div_eq_mul_inv, mul_pow, pow_mul]
  simp only [eqn]
  by_cases hit : a ^ i = h
  · rw [ite_eq_left hit]
    have hunit : h / a ^ i = 1 := by
      rw [← hit, div_self (pow_ne_zero _ ha)]
    rw [hunit]
    simp
  · have neq : h / a ^ i ≠ 1 := by
      intro bad
      exact hit ((div_eq_one_iff_eq (pow_ne_zero _ ha)).mp bad).symm
    rw [ite_eq_right hit, geom_sum_eq neq,
      FiniteField.pow_card_sub_one_eq_one (h / a ^ i)
        (div_ne_zero hh (pow_ne_zero _ ha))]
    simp

/-- The filtered sum over a set `I` of exponents equals `M · c(I)` where
`c(I) = #{i ∈ I : a ^ i = h}` and `M = card F - 1`. -/
theorem filtered_sum {F : Type*} [Field F] [Fintype F] (a h : F) (ha : a ≠ 0) (hh : h ≠ 0)
    (I : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ range (Fintype.card F - 1), h ^ j * (a⁻¹) ^ (i * j)) =
      ((Fintype.card F - 1 : ℕ) : F) * ((I.filter (fun i => a ^ i = h)).card : F) := by
  classical
  simp only [orthogonal a h ha hh]
  rw [← Finset.sum_filter]
  simp [mul_comm]

/-! ### The filter in `F = AdjoinRoot f` -/

section AdjoinRoot

variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)} [hfi : Fact (Irreducible f)]

/-- The filter identity `S(I) = -c(I) · 1_F` of `bilinear.tex` Lemma `lem:filter`
in `F = AdjoinRoot f` (using `q - 1 = -1` in `F`). -/
theorem filter_identity (a h : AdjoinRoot f) (ha : a ≠ 0) (hh : h ≠ 0) (I : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ range (Fintype.card (AdjoinRoot f) - 1),
        h ^ j * (a⁻¹) ^ (i * j)) =
      -((I.filter (fun i => a ^ i = h)).card : AdjoinRoot f) := by
  rw [filtered_sum a h ha hh, card_sub_one_eq_neg_one]
  simp

/-- `d = orderOf a` divides `M = card F - 1` (Fermat). -/
theorem orderOf_dvd_ordBound (a : AdjoinRoot f) (ha : a ≠ 0) :
    orderOf (Units.mk0 a ha) ∣ Fintype.card (AdjoinRoot f) - 1 := by
  refine orderOf_dvd_of_pow_eq_one (x := Units.mk0 a ha) ?_
  have h2 : ((Units.mk0 a ha) ^ (Fintype.card (AdjoinRoot f) - 1) : (AdjoinRoot f)ˣ)
      = Units.mk0 1 one_ne_zero := by
    ext
    simp [Units.val_pow_eq_pow_val, FiniteField.pow_card_sub_one_eq_one a ha]
  rw [h2]
  exact Units.ext rfl

/-- `p ∤ M / d` (since `p ∤ M` and `d ∣ M`). -/
theorem prime_not_dvd_div (a : AdjoinRoot f) (ha : a ≠ 0) :
    ¬ p ∣ (Fintype.card (AdjoinRoot f) - 1) / orderOf (Units.mk0 a ha) := by
  intro hdvd
  have h1 : p ∣ orderOf (Units.mk0 a ha) *
      ((Fintype.card (AdjoinRoot f) - 1) / orderOf (Units.mk0 a ha)) :=
    dvd_mul_of_dvd_right hdvd _
  rw [Nat.mul_div_cancel' (orderOf_dvd_ordBound a ha)] at h1
  have h2 : p ∣ ordBound p f := by
    rw [ordBound_eq]
    exact h1
  exact prime_not_dvd_ordBound h2

/-- Single-query membership, count part (bilinear.tex Lemma `lem:member`): if
`h ∈ ⟨a⟩`, the number of solutions `i < M` of `a ^ i = h` is `M / d`, where
`M = card F - 1` and `d = orderOf a`. -/
theorem membership_count (a h : AdjoinRoot f) (ha : a ≠ 0) (hmem : h ∈ cyclicSub a) :
    ((Finset.range (Fintype.card (AdjoinRoot f) - 1)).filter
        (fun i => a ^ i = h)).card =
      (Fintype.card (AdjoinRoot f) - 1) / orderOf (Units.mk0 a ha) := by
  obtain ⟨x, hx, hxlt⟩ := exists_pow_eq_of_mem ha h hmem
  rw [solution_coset ha (orderOf_dvd_ordBound a ha) hxlt hx,
    Finset.card_image_of_injective _
      (fun k₁ k₂ hk => by
        have hd0 : 0 < orderOf (Units.mk0 a ha) :=
          (isOfFinOrder_of_finite (Units.mk0 a ha)).orderOf_pos
        have h2 : k₁ * orderOf (Units.mk0 a ha) = k₂ * orderOf (Units.mk0 a ha) := by
          omega
        exact Nat.mul_right_cancel hd0 h2),
    Finset.card_range]

/-- Single-query membership (bilinear.tex Lemma `lem:member`): `h ∈ ⟨a⟩` exactly
when the filtered sum over the full range `[0, M)` is nonzero. -/
theorem membership_iff (a h : AdjoinRoot f) (ha : a ≠ 0) (hh : h ≠ 0) :
    h ∈ cyclicSub a ↔
      (∑ i ∈ range (Fintype.card (AdjoinRoot f) - 1),
          ∑ j ∈ range (Fintype.card (AdjoinRoot f) - 1),
            h ^ j * (a⁻¹) ^ (i * j)) ≠ 0 := by
  rw [filter_identity a h ha hh]
  constructor
  · intro hmem hzero
    have hc := membership_count a h ha hmem
    rw [hc] at hzero
    exact prime_not_dvd_div a ha
      ((natCast_eq_zero_iff _).mp (neg_eq_zero.mp hzero))
  · intro hne
    by_contra hnot
    have hempty : (Finset.range (Fintype.card (AdjoinRoot f) - 1)).filter
        (fun i => a ^ i = h) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty]
      refine ⟨fun hi => ?_, fun hi => hi.elim⟩
      obtain ⟨_, hipow⟩ := hi
      exact hnot ((mem_cyclicSub_iff h).mpr ⟨i, hipow⟩)
    rw [hempty] at hne
    simp at hne

end AdjoinRoot

end DLP
