module

public import Mathlib

@[expose] public section

/-!
# Proposition 4.1 of IACR ePrint 2026/3020 (Soundness of fixed-shift certification)

Paper (Section 4.1): `G = ⟨P⟩` is cyclic of order `M_lab ≥ 2`; `A_1, …, A_N` are group elements
with true logarithms `λ_j` (`[λ_j]P = A_j`), coordinate `N0+1` holds `P`; for a candidate table
`y ∈ (ZMod M_lab)^N` and a block-respecting tuple `X` with multiplicity vector `cnt(X)`,
`Λ_y(X) = Σ_j cnt(X)_j y_j`.  Conditions (4.1): `y_{N0+1} ≡ 1` and `y_j ≡ Λ_y(U^{(j)})` where
`U^{(j)}` is a fixed representation of `A_j`.  Proposition 4.1: if moreover every pair `(X, Y)`
with `val(Y) = val(X) + P` satisfies (4.2) `Λ_y(Y) − Λ_y(X) ≡ 1`, then `y_j ≡ λ_j` for all `j`.

The paper's proof uses Theorem 3.1 only for the fact that every `g ∈ G` has at least one
representation.  Here that fact is the explicit hypothesis `hcover`.  (In the paper, Theorem 3.1
in turn rests on the contraction oracle Theorem 2.2 to find the covering seed; nothing about the
oracle is used here.)  We first prove an abstract form, for any type `T` of "tuples" with a value
map `val : T → G` and any "label" map `ℓ : T → ZMod M`, then the paper's linear form.
-/

open Finset

namespace Eprint3020.FixedShift

variable {G : Type*} [AddCommGroup G] {M : ℕ} {T : Type*}

/-- **Abstract fixed-shift soundness.**  If every element of `G = ⟨P⟩` has a representation,
labels increase by exactly `1` along every `+P` step, and some representation of `P` has
label `1`, then every label is the discrete logarithm of the represented element. -/
theorem label_eq_of_nsmul
    (P : G) (val : T → G) (ℓ : T → ZMod M)
    (hcover : ∀ g : G, ∃ X : T, val X = g)
    (hshift : ∀ X Y : T, val Y = val X + P → ℓ Y - ℓ X = 1)
    (UP : T) (hUP : val UP = P) (hUP1 : ℓ UP = 1) :
    ∀ (t : ℕ) (X : T), val X = t • P → ℓ X = t := by
  intro t
  induction t with
  | zero =>
    intro X hX
    have h := hshift X UP (by rw [hUP, hX, zero_smul, zero_add])
    rw [hUP1] at h
    have : ℓ X = 0 := by linear_combination -h
    simpa using this
  | succ t ih =>
    intro X hX
    obtain ⟨X', hX'⟩ := hcover (t • P)
    have h := hshift X' X (by rw [hX, hX', succ_nsmul])
    rw [ih X' hX'] at h
    push_cast
    linear_combination h

/-- The abstract form, as a statement about discrete logarithms: every label `ℓ X` (lifted to
`0 ≤ (ℓ X).val < M`) is a discrete logarithm of `val X`. -/
theorem abstract_soundness [NeZero M]
    (P : G) (hord : addOrderOf P = M) (hgen : ∀ g : G, ∃ t : ℕ, t • P = g)
    (val : T → G) (ℓ : T → ZMod M)
    (hcover : ∀ g : G, ∃ X : T, val X = g)
    (hshift : ∀ X Y : T, val Y = val X + P → ℓ Y - ℓ X = 1)
    (UP : T) (hUP : val UP = P) (hUP1 : ℓ UP = 1) :
    ∀ X : T, (ℓ X).val • P = val X := by
  intro X
  obtain ⟨t, ht⟩ := hgen (val X)
  rw [label_eq_of_nsmul P val ℓ hcover hshift UP hUP hUP1 t X ht.symm, ZMod.val_natCast,
    ← hord, mod_addOrderOf_nsmul, ht]

/-- Discrete logarithms modulo the order are unique. -/
lemma zmod_eq_of_val_nsmul_eq [NeZero M] (P : G) (hord : addOrderOf P = M) (a b : ZMod M)
    (h : a.val • P = b.val • P) : a = b := by
  have := (nsmul_eq_nsmul_iff_modEq (x := P)).mp h
  rw [hord] at this
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr this

/-- **Proposition 4.1 (paper form).**
* `A : Fin N → G` are the indexed elements, `jP` the coordinate holding `P`;
* `cnt X : Fin N → ℕ` is the multiplicity vector of a block-respecting tuple `X`;
* `U j` is the fixed canonical representation of `A j` used in (4.1);
* `hcover` is the representation property supplied by Theorem 3.1.
Then `y j` is the (unique) discrete logarithm of `A j` modulo `M`. -/
theorem prop_4_1 [NeZero M] {N : ℕ}
    (P : G) (hord : addOrderOf P = M) (hgen : ∀ g : G, ∃ t : ℕ, t • P = g)
    (A : Fin N → G) (jP : Fin N) (hAP : A jP = P)
    (val : T → G) (cnt : T → Fin N → ℕ) (U : Fin N → T) (hU : ∀ j, val (U j) = A j)
    (hcover : ∀ g : G, ∃ X : T, val X = g)
    (y : Fin N → ZMod M)
    -- (4.1)
    (h41P : y jP = 1) (h41 : ∀ j, y j = ∑ i, (cnt (U j) i : ZMod M) * y i)
    -- (4.2)
    (h42 : ∀ X Y : T, val Y = val X + P →
      (∑ i, (cnt Y i : ZMod M) * y i) - (∑ i, (cnt X i : ZMod M) * y i) = 1) :
    ∀ j, (y j).val • P = A j ∧ ∀ lam : ZMod M, lam.val • P = A j → y j = lam := by
  set ℓ : T → ZMod M := fun X => ∑ i, (cnt X i : ZMod M) * y i
  have hUP1 : ℓ (U jP) = 1 := (h41 jP).symm.trans h41P
  have key := abstract_soundness P hord hgen val ℓ hcover h42 (U jP) (by rw [hU, hAP]) hUP1
  intro j
  have hj : (y j).val • P = A j := by
    have := key (U j)
    rwa [hU, show ℓ (U j) = y j from (h41 j).symm] at this
  exact ⟨hj, fun lam hlam => zmod_eq_of_val_nsmul_eq P hord _ _ (hj.trans hlam.symm)⟩

/-- Non-vacuity: the hypotheses of `abstract_soundness` hold in a toy model
(`G = ZMod 12`, `P = 1`, tuples = group elements, label = identity). -/
example : ∀ X : ZMod 12, (X.val) • (1 : ZMod 12) = X :=
  abstract_soundness (T := ZMod 12) (M := 12) 1 (ZMod.addOrderOf_one 12)
    (fun g => ⟨g.val, by simp⟩) id id (fun g => ⟨g, rfl⟩)
    (fun X Y h => by simp only [id] at h ⊢; rw [h]; ring) 1 rfl rfl

end Eprint3020.FixedShift

