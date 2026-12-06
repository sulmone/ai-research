-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone.
Released under Apache-2.0 license.
-/
module

public import Mathlib
import Section7.GroupTheory

@[expose] public section

/-!
# Palomar Solution Surface (`ecdlp-every-curve` Section 7, v1.3)

Unconditional proofs of all 17 challenge theorems in `Challenge`, discharged via
`Section7.GroupTheory` using strictly the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Section7.Challenge

open AddSubgroup

/-! ## Blocked factor-base model (Theorem 7.5) -/

/-- `H` picks one element per block. -/
def IsHalf {G : Type*} {m : ℕ} (F : Fin m → Finset G) (H : Fin m → G) : Prop :=
  ∀ i, H i ∈ F i

/-- A tuple: a pair of half-tuples. -/
def IsTuple {G : Type*} {m : ℕ} (F : Fin m → Finset G)
    (X : (Fin m → G) × (Fin m → G)) : Prop :=
  IsHalf F X.1 ∧ IsHalf F X.2

/-- `val X = ∑_i (X_{i,1} + X_{i,2})`. -/
def tval {G : Type*} [AddCommGroup G] {m : ℕ} (X : (Fin m → G) × (Fin m → G)) : G :=
  ∑ i, (X.1 i + X.2 i)

/-- `Λ_y` of a tuple. -/
def tΛ {G : Type*} {m n : ℕ} (y : Fin m → G → ZMod n)
    (X : (Fin m → G) × (Fin m → G)) : ZMod n :=
  ∑ i, (y i (X.1 i) + y i (X.2 i))

/-- `D = F_1 + ⋯ + F_m`. -/
def sumset {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (F : Fin m → Finset G) : Finset G :=
  (Fintype.piFinset F).image fun H => ∑ i, H i

/-- The paper's (4.2) with modulus `r` and right-hand side 1, for all tuple pairs. -/
def Sys42 {G : Type*} [AddCommGroup G] {m r : ℕ} (F : Fin m → Finset G) (P : G)
    (y : Fin m → G → ZMod r) : Prop :=
  ∀ X Y, IsTuple F X → IsTuple F Y → tval Y = tval X + P → tΛ y Y = tΛ y X + 1

/-- The paper's (4.1) with modulus `r`: `y_P = 1`, `y_P = Λ_y(U(P))`, `y_Q = Λ_y(U(Q))`,
`y_{(i,a)} = Λ_y(U(i,a))` for every factor-base coordinate. -/
def Sys41 {G : Type*} [AddCommGroup G] {m r : ℕ} (F : Fin m → Finset G)
    (y : Fin m → G → ZMod r) (yP yQ : ZMod r)
    (UP UQ : (Fin m → G) × (Fin m → G))
    (U : Fin m → G → (Fin m → G) × (Fin m → G)) : Prop :=
  yP = 1 ∧ yP = tΛ y UP ∧ yQ = tΛ y UQ ∧ ∀ i, ∀ a ∈ F i, y i a = tΛ y (U i a)

/-! ## Direct-summand and integer-lift equivalences -/

/-- "Direct summand" has two equivalent meanings: a homomorphism `φ : G → ZMod r` with
`φ P = 1` (`r = addOrderOf P`), or a complement of `⟨P⟩` in the subgroup lattice. -/
theorem summand_iff {G : Type*} [AddCommGroup G] (P : G) (hP : 0 < addOrderOf P) :
    (∃ φ : G →+ ZMod (addOrderOf P), φ P = 1) ↔
      ∃ K : AddSubgroup G, IsCompl (zmultiples P) K :=
  Section7.summand_iff P hP

/-- In an abelian group, `IsCompl H K` in the subgroup lattice is the same as
`IsComplement' H K` (every `g` is uniquely `h + k`): internal direct sum `G = H ⊕ K`. -/
theorem isCompl_iff_isComplement' {G : Type*} [AddCommGroup G] (H K : AddSubgroup G) :
    IsCompl H K ↔ H.IsComplement' K :=
  Section7.isCompl_iff_isComplement' H K

/-- Compatibility with integer lifts `y_j ∈ {0, …, n-1}` and `Λ_y(X) ∈ ℕ`. -/
theorem labels_lift {G : Type*} [AddCommGroup G] {n N : ℕ} [NeZero n]
    (ψ : G →+ ZMod n) (A : Fin N → G) (cnt : Fin N → ℕ) :
    ((∑ j, cnt j * (ψ (A j)).val : ℕ) : ZMod n) = ψ (∑ j, cnt j • A j) :=
  Section7.labels_lift ψ A cnt

/-! ## Proposition 7.2 (a fixed anchored solution always exists) -/

/-- **Proposition 7.2** (homomorphism part): for finite abelian `G` and `P ∈ G`, there is
`ψ : G →+ ZMod |G|` with `ψ P = |G| / ord P`. -/
theorem prop_7_2 {G : Type*} [AddCommGroup G] [Fintype G] (P : G) :
    ∃ ψ : G →+ ZMod (Fintype.card G),
      ψ P = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G)) :=
  Section7.prop_7_2 P

/-- **Proposition 7.2** (system part): `y*_j = ψ(A_j)` satisfies `Λ_{y*}(cnt) = ψ(val cnt)`
and every shift congruence `(4.2')` and anchor condition `(4.1')`. -/
theorem prop_7_2_system {G : Type*} [AddCommGroup G] [Fintype G] (P : G) :
    ∃ ψ : G →+ ZMod (Fintype.card G),
      ψ P = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G)) ∧
      ∀ (N : ℕ) (A : Fin N → G),
        let Λ : (Fin N → ℕ) → ZMod (Fintype.card G) := fun cnt => ∑ j, (cnt j : ZMod _) * ψ (A j)
        (∀ cnt, Λ cnt = ψ (∑ j, cnt j • A j)) ∧
        (∀ cntX cntY : Fin N → ℕ, ∑ j, cntY j • A j = ∑ j, cntX j • A j + P →
            Λ cntY = Λ cntX + ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G))) ∧
        (∀ (j : Fin N) (cntU : Fin N → ℕ), ∑ i, cntU i • A i = A j → ψ (A j) = Λ cntU) ∧
        (∀ cntU : Fin N → ℕ, ∑ i, cntU i • A i = P →
            Λ cntU = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G))) :=
  Section7.prop_7_2_system P

/-! ## Proposition 7.3 (every anchored solution gives the logarithm) -/

/-- **Proposition 7.3** (main part): `Λ X = t c` whenever `val X = t • P`. -/
theorem prop_7_3 {G : Type*} [AddCommGroup G] {T : Type*} {M : ℕ}
    (val : T → G) (Λ : T → ZMod M) (P : G) (c : ZMod M)
    (hcov : Function.Surjective val)
    (hshift : ∀ X Y, val Y = val X + P → Λ Y = Λ X + c)
    (U : T) (hUv : val U = P) (hUl : Λ U = c) :
    ∀ (t : ℕ) (X : T), val X = t • P → Λ X = (t : ZMod M) * c :=
  Section7.prop_7_3 val Λ P c hcov hshift U hUv hUl

/-- **Proposition 7.3** (decoding): with `c * r = M`, `(Λ X).val = c * (t % r)`,
so `c ∣ (Λ X).val` and `(Λ X).val / c = t % r`. -/
theorem prop_7_3_decode {G : Type*} [AddCommGroup G] {T : Type*} {M : ℕ}
    (val : T → G) (Λ : T → ZMod M) (P : G)
    (hcov : Function.Surjective val) (cN r : ℕ) (hcr : cN * r = M)
    (hM : 0 < M)
    (hshift : ∀ X Y, val Y = val X + P → Λ Y = Λ X + (cN : ZMod M))
    (U : T) (hUv : val U = P) (hUl : Λ U = (cN : ZMod M))
    (t : ℕ) (X : T) (hX : val X = t • P) :
    (Λ X).val = cN * (t % r) ∧ cN ∣ (Λ X).val ∧ (Λ X).val / cN = t % r :=
  Section7.prop_7_3_decode val Λ P hcov cN r hcr hM hshift U hUv hUl t X hX

/-! ## Theorem 7.5 (feasibility of unmodified Stage II iff direct summand) -/

/-- **Theorem 7.5** ("only if", abstract density `≥ 7/8` core). -/
theorem thm_7_5_core {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r : ℕ} (P : G) (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card)
    (h f : G → ZMod r) (hadd : ∀ a ∈ D, ∀ b ∈ D, f (a + b) = h a + h b)
    (hshift : ∀ g, f (g + P) = f g + 1) :
    ∃ φ : G →+ ZMod r, φ P = 1 ∧ ∀ a t, a ∈ D → a + t ∈ D → φ t = h (a + t) - h a :=
  Section7.thm_7_5_core P D hD h f hadd hshift

/-- **Theorem 7.5** ("only if", abstract form with the direct-summand conclusion). -/
theorem thm_7_5_only_if_abstract {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (P : G) (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card)
    (h f : G → ZMod (addOrderOf P)) (hadd : ∀ a ∈ D, ∀ b ∈ D, f (a + b) = h a + h b)
    (hshift : ∀ g, f (g + P) = f g + 1) :
    ∃ K : AddSubgroup G, IsCompl (zmultiples P) K :=
  Section7.thm_7_5_only_if_abstract P D hD h f hadd hshift

/-- **Theorem 7.5** (both directions on the blocked Stage II system): on factor bases with
`|F_1 + ⋯ + F_m| ≥ (7/8)|G|`, the unmodified Stage II system `(4.1)` + `(4.2)` with modulus
`r = ord P` and right-hand side `1` is feasible iff `⟨P⟩` is a direct summand of `G`. -/
theorem thm_7_5 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (P Q : G) (F : Fin m → Finset G)
    (hD : 7 * Fintype.card G ≤ 8 * (sumset F).card)
    (UP UQ : (Fin m → G) × (Fin m → G)) (U : Fin m → G → (Fin m → G) × (Fin m → G))
    (hUP : tval UP = P) (hUQ : tval UQ = Q) (hU : ∀ i, ∀ a ∈ F i, tval (U i a) = a) :
    (∃ (y : Fin m → G → ZMod (addOrderOf P)) (yP yQ : ZMod (addOrderOf P)),
        Sys41 F y yP yQ UP UQ U ∧ Sys42 F P y) ↔
      ∃ K : AddSubgroup G, IsCompl (zmultiples P) K :=
  Section7.thm_7_5 P Q F hD UP UQ U hUP hUQ hU

/-! ## Corollary 7.6 (coprime cofactor implies direct summand) and concrete instances -/

/-- **Corollary 7.6** (general implication): if `gcd(c, r) = 1` with `c = |G| / r`, then
`⟨P⟩` is a direct summand of `G`. -/
theorem cor_7_6 {G : Type*} [AddCommGroup G] [Fintype G] (P : G)
    (hcop : Nat.Coprime (Fintype.card G / addOrderOf P) (addOrderOf P)) :
    ∃ K : AddSubgroup G, IsCompl (zmultiples P) K :=
  Section7.cor_7_6 P hcop

/-- **Corollary 7.6 instance (`C₂ × C₂`)**: `c = r = 2` are not coprime... -/
theorem klein_not_coprime :
    ¬ Nat.Coprime (Fintype.card (ZMod 2 × ZMod 2) / addOrderOf ((1, 0) : ZMod 2 × ZMod 2))
      (addOrderOf ((1, 0) : ZMod 2 × ZMod 2)) :=
  Section7.klein_not_coprime

/-- ...yet `⟨(1, 0)⟩` is a direct summand of `ZMod 2 × ZMod 2`. -/
theorem klein_summand :
    ∃ K : AddSubgroup (ZMod 2 × ZMod 2),
      IsCompl (zmultiples ((1, 0) : ZMod 2 × ZMod 2)) K :=
  Section7.klein_summand

/-- **Corollary 7.6 instance (`Z/4`)**: `⟨2⟩` is not a direct summand of `ZMod 4`. -/
theorem z4_not_summand :
    ¬ ∃ K : AddSubgroup (ZMod 4), IsCompl (zmultiples (2 : ZMod 4)) K :=
  Section7.z4_not_summand

/-- **Corollary 7.6 instance (`Z/4 × Z/2`, `P = (2, 0)`)**: `⟨(2, 0)⟩` is not a direct summand... -/
theorem z4z2_not_summand :
    ¬ ∃ K : AddSubgroup (ZMod 4 × ZMod 2),
        IsCompl (zmultiples ((2, 0) : ZMod 4 × ZMod 2)) K :=
  Section7.z4z2_not_summand

/-- ...yet modulus 4 with right-hand side 2 admits a homomorphism `ψ (2, 0) = 2`. -/
theorem z4z2_modulus4 : ∃ ψ : ZMod 4 × ZMod 2 →+ ZMod 4, ψ (2, 0) = 2 :=
  Section7.z4z2_modulus4

/-- **Corollary 7.6 instance (`Z/4 × Z/2`, `P = (0, 1)`)**: a direct summand despite `c = 4`
and `r = 2` sharing the prime `2`. -/
theorem z4z2_summand' :
    ∃ K : AddSubgroup (ZMod 4 × ZMod 2),
      IsCompl (zmultiples ((0, 1) : ZMod 4 × ZMod 2)) K :=
  Section7.z4z2_summand'

end Section7.Challenge
