module

public import Mathlib

@[expose] public section

/-!
# The group theorem behind Bach's primitive-root construction

For a finite commutative group `G` of order `n`, given the factorization `n = ∏ ℓ ^ e ℓ`
(distinct primes `ℓ`, exponents `e ℓ ≥ 1`) and, for each `ℓ`, a witness `a ℓ` with
`a ℓ ^ (n / ℓ) ≠ 1`, the product `∏ (a ℓ) ^ (n / ℓ ^ e ℓ)` has order `n`.
Specialised to `G = (ZMod p)ˣ` this gives a primitive root mod `p`.
No analysis is used.
-/

namespace PrimRoot

open Finset

section Group

variable {G : Type*} [CommGroup G]

/-- Order of a finset product of elements whose orders are pairwise coprime. -/
theorem orderOf_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → G)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (orderOf (f i)) (orderOf (f j))) :
    orderOf (∏ i ∈ s, f i) = ∏ i ∈ s, orderOf (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have ih' := ih (fun x hx y hy hxy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, ih']
    rw [ih']
    apply Nat.Coprime.prod_right
    intro j hj
    exact h i (mem_insert_self i s) j (mem_insert_of_mem hj) (fun hij => hi (hij ▸ hj))

/-- The projected component of a witness has order exactly `ℓ ^ e`. -/
theorem orderOf_component {x : G} {n ℓ e : ℕ} (hℓ : ℓ.Prime) (he : 0 < e)
    (hdvd : ℓ ^ e ∣ n) (hn : x ^ n = 1) (hx : x ^ (n / ℓ) ≠ 1) :
    orderOf (x ^ (n / ℓ ^ e)) = ℓ ^ e := by
  have := Fact.mk hℓ
  obtain ⟨m, rfl⟩ := hdvd
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hℓpos : 0 < ℓ := hℓ.pos
  have hpow : 0 < ℓ ^ (k + 1) := pow_pos hℓpos _
  have h1 : ℓ ^ (k + 1) * m / ℓ ^ (k + 1) = m := by
    rw [Nat.mul_div_cancel_left _ hpow]
  have h2 : ℓ ^ (k + 1) * m / ℓ = m * ℓ ^ k := by
    rw [pow_succ, show ℓ ^ k * ℓ * m = ℓ * (m * ℓ ^ k) by ring, Nat.mul_div_cancel_left _ hℓpos]
  rw [h1]
  apply orderOf_eq_prime_pow
  · rw [← pow_mul]
    rw [h2] at hx
    exact hx
  · rw [← pow_mul, mul_comm]
    exact hn

/-- **The group theorem, with the factorization given as data.**
`F` is the set of prime divisors of `n = |G|`, `e ℓ ≥ 1` their exponents, and
`∏ ℓ ^ e ℓ = n`.  If each `a ℓ` satisfies `a ℓ ^ (n / ℓ) ≠ 1`, then the product of the
projected components has order `n`. -/
theorem orderOf_prod_witnesses_of_factorization [Fintype G]
    (F : Finset ℕ) (e : ℕ → ℕ) (hF : ∀ ℓ ∈ F, ℓ.Prime) (he : ∀ ℓ ∈ F, 0 < e ℓ)
    (hprod : ∏ ℓ ∈ F, ℓ ^ e ℓ = Fintype.card G)
    (a : ℕ → G) (ha : ∀ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ) ≠ 1) :
    orderOf (∏ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ ^ e ℓ)) = Fintype.card G := by
  set n := Fintype.card G
  have hdvd : ∀ ℓ ∈ F, ℓ ^ e ℓ ∣ n := fun ℓ hℓ => hprod ▸ dvd_prod_of_mem _ hℓ
  have hcomp : ∀ ℓ ∈ F, orderOf (a ℓ ^ (n / ℓ ^ e ℓ)) = ℓ ^ e ℓ := fun ℓ hℓ =>
    orderOf_component (hF ℓ hℓ) (he ℓ hℓ) (hdvd ℓ hℓ) (pow_card_eq_one) (ha ℓ hℓ)
  rw [orderOf_prod_of_pairwise_coprime, prod_congr rfl hcomp, hprod]
  intro i hi j hj hij
  rw [hcomp i hi, hcomp j hj]
  exact Nat.coprime_pow_primes _ _ (hF i hi) (hF j hj) hij

/-- **The group theorem, intrinsic form**: `F = primeFactors n`, `e = v_ℓ(n)`. -/
theorem orderOf_prod_witnesses [Fintype G] (a : ℕ → G)
    (ha : ∀ ℓ ∈ (Fintype.card G).primeFactors, a ℓ ^ (Fintype.card G / ℓ) ≠ 1) :
    orderOf (∏ ℓ ∈ (Fintype.card G).primeFactors,
      a ℓ ^ (Fintype.card G / ℓ ^ (Fintype.card G).factorization ℓ)) = Fintype.card G := by
  apply orderOf_prod_witnesses_of_factorization _ _ (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)
    (fun ℓ hℓ => Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hℓ)
      Fintype.card_ne_zero (Nat.dvd_of_mem_primeFactors hℓ)) _ a ha
  exact (Nat.prod_primeFactors_pow_factorization (Fintype.card_ne_zero (α := G))).symm

end Group

section ZModP

variable {p : ℕ} [Fact p.Prime]

/-- **The group theorem for `(ZMod p)ˣ`.**  For `p = 2` the index set is empty and the
product is `1`, which has order `1 = p - 1`; no separate case is needed. -/
theorem orderOf_prod_witnesses_zmod (a : ℕ → (ZMod p)ˣ)
    (ha : ∀ ℓ ∈ (p - 1).primeFactors, a ℓ ^ ((p - 1) / ℓ) ≠ 1) :
    orderOf (∏ ℓ ∈ (p - 1).primeFactors, a ℓ ^ ((p - 1) / ℓ ^ (p - 1).factorization ℓ))
      = p - 1 := by
  have h := orderOf_prod_witnesses (G := (ZMod p)ˣ) a (by rw [ZMod.card_units]; exact ha)
  rwa [ZMod.card_units] at h

theorem isPrimitiveRoot_prod_witnesses_zmod (a : ℕ → (ZMod p)ˣ)
    (ha : ∀ ℓ ∈ (p - 1).primeFactors, a ℓ ^ ((p - 1) / ℓ) ≠ 1) :
    IsPrimitiveRoot (∏ ℓ ∈ (p - 1).primeFactors,
      a ℓ ^ ((p - 1) / ℓ ^ (p - 1).factorization ℓ)) (p - 1) :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_prod_witnesses_zmod a ha)

/-- The case `p = 2` explicitly: the construction returns `1`, a primitive root mod 2. -/
example : IsPrimitiveRoot (1 : (ZMod 2)ˣ) (2 - 1) := by
  simp

end ZModP

end PrimRoot
