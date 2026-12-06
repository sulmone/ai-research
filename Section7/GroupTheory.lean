-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone.
Released under Apache-2.0 license.
-/
module

public import Mathlib

@[expose] public section

/-!
# Engine-free group theory of Section 7 of the note "Discrete logarithms on every elliptic curve over F_p"

Propositions 7.2, 7.3, Theorem 7.5 (both directions: abstract core and the
blocked factor-base system), Corollary 7.6 and its two examples.
All groups are finite abelian, written additively.  Labels live in `ZMod n`
(the note's integer lifts reduced mod n; see `labels_lift`).
-/

namespace Section7

open AddSubgroup

/-! ## 0. Direct summand: the two equivalent meanings -/

section Summand

variable {G : Type*} [AddCommGroup G]

/-- `ιP P : ZMod r →+ G`, `k ↦ k • P`, for `r = addOrderOf P`. -/
noncomputable def ιP (P : G) : ZMod (addOrderOf P) →+ G :=
  ZMod.lift (addOrderOf P) ⟨zmultiplesHom G P, by simp [addOrderOf_nsmul_eq_zero]⟩

lemma ιP_intCast (P : G) (n : ℤ) : ιP P (n : ZMod (addOrderOf P)) = n • P := by
  rw [ιP, ZMod.lift_coe]
  simp

lemma ιP_natCast (P : G) (n : ℕ) : ιP P (n : ZMod (addOrderOf P)) = n • P := by
  have h := ιP_intCast P n
  rw [Int.cast_natCast, natCast_zsmul] at h
  exact h

lemma ιP_one (P : G) : ιP P 1 = P := by
  have h := ιP_natCast P 1
  rw [Nat.cast_one, one_nsmul] at h
  exact h

lemma ιP_injective (P : G) (hP : 0 < addOrderOf P) : Function.Injective (ιP P) := by
  have : NeZero (addOrderOf P) := ⟨hP.ne'⟩
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [← ZMod.natCast_zmod_val k, ιP_natCast] at hk
  have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hk
  have hlt := ZMod.val_lt k
  have h0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero]

/-- A retraction-type homomorphism `φ : G → ZMod r`, `φ P = 1`, splits off `⟨P⟩`:
its kernel is a complement. -/
theorem isCompl_ker_of_hom (P : G) (hP : 0 < addOrderOf P)
    (φ : G →+ ZMod (addOrderOf P)) (hφ : φ P = 1) :
    IsCompl (zmultiples P) φ.ker := by
  have : NeZero (addOrderOf P) := ⟨hP.ne'⟩
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro g hg
    obtain ⟨hg1, hg2⟩ := mem_inf.mp hg
    obtain ⟨n, rfl⟩ := mem_zmultiples_iff.mp hg1
    rw [AddMonoidHom.mem_ker, map_zsmul, hφ, zsmul_eq_mul, mul_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hg2
    rw [mem_bot]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hg2
  · rw [codisjoint_iff, eq_top_iff]
    intro g _
    have e : g = (φ g).val • P + (g - (φ g).val • P) := by abel
    rw [e]
    refine add_mem_sup (nsmul_mem (mem_zmultiples P) _) ?_
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hφ, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, sub_self]

/-- A complement `K` of `⟨P⟩` gives the projection `φ : G → ZMod r` with `φ P = 1`,
vanishing on `K`. -/
theorem hom_of_isCompl (P : G) (hP : 0 < addOrderOf P) (K : AddSubgroup G)
    (hK : IsCompl (zmultiples P) K) :
    ∃ φ : G →+ ZMod (addOrderOf P), φ P = 1 ∧ ∀ k ∈ K, φ k = 0 := by
  let q : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let β : ZMod (addOrderOf P) →+ G ⧸ K := q.comp (ιP P)
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hK' : ιP P k ∈ K := (QuotientAddGroup.eq_zero_iff _).mp hk
    have hZ : ιP P k ∈ zmultiples P := by
      rw [← ZMod.intCast_zmod_cast k, ιP_intCast]
      exact zsmul_mem (mem_zmultiples P) _
    have h0 : ιP P k = 0 := by
      have := hK.inf_eq_bot
      rw [← mem_bot, ← this]
      exact mem_inf.mpr ⟨hZ, hK'⟩
    exact ιP_injective P hP (h0.trans (map_zero _).symm)
  have hsurj : Function.Surjective β := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K x
    have hg : g ∈ zmultiples P ⊔ K := by rw [hK.sup_eq_top]; exact mem_top g
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hg
    obtain ⟨n, rfl⟩ := mem_zmultiples_iff.mp ha
    refine ⟨(n : ZMod (addOrderOf P)), ?_⟩
    show q (ιP P (n : ZMod (addOrderOf P))) = q (n • P + b)
    have hqb : q b = 0 := (QuotientAddGroup.eq_zero_iff b).mpr hb
    rw [ιP_intCast, map_add, hqb, add_zero]
  let e := AddEquiv.ofBijective β ⟨hinj, hsurj⟩
  refine ⟨e.symm.toAddMonoidHom.comp q, ?_, ?_⟩
  · show e.symm (q P) = 1
    rw [AddEquiv.symm_apply_eq]
    show q P = q (ιP P 1)
    rw [ιP_one]
  · intro k hk
    show e.symm (q k) = 0
    have hqk : q k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
    rw [hqk, map_zero]

/-- "Direct summand" has two equivalent meanings: a homomorphism `φ : G → ZMod r` with
`φ P = 1` (`r = addOrderOf P`), or a complement of `⟨P⟩` in the subgroup lattice. -/
theorem summand_iff (P : G) (hP : 0 < addOrderOf P) :
    (∃ φ : G →+ ZMod (addOrderOf P), φ P = 1) ↔ ∃ K : AddSubgroup G, IsCompl (zmultiples P) K := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.ker, isCompl_ker_of_hom P hP φ hφ⟩
  · rintro ⟨K, hK⟩
    obtain ⟨φ, hφ, -⟩ := hom_of_isCompl P hP K hK
    exact ⟨φ, hφ⟩

/-- `summand_iff` with the order given as a number `r`. -/
theorem summand_iff' (P : G) (r : ℕ) (hr : addOrderOf P = r) (hP : 0 < r) :
    (∃ φ : G →+ ZMod r, φ P = 1) ↔ ∃ K : AddSubgroup G, IsCompl (zmultiples P) K := by
  subst hr
  exact summand_iff P hP

/-- In an abelian group, `IsCompl H K` in the subgroup lattice is the same as
`IsComplement' H K` (every `g` is uniquely `h + k`): internal direct sum `G = H ⊕ K`. -/
theorem isCompl_iff_isComplement' (H K : AddSubgroup G) : IsCompl H K ↔ H.IsComplement' K := by
  show IsCompl H K ↔ Function.Bijective (fun x : ↥(H : Set G) × ↥(K : Set G) => (x.1 : G) + x.2)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
      have hab' : a + b = a' + b' := hab
      have e : a - a' = b' - b := by
        rw [sub_eq_sub_iff_add_eq_add, hab', add_comm a' b']
      have hx : a - a' ∈ H ⊓ K := mem_inf.mpr ⟨sub_mem ha ha', e ▸ sub_mem hb' hb⟩
      rw [h.inf_eq_bot, mem_bot] at hx
      have h1 : a = a' := sub_eq_zero.mp hx
      have h2 : b' = b := sub_eq_zero.mp (e ▸ hx)
      subst h1 h2
      rfl
    · intro g
      have hg : g ∈ H ⊔ K := by rw [h.sup_eq_top]; exact mem_top g
      obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp hg
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  · intro hb
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      obtain ⟨hxH, hxK⟩ := mem_inf.mp hx
      have := @hb.1 (⟨x, hxH⟩, ⟨0, K.zero_mem⟩) (⟨0, H.zero_mem⟩, ⟨x, hxK⟩)
        (by simp)
      have hx0 : x = 0 := congrArg (fun p => (p.1 : G)) this
      rw [mem_bot]
      exact hx0
    · rw [codisjoint_iff, eq_top_iff]
      intro g _
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb'⟩⟩, hab⟩ := hb.2 g
      rw [← hab]
      exact add_mem_sup ha hb'

end Summand

/-! ## 1. Labels from a homomorphism (used by Prop 7.2 and Thm 7.5 "if") -/

section Labels

variable {G : Type*} [AddCommGroup G]

/-- Labels `y_j = ψ(A_j)` satisfy `Λ_y(X) = ψ(val X)` for every count vector. -/
theorem labels_of_hom {n N : ℕ} (ψ : G →+ ZMod n) (A : Fin N → G) (cnt : Fin N → ℕ) :
    ∑ j, (cnt j : ZMod n) * ψ (A j) = ψ (∑ j, cnt j • A j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul]

/-- The same with the note's integer lifts `y_j ∈ {0, …, n-1}` and `Λ_y(X) ∈ ℕ`. -/
theorem labels_lift {n N : ℕ} [NeZero n] (ψ : G →+ ZMod n) (A : Fin N → G) (cnt : Fin N → ℕ) :
    ((∑ j, cnt j * (ψ (A j)).val : ℕ) : ZMod n) = ψ (∑ j, cnt j • A j) := by
  rw [← labels_of_hom]
  push_cast
  simp

end Labels

/-! ## 2. Proposition 7.2 -/

section Prop72

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Proposition 7.2** (homomorphism part). For finite abelian `G` and `P ∈ G` there is
`ψ : G → ZMod M`, `M = |G|`, with `ψ P = c = M / ord P`.  Proof as in the note: extend the
character `P ↦ 1/r` of `⟨P⟩` to `G` (the circle is divisible, hence injective), and read off
values in `(1/M)ℤ/ℤ ≅ ZMod M`. -/
theorem prop_7_2 (P : G) : ∃ ψ : G →+ ZMod (Fintype.card G),
    ψ P = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G)) := by
  classical
  have hMpos : 0 < Fintype.card G := Fintype.card_pos
  have hrpos : 0 < addOrderOf P := addOrderOf_pos P
  have : NeZero (Fintype.card G) := ⟨hMpos.ne'⟩
  have : NeZero (addOrderOf P) := ⟨hrpos.ne'⟩
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (ιP P) (ιP_injective P hrpos) (ZMod.toAddCircle (N := addOrderOf P))
  have hrange : ∀ g, χ g ∈ (ZMod.toAddCircle (N := Fintype.card G)).range := by
    intro g
    have h0 : Fintype.card G • χ g = 0 := by rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
    obtain ⟨k, -, hk⟩ := (AddCircle.nsmul_eq_zero_iff hMpos).mp h0
    refine ⟨(k : ZMod (Fintype.card G)), ?_⟩
    rw [ZMod.toAddCircle_natCast, ← hk, mul_one]
  let e := AddMonoidHom.ofInjective (ZMod.toAddCircle_injective (Fintype.card G))
  refine ⟨e.symm.toAddMonoidHom.comp (χ.codRestrict _ hrange), ?_⟩
  show e.symm ⟨χ P, hrange P⟩ = _
  rw [AddEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [AddMonoidHom.ofInjective_apply]
  show χ P = _
  have hP1 : χ P = ZMod.toAddCircle (1 : ZMod (addOrderOf P)) := by
    rw [← hχ, AddMonoidHom.comp_apply, ιP_one]
  have h1cast : (1 : ZMod (addOrderOf P)) = ((1 : ℕ) : ZMod (addOrderOf P)) := Nat.cast_one.symm
  rw [hP1, h1cast, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]
  congr 1
  have hdvd : addOrderOf P ∣ Fintype.card G := addOrderOf_dvd_card
  rw [Nat.cast_div hdvd (by exact_mod_cast hrpos.ne')]
  push_cast
  have h1 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have h2 : (addOrderOf P : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
  field_simp

/-- **Proposition 7.2** (system part). With `y_j = ψ(A_j)` for any list `A : Fin N → G`:
`Λ_y(X) = ψ(val X)` for every count vector; hence the shift congruence (4.2′)
`Λ_y(Y) = Λ_y(X) + c` whenever `val Y = val X + P`, and the anchor conditions (4.1′):
`y_j = Λ_y(U)` for every `U` with value `A_j`, and `Λ_y(U) = c` for every `U` with value `P`. -/
theorem prop_7_2_system (P : G) : ∃ ψ : G →+ ZMod (Fintype.card G),
    ψ P = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G)) ∧
    ∀ (N : ℕ) (A : Fin N → G),
      let Λ : (Fin N → ℕ) → ZMod (Fintype.card G) := fun cnt => ∑ j, (cnt j : ZMod _) * ψ (A j)
      (∀ cnt, Λ cnt = ψ (∑ j, cnt j • A j)) ∧
      (∀ cntX cntY : Fin N → ℕ, ∑ j, cntY j • A j = ∑ j, cntX j • A j + P →
          Λ cntY = Λ cntX + ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G))) ∧
      (∀ (j : Fin N) (cntU : Fin N → ℕ), ∑ i, cntU i • A i = A j → ψ (A j) = Λ cntU) ∧
      (∀ cntU : Fin N → ℕ, ∑ i, cntU i • A i = P →
          Λ cntU = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (Fintype.card G))) := by
  obtain ⟨ψ, hψ⟩ := prop_7_2 P
  refine ⟨ψ, hψ, fun N A => ?_⟩
  refine ⟨fun cnt => labels_of_hom ψ A cnt, ?_, ?_, ?_⟩
  · intro cntX cntY h
    show ∑ j, (cntY j : ZMod _) * ψ (A j) = ∑ j, (cntX j : ZMod _) * ψ (A j) + _
    rw [labels_of_hom, labels_of_hom, h, map_add, hψ]
  · intro j cntU h
    show ψ (A j) = ∑ i, (cntU i : ZMod _) * ψ (A i)
    rw [labels_of_hom, h]
  · intro cntU h
    show ∑ i, (cntU i : ZMod _) * ψ (A i) = _
    rw [labels_of_hom, h, hψ]

end Prop72

/-! ## 3. Proposition 7.3 (abstract tuple setting) -/

section Prop73

variable {G : Type*} [AddCommGroup G] {T : Type*} {M : ℕ}
variable (val : T → G) (Λ : T → ZMod M) (P : G) (c : ZMod M)

/-- Step 1 of Prop 7.3: `Λ` is constant on the fibres of `val`. -/
theorem prop_7_3_welldef (hcov : Function.Surjective val)
    (hshift : ∀ X Y, val Y = val X + P → Λ Y = Λ X + c)
    {X X' : T} (h : val X = val X') : Λ X = Λ X' := by
  obtain ⟨Y, hY⟩ := hcov (val X + P)
  have h1 := hshift X Y hY
  have h2 := hshift X' Y (by rw [hY, h])
  exact add_right_cancel (h1.symm.trans h2)

/-- **Proposition 7.3** (main part): `Λ X = t c` whenever `val X = t • P`. -/
theorem prop_7_3 (hcov : Function.Surjective val)
    (hshift : ∀ X Y, val Y = val X + P → Λ Y = Λ X + c)
    (U : T) (hUv : val U = P) (hUl : Λ U = c) :
    ∀ (t : ℕ) (X : T), val X = t • P → Λ X = (t : ZMod M) * c := by
  intro t
  induction t with
  | zero =>
    intro X hX
    rw [zero_nsmul] at hX
    have h := hshift X U (by rw [hUv, hX, zero_add])
    rw [hUl] at h
    have h' : Λ X = 0 := by
      have := congrArg (· - c) h
      simpa using this.symm
    rw [h', Nat.cast_zero, zero_mul]
  | succ t ih =>
    intro X hX
    obtain ⟨X', hX'⟩ := hcov (t • P)
    have h := hshift X' X (by rw [hX, hX', succ_nsmul])
    rw [h, ih X' hX']
    push_cast
    ring

/-- **Proposition 7.3** (decoding): with `c * r = M`, the representative `ȳ = (Λ X).val` of a
tuple with value `t • P` is `c * (t mod r)`; so `c ∣ ȳ` and `ȳ / c = t mod r`. -/
theorem prop_7_3_decode (hcov : Function.Surjective val) (cN r : ℕ) (hcr : cN * r = M)
    (hM : 0 < M)
    (hshift : ∀ X Y, val Y = val X + P → Λ Y = Λ X + (cN : ZMod M))
    (U : T) (hUv : val U = P) (hUl : Λ U = (cN : ZMod M))
    (t : ℕ) (X : T) (hX : val X = t • P) :
    (Λ X).val = cN * (t % r) ∧ cN ∣ (Λ X).val ∧ (Λ X).val / cN = t % r := by
  have hc : 0 < cN := by
    rcases Nat.eq_zero_or_pos cN with h | h
    · subst h; omega
    · exact h
  have hΛ := prop_7_3 val Λ P (cN : ZMod M) hcov hshift U hUv hUl t X hX
  have hv : (Λ X).val = cN * (t % r) := by
    rw [hΛ, ← Nat.cast_mul, ZMod.val_natCast, ← hcr, mul_comm t cN, Nat.mul_mod_mul_left]
  refine ⟨hv, ⟨t % r, hv⟩, ?_⟩
  rw [hv, Nat.mul_div_cancel_left _ hc]

end Prop73

/-! ## 4. Theorem 7.5: the density argument (abstract core) -/

section Density

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_translate (D : Finset G) (u : G) :
    (Finset.univ.filter fun a => a + u ∈ D).card = D.card := by
  have e : (Finset.univ.filter fun a => a + u ∈ D) = D.image (fun d => d - u) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨a + u, h, by abel⟩
    · rintro ⟨d, hd, rfl⟩
      simpa using hd
  rw [e, Finset.card_image_of_injective _ sub_left_injective]

/-- Three translates of a set of density `≥ 7/8` intersect. -/
lemma three_translates (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card) (u v : G) :
    ∃ a, a ∈ D ∧ a + u ∈ D ∧ a + v ∈ D := by
  by_contra hne
  push Not at hne
  let B : G → Finset G := fun w => Finset.univ.filter fun a => a + w ∉ D
  have hB : ∀ w, (B w).card + D.card = Fintype.card G := by
    intro w
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset G)) (fun a => a + w ∈ D)
    rw [card_translate, Finset.card_univ] at this
    change (Finset.univ.filter fun a => a + w ∉ D).card + D.card = Fintype.card G
    omega
  have hsub : (Finset.univ : Finset G) ⊆ B 0 ∪ B u ∪ B v := by
    intro a _
    simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
    by_cases h1 : a ∈ D
    · by_cases h2 : a + u ∈ D
      · exact Or.inr (hne a h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (B 0 ∪ B u) (B v)
  have h3 := Finset.card_union_le (B 0) (B u)
  have h4 := hB 0
  have h5 := hB u
  have h6 := hB v
  have h7 : 0 < Fintype.card G := Fintype.card_pos
  rw [Finset.card_univ] at h1
  omega

/-- **Theorem 7.5, "only if", abstract core.** If `D ⊆ G` has `8|D| ≥ 7|G|`, and
`f, h : G → ZMod r` satisfy `f (a + b) = h a + h b` on `D × D` and `f (g + P) = f g + 1`,
then `δ(t) = h(a + t) - h(a)` (any `a ∈ D ∩ (D - t)`) is a homomorphism with `δ P = 1`. -/
theorem thm_7_5_core {r : ℕ} (P : G) (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card)
    (h f : G → ZMod r) (hadd : ∀ a ∈ D, ∀ b ∈ D, f (a + b) = h a + h b)
    (hshift : ∀ g, f (g + P) = f g + 1) :
    ∃ φ : G →+ ZMod r, φ P = 1 ∧ ∀ a t, a ∈ D → a + t ∈ D → φ t = h (a + t) - h a := by
  have indep : ∀ a a' t, a ∈ D → a + t ∈ D → a' ∈ D → a' + t ∈ D →
      h (a + t) - h a = h (a' + t) - h a' := by
    intro a a' t ha hat ha' ha't
    have e1 := hadd _ hat _ ha'
    have e2 := hadd _ ha _ ha't
    have e3 : a + t + a' = a + (a' + t) := by abel
    rw [e3, e2] at e1
    linear_combination -e1
  have ex2 : ∀ t, ∃ a, a ∈ D ∧ a + t ∈ D := fun t => by
    obtain ⟨a, ha, hat, -⟩ := three_translates D hD t t
    exact ⟨a, ha, hat⟩
  choose a0 ha0 ha0t using ex2
  let δ : G → ZMod r := fun t => h (a0 t + t) - h (a0 t)
  have hδ : ∀ a t, a ∈ D → a + t ∈ D → δ t = h (a + t) - h a :=
    fun a t ha hat => indep _ _ _ (ha0 t) (ha0t t) ha hat
  have hδadd : ∀ s t, δ (s + t) = δ s + δ t := by
    intro s t
    obtain ⟨a, ha, has, hast⟩ := three_translates D hD s (s + t)
    have e : a + s + t = a + (s + t) := add_assoc _ _ _
    rw [hδ a (s + t) ha hast, hδ a s ha has, hδ (a + s) t has (by rw [e]; exact hast), e]
    ring
  refine ⟨AddMonoidHom.mk' δ hδadd, ?_, fun a t ha hat => hδ a t ha hat⟩
  show δ P = 1
  have ha := ha0 P
  have haP := ha0t P
  set a := a0 P
  have e1 := hadd _ haP _ ha
  have e2 := hshift (a + a)
  have e3 := hadd _ ha _ ha
  have e4 : a + P + a = a + a + P := by abel
  rw [e4, e2, e3] at e1
  show h (a + P) - h a = 1
  linear_combination -e1

/-- **Theorem 7.5, "only if", abstract form with the summand conclusion.** -/
theorem thm_7_5_only_if_abstract (P : G) (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card)
    (h f : G → ZMod (addOrderOf P)) (hadd : ∀ a ∈ D, ∀ b ∈ D, f (a + b) = h a + h b)
    (hshift : ∀ g, f (g + P) = f g + 1) :
    ∃ K : AddSubgroup G, IsCompl (zmultiples P) K := by
  obtain ⟨φ, hφ, -⟩ := thm_7_5_core P D hD h f hadd hshift
  exact (summand_iff P (addOrderOf_pos P)).mp ⟨φ, hφ⟩

end Density

/-! ## 5. Theorem 7.5 on the note's blocked system

Blocks `F_i` (`i : Fin m`) are the disjoint coordinate blocks of the factor-base list; a
coordinate is a pair `(i, a)` with `a ∈ F_i`, with label `y i a`.  A half-tuple is
`H : Fin m → G` with `H i ∈ F_i`; a tuple is a pair of half-tuples `(X.1, X.2)`, i.e.
`(X_{i,1}, X_{i,2})_i`.  `val X = ∑_i (X_{i,1} + X_{i,2})`,
`Λ_y(X) = ∑_i (y_i(X_{i,1}) + y_i(X_{i,2}))` (the count-vector sum, reduced mod r).
The coordinates of `P` and `Q` have labels `yP, yQ`, and `U` gives the fixed tuples `U(j)`. -/

section Blocked

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- `H` picks one element per block. -/
def IsHalf (F : Fin m → Finset G) (H : Fin m → G) : Prop := ∀ i, H i ∈ F i

/-- A tuple: a pair of half-tuples. -/
def IsTuple (F : Fin m → Finset G) (X : (Fin m → G) × (Fin m → G)) : Prop :=
  IsHalf F X.1 ∧ IsHalf F X.2

/-- `val X = ∑_i (X_{i,1} + X_{i,2})`. -/
def tval (X : (Fin m → G) × (Fin m → G)) : G := ∑ i, (X.1 i + X.2 i)

/-- `Λ_y` of a half-tuple. -/
def hΛ {n : ℕ} (y : Fin m → G → ZMod n) (H : Fin m → G) : ZMod n := ∑ i, y i (H i)

/-- `Λ_y` of a tuple. -/
def tΛ {n : ℕ} (y : Fin m → G → ZMod n) (X : (Fin m → G) × (Fin m → G)) : ZMod n :=
  ∑ i, (y i (X.1 i) + y i (X.2 i))

/-- `D = F_1 + ⋯ + F_m`. -/
def sumset [DecidableEq G] (F : Fin m → Finset G) : Finset G :=
  (Fintype.piFinset F).image fun H => ∑ i, H i

lemma tval_eq (X : (Fin m → G) × (Fin m → G)) : tval X = (∑ i, X.1 i) + ∑ i, X.2 i := by
  simp [tval, Finset.sum_add_distrib]

omit [AddCommGroup G] in
/-- `Λ_y` is additive over the two halves. -/
lemma tΛ_eq {n : ℕ} (y : Fin m → G → ZMod n) (X : (Fin m → G) × (Fin m → G)) :
    tΛ y X = hΛ y X.1 + hΛ y X.2 := by
  simp [tΛ, hΛ, Finset.sum_add_distrib]

lemma mem_sumset [DecidableEq G] (F : Fin m → Finset G) (a : G) :
    a ∈ sumset F ↔ ∃ H, IsHalf F H ∧ ∑ i, H i = a := by
  simp [sumset, IsHalf, Fintype.mem_piFinset]

/-- The paper's (4.2) with modulus `r` and right-hand side 1, for all tuple pairs. -/
def Sys42 {r : ℕ} (F : Fin m → Finset G) (P : G) (y : Fin m → G → ZMod r) : Prop :=
  ∀ X Y, IsTuple F X → IsTuple F Y → tval Y = tval X + P → tΛ y Y = tΛ y X + 1

/-- The paper's (4.1) with modulus `r`: `y_P = 1`, `y_P = Λ_y(U(P))`, `y_Q = Λ_y(U(Q))`,
`y_{(i,a)} = Λ_y(U(i,a))` for every factor-base coordinate. -/
def Sys41 {r : ℕ} (F : Fin m → Finset G) (y : Fin m → G → ZMod r) (yP yQ : ZMod r)
    (UP UQ : (Fin m → G) × (Fin m → G)) (U : Fin m → G → (Fin m → G) × (Fin m → G)) : Prop :=
  yP = 1 ∧ yP = tΛ y UP ∧ yQ = tΛ y UQ ∧ ∀ i, ∀ a ∈ F i, y i a = tΛ y (U i a)

variable [Fintype G] [DecidableEq G]

/-- `|D| > |G|/2` gives `D + D = G`. -/
lemma sumset_cover (D : Finset G) (hD : 7 * Fintype.card G ≤ 8 * D.card) (g : G) :
    ∃ a ∈ D, ∃ b ∈ D, a + b = g := by
  by_contra hne
  push Not at hne
  have hinter : D ∩ D.image (fun b => g - b) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
    exact hne _ ha1 b hb (by abel)
  have h1 := Finset.card_union_add_card_inter D (D.image (fun b => g - b))
  rw [hinter, Finset.card_empty, add_zero,
    Finset.card_image_of_injective _ sub_right_injective] at h1
  have h2 := Finset.card_le_univ (D ∪ D.image (fun b => g - b))
  have h3 : 0 < Fintype.card G := Fintype.card_pos
  omega

/-- After Stage I every element is the value of a tuple. -/
lemma tuple_cover (F : Fin m → Finset G) (hD : 7 * Fintype.card G ≤ 8 * (sumset F).card)
    (g : G) : ∃ X, IsTuple F X ∧ tval X = g := by
  obtain ⟨a, ha, b, hb, hab⟩ := sumset_cover _ hD g
  obtain ⟨H, hH, hHa⟩ := (mem_sumset F a).mp ha
  obtain ⟨H', hH', hH'b⟩ := (mem_sumset F b).mp hb
  exact ⟨(H, H'), ⟨hH, hH'⟩, by rw [tval_eq, hHa, hH'b, hab]⟩

/-- **Theorem 7.5, "only if", on the blocked system**: a solution of (4.2) (modulus
`r = ord P`, right-hand side 1) on factor bases with `|D| ≥ 7/8 |G|` gives `φ` with `φ P = 1`. -/
theorem thm_7_5_only_if (P : G) (F : Fin m → Finset G)
    (hD : 7 * Fintype.card G ≤ 8 * (sumset F).card)
    (y : Fin m → G → ZMod (addOrderOf P)) (hy : Sys42 F P y) :
    ∃ φ : G →+ ZMod (addOrderOf P), φ P = 1 := by
  -- every element is the value of a tuple; `Λ_y` is constant on fibres of `val`
  choose Xg hXg hXgv using tuple_cover F hD
  have welldef : ∀ X X', IsTuple F X → IsTuple F X' → tval X = tval X' → tΛ y X = tΛ y X' := by
    intro X X' hX hX' h
    have h1 := hy X (Xg (tval X + P)) hX (hXg _) (hXgv _)
    have h2 := hy X' (Xg (tval X + P)) hX' (hXg _) (by rw [hXgv, h])
    exact add_right_cancel (h1.symm.trans h2)
  let f : G → ZMod (addOrderOf P) := fun g => tΛ y (Xg g)
  have hf : ∀ g, f (g + P) = f g + 1 := fun g => hy _ _ (hXg g) (hXg _) (by rw [hXgv, hXgv])
  -- half-tuple representatives of elements of D
  have exH : ∀ a, ∃ H : Fin m → G, a ∈ sumset F → IsHalf F H ∧ ∑ i, H i = a := by
    intro a
    by_cases ha : a ∈ sumset F
    · obtain ⟨H, hH⟩ := (mem_sumset F a).mp ha
      exact ⟨H, fun _ => hH⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose Ha hHa using exH
  let h : G → ZMod (addOrderOf P) := fun a => hΛ y (Ha a)
  have hadd : ∀ a ∈ sumset F, ∀ b ∈ sumset F, f (a + b) = h a + h b := by
    intro a ha b hb
    obtain ⟨hH1, hs1⟩ := hHa a ha
    obtain ⟨hH2, hs2⟩ := hHa b hb
    show tΛ y (Xg (a + b)) = hΛ y (Ha a) + hΛ y (Ha b)
    rw [← tΛ_eq y (Ha a, Ha b)]
    exact welldef _ _ (hXg _) ⟨hH1, hH2⟩ (by rw [hXgv, tval_eq, hs1, hs2])
  obtain ⟨φ, hφ, -⟩ := thm_7_5_core P (sumset F) hD h f hadd hf
  exact ⟨φ, hφ⟩

/-- **Theorem 7.5** (both directions). On factor bases with `|F_1 + ⋯ + F_m| ≥ 7/8 |G|`, the
paper's Stage II system ((4.1) and (4.2), modulus `r = ord P`, right-hand side 1) is feasible
iff `⟨P⟩` is a direct summand of `G`. -/
theorem thm_7_5 (P Q : G) (F : Fin m → Finset G)
    (hD : 7 * Fintype.card G ≤ 8 * (sumset F).card)
    (UP UQ : (Fin m → G) × (Fin m → G)) (U : Fin m → G → (Fin m → G) × (Fin m → G))
    (hUP : tval UP = P) (hUQ : tval UQ = Q) (hU : ∀ i, ∀ a ∈ F i, tval (U i a) = a) :
    (∃ (y : Fin m → G → ZMod (addOrderOf P)) (yP yQ : ZMod (addOrderOf P)),
        Sys41 F y yP yQ UP UQ U ∧ Sys42 F P y) ↔
      ∃ K : AddSubgroup G, IsCompl (zmultiples P) K := by
  constructor
  · rintro ⟨y, -, -, -, hy⟩
    exact (summand_iff P (addOrderOf_pos P)).mp (thm_7_5_only_if P F hD y hy)
  · rintro ⟨K, hK⟩
    obtain ⟨φ, hφ, -⟩ := hom_of_isCompl P (addOrderOf_pos P) K hK
    have hΛ : ∀ X : (Fin m → G) × (Fin m → G), tΛ (fun _ a => φ a) X = φ (tval X) := by
      intro X
      simp [tΛ, tval, map_sum, map_add]
    refine ⟨fun _ a => φ a, 1, φ Q, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · rw [hΛ, hUP, hφ]
    · rw [hΛ, hUQ]
    · intro i a ha
      rw [hΛ, hU i a ha]
    · intro X Y _ _ hXY
      rw [hΛ, hΛ, hXY, map_add, hφ]

end Blocked

/-! ## 6. Corollary 7.6 and examples -/

section Cor76

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Corollary 7.6** (coprime cofactor): if `gcd(c, r) = 1` with `c = |G| / r`, then `⟨P⟩` is a
direct summand.  (Proof differs from the note's Sylow argument: reduce the `ψ` of Prop 7.2
mod `r` and divide by the unit `c`.) -/
theorem cor_7_6_hom (P : G)
    (hcop : Nat.Coprime (Fintype.card G / addOrderOf P) (addOrderOf P)) :
    ∃ φ : G →+ ZMod (addOrderOf P), φ P = 1 := by
  obtain ⟨ψ, hψ⟩ := prop_7_2 P
  have hdvd : addOrderOf P ∣ Fintype.card G := addOrderOf_dvd_card
  let ψ' : G →+ ZMod (addOrderOf P) :=
    (ZMod.castHom hdvd (ZMod (addOrderOf P))).toAddMonoidHom.comp ψ
  have hψ' : ψ' P = ((Fintype.card G / addOrderOf P : ℕ) : ZMod (addOrderOf P)) := by
    show ZMod.castHom hdvd (ZMod (addOrderOf P)) (ψ P) = _
    rw [hψ, map_natCast]
  let u := ZMod.unitOfCoprime _ hcop
  refine ⟨(AddMonoidHom.mulLeft ((u⁻¹ : (ZMod (addOrderOf P))ˣ) : ZMod (addOrderOf P))).comp ψ',
    ?_⟩
  show ((u⁻¹ : (ZMod (addOrderOf P))ˣ) : ZMod (addOrderOf P)) * ψ' P = 1
  rw [hψ', ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem cor_7_6 (P : G) (hcop : Nat.Coprime (Fintype.card G / addOrderOf P) (addOrderOf P)) :
    ∃ K : AddSubgroup G, IsCompl (zmultiples P) K :=
  (summand_iff P (addOrderOf_pos P)).mp (cor_7_6_hom P hcop)

end Cor76

section Examples

/-- Klein four group, `P = (1, 0)`: `r = 2`, `c = 4 / 2 = 2`. -/
theorem klein_order : addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 :=
  addOrderOf_eq_prime (by decide) (by decide)

theorem klein_card : Fintype.card (ZMod 2 × ZMod 2) = 4 := rfl

/-- In the Klein four group `c = r = 2` are not coprime ... -/
theorem klein_not_coprime :
    ¬ Nat.Coprime (Fintype.card (ZMod 2 × ZMod 2) / addOrderOf ((1, 0) : ZMod 2 × ZMod 2))
      (addOrderOf ((1, 0) : ZMod 2 × ZMod 2)) := by
  rw [klein_card, klein_order]; decide

/-- ... yet `⟨(1,0)⟩` is a direct summand (`φ = fst`). -/
theorem klein_summand : ∃ K : AddSubgroup (ZMod 2 × ZMod 2),
    IsCompl (zmultiples ((1, 0) : ZMod 2 × ZMod 2)) K :=
  (summand_iff' _ 2 klein_order (by norm_num)).mp ⟨AddMonoidHom.fst _ _, rfl⟩

theorem z4_order : addOrderOf (2 : ZMod 4) = 2 :=
  addOrderOf_eq_prime (by decide) (by decide)

/-- In `ZMod 4`, no `φ : ZMod 4 → ZMod 2` has `φ 2 = 1`. -/
theorem z4_no_hom : ¬ ∃ φ : ZMod 4 →+ ZMod 2, φ 2 = 1 := by
  rintro ⟨φ, hφ⟩
  have e : (2 : ZMod 4) = 1 + 1 := rfl
  rw [e, map_add] at hφ
  generalize φ 1 = x at hφ
  revert x
  decide

/-- So `⟨2⟩` is not a direct summand of `ZMod 4`. -/
theorem z4_not_summand : ¬ ∃ K : AddSubgroup (ZMod 4), IsCompl (zmultiples (2 : ZMod 4)) K := by
  rw [← summand_iff' _ 2 z4_order (by norm_num)]
  exact z4_no_hom

/-- `ZMod 4 × ZMod 2`, `P = (2, 0)`: not a summand (no `φ` to `ZMod 2` with `φ P = 1`) ... -/
theorem z4z2_order : addOrderOf ((2, 0) : ZMod 4 × ZMod 2) = 2 :=
  addOrderOf_eq_prime (by decide) (by decide)

theorem z4z2_not_summand :
    ¬ ∃ K : AddSubgroup (ZMod 4 × ZMod 2), IsCompl (zmultiples ((2, 0) : ZMod 4 × ZMod 2)) K := by
  rw [← summand_iff' _ 2 z4z2_order (by norm_num)]
  rintro ⟨φ, hφ⟩
  have e : ((2, 0) : ZMod 4 × ZMod 2) = (1, 0) + (1, 0) := rfl
  rw [e, map_add] at hφ
  generalize φ (1, 0) = x at hφ
  revert x
  decide

/-- ... but the anchored repair with another modulus works: projection to the first factor is a
homomorphism to `ZMod 4` with `P ↦ 2` (modulus 4, right-hand side 2; the note's remark). -/
theorem z4z2_modulus4 : ∃ ψ : ZMod 4 × ZMod 2 →+ ZMod 4, ψ (2, 0) = 2 :=
  ⟨AddMonoidHom.fst _ _, rfl⟩

/-- `ZMod 4 × ZMod 2`, `P = (0, 1)`: a summand although `c = 4` and `r = 2` share the prime 2. -/
theorem z4z2_order' : addOrderOf ((0, 1) : ZMod 4 × ZMod 2) = 2 :=
  addOrderOf_eq_prime (by decide) (by decide)

theorem z4z2_summand' :
    ∃ K : AddSubgroup (ZMod 4 × ZMod 2), IsCompl (zmultiples ((0, 1) : ZMod 4 × ZMod 2)) K :=
  (summand_iff' _ 2 z4z2_order' (by norm_num)).mp ⟨AddMonoidHom.snd _ _, rfl⟩

end Examples

end Section7
