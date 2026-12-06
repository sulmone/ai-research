module

public import GrhConsequences.Eprint3020.CosetUpdate

@[expose] public section

/-!
# The all-cofactor extraction of the improvement round (algebraic part)

Improvement #2 of the review round on ePrint 2026/3020 (proposed by a GPT-6.2 reviewer): hash all ambient points,
`M = |E(F_p)|`; from `N+1` accepted rows `R_i = u_i P + v_i Q = Σ_j A_ij B_j` take a primitive
integer left null vector `w` (`wᵀ A = 0`); put `U = wᵀ u`, `V = wᵀ v`, so `U P + V Q = 0`.
Collect two such relations; if `gcd(V_1, V_2, M) = 1`, Bézout gives `a V_1 + c V_2 ≡ 1 (mod M)`
and `d = −a U_1 − c U_2` satisfies `d P = Q`.

Proved here (all in an arbitrary additive commutative group annihilated by `M`, so the
ambient group may have any structure, and factor-base points need not lie in `⟨P⟩`):
* `dependency_cancels`: `wᵀ A = 0` cancels every factor-base point exactly, giving `U P + V Q = 0`;
* `bezout_combine`: `gcd(V_1, V_2, M) = 1` gives the explicit `d` with `d • P = Q`;
* `primitive_form_surjective`, `primitive_form_fiber_card`: if `gcd(w) = 1`, then
  `v ↦ wᵀ v` on `(ZMod M)^k` is onto with all fibres of size `M^k / M`, so `V = wᵀ v` is uniform
  modulo `M` when `v` is (the "primitivity makes V uniform" step);
* not proved here (no Lean declaration): the count of coprime pairs is the Jordan totient
  `J_2(M) = M² Π_{ℓ | M}(1 − ℓ^{−2})`, and `≥ 6/π²` is analytic (`Π_ℓ (1 − ℓ^{−2}) = 1/ζ(2)`).
-/

open Finset

namespace Eprint3020.Bezout

variable {G : Type*} [AddCommGroup G]

/-- An integer left dependency of the incidence matrix cancels all factor-base points. -/
theorem dependency_cancels {n k : ℕ} (P Q : G) (B : Fin k → G) (A : Fin n → Fin k → ℤ)
    (u v : Fin n → ℤ) (hrow : ∀ i, u i • P + v i • Q = ∑ j, A i j • B j)
    (w : Fin n → ℤ) (hw : ∀ j, ∑ i, w i * A i j = 0) :
    (∑ i, w i * u i) • P + (∑ i, w i * v i) • Q = 0 := by
  calc (∑ i, w i * u i) • P + (∑ i, w i * v i) • Q
      = ∑ i, w i • (u i • P + v i • Q) := by
        simp only [Finset.sum_smul, smul_add, Finset.sum_add_distrib, mul_smul]
    _ = ∑ i, w i • ∑ j, A i j • B j := by simp_rw [hrow]
    _ = ∑ j, (∑ i, w i * A i j) • B j := by
        simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw]

/-- **Bézout combination.**  In a group annihilated by `M`, two relations `U_j P + V_j Q = 0`
with `gcd(V_1, V_2, M) = 1` give `d P = Q` for `d = −a U_1 − c U_2`, where `a, c` are the
Bézout coefficients of `gcd(V_1, V_2)` scaled by those of `gcd(gcd(V_1,V_2), M)`. -/
theorem bezout_combine (M : ℕ) (hM : ∀ g : G, (M : ℤ) • g = 0) (P Q : G) (U₁ V₁ U₂ V₂ : ℤ)
    (h₁ : U₁ • P + V₁ • Q = 0) (h₂ : U₂ • P + V₂ • Q = 0)
    (hgcd : Int.gcd (Int.gcd V₁ V₂ : ℤ) (M : ℤ) = 1) :
    let g := (Int.gcd V₁ V₂ : ℤ)
    let s := Int.gcdA g (M : ℤ)
    let a := s * Int.gcdA V₁ V₂
    let c := s * Int.gcdB V₁ V₂
    (-a * U₁ - c * U₂) • P = Q := by
  intro g s a c
  have hb1 := Int.gcd_eq_gcd_ab V₁ V₂          -- g = V₁ x + V₂ y
  have hb2 := Int.gcd_eq_gcd_ab g (M : ℤ)      -- gcd(g, M) = g s + M t
  rw [hgcd] at hb2
  -- 1 = a V₁ + c V₂ + t M
  have hone : (1 : ℤ) = a * V₁ + c * V₂ + Int.gcdB g M * M := by
    simp only [a, c, s]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, hb2]
    simp only [g]; rw [hb1]; ring
  have hQ1 : V₁ • Q = -(U₁ • P) := eq_neg_of_add_eq_zero_right h₁
  have hQ2 : V₂ • Q = -(U₂ • P) := eq_neg_of_add_eq_zero_right h₂
  calc (-a * U₁ - c * U₂) • P
      = a • (-(U₁ • P)) + c • (-(U₂ • P)) := by
        rw [sub_smul, mul_smul, mul_smul, neg_smul, smul_neg, smul_neg]; abel
    _ = a • (V₁ • Q) + c • (V₂ • Q) + Int.gcdB g M • ((M : ℤ) • Q) := by
        rw [hQ1, hQ2, hM Q, smul_zero, add_zero]
    _ = (a * V₁ + c * V₂ + Int.gcdB g M * M) • Q := by
        simp only [add_smul, mul_smul]
    _ = Q := by rw [← hone, one_smul]

/-! ### Primitivity makes `V = wᵀ v` uniform modulo `M` -/

variable {M : ℕ}

/-- The linear form `v ↦ wᵀ v` on `(ZMod M)^n`. -/
def form (M : ℕ) {n : ℕ} (w : Fin n → ℤ) : (Fin n → ZMod M) →+ ZMod M :=
  Eprint3020.CosetUpdate.phi M w

/-- A primitive integer vector (`gcd = 1`) is a `ℤ`-combination of value `1`. -/
lemma exists_comb_one {n : ℕ} (w : Fin n → ℤ) (hw : univ.gcd w = 1) :
    ∃ z : Fin n → ℤ, ∑ i, w i * z i = 1 := by
  let ψ := Eprint3020.CosetUpdate.dotZ w
  have hle : AddSubgroup.closure (Set.range w) ≤ ψ.range := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    simp [ψ, Eprint3020.CosetUpdate.dotZ_apply, Pi.single_apply]
  have := hle (Eprint3020.CosetUpdate.finsetGcd_mem_closure w)
  rw [hw] at this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, by simpa [ψ] using hz⟩

theorem primitive_form_surjective {n : ℕ} (w : Fin n → ℤ) (hw : univ.gcd w = 1) :
    Function.Surjective (form M w) := by
  obtain ⟨z, hz⟩ := exists_comb_one w hw
  intro t
  refine ⟨fun i => t * (z i : ZMod M), ?_⟩
  simp only [form, Eprint3020.CosetUpdate.phi_apply]
  have : ∑ i, (w i : ZMod M) * (t * (z i : ZMod M)) = t * ((∑ i, w i * z i : ℤ) : ZMod M) := by
    push_cast; rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [this, hz]; simp

/-- Every fibre of `v ↦ wᵀ v` has the same size: `|fibre| · M = M^n`.  Hence if `v` is uniform on
`(ZMod M)^n`, then `V = wᵀ v` is uniform on `ZMod M`. -/
theorem primitive_form_fiber_card [NeZero M] {n : ℕ} (w : Fin n → ℤ) (hw : univ.gcd w = 1)
    (t : ZMod M) :
    (univ.filter fun v : Fin n → ZMod M => form M w v = t).card * M = M ^ n := by
  have hs := primitive_form_surjective (M := M) w hw
  obtain ⟨v0, hv0⟩ := hs t
  -- the fibre is a translate of the kernel
  have hfib : (univ.filter fun v : Fin n → ZMod M => form M w v = t).card =
      Nat.card (form M w).ker := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective
      (fun v => (⟨v.1 - v0, ?_⟩ : (form M w).ker)) ⟨?_, ?_⟩)
    · have := v.2; simp only [Finset.mem_filter, mem_univ, true_and] at this
      simp [AddMonoidHom.mem_ker, map_sub, this, hv0]
    · intro a b h
      simp only [Subtype.mk.injEq, sub_left_inj] at h
      exact Subtype.ext h
    · rintro ⟨k, hk⟩
      refine ⟨⟨k + v0, ?_⟩, by simp⟩
      rw [AddMonoidHom.mem_ker] at hk
      simp [map_add, hk, hv0]
  have hker := AddSubgroup.card_ker_mul_card_range (form M w)
  rw [AddMonoidHom.range_eq_top_of_surjective _ hs, AddSubgroup.card_top,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Fin n → ZMod M)] at hker
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin] at hker
  rw [hfib, Nat.card_eq_fintype_card, ← hker, Nat.card_zmod]

/-- The reviewer's check: in `ℤ/12 × ℤ/2` (annihilated by `M = 24`), `P = (2,0)`, `Q = 5P`,
relations `(U,V) = (2,2), (3,3)`.  Neither `V` is invertible mod 24, but `gcd(2,3,24) = 1`, and
the Bézout combination returns a logarithm (here `d = -1 ≡ 5 (mod 6 = ord P)`). -/
example :
    let P : ZMod 12 × ZMod 2 := (2, 0)
    let Q : ZMod 12 × ZMod 2 := (5 : ℤ) • P
    let g := (Int.gcd 2 3 : ℤ)
    let s := Int.gcdA g (24 : ℤ)
    (-(s * Int.gcdA 2 3) * 2 - (s * Int.gcdB 2 3) * 3) • P = Q :=
  bezout_combine 24 (by decide) _ _ 2 2 3 3 (by decide) (by decide) (by decide)

example : (-1 : ℤ) • ((2, 0) : ZMod 12 × ZMod 2) = (5 : ℤ) • (2, 0) := by decide

end Eprint3020.Bezout

