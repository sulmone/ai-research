module

public import GrhConsequences.Miller.Bach
public import GrhConsequences.CharSum

@[expose] public section

/-!
# The subgroup bound from the smoothed character-sum hypothesis

The hypothesis `SmoothedPsiBound C` (for every modulus `N ≥ 2`) and the two elementary lemmas
`psi1_eq_psi1_one`, `sq_le_of_trivial_on_primes` live in `GrhConsequences/CharSum.lean` and
are shared with the primitive-root results.

Here: a nonprincipal character trivial on any proper subgroup `H` of `(ZMod n)ˣ`, and
`SmoothedPsiBound C → SubgroupBound (16 C² (log n)² + 1)`, hence Miller witnesses
`≤ 16 C² (log n)² + 1`.
-/

namespace Miller

open Finset CharSum

/-! ### Subgroups of `(ZMod n)ˣ` -/

/-- The general form of the subgroup bound, with any bound function `B`. -/
def SubgroupBound (B : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ B n ∧ ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H

lemma bachSubgroupBound_iff (C : ℝ) :
    BachSubgroupBound C ↔ SubgroupBound (fun n => C * Real.log n ^ 2) := Iff.rfl

/-- For a proper subgroup `H` of `(ZMod n)ˣ` there is a nonprincipal Dirichlet character
mod `n` that is `1` on `H`. -/
theorem exists_char_trivial_on (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧ ∀ u ∈ H, χ (u : ZMod n) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.mpr fun x _ => h x)
  have hy : (QuotientGroup.mk g : (ZMod n)ˣ ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  have : NeZero ((Monoid.exponent ((ZMod n)ˣ ⧸ H) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := (ZMod n)ˣ ⧸ H))⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    ((ZMod n)ˣ ⧸ H) ℂ hy
  refine ⟨MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H)), ?_, ?_⟩
  · intro h1
    apply hφ
    have := congrArg (fun χ : DirichletCharacter ℂ n => χ (g : ZMod n)) h1
    simp only [MulChar.ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply,
      MulChar.one_apply_coe] at this
    exact Units.ext this
  · intro u hu
    rw [MulChar.ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu, map_one, Units.val_one]

/-- **The subgroup bound from the smoothed character-sum hypothesis.** `SmoothedPsiBound C` gives: every proper
subgroup of `(ZMod n)ˣ` omits some `0 < a ≤ 16 C² (log n)² + 1`. -/
theorem subgroupBound_of_smoothed (C : ℝ) (hC : SmoothedPsiBound C) :
    SubgroupBound (fun n => 16 * C ^ 2 * Real.log n ^ 2 + 1) := by
  intro n hn H hH
  have : NeZero n := ⟨by omega⟩
  set L := Real.log n
  set X : ℝ := 16 * C ^ 2 * L ^ 2 + 1
  by_contra hno
  push Not at hno
  obtain ⟨χ, hχ1, hχH⟩ := exists_char_trivial_on n H hH
  have htriv : ∀ q : ℕ, q.Prime → (q : ℝ) ≤ X → χ q = 1 := by
    intro q hq hqX
    obtain ⟨u, hu, huH⟩ := hno q hq.pos hqX
    rw [← hu]
    exact hχH u huH
  have hX1 : 1 ≤ X := by have := sq_nonneg (C * L); nlinarith
  obtain ⟨hup, hlow⟩ := hC n hn X hX1
  have key := sq_le_of_trivial_on_primes χ X _ (hup χ hχ1) hlow htriv
  set s := Real.sqrt X
  have hs0 : 0 ≤ s := Real.sqrt_nonneg X
  have hss : s * s = X := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
  have hsle : s ≤ 4 * C * L := by
    have hXs : 0 < X * s := by positivity
    have : X * s * s ≤ X * s * (4 * C * L) := by nlinarith
    exact le_of_mul_le_mul_left this hXs
  have : X ≤ 16 * C ^ 2 * L ^ 2 := by nlinarith
  linarith

/-- Miller witnesses from any subgroup bound `B`. -/
theorem exists_millerWitness_of_subgroupBound {B : ℕ → ℝ} (hB : SubgroupBound B) (n : ℕ)
    (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ B n ∧ IsMillerWitness n (a : ZMod n) := by
  obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  obtain ⟨H, hH, hliar⟩ := strongLiars_le_proper_subgroup n s d hn hodd hnp hsd hd
  obtain ⟨a, ha0, hab, haH⟩ := hB n hn H hH
  refine ⟨a, ha0, hab, ?_⟩
  intro s' d' hsd' hd' hl
  obtain ⟨rfl, rfl⟩ := twoPow_mul_odd_unique hd hd' (hsd.symm.trans hsd')
  have hu : IsUnit (a : ZMod n) := isUnit_of_isStrongLiar hd.pos hl
  exact haH hu.unit rfl (hliar hu.unit (by simpa using hl))

/-- **Miller witnesses from the smoothed character-sum hypothesis**: `≤ 16 C² (log n)² + 1`. -/
theorem exists_millerWitness_of_smoothed (C : ℝ) (hC : SmoothedPsiBound C) (n : ℕ)
    (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log n ^ 2 + 1 ∧
      IsMillerWitness n (a : ZMod n) :=
  exists_millerWitness_of_subgroupBound (subgroupBound_of_smoothed C hC) n hn hodd hnp

/-- **Deterministic Miller test under GRH, with one open analytic hypothesis.**
grh-lean's GRH statement plus "GRH ⇒ ∃ C, SmoothedPsiBound C" give a constant `C` such that
every odd composite `n` has a Miller witness `a ≤ 16 C² (log n)² + 1`. -/
theorem miller_witness_of_grh_smoothed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hAn : DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBound C) :
    ∃ C : ℝ, ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log n ^ 2 + 1 ∧
        IsMillerWitness n (a : ZMod n) := by
  obtain ⟨C, hC⟩ := hAn hGRH
  exact ⟨C, fun n hn hodd hnp => exists_millerWitness_of_smoothed C hC n hn hodd hnp⟩

end Miller
