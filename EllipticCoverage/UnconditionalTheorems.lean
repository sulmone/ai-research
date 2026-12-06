-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import EllipticCoverage.M4Torsion.UniformBlockTorsion
public import EllipticCoverage.M4Char0.ConcreteCharZeroCounts
public import EllipticCoverage.M4Capstone.MainAndExtraTheorems
public import EllipticCoverage.M4Capstone.FactorialTheorem
public import EllipticCoverage.M4Capstone.ExtraTheorem

@[expose] public section

/-!
# Unconditional End-to-End Closure of All Paper Theorems (`elliptic-interval-sums` 4.0.0)

This module closes all four main results of *Short-interval sumsets on elliptic curves over
finite fields* completely unconditionally in Lean 4.35.0 (relying solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. `theorem_main_unconditional` — Paper Theorem 1 (`thm:main`): simultaneous short-interval
   size, additive energy, and coverage lower bounds across dilates `1 ≤ u ≤ (log p)^L` and
   multiplicities `2 ≤ m ≤ c log log p / log log log p`.
2. `corollary_sharp_critical_exponent_unconditional` — Paper Corollary (`cor:upper`): sharp
   critical exponent `-c` at `m = ⌊c log log p / log log log p⌋` for every `c ≥ 1`.
3. `theorem_factorial_unconditional` — Paper Theorem 2 (`t:factorial`): factorial-obstruction
   asymptotic `|mF| ~ |F|^m / m! ~ p / m!` with almost all words and multiset targets unique
   (using the refined convergent threshold `v(p) · 64^m · log(2p) ≤ m!`), plus the `m - 1`
   previous-order regime.
4. `corollary_factorial_critical_c_gt_one_unconditional` — Paper Corollary (`c > 1`): exact
   factorial asymptotic at `m = ⌊c log log p / log log log p⌋` for every `c > 1`.
5. `theorem_extra_unconditional` — Paper Theorem 3 (`t:extra`): one-extra-summand `(m + 1)F`
   normalized energy and coverage lower bounds across `2 ≤ m ≤ K log log p`.
-/

namespace EllipticCoverage.Unconditional

open EllipticCoverage

/-- **Paper Theorem 1 (`thm:main`), unconditional.** -/
theorem theorem_main_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (c L ε : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hε : 0 < ε) :
    let b : ℝ := L + max 1 c + ε
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∃ C_size C_en C_cov : ℝ, 0 < C_size ∧ 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        ∀ m u : ℕ, 2 ≤ m →
          (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
          1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p u Xp
          |((F.card : ℝ) - (Xp : ℝ))| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 ∧
          (M4Core.additiveEnergy F m : ℝ) ≤ C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ b ∧
          C_cov * (Real.log (p : ℝ)) ^ (-b) ≤
            ((Composition.mF F m).card : ℝ) /
              (Fintype.card
                (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
  obtain ⟨D_E, hD_E, hChar0⟩ :=
    M4Char0.lem_zero_refined_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  exact M4Capstone.theorem_main_of_charZero A B hΔ D_E hD_E
    (fun u m X hu hm hX huX => by simpa using hChar0 u m X hu hm hX huX)
    c L ε hc hL hε

/-- **Paper Corollary (`cor:upper`), unconditional.** -/
theorem corollary_sharp_critical_exponent_unconditional (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (c : ℝ) (hc : 1 ≤ c) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∀ δ : ℝ, 0 < δ → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        |Real.log (((Composition.mF F m).card : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) - (-c)| ≤ δ := by
  obtain ⟨D_E, hD_E, hChar0⟩ :=
    M4Char0.lem_zero_refined_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  exact M4Capstone.corollary_sharp_critical_exponent_of_charZero A B hΔ D_E hD_E
    (fun u m X hu hm hX huX => by simpa using hChar0 u m X hu hm hX huX)
    c hc

/-- **Paper Theorem 2 (`t:factorial`), unconditional.** -/
theorem theorem_factorial_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F m ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m) ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          let r := m - 1
          |(((Composition.mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
          1 - η ≤ M4Core.uniqueWordFraction F r ∧
          1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F r)) := by
  obtain ⟨C_E, hC_E, hNonpaired⟩ :=
    M4Char0.lem_nonpaired_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  exact M4Capstone.theorem_factorial_of_nonpaired A B hΔ C_E hC_E hNonpaired K hK v hv

/-- **Paper Theorem 2 `c > 1` Critical Corollary, unconditional.** -/
theorem corollary_factorial_critical_c_gt_one_unconditional (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (c : ℝ) (hc : 1 < c) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        |(((Composition.mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        |(((Composition.mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        1 - η ≤ M4Core.uniqueWordFraction F m ∧
        1 - η ≤ M4Collisions.uniqueMultisetTargetFraction F m := by
  obtain ⟨C_E, hC_E, hNonpaired⟩ :=
    M4Char0.lem_nonpaired_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  exact M4Capstone.corollary_factorial_critical_c_gt_one_of_nonpaired A B hΔ C_E hC_E hNonpaired c hc

/-- **Paper Theorem 3 (`t:extra`), unconditional.** -/
theorem theorem_extra_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∃ C_en C_cov : ℝ, 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          (p : ℝ) * M4Core.normalizedEnergy F (m + 1) ≤
            C_en * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) ∧
          C_cov * (16 : ℝ) ^ (-(m + 1 : ℤ)) * (Real.log (p : ℝ)) ^ (-(1 + ε)) ≤
            ((Composition.mF F (m + 1)).card : ℝ) /
              (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by
  obtain ⟨D_E, hD_E, hChar0⟩ :=
    M4Char0.lem_zero_refined_concrete_of_torsion A B hΔ
      (M4Torsion.uniformBlockTorsionData A B hΔ)
  exact M4Capstone.theorem_extra_of_charZero A B hΔ D_E hD_E
    (fun u m X hu hm hX huX => by simpa using hChar0 u m X hu hm hX huX)
    K ε hK hε

end EllipticCoverage.Unconditional
