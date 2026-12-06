-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Top-level capstone for the elliptic interval sums formalization
(`elliptic_interval_sums.tex`). This module unites the three `M3Final` modules

  * `EllipticCoverage.M3Final.BucketAndEnergyClose`  (bucket / energy / coverage),
  * `EllipticCoverage.M3Final.SizeChebyshevClose`    (size variance, Chebyshev, Hasse),
  * `EllipticCoverage.M3Final.DensityAndFactorialClose` (density one, factorial, obstruction)

into top-level theorems. Every statement below depends strictly on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`. (See `README.md` for the
exact distinction between unconditional building blocks and conditional averaging
wrappers.)
-/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import EllipticCoverage.M3Final.BucketAndEnergyClose
public import EllipticCoverage.M3Final.SizeChebyshevClose
public import EllipticCoverage.M3Final.DensityAndFactorialClose

@[expose] public section

/-! ## Top-level paper theorems -/

namespace EllipticCoverage.Final

/-- **Paper Theorem 1.1 (simultaneous size, energy and coverage, unconditional bucket side).**

For every height bound `H₀ ≥ 0` there are explicit constants `C₁, C₂, C₃ > 0` such that,
for all integers `a, b, d` with `|a|, |b| ≤ H₀`, nonsingular curve
`4a³ + 27b² ≠ 0` and `d ≠ 0`, every finite set `S` of integral points
`(x, w)` on `x³ − d·w² + a·x + b = 0` with `|x| ≤ X` satisfies:

* the uniform square-root bound `|S| ≤ C₁ · X^(1/2)` (all `d ≠ 0`),
* the `δ = 1/48` saving `|S| ≤ C₂ · X^(23/48)` whenever `|d| > X^(1/4)`,
* the second-moment bound `∑_d |S_d|² ≤ C₃ · X^(3/2)` over any squareclass bucket family
  with `∑_d |S_d| ≤ 2X` and `0 ∉ s`.

This packages `lem_bucket_unconditional_combined` and
`lem_bucket_second_moment_unconditional` from `BucketAndEnergyClose`. -/
theorem theorem_1_1_elliptic_interval_coverage (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      (∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ → |(b : ℝ)| ≤ H₀ →
        4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → d ≠ 0 →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C₁ * X ^ ((1 : ℝ) / 2)) ∧
      (∀ (X : ℝ) (a b d : ℤ) (S : Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ → |(b : ℝ)| ≤ H₀ →
        X ^ ((1 : ℝ) / 4) < |(d : ℝ)| →
        (∀ q ∈ S, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ q ∈ S, |(q.1 : ℝ)| ≤ X) →
        (S.card : ℝ) ≤ C₂ * X ^ ((23 : ℝ) / 48)) ∧
      (∀ (X : ℝ) (a b : ℤ) (s : Finset ℤ) (S : ℤ → Finset (ℤ × ℤ)),
        1 ≤ X → |(a : ℝ)| ≤ H₀ → |(b : ℝ)| ≤ H₀ →
        4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (0 : ℤ) ∉ s →
        (∀ d ∈ s, ∀ q ∈ S d, q.1 ^ 3 - d * q.2 ^ 2 + a * q.1 + b = 0) →
        (∀ d ∈ s, ∀ q ∈ S d, |(q.1 : ℝ)| ≤ X) →
        (∑ d ∈ s, ((S d).card : ℝ)) ≤ 2 * X →
        (∑ d ∈ s, ((S d).card : ℝ) ^ 2) ≤ C₃ * X ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h1, h2⟩ :=
    EllipticCoverage.M3Final.lem_bucket_unconditional_combined H₀ hH₀
  obtain ⟨C₃, hC₃, h3⟩ :=
    EllipticCoverage.M3Final.lem_bucket_second_moment_unconditional H₀ hH₀
  exact ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, h1, h2, h3⟩

/-- **Paper Theorem 1.2 (factorial diameter).**

For every fixed `Λ : ℝ` there is an explicit threshold `m0` such that the factorial
eventually dominates the exponential growth of the word-count obstruction:
`16^m · e^Λ ≤ m!` for all `m ≥ m0`.

This packages `exists_factorial_dominates_exp` from `DensityAndFactorialClose`
(Stirling-based: `√(2πm)·(m/e)^m ≤ m!`). -/
theorem theorem_1_2_factorial_diameter (Λ : ℝ) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      (16 : ℝ) ^ m * Real.exp Λ ≤ (Nat.factorial m : ℝ) :=
  EllipticCoverage.M3Final.exists_factorial_dominates_exp Λ

/-- **Paper Theorem 1.3 (obstruction threshold).**

For `m ≥ 9` the multiset-count obstruction is uniformly at most `2`: on any
fixed model with `1 ≤ m ≤ X_p`, `f ≤ 2X_p`, `X_p^m ≤ p` and a good class of
cardinality at least `p/2`, the average number of unordered size-`m` multisets
per covered class satisfies

`(choose (f + m - 1) m) / Gcard ≤ 2`.

Indeed the wired bound `2·(3e/m)^m ≤ 2` for `m ≥ 9` since `3e < 9 ≤ m`.

This packages `obstruction_multiset_bound` from `DensityAndFactorialClose`. -/
theorem theorem_1_3_obstruction_threshold (m Xp f p : ℕ) (Gcard : ℝ)
    (hm1 : 1 ≤ m) (hmX : m ≤ Xp) (hf : f ≤ 2 * Xp)
    (hpX : Xp ^ m ≤ p) (hG : (p : ℝ) / 2 ≤ Gcard) (hm9 : 9 ≤ m) :
    (Nat.choose (f + m - 1) m : ℝ) / Gcard ≤ 2 := by
  have hbound :=
    EllipticCoverage.M3Final.obstruction_multiset_bound m Xp f p Gcard hm1 hmX hf hpX hG
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have h9 : (9 : ℝ) ≤ m := by exact_mod_cast hm9
  have hle : (3 : ℝ) * Real.exp 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hmpos]
    linarith [Real.exp_one_lt_three]
  have hpow : ((3 : ℝ) * Real.exp 1 / (m : ℝ)) ^ m ≤ 1 := by
    have h0 : 0 ≤ (3 : ℝ) * Real.exp 1 / (m : ℝ) := by positivity
    calc ((3 : ℝ) * Real.exp 1 / (m : ℝ)) ^ m
        ≤ (1 : ℝ) ^ m := pow_le_pow_left₀ h0 hle m
      _ = 1 := one_pow m
  calc (Nat.choose (f + m - 1) m : ℝ) / Gcard
      ≤ 2 * ((3 : ℝ) * Real.exp 1 / (m : ℝ)) ^ m := hbound
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hpow zero_le_two
    _ = 2 := by norm_num

/-- **Paper Theorem 1.4 (Lambert-`W` sufficient threshold).**

If `W > 0` satisfies `W·e^W = Λ / (16e)` and `m = ⌈Λ/W⌉`, then Stirling gives the
leading term

`√(2πm) ≤ m! / (16^m · e^Λ)`,

i.e. `m` at the Lambert-`W` threshold already makes the factorial dominate the
`16^m e^Λ` word growth. This packages `lambert_w_factorial_threshold`. -/
theorem theorem_1_4_lambert_w_threshold (Λ W : ℝ) (hΛ : 0 < Λ) (hW : 0 < W)
    (hWdef : W * Real.exp W = Λ / (16 * Real.exp 1))
    (m : ℕ) (hm : m = Nat.ceil (Λ / W)) :
    Real.sqrt (2 * Real.pi * m) ≤
      (Nat.factorial m : ℝ) / ((16 : ℝ) ^ m * Real.exp Λ) :=
  EllipticCoverage.M3Final.lambert_w_factorial_threshold Λ W hΛ hW hWdef m hm

/-! ## Size, Chebyshev and Hasse (Theorem 1.5: unconditional size variance) -/

/-- **Paper Theorem 1.5 (unconditional size variance / Chebyshev on dyadic blocks).**

For `P ≥ 400000`, `a b : ℤ`, `X P : ℕ` and any threshold `t : ℝ`, the number of primes
in the dyadic block `P/2 < p ≤ P` with bucket characteristic sum at least `√t`
satisfies the Markov/Chebyshev bound

`#{p : t ≤ ‖bucketCharSum a b X p‖²} · t · (P / (4 log P)) ≤
  bucketMomentBound a b X P · |dyadicBlock P|`.

This packages `prop_size_unconditional` from `SizeChebyshevClose`. -/
theorem theorem_1_5_size_chebyshev (a b : ℤ) (X P : ℕ) (hP : 400000 ≤ P)
    {t : ℝ} :
    ((EllipticCoverage.M3Final.dyadicBlock P).filter
        (fun p => t ≤ ‖EllipticCoverage.M3Final.bucketCharSum a b X p‖ ^ 2)).card * t *
        ((1 / 4 : ℝ) * ↑P / Real.log ↑P)
      ≤ EllipticCoverage.M3Final.bucketMomentBound a b X P *
        ↑(EllipticCoverage.M3Final.dyadicBlock P).card :=
  EllipticCoverage.M3Final.prop_size_unconditional a b X P hP

/-- **Mean squared bucket error over a dyadic block (unconditional).**

`bucketMoment a b X P / |dyadicBlock P| ≤ bucketMomentBound a b X P · 8 log P / P`
for `P ≥ 400000`. This packages `bucket_variance_mean_unconditional`. -/
theorem theorem_1_5_bucket_variance_mean (a b : ℤ) (X P : ℕ) (hP : 400000 ≤ P) :
    EllipticCoverage.M3Final.bucketMoment a b X P /
        ↑(EllipticCoverage.M3Final.dyadicBlock P).card
      ≤ EllipticCoverage.M3Final.bucketMomentBound a b X P * (8 * Real.log ↑P / ↑P) :=
  EllipticCoverage.M3Final.bucket_variance_mean_unconditional a b X P hP

/-- **Hasse bound (Theorem 1.6):** for an odd prime `p` and a nonsingular curve
`4a³ + 27b² ≠ 0` over `ZMod p`, `|#affPts − p| ≤ 2√p`.

This packages `hasse_affPts_card_error_of_disc` from `SizeChebyshevClose`. -/
theorem theorem_1_6_hasse (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (a b : ZMod p) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    |((EllipticCoverage.M3HasseChebyshev.affPts p a b).card : ℝ) - (p : ℝ)|
      ≤ 2 * Real.sqrt (p : ℝ) :=
  EllipticCoverage.M3Final.hasse_affPts_card_error_of_disc p hp2 a b h

/-! ## Dyadic energy and collision endgames (Theorem 1.7) -/

/-- **Paper Theorem 1.7 (dyadic energy endgame, unconditional).**

There is `D ≥ 1` (from the bucket constants at height `H₀`) such that for every
finite family `GoodPrimes` of good primes the averaged energy is bounded by the
refined `δ = 1/48` endgame term

`(1/|GoodPrimes|) ∑_p E p ≤ C0 · (X^m D^(2m) (m!₂₋₁ + (2m)^(2m) X^(−1/48)) +
  m·16^m·X^(2m)·log(2X)/P)`,

given the per-prime bounds. This packages `prop_dyadic_energy_unconditional`
from `BucketAndEnergyClose`. -/
theorem theorem_1_7_dyadic_energy (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ {ι : Type*} [DecidableEq ι] (m : ℕ) (C0 X P : ℝ)
        (GoodPrimes : Finset ι) (E : ι → ℝ),
        2 ≤ m → 1 ≤ X → 0 < GoodPrimes.card →
        (∀ p ∈ GoodPrimes, E p ≤
          C0 * (X ^ m * D ^ (2 * m) *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) +
            (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / P)) →
        (1 / (GoodPrimes.card : ℝ)) * ∑ p ∈ GoodPrimes, E p ≤
          C0 * (X ^ m * D ^ (2 * m) *
            (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
              (2 * m : ℝ) ^ (2 * m) * X ^ (-(1 / 48) : ℝ)) +
            (m : ℝ) * 16 ^ m * X ^ (2 * m) * Real.log (2 * X) / P) :=
  EllipticCoverage.M3Final.prop_dyadic_energy_unconditional H₀ hH₀

/-- **Paper Theorem 1.8 (non-paired collision endgame, unconditional).**

There is `CE ≥ 1` such that for every finite family `GoodPrimes` the averaged
non-paired collision count is bounded by

`(X^(r − 1/48) CE^(2r) (2r)^(2r) + r·16^r·X^(2r)·log(2X)/P) / (r!)²`,

given the per-prime bounds. This packages
`prop_dyadic_nonpaired_collisions_unconditional` from `BucketAndEnergyClose`. -/
theorem theorem_1_8_nonpaired_collisions (H₀ : ℝ) (hH₀ : 0 ≤ H₀) :
    ∃ CE : ℝ, 1 ≤ CE ∧
      ∀ {ι : Type*} [DecidableEq ι] (r : ℕ) (X P : ℝ)
        (GoodPrimes : Finset ι) (Np : ι → ℝ),
        2 ≤ r → 1 ≤ X → 0 < GoodPrimes.card →
        (∀ p ∈ GoodPrimes, Np p ≤
          (X ^ ((r : ℝ) - 1 / 48) * CE ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * 16 ^ r * X ^ (2 * r) * Real.log (2 * X) / P) /
            (((Nat.factorial r : ℕ) : ℝ) ^ 2)) →
        (1 / (GoodPrimes.card : ℝ)) * ∑ p ∈ GoodPrimes, Np p ≤
          (X ^ ((r : ℝ) - 1 / 48) * CE ^ (2 * r) * (2 * r : ℝ) ^ (2 * r) +
            (r : ℝ) * 16 ^ r * X ^ (2 * r) * Real.log (2 * X) / P) /
            (((Nat.factorial r : ℕ) : ℝ) ^ 2) :=
  EllipticCoverage.M3Final.prop_dyadic_nonpaired_collisions_unconditional H₀ hH₀

/-- **Paper Theorem 1.9 (prime density one from dyadic block counts).**

If the bad-prime proportion over dyadic blocks tends to `0`,
`blockBadCount E k / blockPrimeCount k → 0`, then the complement `Eᶜ` has
natural prime density one. This packages
`density_one_from_dyadic_energy_unconditional` from `DensityAndFactorialClose`. -/
theorem theorem_1_9_prime_density_one (E : Set ℕ)
    (hfreq : Filter.Tendsto (fun k : ℕ =>
      (EllipticCoverage.M3DensityAssembly.blockBadCount E k : ℝ) /
      (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ)) Filter.atTop
      (nhds 0)) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne Eᶜ :=
  EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional E hfreq

end EllipticCoverage.Final
