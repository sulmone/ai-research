-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage contributors.
Released under Apache-2.0 license.
-/
module

public import Mathlib

@[expose] public section

/-!
# Palomar Challenge Surface (`elliptic-interval-sums` 4.0.0)

Standalone challenge statements for the five unconditional end-to-end theorems of
*Factorial coverage and additive energy of short elliptic-curve intervals across primes
of reduction*. This module imports only `Mathlib` and defines the elementary curve,
interval, sumset, energy, and prime-density notions needed to state all five results.
-/

namespace EllipticCoverage.Challenge

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-! ## Natural prime density -/

/-- The finset of primes in `[1, N]`. -/
noncomputable def primeUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

/-- The primes in `[1, N]` that belong to `S`. -/
noncomputable def primesInUpTo (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (primeUpTo N).filter (fun p => p ∈ S)

/-- The natural density of `S` inside the primes is one. -/
noncomputable def HasPrimeDensityOne (S : Set ℕ) : Prop :=
  Filter.Tendsto (fun N => ((primesInUpTo S N).card : ℝ) / ((primeUpTo N).card : ℝ))
    Filter.atTop (nhds 1)

/-! ## Short Weierstrass models and interval point sets -/

/-- A prime `p` is good for the integer model `y² = x³ + A x + B` when `p > 3` and `p` does not
divide the discriminant `4 A³ + 27 B²`. -/
def IsGoodPrime (A B : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ¬ (p : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2)

/-- Short Weierstrass model `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrass (p : ℕ) (a b : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The short Weierstrass curve `y² = x³ + a x + b` over `ZMod p`. -/
def shortWeierstrassMod (p : ℕ) (a b : ℤ) : WeierstrassCurve.Affine (ZMod p) :=
  shortWeierstrass p (a : ZMod p) (b : ZMod p)

/-- A prime modulus is a nonzero natural, as an instance. -/
instance factPrimeNeZero (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A `Fintype` instance for the affine points, transported from `nonsingularPointEquiv`. -/
noncomputable instance instFintypePoint (p : ℕ) [NeZero p] (a b : ℤ) :
    Fintype (shortWeierstrassMod p a b).Point :=
  letI : Fintype (WithZero {xy : ZMod p × ZMod p //
      (shortWeierstrassMod p a b).Nonsingular xy.1 xy.2}) :=
    show Fintype (Option _) from inferInstance
  Fintype.ofEquiv _ (WeierstrassCurve.Affine.nonsingularPointEquiv (shortWeierstrassMod p a b)).symm

/-- Affine nonsingular points whose `x`-coordinate is one of `1, ..., Y` modulo `p`. -/
noncomputable def intervalPoints (p : ℕ) [Fact p.Prime] (a b : ℤ) (Y : ℕ) :
    Finset (shortWeierstrassMod p a b).Point := by
  classical
  exact (Finset.Icc (1 : ℤ) (Y : ℤ)).biUnion fun x =>
    ((Finset.univ.filter fun y : ZMod p =>
        (shortWeierstrassMod p a b).Nonsingular (x : ZMod p) y).attach).image
      fun y => WeierstrassCurve.Affine.Point.some (x : ZMod p) y.1
        (Finset.mem_filter.mp y.2).2

/-- The dilated curve `y² = x³ + A u⁴ x + B u⁶` over `ZMod p`, restricted to `x ∈ {1, ..., Y}`. -/
noncomputable def dilatedIntervalPoints (A B : ℤ) (p : ℕ) [Fact p.Prime] (u Y : ℕ) :
    Finset (shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point :=
  intervalPoints p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y

/-! ## Sumsets, additive energy, and uniqueness fractions -/

/-- The set of ordered `m`-words with entries in `F`. -/
def words {G : Type*} [AddCommMonoid G] [DecidableEq G] (F : Finset G) (m : ℕ) :
    Finset (Fin m → G) :=
  Fintype.piFinset (fun _ => F)

/-- The `m`-fold sumset of `F`. -/
def mF {G : Type*} [AddCommMonoid G] [DecidableEq G] (F : Finset G) (m : ℕ) : Finset G :=
  (words F m).image (fun t => ∑ i, t i)

/-- The number of ordered `m`-words from `F` summing to `y`. -/
def fiberCard {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) (y : G) : ℕ :=
  (words F m).filter (fun t => ∑ i, t i = y) |>.card

/-- The `m`-fold additive energy of a finite set, defined via representation counts. -/
noncomputable def additiveEnergy {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : ℕ :=
  ∑ y ∈ mF F m, (fiberCard F m y) ^ 2

/-- The additive energy normalised by `|F| ^ (2m)`. -/
noncomputable def normalizedEnergy {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : ℝ :=
  (additiveEnergy F m : ℝ) / ((F.card : ℝ) ^ (2 * m))

/-- The fraction of unordered `r`-multisets from `F` whose sum is unique among such multisets. -/
noncomputable def uniqueWordFraction {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : ℝ :=
  (((F.sym r).filter fun s : Sym G r =>
      ((F.sym r).filter fun t : Sym G r => (t : Multiset G).sum = (s : Multiset G).sum).card = 1).card : ℝ) /
    ((F.sym r).card : ℝ)

/-- The `m`-fold sumset `mF`, realized via size-`m` multisets supported in `F`. -/
def mSumset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (m : ℕ) : Finset G :=
  (F.sym m).image (fun s : Sym G m => (s : Multiset G).sum)

/-- The multisets whose sum has exactly one representation in `F.sym r`. -/
noncomputable def globallyUniqueMultisets {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (F : Finset G) (r : ℕ) : Finset (Sym G r) :=
  (F.sym r).filter fun s : Sym G r =>
    ((F.sym r).filter fun t : Sym G r =>
      (t : Multiset G).sum = (s : Multiset G).sum).card = 1

/-- The fraction of elements of `mSumset F r` with one unordered multiset representation. -/
noncomputable def uniqueMultisetTargetFraction {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (F : Finset G) (r : ℕ) : ℝ :=
  ((globallyUniqueMultisets F r).card : ℝ) / ((mSumset F r).card : ℝ)

/-! ## Challenge theorem statements

Throughout all five theorems below, `E : y² = x³ + A x + B` is a fixed nonsingular integral
short Weierstrass elliptic curve (`4 A³ + 27 B² ≠ 0`). Only Theorem 1 (`theorem_main_unconditional`)
varies a dilation `u ∈ [1, (log p)^L]` on the dilated curve `E_u : y² = x³ + A u⁴ x + B u⁶`;
all four remaining theorems specialize to the undilated curve `u = 1` (`E(𝔽_p)`).
-/

/-- **Paper Theorem 1 (`thm:main`), unconditional: uniform interval size, additive energy, and
inverse-polylogarithmic coverage across summand counts and dilations.**

Fix a nonsingular integral short Weierstrass curve `E : y² = x³ + A x + B` (`4 A³ + 27 B² ≠ 0`)
and parameters `c > 0`, `L ≥ 0`, `ε > 0`, and set `b := L + max 1 c + ε`. Then there exist a set
`S` of primes of natural prime density `1`, constants `C_size, C_en, C_cov > 0`, and a cutoff
`P₀ ∈ ℕ` (all depending only on `A, B, c, L, ε`) such that every `p ∈ S` with `p ≥ P₀` is a
good-reduction prime for `E` (`p > 3`, `p ∤ 4 A³ + 27 B²`) and, **uniformly** over all summand
counts `m ∈ ℕ` with `2 ≤ m ≤ c · log(log p) / log(log(log p))` and all dilations `u ∈ ℕ` with
`1 ≤ u ≤ (log p)^L`, writing `X_p = ⌊p^(1/m)⌋` and `F = dilatedIntervalPoints A B p u X_p`:
1. **Interval size:** `||F| - X_p| ≤ C_size · X_p / (log p)²`.
2. **Additive energy:** `E_m(F) ≤ C_en · p · (log p)^b`.
3. **Coverage:** `|mF| / |E_u(𝔽_p)| ≥ C_cov · (log p)^(-b)`. -/
theorem theorem_main_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (c L ε : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hε : 0 < ε) :
    let b : ℝ := L + max 1 c + ε
    ∃ S : Set ℕ, HasPrimeDensityOne S ∧
      ∃ C_size C_en C_cov : ℝ, 0 < C_size ∧ 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        IsGoodPrime A B p ∧
        ∀ m u : ℕ, 2 ≤ m →
          (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
          1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := dilatedIntervalPoints A B p u Xp
          |((F.card : ℝ) - (Xp : ℝ))| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 ∧
          (additiveEnergy F m : ℝ) ≤ C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ b ∧
          C_cov * (Real.log (p : ℝ)) ^ (-b) ≤
            ((mF F m).card : ℝ) /
              (Fintype.card
                (shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
  sorry

/-- **Paper Corollary 11 (`cor:upper`), unconditional: exact sharp critical exponent `-c`.**

Fix a nonsingular integral short Weierstrass curve `E : y² = x³ + A x + B` and a real parameter
`c ≥ 1`. On the undilated curve (`u = 1`) at the single critical summand scale
`m = ⌊c · log(log p) / log(log(log p))⌋`, with `X_p = ⌊p^(1/m)⌋` and `F = intervalPoints p A B X_p`,
there exists a prime set `S` of natural density `1` such that for every `δ > 0`, all sufficiently
large `p ∈ S` are good-reduction primes for `E` and satisfy
`|log(|mF| / |E(𝔽_p)|) / log(log p) - (-c)| ≤ δ`.
Thus the normalized log-coverage converges along `S` to the exact critical limit `-c`. -/
theorem corollary_sharp_critical_exponent_unconditional (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (c : ℝ) (hc : 1 ≤ c) :
    ∃ S : Set ℕ, HasPrimeDensityOne S ∧
      ∀ δ : ℝ, 0 < δ → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := dilatedIntervalPoints A B p 1 Xp
        |Real.log (((mF F m).card : ℝ) /
            (Fintype.card (shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) - (-c)| ≤ δ := by
  sorry

/-- **Paper Theorem 2 (`t:factorial`), unconditional: exact factorial sumset asymptotics and
unordered-multiset uniqueness in both the thresholded `m`-summand regime and the unthresholded
`(m - 1)`-summand regime.**

Fix a nonsingular integral curve `E : y² = x³ + A x + B`, a real constant `K > 0`, and any
diverging function `v : ℕ → ℝ` (`v(p) → +∞` as `p → ∞`). On the undilated curve (`u = 1`),
there exists a prime set `S` of natural density `1` such that for every `η > 0`, there is a
cutoff `P₀ ∈ ℕ` such that every `p ∈ S` with `p ≥ P₀` is good for `E` and satisfies two uniform
asymptotic regimes (each with `X_p = ⌊p^(1/m)⌋` and `F = intervalPoints p A B X_p`):
1. **Full `m`-summand regime** (uniform over all `2 ≤ m ≤ K · log(log p)` satisfying the
   convergent factorial threshold `v(p) · 64^m · log(2p) ≤ m!`):
   - `||mF| / (|F|^m / m!) - 1| ≤ η` and `||mF| / (p / m!) - 1| ≤ η`;
   - `uniqueWordFraction F m ≥ 1 - η` (at least `1 - η` of size-`m` unordered multisets in
     `F.sym m` have a sum uniquely achieved by that multiset);
   - `uniqueMultisetTargetFraction F m ≥ 1 - η` (at least `1 - η` of elements in `mF` have a
     unique unordered size-`m` multiset representation from `F`).
2. **Separate `(m - 1)`-summand regime** (uniform over all `2 ≤ m ≤ K · log(log p)` with **no**
   factorial lower bound on `m!`, setting `r = m - 1` while keeping `X_p = ⌊p^(1/m)⌋`):
   - `||rF| / (|F|^r / r!) - 1| ≤ η` (here `|F|^(m-1) ≈ p^(1 - 1/m) = o(p)`, so there is no
     `p / r!` comparison);
   - `uniqueWordFraction F r ≥ 1 - η` and `uniqueMultisetTargetFraction F r ≥ 1 - η`. -/
theorem theorem_factorial_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K : ℝ) (hK : 0 < K) (v : ℕ → ℝ) (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    ∃ S : Set ℕ, HasPrimeDensityOne S ∧
      (∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        IsGoodPrime A B p ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          v p * (64 : ℝ) ^ m * Real.log (2 * (p : ℝ)) ≤ (Nat.factorial m : ℝ) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := dilatedIntervalPoints A B p 1 Xp
          |(((mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          |(((mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
          1 - η ≤ uniqueWordFraction F m ∧
          1 - η ≤ uniqueMultisetTargetFraction F m) ∧
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := dilatedIntervalPoints A B p 1 Xp
          let r := m - 1
          |(((mF F r).card : ℝ) / ((F.card : ℝ) ^ r / (Nat.factorial r : ℝ))) - 1| ≤ η ∧
          1 - η ≤ uniqueWordFraction F r ∧
          1 - η ≤ uniqueMultisetTargetFraction F r)) := by
  sorry

/-- **Paper Theorem 2 `c > 1` Critical Corollary, unconditional: specialization of the full
`m`-summand factorial asymptotics and multiset uniqueness at the critical scale.**

Fix a nonsingular integral curve `E : y² = x³ + A x + B` and a real parameter `c > 1` (strictly
greater than `1`, so `m!` outgrows `64^m · log(2p)` automatically). On the undilated curve
(`u = 1`) at the single critical summand count `m = ⌊c · log(log p) / log(log(log p))⌋`, with
`X_p = ⌊p^(1/m)⌋` and `F = intervalPoints p A B X_p`, there exists a prime set `S` of natural
density `1` such that for every `η > 0`, all sufficiently large `p ∈ S` are good for `E` and
satisfy all four full-`m` conclusions of Theorem 2:
`||mF| / (|F|^m / m!) - 1| ≤ η`, `||mF| / (p / m!) - 1| ≤ η`,
`uniqueWordFraction F m ≥ 1 - η`, and `uniqueMultisetTargetFraction F m ≥ 1 - η`. -/
theorem corollary_factorial_critical_c_gt_one_unconditional (A B : ℤ)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (c : ℝ) (hc : 1 < c) :
    ∃ S : Set ℕ, HasPrimeDensityOne S ∧
      ∀ η : ℝ, 0 < η → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_ : Fact p.Prime),
        IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := dilatedIntervalPoints A B p 1 Xp
        |(((mF F m).card : ℝ) / ((F.card : ℝ) ^ m / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        |(((mF F m).card : ℝ) / ((p : ℝ) / (Nat.factorial m : ℝ))) - 1| ≤ η ∧
        1 - η ≤ uniqueWordFraction F m ∧
        1 - η ≤ uniqueMultisetTargetFraction F m := by
  sorry

/-- **Paper Theorem 3 (`t:extra`), unconditional: normalized additive energy and coverage with
one extra summand (`(m + 1)F`).**

Fix a nonsingular integral curve `E : y² = x³ + A x + B` and real parameters `K > 0`, `ε > 0`.
There exist a prime set `S` of natural density `1`, constants `C_en, C_cov > 0`, and a cutoff
`P₀ ∈ ℕ` (depending only on `A, B, K, ε`) such that every `p ∈ S` with `p ≥ P₀` is good for `E`
and, on the undilated curve (`u = 1`) **uniformly** over all `m ∈ ℕ` with `2 ≤ m ≤ K · log(log p)`
(taking `m + 1` summands from the `m`-scale interval `X_p = ⌊p^(1/m)⌋`, `F = intervalPoints p A B X_p`):
1. **Normalized `(m + 1)`-fold additive energy:**
   `p · (E_{m+1}(F) / |F|^(2(m+1))) ≤ C_en · 16^(m+1) · (log p)^(1 + ε)`.
2. **`(m + 1)`-fold sumset coverage:**
   `|(m + 1)F| / |E(𝔽_p)| ≥ C_cov · 16^(-(m+1)) · (log p)^(-(1 + ε))`. -/
theorem theorem_extra_unconditional (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ S : Set ℕ, HasPrimeDensityOne S ∧
      ∃ C_en C_cov : ℝ, 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        IsGoodPrime A B p ∧
        ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := dilatedIntervalPoints A B p 1 Xp
          (p : ℝ) * normalizedEnergy F (m + 1) ≤
            C_en * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) ∧
          C_cov * (16 : ℝ) ^ (-(m + 1 : ℤ)) * (Real.log (p : ℝ)) ^ (-(1 + ε)) ≤
            ((mF F (m + 1)).card : ℝ) /
              (Fintype.card (shortWeierstrassMod p A B).Point : ℝ) := by
  sorry

end EllipticCoverage.Challenge
