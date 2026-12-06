# Elliptic Interval Sums — Lean 4.35.0 Partial Formalization

This directory contains the Apache-2.0 Lean 4.35.0 formalization accompanying
`elliptic_interval_sums.tex`. It consists of **35** `EllipticCoverage` Lean
files (**33** core production modules totaling **11,728 LOC**, plus **2**
`#print axioms` audit modules totaling **47 LOC**; **11,775 LOC** overall),
together with a 1-file `native_decide`-free standalone port of Chebyshev's
30-method (`PrimeNumberTheoremAnd/IEANTN/ChebyshevStandalone.lean`, 750 LOC,
plus a 3-line re-export shim `PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean`).

Every theorem in the 35-file closure compiles with `-DautoImplicit=false` and
`-DwarningAsError=true`, contains zero `sorry`, `admit`, `axiom`, `opaque`,
`native_decide`, `unsafe`, `implemented_by`, or `@[extern]` declarations, and
depends strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.

---

## Scope: What Is Proved vs. Open

This is a **partial formalization** covering the core unconditional analytic,
algebraic, and combinatorial building blocks plus the finite-form
exponent-transfer and prime-density-one composition skeleton. It is **not** a
complete end-to-end formalization of `thm:main`, `t:factorial`, or `t:extra`.

### 1. Proved Unconditionally

- **Squareclass bucket & second-moment bounds
  (`EllipticCoverage.Final.theorem_1_1_elliptic_interval_coverage`):**
  uniform bound `|S| ≤ C₁ X^{1/2}` for all `d ≠ 0`; `δ = 1/48` saving
  `|S| ≤ C₂ X^{23/48}` for `|d| > X^{1/4}`; and second-moment bound
  `∑_d |S_d|^2 ≤ C₃ X^{3/2}` whenever `∑_d |S_d| ≤ 2 X`, `0 ∉ s`.
  (`BucketAndEnergyClose` also wires these bucket bounds into
  `char0_block_count_le_unconditional` and
  `char0_block_count_le_refined_unconditional`.)
- **Factorial, obstruction, and Lambert-`W` bounds
  (`theorem_1_2_factorial_diameter`, `theorem_1_3_obstruction_threshold`,
  `theorem_1_4_lambert_w_threshold`):**
  Stirling domination `16^m e^Λ ≤ m!` (`m ≥ m₀`), multiset obstruction `≤ 2`
  (`m ≥ 9`), and Lambert-`W` threshold `√(2πm) ≤ m! / (16^m e^Λ)`.
- **Dyadic size Chebyshev & Hasse bound
  (`theorem_1_5_size_chebyshev`, `theorem_1_5_bucket_variance_mean`,
  `theorem_1_6_hasse`):**
  unconditional Markov/Chebyshev concentration and mean-squared bound for
  `bucketCharSum` over `dyadicBlock P` (`P ≥ 400000`, using
  `IEANTN.Chebyshev.dyadic_prime_count_lower` and
  `M2SizeVarianceModel.curve_bucket_second_moment_le`), and Hasse's bound
  `|#affPts - p| ≤ 2√p` (via `TauCeti`).
- **Prime density-one transfer & diagonalization
  (`theorem_1_9_prime_density_one`, `block_fractions_to_density_one`,
  `diagonalized_finite_intersections`):**
  vanishing dyadic block bad-prime fraction implies natural prime density one
  (with Chebyshev's dyadic `π`-ratio discharged unconditionally), plus
  countable diagonalization over growing finite parameter sets.
- **Sumset combinatorics & finite-form exponent transfer
  (`EllipticCoverage.Composition.Coverage` and
  `EllipticCoverage.Composition.PaperComposition`):**
  `sumset_card_ge_of_collision_pairs`, `cs_coverage` (`|F|^{2m} ≤ |mF| · E_m(F)`),
  `card_mF_le_choose`, `card_mF_ge_choose_sub_collisions`,
  `coverage_lower_bound_finite`, `sixteen_pow_le_log_pow`, `m_log_m_le`,
  `coverage_lower_main_finite`, `coverage_upper_obstruction`,
  `factorial_two_sided_finite`, `union_bad_fraction_le`, and
  `good_fraction_of_union`.

### 2. Conditional Averaging Wrappers

- `theorem_1_7_dyadic_energy` and `theorem_1_8_nonpaired_collisions` existentially
  supply constants `D ≥ 1` and `CE ≥ 1` from the bucket constants and average
  uniform **hypothesized** per-prime energy / non-paired collision bounds over
  `GoodPrimes`. They do not derive those per-prime bounds from Semaev
  polynomials or bucket moments inside Lean.

### 3. Open Discharge Steps (Not Formalized in Lean)

1. **Per-prime energy discharge:** deriving
   `E_m(F_{p,u}(X_p)) ≤ C₀ · 16^m · (log p)^b` for good primes `p` on the fixed
   Weierstrass model from the bucket second moment and `u² ≤ X_p`.
2. **Per-prime size discharge:** deriving `|F_{p,u}(X_p)| ≥ X_p (1 - η)` from
   Chebyshev concentration, the square-root bridge from `bucketCharSum` to
   `intervalPointCount`, and Burgess-type character-sum input.
3. **Collision discharge (`t:factorial`):** deriving
   `#collisionPairs ≤ δ · choose(|F| + m - 1, m)` with `δ → 0` from non-paired
   collision bounds and same-multiplicity analysis.
4. **Block-level union-bound instantiation:** instantiating
   `union_bad_fraction_le` / `good_fraction_of_union` with concrete `(m, u)`
   exceptional sets and feeding into `block_fractions_to_density_one` and
   `diagonalized_finite_intersections`. (Stage 3 / `t:extra` is also not
   formalized.)

---

## Dependencies & Licensing

All files in this directory and all pinned external dependencies are licensed
under **Apache-2.0** (see `LICENSE` and `NOTICE`). Zero GPL dependencies are
used or imported.

| Component | Upstream Repository & Pin | Licence |
| :--- | :--- | :--- |
| **Lean 4** | `leanprover/lean4:v4.35.0` | Apache-2.0 |
| **Mathlib 4** | `leanprover-community/mathlib4` @ `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0 |
| **`CCDN` + `ArithmeticHeights` + `Mertens`** | `jasondavies/ccdn-dimension-growth` @ `70b1c222cafbfd1631b8656b51a3f516b8768015` | Apache-2.0 |
| **`TauCeti` (`HasseBound`)** | `TauCetiProject/TauCeti` @ `f0db0fdb27211d37c49fc67c79c7c23115698d2f` | Apache-2.0 |
| **`IEANTN.Chebyshev` (vendored)** | Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` @ `471f10c8164d59ed782680c5cd5d884e632e43c9` | Apache-2.0 |

> **Compatibility note on `TauCeti`:** `lakefile.toml` pins the upstream
> `TauCetiProject/TauCeti` commit `f0db0fdb27211d37c49fc67c79c7c23115698d2f`
> (originally targeting Lean `v4.34.0-rc2`). Our Lean `v4.35.0` / Mathlib
> `56a00585` verification build used the Apache-2.0 Lean 4.35.0 compatibility
> snapshot of the same `TauCeti` Hasse-bound closure published in
> `AxiomMath/LeanEval-solutions` at commit
> `0d9be0a3aaad5d3c5479e7ea883224f9e040e07c`.

---

## Reproduction Instructions

Ensure `elan` is installed (the pinned toolchain `leanprover/lean4:v4.35.0` is
picked up automatically from `lean-toolchain`):

```bash
cd code

# Fetch pinned Mathlib cache (recommended before building dependencies)
lake exe cache get

# Build all 35 EllipticCoverage modules (including FinalCheck and CompositionCheck)
lake build

# Re-run the #print axioms audit on all 26 top-level theorems
# (10 in FinalCheck.lean, 16 in CompositionCheck.lean):
lake env lean EllipticCoverage/FinalCheck.lean
lake env lean EllipticCoverage/CompositionCheck.lean
```

Each of the 26 `#print axioms` lines must report strictly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```
