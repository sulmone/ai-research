# Elliptic Interval Sums — Palomar Registry Submission (`elliptic-interval-sums` 4.0.0)

This repository packages the unconditional Lean 4.35.0 formalization of
**Factorial coverage and additive energy of short elliptic-curve intervals across primes of reduction**
(Diana Sulmone, with autonomous research and verification support from Jarvis;
[`sulmone/ai-research` Release 4.0.0](https://github.com/sulmone/ai-research/releases/tag/4.0.0),
DOI [`10.5281/zenodo.24670213`](https://doi.org/10.5281/zenodo.24670213))
for mechanical verification and registration on the Palomar Registry.

## Formalized Results & Comparator Boundary

- **Challenge surface:** [`EllipticCoverage/Challenge.lean`](EllipticCoverage/Challenge.lean) (`EllipticCoverage.Challenge`) imports only `Mathlib` and defines the elementary prime-density, short Weierstrass curve, dilated interval-point, sumset, additive-energy, and uniqueness notions needed to state all five paper theorems.
- **Solution surface:** `EllipticCoverage.Solution` closes all five Challenge statements unconditionally via [`EllipticCoverage/UnconditionalTheorems.lean`](EllipticCoverage/UnconditionalTheorems.lean) (`EllipticCoverage.Unconditional`).
- **Comparator configuration:** [`comparator.json`](comparator.json) checks:
  1. `EllipticCoverage.Challenge.theorem_main_unconditional` — Paper Theorem 1 (`thm:main`)
  2. `EllipticCoverage.Challenge.corollary_sharp_critical_exponent_unconditional` — Paper Corollary 11 (`cor:upper`)
  3. `EllipticCoverage.Challenge.theorem_factorial_unconditional` — Paper Theorem 2 (`t:factorial`, with refined convergent threshold `v(p) * 64^m * log(2p) <= m!` and `m - 1` regime)
  4. `EllipticCoverage.Challenge.corollary_factorial_critical_c_gt_one_unconditional` — Paper Theorem 2 `c > 1` critical corollary
  5. `EllipticCoverage.Challenge.theorem_extra_unconditional` — Paper Theorem 3 (`t:extra`)

All five theorems compile with `-DautoImplicit=false -DwarningAsError=true` and depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry` in the proof development, zero custom axioms, zero `native_decide`, and zero GPL dependencies.

## Scope & Honest Disclosure

- **Formalized in Lean 4:** Theorems 1–3, Corollary 11, and the `c > 1` critical factorial corollary unconditionally end-to-end on a natural-density-one set of good-reduction primes for a fixed integral short Weierstrass curve `E : y^2 = x^3 + Ax + B`.
- **Manuscript-only:** The Section 6 probabilistic random-list covering, subset-sum, and signed-sum applications (`thm:signed`, `cor:common`, `prop:allwords`) remain proved in the manuscript (`elliptic-interval-sums/paper/elliptic_interval_sums.pdf`) only.
- **Threshold note:** Formalizing the dyadic union bound in Theorem 2 required refining the factorial threshold from `16^m` to `v(p) * 64^m * log(2p) <= m!` so the dyadic error series converges geometrically for every `v(p) -> infinity` (leaving all `c > 1` and Lambert-W corollaries unchanged).

## Building & Checking Locally

```bash
lake build
lake env lean -DautoImplicit=false EllipticCoverage/Challenge.lean
```

## Licensing & Attribution

Released under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). Metadata is recorded in [`formalization.yaml`](formalization.yaml).
