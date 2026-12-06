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
- **Common setup across all five results:** Fix any nonsingular integral short Weierstrass elliptic curve `E : y^2 = x^3 + A x + B` (`A, B ∈ ℤ`, `4 A^3 + 27 B^2 ≠ 0`). A prime `p` is *good* (`IsGoodPrime A B p`) when `p > 3` and `p ∤ 4 A^3 + 27 B^2`. A set of primes `S` has natural prime density `1` (`HasPrimeDensityOne S`) when `#{p ≤ N : p ∈ S} / π(N) → 1` as `N → ∞`. For a dilation `u ∈ ℕ` and interval height `X_p = ⌊p^(1/m)⌋`, let `E_u(𝔽_p)` be the dilated curve `y^2 = x^3 + A u^4 x + B u^6` over `𝔽_p`, let `F = F_{u, X_p} ⊆ E_u(𝔽_p)` (`dilatedIntervalPoints A B p u X_p`) be the affine nonsingular points whose `x`-coordinate lies in `{1, ..., X_p} mod p`, let `mF` be the `m`-fold sumset of `F`, and let `E_m(F) = ∑_{y ∈ mF} r_m(y)^2` (`additiveEnergy F m`) be its `m`-fold additive energy (counting ordered `m`-words with equal sum), with normalized energy `normalizedEnergy F m = E_m(F) / |F|^(2m)`. For unordered size-`r` multisets (`F.sym r`), `uniqueWordFraction F r` is the fraction of multisets in `F.sym r` whose sum is attained by no other multiset in `F.sym r`, and `uniqueMultisetTargetFraction F r` is the fraction of elements of the sumset `rF` admitting a unique unordered size-`r` multiset representation from `F`.

### Plain-Language Statement of the Five Comparator-Checked Theorems ([`comparator.json`](comparator.json))

Only **Theorem 1** varies the dilation `u ∈ [1, (log p)^L]`; **Results 2–5** all take the **undilated** curve `u = 1` (`E(𝔽_p)`).

1. **`EllipticCoverage.Challenge.theorem_main_unconditional` — Paper Theorem 1 (`thm:main`), uniform over summand count and dilation.**
   - **Hypotheses:** Fixed nonsingular `E : y^2 = x^3 + Ax + B` and real parameters `c > 0`, `L ≥ 0`, `ε > 0`; set `b := L + max(1, c) + ε`.
   - **Uniform range:** There exist a prime set `S` of natural density `1`, constants `C_size, C_en, C_cov > 0`, and a cutoff `P_0 ∈ ℕ` (depending only on `A, B, c, L, ε`) such that for every `p ∈ S` with `p ≥ P_0`, `p` is good for `E`, and **uniformly over all** `m ∈ ℕ` with `2 ≤ m ≤ c · log(log p) / log(log(log p))` and **all** dilations `u ∈ ℕ` with `1 ≤ u ≤ (log p)^L`, with `X_p = ⌊p^(1/m)⌋` and `F = F_{u, X_p}`:
     - Interval size: `||F| - X_p| ≤ C_size · X_p / (log p)^2`;
     - Additive energy: `E_m(F) ≤ C_en · p · (log p)^b`;
     - Sumset coverage: `|mF| / |E_u(𝔽_p)| ≥ C_cov · (log p)^(-b)`.

2. **`EllipticCoverage.Challenge.corollary_sharp_critical_exponent_unconditional` — Paper Corollary 11 (`cor:upper`), exact sharp critical exponent.**
   - **Hypotheses & critical scale:** Fixed nonsingular `E` and real `c ≥ 1`. Undilated curve (`u = 1`) at the single critical summand count `m = ⌊c · log(log p) / log(log(log p))⌋`, with `X_p = ⌊p^(1/m)⌋` and `F = F_{1, X_p}`.
   - **Conclusion (limit):** There exists a prime set `S` of natural density `1` such that for every `δ > 0`, all sufficiently large `p ∈ S` are good for `E` and satisfy
     `|log(|mF| / |E(𝔽_p)|) / log(log p) - (-c)| ≤ δ`.
     Hence `log(|mF| / |E(𝔽_p)|) / log(log p) → -c` along `S`, showing that the critical polylogarithmic exponent `-c` is sharp.

3. **`EllipticCoverage.Challenge.theorem_factorial_unconditional` — Paper Theorem 2 (`t:factorial`), exact factorial asymptotics and multiset uniqueness in two regimes.**
   - **Hypotheses:** Fixed nonsingular `E`, real `K > 0`, and any diverging function `v : ℕ → ℝ` (`v(p) → +∞`). Undilated curve (`u = 1`), `X_p = ⌊p^(1/m)⌋`, `F = F_{1, X_p}`.
   - **Conclusion:** There exists a prime set `S` of natural density `1` such that for every `η > 0`, there is `P_0 ∈ ℕ` such that every `p ∈ S` with `p ≥ P_0` is good for `E` and satisfies **two separate uniform regimes**:
     - *Full `m`-summand regime* (uniform over all `2 ≤ m ≤ K · log(log p)` satisfying the convergent factorial threshold `v(p) · 64^m · log(2p) ≤ m!`):
       (i) `||mF| / (|F|^m / m!) - 1| ≤ η`,
       (ii) `||mF| / (p / m!) - 1| ≤ η`,
       (iii) `uniqueWordFraction F m ≥ 1 - η` (unordered size-`m` multisets in `F.sym m` with unique sum), and
       (iv) `uniqueMultisetTargetFraction F m ≥ 1 - η` (elements of `mF` with a unique unordered size-`m` multiset representation).
     - *Separate `(m - 1)`-summand regime* (uniform over all `2 ≤ m ≤ K · log(log p)` with **no** factorial lower bound on `m!`, setting `r = m - 1` while keeping the same `m`-scale interval `X_p = ⌊p^(1/m)⌋`):
       (i) `||rF| / (|F|^r / r!) - 1| ≤ η` (no `p / r!` comparison since `|F|^(m-1) ≈ p^(1 - 1/m) = o(p)`),
       (ii) `uniqueWordFraction F r ≥ 1 - η`, and
       (iii) `uniqueMultisetTargetFraction F r ≥ 1 - η`.

4. **`EllipticCoverage.Challenge.corollary_factorial_critical_c_gt_one_unconditional` — Paper Theorem 2 `c > 1` critical specialization.**
   - **Hypotheses & scale:** Fixed nonsingular `E` and real `c > 1` (strictly above `1`, so `m!` automatically outgrows `64^m · log(2p)` without needing `v` or `K`). Undilated curve (`u = 1`) at the single critical summand count `m = ⌊c · log(log p) / log(log(log p))⌋`, `X_p = ⌊p^(1/m)⌋`, `F = F_{1, X_p}`.
   - **Conclusion:** There exists a prime set `S` of natural density `1` such that for every `η > 0`, all sufficiently large `p ∈ S` are good for `E` and satisfy all four full-`m` conclusions of Theorem 2: `||mF| / (|F|^m / m!) - 1| ≤ η`, `||mF| / (p / m!) - 1| ≤ η`, `uniqueWordFraction F m ≥ 1 - η`, and `uniqueMultisetTargetFraction F m ≥ 1 - η`.

5. **`EllipticCoverage.Challenge.theorem_extra_unconditional` — Paper Theorem 3 (`t:extra`), one extra summand `(m + 1)F`.**
   - **Hypotheses & uniform range:** Fixed nonsingular `E` and real parameters `K > 0`, `ε > 0`. Undilated curve (`u = 1`), taking **`m + 1` summands** from the `m`-scale interval `X_p = ⌊p^(1/m)⌋`, `F = F_{1, X_p}`.
   - **Conclusion:** There exist a prime set `S` of natural density `1`, constants `C_en, C_cov > 0`, and `P_0 ∈ ℕ` (depending only on `A, B, K, ε`) such that every `p ∈ S` with `p ≥ P_0` is good for `E` and, **uniformly over all** `m ∈ ℕ` with `2 ≤ m ≤ K · log(log p)`:
     - Normalized `(m + 1)`-fold additive energy: `p · normalizedEnergy F (m + 1) ≤ C_en · 16^(m + 1) · (log p)^(1 + ε)` (i.e., `p · E_{m+1}(F) / |F|^(2(m+1)) ≤ C_en · 16^(m+1) · (log p)^(1 + ε)`);
     - `(m + 1)`-fold sumset coverage: `|(m + 1)F| / |E(𝔽_p)| ≥ C_cov · 16^(-(m + 1)) · (log p)^(-(1 + ε))`.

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
