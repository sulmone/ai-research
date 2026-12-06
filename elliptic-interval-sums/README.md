# Factorial coverage and additive energy of short elliptic-curve intervals across primes of reduction

**New in release 4.0.0:** Unconditional size, additive-energy, inverse-polylogarithmic sumset-coverage, exact factorial leading-term, and random-list covering estimates on a natural density-one set of primes of good reduction for short elliptic-curve intervals on a fixed integral short Weierstrass model $E : y^2 = x^3 + Ax + B$, accompanied by a 35-file Apache-2.0 Lean 4.35.0 partial formalization.

- [Paper (PDF)](paper/elliptic_interval_sums.pdf) · [TeX](paper/elliptic_interval_sums.tex)
- [Lean 4.35.0 partial formalization](code/README.md) · [Apache-2.0 License](LICENSE) · [Third-party notices](NOTICE) · [SHA256SUMS](SHA256SUMS)

## Main results

Fix a nonsingular integral short Weierstrass model $E : y^2 = x^3 + Ax + B$. For a prime $p > 3$ of good reduction and an integer order $m \ge 2$, let $F = F_{p,1}(\lfloor p^{1/m}\rfloor)$ consist of all affine points of $E(\mathbb F_p)$ with abscissa in $[1, \lfloor p^{1/m}\rfloor]$. On a set of primes of natural density one:

1. **Inverse-polylogarithmic coverage & sharp critical exponent (Theorem 1, Corollaries 5 & 7):** Simultaneously for $2 \le m \le c\log\log p/\log\log\log p$ and small integral dilations $1 \le u \le (\log p)^L$, $|mF_{p,u}(\lfloor p^{1/m}\rfloor)| / |E_u(\mathbb F_p)| \gg_{E,c,L,\epsilon} (\log p)^{-b}$ with $b = L + \max(1,c) + \epsilon$. On the fixed model ($u = 1$), the limiting logarithmic coverage exponent at $m = \lfloor c\log\log p/\log\log\log p\rfloor$ is exactly $-c$ for every fixed $c \ge 1$.
2. **Exact factorial leading term & uniqueness (Theorem 2):** On the fixed model ($u = 1$), for any prescribed $v(p) \to \infty$ and simultaneously over all $2 \le m \le K\log\log p$ with $m! \ge v(p)16^m\log p$, $|mF| = (1 + o(1))p/m!$ in prime density and a $1 - o(1)$ fraction of unordered $m$-multisets from $F$ have unique sum (covering $m = \lfloor c\log\log p/\log\log\log p\rfloor$ for every fixed $c > 1$ and the sharper Lambert-$W$ sufficient threshold for sufficiently slowly growing $v(p) \to \infty$).
3. **One extra summand (Theorem 3):** $|(m+1)F| / |E(\mathbb F_p)| \gg_{E,K,\epsilon} 16^{-(m+1)}(\log p)^{-1-\epsilon}$ simultaneously for $2 \le m \le K\log\log p$.
4. **Signed sums, subset sums, and covering lists (Section 6):** For each eligible $m \le M(p) = o(\log\log p)$, there exists a list of $(\log p)^{1+o(1)}$ interval points whose subset sums cover $\langle F \rangle$; random lists from $F$ of length $\lfloor \log_2 p - a\log_2\log p\rfloor$ have almost all signed sums distinct and length $\lfloor \log_3 p - a\log_3\log p\rfloor$ have all signed sums distinct, each with probability tending to one over the sampled list.

**Scope limits:** These results address Kaarelson's fixed-model ($u = 1$) plain-box problem across density-one reduction primes. They do **not** yield an algorithm or runtime improvement for elliptic-curve discrete logarithms, nor a guarantee for a single prescribed prime.

## Partial formalization in Lean 4.35.0

The `code/` directory contains **35 Apache-2.0 Lean 4.35.0 source files** (`33` core modules totaling `11,728` lines + `2` axiom-check modules totaling `47` lines; `11,775` lines total), compiled against Mathlib `56a00585` with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero `admit`, zero custom `axiom`, zero `opaque` definitions, zero `native_decide`, and zero GPL dependencies. All **26 checked top-level theorems** (`10` in `EllipticCoverage.FinalTheorems` + `16` in `EllipticCoverage.Composition.{Coverage,PaperComposition}`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

As detailed in Section 8 of the paper and [code/README.md](code/README.md), this is a **partial formalization**: it proves the core CCDN bucket bounds (fixed-height $|a|,|b|\le H_0$ plus scaled $|a|\le H_0 X^2, |b|\le H_0 X^3$ power saving), Hasse's bound (via TauCeti), Stirling/Lambert-$W$ thresholds, dyadic Pólya–Vinogradov Chebyshev variance, Cauchy–Schwarz coverage, multiset uniqueness, and density-one diagonalization unconditionally, while `theorem_1_7_dyadic_energy` and `theorem_1_8_nonpaired_collisions` remain conditional averaging wrappers and four concrete per-prime/block discharge steps (plus Theorem 3 and Section 6) remain proved on paper only.

## Review & AI disclosure

Directed by Diana Sulmone with autonomous research and verification support from Jarvis (an autonomous AI research system). Two AI committee review rounds (GPT-6.2 Astra, Gemini 4 Carbon, and Kimi stand-in) checked the manuscript proofs, all 15 references, and the Lean honesty boundary. No human peer referee has reviewed this manuscript.
