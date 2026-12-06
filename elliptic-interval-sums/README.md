# Factorial coverage and additive energy of short elliptic-curve intervals across primes of reduction

**New in release 4.0.0:** Unconditional size, additive-energy, inverse-polylogarithmic sumset-coverage, exact factorial leading-term, and random-list covering estimates on a natural density-one set of primes of good reduction for short elliptic-curve intervals on a fixed integral short Weierstrass model $E : y^2 = x^3 + Ax + B$, accompanied by a **100% unconditional end-to-end Apache-2.0 Lean 4.35.0 formalization** of Theorems 1–3, Corollary 11, and the $c > 1$ factorial corollary (`67` `EllipticCoverage` modules, `44,947` LOC, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, `0` sorry, `0` custom axioms, `0` GPL).

- [Paper (PDF)](paper/elliptic_interval_sums.pdf) · [TeX](paper/elliptic_interval_sums.tex)
- [Lean 4.35.0 formalization](code/README.md) · [Apache-2.0 License](LICENSE) · [Third-party notices](NOTICE) · [SHA256SUMS](SHA256SUMS)

## Main results

Fix a nonsingular integral short Weierstrass model $E : y^2 = x^3 + Ax + B$. For a prime $p > 3$ of good reduction and an integer order $m \ge 2$, let $F = F_{p,1}(\lfloor p^{1/m}\rfloor)$ consist of all affine points of $E(\mathbb F_p)$ with abscissa in $[1, \lfloor p^{1/m}\rfloor]$. On a set of primes of natural density one:

1. **Inverse-polylogarithmic coverage & sharp critical exponent (Theorem 1, Corollaries 9 & 11 — unconditionally formalized in Lean 4):** Simultaneously for $2 \le m \le c\log\log p/\log\log\log p$ and small integral dilations $1 \le u \le (\log p)^L$, $|mF_{p,u}(\lfloor p^{1/m}\rfloor)| / |E_u(\mathbb F_p)| \gg_{E,c,L,\epsilon} (\log p)^{-b}$ with $b = L + \max(1,c) + \epsilon$. On the fixed model ($u = 1$), the limiting logarithmic coverage exponent at $m = \lfloor c\log\log p/\log\log\log p\rfloor$ is exactly $-c$ for every fixed $c \ge 1$.
2. **Exact factorial leading term & uniqueness (Theorem 2 — unconditionally formalized in Lean 4):** On the fixed model ($u = 1$), for any prescribed $v(p) \to \infty$ and simultaneously over all $2 \le m \le K\log\log p$ with $m! \ge v(p)\,64^m\log(2p)$, $|mF| = (1 + o(1))|F|^m/m! = (1 + o(1))p/m!$ in prime density and a $1 - o(1)$ fraction of words and unordered $m$-multisets from $F$ have unique sum (covering $m = \lfloor c\log\log p/\log\log\log p\rfloor$ for every fixed $c > 1$ and the sharper Lambert-$W$ sufficient threshold for sufficiently slowly growing $v(p) \to \infty$).
3. **One extra summand (Theorem 3 — unconditionally formalized in Lean 4):** $|(m+1)F| / |E(\mathbb F_p)| \gg_{E,K,\epsilon} 16^{-(m+1)}(\log p)^{-1-\epsilon}$ simultaneously for $2 \le m \le K\log\log p$.
4. **Signed sums, subset sums, and covering lists (Section 6 — proved in manuscript):** For each eligible $m \le M(p) = o(\log\log p)$, there exists a list of $(\log p)^{1+o(1)}$ interval points whose subset sums cover $\langle F \rangle$; random lists from $F$ of length $\lfloor \log_2 p - a\log_2\log p\rfloor$ have almost all signed sums distinct and length $\lfloor \log_3 p - a\log_3\log p\rfloor$ have all signed sums distinct, each with probability tending to one over the sampled list.

**Scope limits:** These results address Kaarelson's fixed-model ($u = 1$) plain-box problem across density-one reduction primes. They do **not** yield an algorithm or runtime improvement for elliptic-curve discrete logarithms, nor a guarantee for a single prescribed prime.

## Unconditional formalization in Lean 4.35.0

The `code/` directory contains **67 Apache-2.0 `EllipticCoverage` Lean 4.35.0 source files** (`64` core modules totaling `44,888` lines + `3` axiom-check modules totaling `59` lines; `44,947` lines total; `70` Lean files / `45,723` lines including vendored `IEANTN.Chebyshev` and the `Submission.CubefreeBurgess` wrapper), compiled against Mathlib `56a00585` with `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero `admit`, zero custom `axiom`, zero `opaque` definitions, zero `native_decide`, and zero GPL dependencies.

All **5 unconditional end-to-end paper theorems** in `EllipticCoverage.Unconditional` (`theorem_main_unconditional`, `corollary_sharp_critical_exponent_unconditional`, `theorem_factorial_unconditional`, `corollary_factorial_critical_c_gt_one_unconditional`, `theorem_extra_unconditional`), together with the `26` Milestone 1–3 checkpoint theorems in `FinalCheck.lean` and `CompositionCheck.lean` (**31 checked top-level theorems total**), depend strictly on `[propext, Classical.choice, Quot.sound]`. As detailed in Section 8 of the paper and [code/README.md](code/README.md), the Section 6 random-list applications remain proved in the manuscript only.

## Review & AI disclosure

Directed by Diana Sulmone with autonomous research and verification support from Jarvis (an autonomous AI research system). Two AI committee review rounds (GPT-6.2 Astra, Gemini 4 Carbon, and Kimi stand-in) checked the manuscript proofs, all 15 references, and the Lean verification boundary. No human peer referee has reviewed this manuscript.
