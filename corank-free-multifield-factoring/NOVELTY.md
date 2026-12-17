# Prior-art and novelty record (`corank-free-multifield-factoring`)

## Closest prior work

1. **Buhler, Lenstra, and Pomerance (1993)** (*Factoring integers with the number field sieve*, LNM 1554, pp. 50–94):
   Established the heuristic single-polynomial GNFS complexity estimate $L_N[1/3, (64/9)^{1/3} + o(1)] \approx L_N[1/3, 1.9229994]$. Did not prove the smoothness and matrix-rank assumptions rigorously.
2. **Coppersmith (1993)** (*Modifications to the number field sieve*, J. Cryptology 6(3), 169–180):
   Introduced the multiple-polynomial "factorization factory" sharing a single linear rational polynomial across $L_N[1/3, \eta]$ algebraic number fields ($\eta \approx 0.1250$, per-field algebraic smoothness $L_N[1/3, a]$ with $a \approx 0.8259$, shared rational cutoff $L_N[1/3, b]$ with $b = \eta + a \approx 0.95094$), lowering the heuristic factoring exponent to $C_m = ((92 + 26\sqrt{13})/27)^{1/3} = 1.901883611864\dots$ Relies heuristically on both polynomial smoothness and dense cross-field $\mathbb{F}_2$ linear dependence across disjoint algebraic factor bases.
3. **Lee and Venkatesan (2018)** (*Rigorous analysis of a randomised number field sieve*, J. Number Theory 187, 92–159; `arXiv:1805.08873`):
   Analyzed rigorous parameter regimes and character-obstruction / smoothness trade-offs for randomized NFS variants under explicit analytic and rank hypotheses.
4. **Sulmone (November 2026, AI-assisted preprint produced with GPT-6.2 Astra)** (*Factoring every integer $N \ge 2$ in expected randomized bit time $L_N[1/3, 1.9431417]$ assuming RH, GRH for Dirichlet $L$-functions and the corrected KeyBreak estimates*, HexagonMath `hexagon:2611.01427v1`, unrefereed preprint):
   Proved a rigorous conditional expected bit bound of $L_N[1/3, 1.9431417 + o(1)]$ under RH, Dirichlet GRH, and corrected KeyBreak multilevel descent estimates, using staged private screening and strictly upper-triangular descent without an open matrix-rank hypothesis.
5. **Brown (December 2026)** (*Complete Integer Factorisation at the Heuristic Number Field Sieve Constant $L_N[1/3, (64/9)^{1/3}]$: An extension of KeyBreak's multilevel descent with a Lean 4 formalisation*, HexagonMath `hexagon:2612.02791v1`, unrefereed preprint crediting Section 3 of `hexagon:2611.01427v1`):
   Reached the single-field special-$\mathfrak{q}$ GNFS constant $L_N[1/3, (64/9)^{1/3} + o(1)] = L_N[1/3, 1.9229994\dots]$ assuming RH and Dirichlet GRH via single-field special-$\mathfrak{q}$ descent, upper-triangular high-prime elimination, Wiedemann's $\ge 7/8$ feasible-mark density, and quadratic class-group coin switching.
6. **Alpöge (2026) / `lsernau/grh-lean` (`72fead10`)** and **Cureton and Thorner (2026) (`hexagon:2610.00200v2`)**:
   Public Lean 4 formalizations of RH for $\zeta(s)$ and GRH for Dirichlet $L$-functions and of an unconditional Dedekind zero-free strip $\Re s > 31/32$ (unrefereed preprints).

## What appears new in this package

1. **Achieving Coppersmith's multiple-polynomial constant $C_m = ((92 + 26\sqrt{13})/27)^{1/3} = 1.9018836118648394\dots$ with zero bulk matrix-corank hypothesis:**
   Combines relaxed-rational Stage-2 single-field auxiliary descent ($1/B + 1/R_{\mathrm{aux}} \le \frac{9}{4}B^2$) with **one-pass ($M = 1$) bulk unary anchor peeling** on a Cartesian prime-denominator bulk strip evaluated across the universal Coppersmith shared-root pool $(\kappa_u, \eta_{\mathrm{copp}})$ ($a_0 = B - \eta_{\mathrm{copp}}$). Assigning each hit degree-$1$ algebraic prime ideal $\mathfrak{p} \in (L[a_0], L[a_1]]$ to its minimum rational-cofactor-$\operatorname{gpf}$ band and lazily instantiating only the $\le L[B + o(1)]$ odd-valuation unary anchor rows referenced by Stage-3 rational pivots preserves a **100% strictly upper-triangular $\mathbb{F}_2$ pivot block** while closing $100\%$ of the $(64/9)^{1/3} \to C_m$ gap in a single peeling pass assuming RH and primitive Dirichlet GRH together with the cited results of Cureton–Thorner, Brown, and Sulmone.
2. **Matching polynomial-sieve lower bound $C_m \le \max(2B_{\mathrm{col}}, 2e_{\mathrm{bulk}})$ with 4-coordinate uniqueness, unpeeled baseline $C_{\triangle} = 1.903812586\dots$, and deterministic high-girth dense-$\mathbb{F}_2$ zero-export obstructions:**
   Proves via homogeneous $(\mu_s^2, 1/\mu_s)$ rescaling that no degree-$1$-rational shared-root polynomial-sieve or arbitrary $M$-pass bulk-peeling schedule in our parameterization can beat $C_m$ (with equality uniquely at Coppersmith's tuple); establishes the exact depressed-cubic constant $C_{\triangle} = 1.903812586242\dots$ ($z_*^3 - 36z_* + 27 = 0$) and five-way optimality of the unpeeled ($M = 0$) architecture; and constructs explicit $2$-core, overlap-$\le 1$, arbitrary-girth-$2g$ ($2g \ge 6$) sparse $\mathbb{F}_2$ block matrices exporting zero shared vectors ($\operatorname{codim} W = V$).
3. **Non-maximal quadratic-order switch & 9-module Lean 4.35.0 formalization (`54/54` standard-axiom checks):**
   Machine-checks all exact constants, the $12$-step `1.9019` rational peeling schedule, arbitrary-$\varepsilon$ single-pass $< C_m + \varepsilon$ schedules, the global $C_m$ lower bound and uniqueness, the algebraic bounded-multiplicity threshold $E_{\mathrm{cap}}$, the $25$-step `1.9040` unpeeled schedule, the global $C_{\triangle}$ lower bound and five-way audit, the non-maximal $\mathbb{Z}[\sqrt{-3N}]$ switch (requiring zero mod-4 or mod-8 congruence normalization), and upper-triangular $\mathbb{F}_2$ pigeonhole (including pivot-representation uniqueness, $\ge 7/8$ feasible marks, and $\ge 1/2$ coin splits) in Lean 4.35.0 (`0` `sorry`).

## What is not new or remains open

- Shared-root multiple-polynomial pooling and the heuristic constant $C_m$ itself are due to Coppersmith (1993).
- Staged screening, special-$\mathfrak{q}$ lattice descent, sparse Wiedemann kernel sampling, and $2$-adic Hensel algebraic square-root extraction follow established NFS literature (`BLP93`, `LPP93`, `LPP02`, `LV18`, `Sul26`, `Bro26`).
- Beating $C_m$ itself would require leaving the degree-$1$-rational shared-root polynomial-sieve / bulk-peeling paradigm (Theorem 1.2(c)).
- Analytic smoothness, prime-GRH Parseval strip concentration, discrete-Gaussian Bézout sublattice equidistribution, Cureton–Thorner probe complexity, and Turing-machine bit compilation are proved in the manuscript rather than in Lean 4.35.0.
