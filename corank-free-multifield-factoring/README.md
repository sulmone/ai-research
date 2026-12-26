# `corank-free-multifield-factoring`: Unconditional Lean 4.36.0 Kernel-Verified Corank-Free Multi-Field Integer Factorization at Coppersmith's Constant $C_m = 1.901883612\dots$

**Paper (`v2` / Release `6.0.0`):** [`paper/paper.pdf`](paper/paper.pdf) (31 pages, compiled from [`paper/paper.tex`](paper/paper.tex); HexagonMath preprint [`hexagon:2612.03591v2`](https://hexagonmath.org/2612.03591))  
**Unconditional Lean 4.36.0 Turing-machine formalization (Palomar package):** [`palomar/`](palomar/) (`Challenge.lean`, `Solution.lean` proving `OneNorm.completeFactorisation`, `comparator.json`, `formalization.yaml`, `ReleaseAudit.lean`, `PalomarShapeAudit.lean`, and conditional/analytic/machine modules in [`palomar/src/`](palomar/src/); strictly `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `AGPL-3.0`, checked by `leanchecker`)  
**Standalone Lean 4.35.0 variational & schedule suite:** [`code/lean/`](code/lean/) ([`code/lean-toolchain`](code/lean-toolchain), [`code/lakefile.toml`](code/lakefile.toml); 9 modules, 54 `#print axioms` checks, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)  
**Finite diagnostics:** [`code/scripts/run_corank_free_experiments.py`](code/scripts/run_corank_free_experiments.py) and [`code/results/corank_free_experiments.json`](code/results/corank_free_experiments.json)  
**Multi-agent review & defense record:** Round 2 ([`review/CLAUDE-FABLE-V4-REVIEW.md`](review/CLAUDE-FABLE-V4-REVIEW.md), [`review/NEON-HIGH-V4-REVIEW.md`](review/NEON-HIGH-V4-REVIEW.md), [`review/DEEPSEEK-HIGH-V4-REVIEW.md`](review/DEEPSEEK-HIGH-V4-REVIEW.md), [`review/ASTRA-HIGH-V4-REVIEW.md`](review/ASTRA-HIGH-V4-REVIEW.md), [`review/DEFENSE-V4-REFEREES.md`](review/DEFENSE-V4-REFEREES.md)) and Round 1 ([`review/NEON-HIGH-REVIEW.md`](review/NEON-HIGH-REVIEW.md), [`review/DEEPSEEK-HIGH-REVIEW.md`](review/DEEPSEEK-HIGH-REVIEW.md), [`review/DEFENSE-REFEREES.md`](review/DEFENSE-REFEREES.md))  
**Verification log:** [`CHECKS.md`](CHECKS.md) · **Prior art:** [`NOVELTY.md`](NOVELTY.md) · **Credits:** [`AUTHORS.md`](AUTHORS.md)

---

## Summary of Main Results

Write $\ell(N) := (\log N)^{1/3}(\log\log N)^{2/3}$ and $L_N[1/3, c] := \exp(c\,\ell(N))$. With **zero** unproved bulk matrix-rank or random-hypergraph corank hypothesis, we prove—both as a self-contained analytic reduction in [`paper/paper.pdf`](paper/paper.pdf) from $\mathrm{RH}$ for $\zeta(s)$ and $\mathrm{GRH}$ for primitive Dirichlet $L$-functions $L(s, \chi)$ (together with Cureton–Thorner `hexagon:2610.00200v2`, Brown `hexagon:2612.02791v1`, and Sulmone `hexagon:2611.01427v1`) and as an **unconditional** end-to-end Lean 4.36.0 kernel-verified theorem `OneNorm.completeFactorisation` against standalone Mathlib-only [`palomar/Challenge.lean`](palomar/Challenge.lean) (composing our conditional closure with `grh-compact-436` / `lsernau/grh-lean` under `[propext, Classical.choice, Quot.sound]`)—that every integer $N \ge 2$ can be completely factored into primes by a single Las Vegas randomized Turing machine in expected bit complexity

$$L_N\!\left[\frac{1}{3},\, C_m + o(1)\right], \qquad C_m = \left(\frac{92 + 26\sqrt{13}}{27}\right)^{1/3} = 1.9018836118648394\dots,$$

achieving **Coppersmith's multiple-polynomial number-field sieve constant** and closing **$100.00\%$** of the gap below the single-field special-$\mathfrak{q}$ bound $(64/9)^{1/3} = 1.922999427076\dots$:

- **Two-mechanism corank-free progression ($100\%$ strictly upper-triangular $\mathbb{F}_2$ pivot block):**
  1. *Algebraic/rational cutoff decoupling ($M = 0$ baseline $C_{\triangle}$):* Relaxing Stage-2 single-field auxiliary rational cofactors from $L_N[1/3, B]$ to $L_N[1/3, R_{\mathrm{aux}}]$ ($1/B + 1/R_{\mathrm{aux}} \le \frac{9}{4}B^2$) and contracting $(L_N[1/3, B], L_N[1/3, R_{\mathrm{aux}}]]$ across a single shared-root pool ($\mu + a_0 = B$) reaches the depressed-cubic infimum $C_{\triangle} = 1.903812586242\dots$ ($z_*^3 - 36z_* + 27 = 0$, proved five-way optimal among unpeeled $M = 0$ schedules).
  2. *One-pass ($M = 1$) bulk unary anchor peeling with lazy minimum-$\operatorname{gpf}$ instantiation ($\to C_m$):* Scanning one Cartesian prime-denominator bulk strip of width $L_N[1/3, B]$ upfront across the universal Coppersmith shared-root pool $(\kappa_u, \eta_{\mathrm{copp}})$ ($a_0 = B - \eta_{\mathrm{copp}}$) harvests valuation-$1$ unary anchor rows up to $L_N[1/3, a_1(P_{j-1})]$, closing the remaining $C_{\triangle} - C_m = 0.001929$ gap in a **single** peeling pass while lazily instantiating only the $\le L_N[1/3, B + o(1)]$ odd-valuation referenced anchors in ascending minimum-$\operatorname{gpf}$ band order.
- **Constructive rational certificates & matching model lower bound:** Certifies an explicit $12$-step one-pass peeling ladder at $2B_{\mathrm{peel}} = 1.9019 < C_{\triangle}$ (`CoppersmithUnaryPeeling.lean`), constructs arbitrary-$\varepsilon$ single-pass schedules below $C_m + \varepsilon$, and proves the matching polynomial-sieve lower bound $C_m \le \max(2B_{\mathrm{col}}, 2e_{\mathrm{bulk}})$ with equality uniquely at $(b_{\mathrm{copp}}, b_{\mathrm{copp}}, \kappa_u, a_{\mathrm{copp}})$ (`global_polynomial_sieve_coppersmith_eq_iff`).

---

## Verification Boundary (Lean 4.36.0 End-to-End Closure + Lean 4.35.0 Suite vs. Paper Proofs)

- **End-to-end unconditional Lean 4.36.0 Las Vegas Turing-machine theorem (`palomar/`, `OneNorm.completeFactorisation`, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`, 0 `AGPL-3.0`):**
  - `palomar/Challenge.lean` & `palomar/Solution.lean` (`PalomarShapeAudit.lean`, `ReleaseAudit.lean`, `leanchecker Solution`): Certifies `OneNorm.completeFactorisation` at $C_m = ((92 + 26\sqrt{13})/27)^{1/3}$ against a standalone Mathlib-only multitape randomized Turing-machine problem specification with zero analytic premises, across two independent air-gapped Bubblewrap replays with matching `.olean` SHA-256s.
  - Formalizes Links 1–4 (`ParsevalPrimeStrip`, `Link1DeterminantPairs`, `Link1PrimeStripGRHGlue`, `BezoutSublatticeEquidist`, `DiscreteGaussianPoisson`, `Link23BezoutGaussianGlue`, `BoundedMultiplicitySmooth`, `PaleyZygmundBoosting`), Wide-first auxiliary erasure (Stage 2), two-pass odd-valuation Narrow grouped/rational peeling (two streaming tape passes implementing Stage 3's single-pass $M = 1$ unary-anchor and rational-band contraction), $64\times$ private screen oversampling (Stage 1), and cofinal public/private Turing-machine bit-cost ledgers (`Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional`), built above Brown's MIT-licensed single-field machine model with clean-room Apache-2.0 `ArcsBoundApache.lean` and composed with `grh-compact-436` (`Main.riemannHypothesis`, `GrhBridge436.primitiveDirichletGRH`). All `1,999` first-party closure, analytic-glue, and bridge Lean 4.36.0 sources (`1,973` closure modules = `928` replayed twice from source + `1,045` pre-audited base modules, plus `26` first-party base/bridge modules) are archived in [`palomar/src/`](palomar/src/).
- **Standalone Lean 4.35.0 variational, schedule, switch, and linear-algebra suite (`code/lean/*.lean`, 9 modules, 54 `#print axioms` checks, 0 `sorry`):**
  1. `CoppersmithConstants.lean` (`7` checks): Exact Coppersmith constants $(x_c, C_m, b_{\mathrm{copp}}, a_{\mathrm{copp}}, \eta_{\mathrm{copp}}, \kappa_u)$ and global variational uniqueness of $C_m$.
  2. `CoppersmithUnaryPeeling.lean` (`9` checks): Bounded-multiplicity rate algebraic characterization (`E_cap_nonbinding_iff`, `E_cap_strictly_improves_unpeeled`), global polynomial-sieve lower bound $C_m \le \max(2B_{\mathrm{col}}, 2e_{\mathrm{bulk}})$ and exact 4-coordinate uniqueness (`global_polynomial_sieve_coppersmith_eq_iff`), explicit $12$-step rational peeling schedule at $2B_{\mathrm{peel}} = 1.9019 < C_{\triangle}$, and arbitrary-$\varepsilon$ single-pass ($M = 1$) schedules $< C_m + \varepsilon$ reusing $(\kappa_u, \eta_{\mathrm{copp}})$ with Stage-1 rate $< 1.897$ and Stage-2 contraction slope $< 2/5$.
  3. `TenScreenSchedule.lean` (`4` checks): Stage-1 $10$-screen $\operatorname{Pic}(\mathbb{Z}[\sqrt{-3N}])$ + main-descent schedule ($< 1.896 < C_m$), continuous $(2/3)^{1/3}$ limit, and Minkowski degree-$2$ class-wrapper optimality.
  4. `NonMaximalSwitch.lean` (`5` checks): Non-maximal quadratic-order switch ideal square $U^2 = (u - 3v + 2\theta)$ in $\mathbb{Z}[\sqrt{-3N}]$ without any $N \bmod 4$ or $N \bmod 8$ congruence restriction, ratio sign-flip instantiation, deterministic CRT dichotomy, and multi-slot $\ge 1/2$ coin-splitting bijection.
  5. `CorankFreeConstant.lean` (`6` checks): Existence, uniqueness on $[-3, 3]$, and $7$-digit bounds for $z_*$; closed forms for $G(z_*), B_{\triangle}, C_{\triangle}, R_{\triangle}$; $>90\%$ gap-closure inequality; and double-root identity $24 z_*^2 z^2 (G(z_*) - G(z)) = (z - z_*)^2 (27 - 2 z_*^2 z)$.
  6. `RelaxedAuxiliaryTree.lean` (`7` checks): Stage-2 relaxed barrier $1/B + 1/R_{\mathrm{aux}} \le \frac{9}{4}B^2$, optimal $\delta_u^* = \frac{3}{2}B$, and Stage 1–2 rational feasibility at $2B_{\mathrm{sched}} = 1.904$.
  7. `MultiFieldRationalLadder.lean` (`3` checks): Global symmetric unpeeled lower bound $2B \ge C_{\triangle}$ and kernel-checked $25$-step unpeeled rational ladder at $2B_{\mathrm{sched}} = 1.904$.
  8. `CorankFreeOptimalityAudit.lean` (`7` checks): Exact Stage-2 slack, single-pool progress identity, arbitrary-$\varepsilon$ unpeeled schedules $< C_{\triangle} + \varepsilon$, asymmetric-budget lower bound $\max(2B_{\mathrm{col}}, B_{\mathrm{col}} + W_{\mathrm{piv}}) \ge C_{\triangle}$, and the four loss-model inequalities (ii)–(v) of Section 5.1.
  9. `UpperTriangularPigeonhole.lean` (`6` checks): Strictly upper-triangular pivot spanning, linear independence, and uniqueness (`upper_triangular_high_unique`) over $\mathbb{F}_2$, corank-free even-private pigeonhole, $|\mathrm{Bad}| \le d_{\mathrm{col}} + 1$ ($\ge 7/8$ feasible Wiedemann marks), and end-to-end $\ge 1/2$ coin-splitting guarantee.
- **Standalone paper proof not formalized in Lean (`paper/paper.tex`, Proposition 5.1):**
  - Proposition 5.1's negative dense-pooling $\mathbb{F}_2$ counterexamples (exact shared-dictionary codimension and high-girth zero-export / $\Theta(V/w)$ block constructions) are proved in Section 5.2 of the manuscript and are not needed by `OneNorm.completeFactorisation`.
- **Limits:** AI-produced, kernel-verified in Lean 4.36.0 + `leanchecker`, and AI-audited; **no human referee has peer-reviewed the prose manuscript, audited `Challenge.lean` for semantic fidelity to standard Turing-machine complexity definitions, or human-reviewed the upstream preprints (`Alp26`, `CT26`, `Bro26`, `Sul26`)**. Asymptotic complexity bound only; establishes no practical speed-up or cryptographic break at concrete key sizes.

---

## Reproducing the Checks

```bash
# 1. Re-run the deterministic 50-digit constants, 1.9019 peeling audit, lazy anchor trial, and F_2 corank suite
python3 -I code/scripts/run_corank_free_experiments.py

# 2. Build all 9 Lean 4.35.0 modules and print all 54 axiom footprints via Lake (or air-gapped ./offline.sh)
cd code && lake build

# 3. Rebuild the 31-page manuscript PDF (0 undefined references/citations)
cd ../paper && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```

## License

First-party code is licensed under Apache License 2.0 ([`LICENSE`](LICENSE)); portions of `palomar/` adapted from Adam Brown's `CompleteFactorisation20261216` carry the MIT License ([`palomar/LICENSE-MIT`](palomar/LICENSE-MIT)); manuscript files in `paper/` are under CC-BY-4.0. See [`NOTICE`](NOTICE) for full details.
