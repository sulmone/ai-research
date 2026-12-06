# Elliptic Interval Sums — Lean 4.35.0 Unconditional Formalization

This directory contains the Apache-2.0 Lean 4.35.0 formalization accompanying
`elliptic_interval_sums.tex`. It consists of **67** `EllipticCoverage` Lean
files (**64** core production modules totaling **41,744 LOC**, plus **3**
`#print axioms` audit modules totaling **59 LOC**; **41,803 LOC** overall),
together with a 2-file `native_decide`-free standalone port of Chebyshev's
30-method (`PrimeNumberTheoremAnd/IEANTN/ChebyshevStandalone.lean` + shim,
753 LOC) and the 23-LOC `Submission/CubefreeBurgess.lean` wrapper (**70** Lean
files / **42,579 LOC** in total).

Every theorem in the 67-file `EllipticCoverage` closure compiles with
`-DautoImplicit=false` and `-DwarningAsError=true`, contains zero `sorry`,
`admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `implemented_by`, or
`@[extern]` declarations, and depends strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.

---

## Scope: What Is Proved Unconditionally in Lean 4

`EllipticCoverage/UnconditionalTheorems.lean` (`EllipticCoverage.Unconditional`)
closes **Theorems 1–3, Corollary 11, and the $c > 1$ critical factorial corollary** of the paper
**100% unconditionally end-to-end** (zero open discharge hypotheses):

1. **Paper Theorem 1 (`thm:main`) —
   `EllipticCoverage.Unconditional.theorem_main_unconditional`:**
   For any nonsingular integral short Weierstrass curve $E : y^2 = x^3 + Ax + B$
   ($4A^3 + 27B^2 \ne 0$) and any $c > 0$, $L \ge 0$, $\varepsilon > 0$, setting
   $b = L + \max(1, c) + \varepsilon$, there exists a natural-density-one set of
   primes $S$ on which simultaneously for all $2 \le m \le c \log\log p / \log\log\log p$
   and $1 \le u \le (\log p)^L$, the short interval $F = F_{p,u}(\lfloor p^{1/m}\rfloor)$
   satisfies the size estimate $|F| = X_p(1 + O((\log p)^{-2}))$, the additive
   energy bound $E_m(F) \le C_{\mathrm{en}}\, p (\log p)^b$, and the coverage
   lower bound $|mF| / |E_u(\mathbb F_p)| \ge C_{\mathrm{cov}} (\log p)^{-b}$.
2. **Paper Corollary (`cor:upper`) —
   `EllipticCoverage.Unconditional.corollary_sharp_critical_exponent_unconditional`:**
   For every $c \ge 1$, on a natural-density-one set of primes $S$ with $u = 1$
   and $m = \lfloor c \log\log p / \log\log\log p \rfloor$,
   $\log(|mF| / |E(\mathbb F_p)|) / \log\log p \to -c$.
3. **Paper Theorem 2 (`t:factorial`) —
   `EllipticCoverage.Unconditional.theorem_factorial_unconditional`:**
   For any $K > 0$ and any $v(p) \to \infty$, on a natural-density-one set of
   primes $S$ with $u = 1$, simultaneously over all $2 \le m \le K \log\log p$
   satisfying $m! \ge v(p)\, 64^m \log(2p)$, we have
   $|mF| = (1 + o(1)) |F|^m / m! = (1 + o(1)) p / m!$, and a $1 - o(1)$
   fraction of words and unordered $m$-multisets have unique sum; simultaneously
   for all $2 \le m \le K \log\log p$ at order $r = m - 1$,
   $|rF| = (1 + o(1)) |F|^r / r!$ with $1 - o(1)$ unique words and multiset
   targets.
4. **Paper Theorem 2 `c > 1` Critical Corollary —
   `EllipticCoverage.Unconditional.corollary_factorial_critical_c_gt_one_unconditional`:**
   For every $c > 1$, instantiating Theorem 2 at
   $m = \lfloor c \log\log p / \log\log\log p \rfloor$ gives
   $|mF| = (1 + o(1)) |F|^m / m! = (1 + o(1)) p / m!$ and $1 - o(1)$ unique
   words and multiset targets on a density-one prime set.
5. **Paper Theorem 3 (`t:extra`) —
   `EllipticCoverage.Unconditional.theorem_extra_unconditional`:**
   For any $K > 0$ and $\varepsilon > 0$, on a natural-density-one set of primes
   $S$ with $u = 1$, simultaneously over all $2 \le m \le K \log\log p$,
   $p \cdot e_{m+1}(F) \le C_{\mathrm{en}} 16^{m+1} (\log p)^{1+\varepsilon}$
   and $|(m+1)F| / |E(\mathbb F_p)| \ge C_{\mathrm{cov}} 16^{-(m+1)} (\log p)^{-(1+\varepsilon)}$.

### Key Architectural Highlights of the Mechanized Proof

- **Elementary Mazur-free uniform quadratic-field 2-primary torsion
  (`EllipticCoverage/M4Torsion/QbarQuadraticTorsion.lean` & `UniformBlockTorsion.lean`):**
  Rather than formalizing Mazur's rational torsion theorem or $p$-adic formal
  groups, we pick a single odd prime $\ell \nmid 4A^3 + 27B^2$, prove by direct
  valuation arithmetic on the Weierstrass duplication formula that the
  good-reduction map is injective on the $2$-primary torsion of $E(\mathbb Q(\sqrt{d}))$
  at any prime $\mathfrak p \mid \ell$ (giving uniform exponent
  $M_E = 2^{2\ell^2 + 1}$ independent of $d$), and combine this with
  multiquadratic Galois character orthogonality over $\overline{\mathbb Q}$ to
  construct `UniformBlockTorsionData A B` completely unconditionally.
- **Refined convergent threshold $64^m$ in `t:factorial`:**
  Formalization of the dyadic block union bound over $2 \le m \le K \log\log p$
  caught that summing $m \cdot 2^m \cdot 16^m / m!$ over arbitrarily slowly
  growing $v(p) \to \infty$ requires replacing $16^m$ with $64^m$ so that
  $\sum_m m \cdot 2^m \cdot 16^m / (v(p) 64^m) = O(1/v(p))$ converges
  geometrically for every $v(p) \to \infty$ while preserving all $c > 1$ and
  Lambert-$W$ corollaries unchanged.
- **Not formalized in Lean:** The probabilistic random-list covering and signed-sum
  applications of Section 6 (Theorem `thm:signed`, Corollary `cor:common`,
  Proposition `prop:allwords`) remain proved mathematically in the manuscript.

### Legacy Milestone 1–3 Checkpoints (Retained)

`EllipticCoverage.FinalTheorems` (`10` theorems in `FinalCheck.lean`) and
`EllipticCoverage.Composition.{Coverage,PaperComposition}` (`16` theorems in
`CompositionCheck.lean`) remain in the library and audited alongside the `5`
unconditional end-to-end paper theorems in `EllipticCoverage.UnconditionalCheck`
(**31** checked top-level theorems total, all strictly `[propext, Classical.choice, Quot.sound]`).

---

## Dependencies & Licensing

All files in this directory and all external dependencies are licensed under
**Apache-2.0** (see `LICENSE` and `NOTICE`). Zero GPL dependencies are used or
imported.

| Component | Upstream Repository & Pin | Licence |
| :--- | :--- | :--- |
| **Lean 4** | `leanprover/lean4:v4.35.0` | Apache-2.0 |
| **Mathlib 4** | `leanprover-community/mathlib4` @ `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0 |
| **`CCDN` + `ArithmeticHeights` + `Mertens`** | `jasondavies/ccdn-dimension-growth` @ `70b1c222cafbfd1631b8656b51a3f516b8768015` | Apache-2.0 |
| **`TauCeti` (`HasseBound`, `GoodReduction`, `VariableChange`, `Torsion.Structure`)** | `TauCetiProject/TauCeti` @ `f0db0fdb27211d37c49fc67c79c7c23115698d2f` (Lean 4.35.0 compat snapshot: `AxiomMath/LeanEval-solutions` @ `0d9be0a3aaad5d3c5479e7ea883224f9e040e07c`) | Apache-2.0 |
| **`Submission.CubefreeBurgess` + `DivisorBound`** | `SkidanovAlex/leaneval-deepseek` `linnik/` @ `896822d055dbaee35de1ca04cf46c2bf203000c9` | Apache-2.0 |
| **`IEANTN.Chebyshev` (vendored)** | Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` @ `471f10c8164d59ed782680c5cd5d884e632e43c9` | Apache-2.0 |

---

## Reproduction Instructions

Ensure `elan` is installed (the pinned toolchain `leanprover/lean4:v4.35.0` is
picked up automatically from `lean-toolchain`):

```bash
cd code

# Fetch pinned Mathlib cache (recommended before building dependencies)
lake exe cache get

# Build all 67 EllipticCoverage modules (including UnconditionalCheck, FinalCheck, CompositionCheck)
lake build

# Re-run the #print axioms audit on all 31 top-level theorems:
lake env lean EllipticCoverage/UnconditionalCheck.lean
lake env lean EllipticCoverage/FinalCheck.lean
lake env lean EllipticCoverage/CompositionCheck.lean
```

Each `#print axioms` line must report strictly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```
