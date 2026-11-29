# Open proofs and premises

**`sorry`: none.** A text search of the `.lean` files finds no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `opaque` or `unsafe`. [AXIOMS.txt](AXIOMS.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for every reported declaration.

**Premises of the top theorems** (`appendixA`, `theoremSix`, `h01_of_rh`, `h01_r44_of_rh` in [Six.lean](Six.lean)):

| Premise | Lean type | Statement | Status |
|---|---|---|---|
| `rh` | `RiemannHypothesis` (Mathlib) | Every nontrivial zero of ζ has real part 1/2. | Assumed. The paper's premise A1. |
| `weil` | `SixA1.WeilExplicitFormula` (A1Explicit.lean) | For real C² `g` with compact support in `[1,∞)` and real `t`: both zero series converge absolutely and `Σ Λ(n)/n g(log n) n^{−it} = ĝ(−it) − Σ_ρ m_ρ ĝ(ρ−1−it) − Σ_{m≥1} ĝ(−2m−1−it)`, with `ĝ(s) = ∫ g(u)e^{su} du`. | Unconditional theorem (a variant of Iwaniec–Kowalski, Thm 5.12, which is stated there in a symmetric form). Not proved in Lean here. |
| `zwc` | `SixA1.ZeroWindowCount` (A1Explicit.lean) | There is `C > 0` such that for every real `T` the zeros with `0 < β < 1`, `|γ − T| ≤ 1` are finitely many and their multiplicities sum to at most `C log(|T|+2)`. | Unconditional. Proved in Alpöge's Lean development (`GlobalTheory.ZeroWindow.count_zeros_window`); that code is not included (no licence). |

The premises enter only through `SixA1.zeroSumBound` (`zwc`), `SixA1.explicitFormulaRH` (`rh`, `weil`, `zwc`), `SixA1.a1_generic`, `Six.smoothedExplicitFormula` and `Six.a1_on_interval`. Every other step is proved without them. `cycleMiddleBound` and `lowFrequencyL1` take (A.1) itself (`A1 φ lo hi`) as a premise and are proved from it.

To remove `weil`, prove the explicit formula for C² compactly supported tests: Mellin inversion on Re s = 2, the Hadamard partial fractions for ξ′/ξ, exchange of the zero sum and the integral, the residues, and the digamma partial fractions for the trivial zeros. To remove `zwc`, prove the local zero count from Jensen's formula and a bound for ζ in a disc of fixed radius. Neither is specific to the paper.
