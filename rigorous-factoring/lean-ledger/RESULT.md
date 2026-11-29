# Lean certificate for the r09 fine grid

**Lean proves that every one of the \(2^{44}\) private screens attains exactly \(21546302153/10^{10}=2.1546302153\).** Every other leading cost coefficient is strictly smaller. Shape draws are second, about \(4.46137\times10^{-14}\) below the screens. Near-base raw draws are third, about \(1.21533\times10^{-12}\) below. Lean proves the ordering even at these small gaps. [Main theorem](Ledger.lean) · [Exact values](values.tsv)

This completes the finite arithmetic for the fixed fine-grid witness in supplement lines 2108–2145. The analytic estimates that justify assigning these charges, the expected running time of the factoring algorithm, and the limiting optimum remain outside this theorem. The 512-band example has its own budget of 2.155. The Lean certificate concerns the fine grid named in the brief.

## What Lean proves

The source constants, the derived base and width, and every indexed band and mass use exact numbers. Summing the actual masses gives the required normalized moment of one. For every stage, Lean identifies the remaining mass with the finite sum from that stage through the last. The indexed identity then gives the same private charge at every stage. [Parameters and schedules](Ledger/Parameters.lean) · [Finite sums and band geometry](Ledger/Grid.lean)

The main theorem identifies the greatest element of the **real-valued** row range and characterizes all its maximizers. The two public recognition rows contain actual square roots. Lean brackets each root by squaring adjacent rationals on the frozen ledger’s decimal grid. It proves the upper charge dominates the real row. For every private band it proves that the square root in the price equals the rational grid coordinate. [Row formulas and radical bounds](Ledger/Rows.lean) · [Theorem statement](Ledger.lean)

Lean verifies the positive field, period, variance, density, quota, and elliptic trial margins. Every band has positive separation from the preceding band, including the first. The smallest own-area margin is about \(2.31234\times10^{-42}\). The mean has exactly \(2\xi\) left after quota slack and exactly \(\xi=10^{-16}\) after spending the chosen rate. The internal width and area inequalities hold under ceiling and floor at every active step, including the last. The inventory gives every fixed margin checked, its exact rational value, and the frozen supplement lines. [Margin inventory](MARGINS.md) · [Guard proofs](Ledger/Guards.lean)

## Coverage of the leading charges

| Operation | Certified charge or comparison | Supplement lines |
|---|---|---|
| Private screen at stage \(i\) | \(b+\xi+S_i/3+\tau w_i=c\), all \(1\le i\le m\) | 394–401, 1805–1819, 2124–2136 |
| Shape draws | \(c-\tau T/m<c\) | 2131–2135 |
| Raw draws, near, far, top | \(b+2\xi\) plus each of the three joint losses | 918–929, 959–969, 2134–2145 |
| Recognition, near, far, top | \(b+2\xi\) plus each point loss and its local test price | 951–969, 1985–1993, 2134–2143 |
| Admission | \(b+\xi\) | 399–402 |
| Trial division and field setup | \(b\) | 464–473 |
| Short-probe construction | \(0\) | 1036–1043, 1056–1067 |
| Retained signs and expanded-sign allowance | \(b\) and \(2b\) | 1062–1067, 2142–2143 |
| One sparse registration or sorting pass | \(b\) | 2027–2038 |
| Matrix assembly and sparse dependence | \(2b\) each | 472–476, 1071–1074, 2080–2085 |
| Expanded products and verified integral root | \(b+(18/17)b\) and \((1+18/17)b\), both \(35b/17\) | 2088–2105 |

Here \(S_i\) sums the remaining private masses. The three point losses, the three joint losses and the two recognition radicals are defined directly in the row file. Near recognition has zero leading test price. Rational tests at the base and the small-cutoff fallback also have zero leading test price per invocation. The enclosing draw or opportunity still pays its row charge. [Frozen supplement, lines 464–472, 951–969 and 1985–1993](../frozen/supplement-c2.15463.tex) · [Row definitions](Ledger/Rows.lean)

## Cross-check and proof boundary

**The exact diff found no arithmetic discrepancy with the frozen fine-grid ledger.** All 16 printed ledger labels matched. Lean reports products and root verification separately and adds an explicit sorting row. The comparison checks sorting against the independent audit’s sparse registration charge. The two recognition decimals differ slightly across the reference scripts because each uses a different outward rounding grid. [Row-by-row diff](DIFF.md) · [Independent audit](../review/rb-pair-audit-r09/RESULT.md)

The Python replays also exercise example paths and run the second checker’s floor calculation. These computations supply no Lean theorem about an effective input threshold, a common field, elliptic recognition success, sparse dependence recovery, or the infimum. The fixed exponent tests for the fine-grid tuple example have a separate Lean proof. [Guard proofs](Ledger/Guards.lean)

The main theorem reports exactly the three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. Build instructions and the recorded result are in BUILD.md. [Axiom output](AXIOMS.txt) · [Build instructions and input pins](unpublished:BUILD.md)

The r09 audit is the prior-work reference. [r09 audit](../review/rb-pair-audit-r09/RESULT.md)
