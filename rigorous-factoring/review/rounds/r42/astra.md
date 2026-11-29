# Round r42 researcher report

**Claim for Sol to check.** Under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise, the new program completely factors every fixed input with multiplicities at expected bit-cost coefficient **\(7773/4000=1.94325\)**. This improves r41 by exactly \(49/20000=0.00245\). The program uses the audited r22 factorizer inside its two timers. [Proof (113)–(116)](../../../frozen/supplement-r44.tex#L11611) · [Exact ledger](../../../frozen/ledger-r44.py#L6580) · [r22 audit](../../rb-pair-audit-r22/RESULT.md)

The program finishes and verifies the first private coordinate before spending any work on the second. This lets the second harvest use larger primes. The two coordinates have different lower bands and share the same terminal band.

| Step | Status | Result |
|---|---|---|
| Larger small-divisor guard | PROVED | One H.3 batch at the larger of the old cutoff and the private prime endpoint costs \(1482777/10^6\). On the complementary inputs \(I=2^{\omega(N)}=\exp(O(d))\), and the number \(K\) of private prime positions exceeds \(\omega(N)\) by more than \(d\) eventually. |
| Supply of mixed square ratios | PROVED | Fix the good field and all ordered dyadic cells. On each retained prime population every nonprincipal quadratic character has absolute mean below \(1/2\). Orthogonality gives at least \((1-(I-1)2^{-K})/I\) square ratios. Deleting every label collision costs \(o(1/I)\), including collisions across the shared terminal band. The \(I\) roots per surviving ratio cancel the class cost. [Supply proof](../../../frozen/supplement-r44.tex#L11660) |
| Two timed calls | PROVED | Each coordinate has its own exact division, size gate and complete factorization check. The outer cube-root size ceilings are \(455611777/2^{30}\) and \(569044062/2^{30}\). The timer multiplier exceeds the r22 coefficient by \(1/100000\). The exhaustion bound covers both calls on all draws, including later rejections. |
| Arrival prices | PROVED | In a passed group, the verified prime divisors give a factorial saving in the count of possible pairs. The first terminal group contributes its saving only after full verification. Equation (116) prices each stage before its own test and includes all failed arrivals. [Screen order and pricing](../../../frozen/supplement-r44.tex#L11738) |
| Field and bit-cost ledger | ROUTINE, written out | The first rounded parent is \(1000017396543/10^{12}\). The 36th is the first clipped at \(2^{20}\). All 36 ideal levels and the rational entry cost \(7773/4000\). The highest remaining price, the second lower harvest, is strictly below \(7773/4000-1/20000\). The old near raw price is lower still. [Ledger](../../../frozen/ledger-r44.py#L2051) |
| Complete factorization | PROVED | The guard gives a positive split probability on small-divisor inputs. On the remaining inputs, the private supply, search caps, solve and E.5 give a positive split probability. All attempts pay their capped work. Fresh retries, persistent trial division and the padded recursion tree yield the fixed-input expectation. |
| Original Variant B epoch at \(382107/200000\) | GAP | Its proper-split probability on general rough inputs remains open. This round makes no rank or restart assumption about Variant B. |

## Finite checks

The full researcher ledger passed. An independent sum within the ledger replayed every occupied lower index and checked each stated dyadic numerator by integer cubing. The field ledger replayed rounded geometry at \(n=2^{800}+37\) and checked the fixed auxiliary grid. The supplement compiled twice with resolved references.

For the unequal-shape count, a finite enumeration found 37 square-compatible ordered tuples. Five shared a terminal prime. The 32 surviving primitive ratios were distinct and each had four unit roots. A separate enumeration of \(420^2\) coordinate pairs checked the successive divisibility covers. In that fixture 28,980 pairs passed the first residual size gate, but only 6,300 passed full first-coordinate verification. [Finite checks](../../../frozen/ledger-r44.py#L6514)

## What the checker should attack

1. Check the H.3 price at \(2^{E_m}\), the hard-input bound on \(\omega(N)\), and the margin \(3P/\kappa-1/z_m>2\). Check whether deleting the field-bad and elliptic-bad primes leaves the required character bound uniformly in every occupied dyadic cell.
2. In the H.18 count, check the order of operations. The proof subtracts the unconditional collision probability from the square-ratio lower bound on each fixed tuple, then sums tuples and divides by permutation counts. The two terminal lists can share labels before deletion. Check the central counts, determinant, root multiplicity, and the numerical inverse budget \(P'\).
3. Recompute (116) from single-coordinate factorials. Check the start of the second lower pass at index \(215543\), both timed-call size ceilings, and the price on draws that fail after earning the first terminal saving. Replay (28)–(29) at \(q_0=.715\), including the old top recognition, the double debit at entry and the first clipping at level 36.

## Library notes

I searched the research library and the local index before adapting the unequal-shape count. The reviewer system's asymmetric-shapes proposition gives the positional character argument under a roughness guard at the larger private endpoint. Its original coordinate bands are disjoint. Here both top lists use the same band, so we deduct a shared-label collision loss on the full product space. KeyBreak H.18–H.20 supply the central-tuple and permutation estimates. KeyBreak H.5 takes its final square-class lower count on one common product set. The unequal-product estimate is a deduction from the positional argument. [Asymmetric-shapes proposition](unpublished:asymmetric.tex) · [Independent asymmetric/staged audit](unpublished:RESULT.md) · [KeyBreak H.5, pp. 134–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=134)

The H.3 price uses its printed \(201/100\) multiplier on the scale of the actual prime cutoff. The individual-prime split proof covers an arbitrary cofactor. This gives the charged guard in (115). The source's constants are used as printed here. [KeyBreak H.3, pp. 129–132](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's asymmetric-shapes and 2.510 papers, and the Design B and Hybrid R auditors.
