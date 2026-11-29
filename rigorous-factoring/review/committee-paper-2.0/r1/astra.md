**FIX FIRST.** The headline can stay at r08, \(2.169\). Make these edits before release.

- **r08, “Elliptic splits.”** Replace “with \(p+1-h\) points” with “of trace \(p+1-h\) and order \(h\).” The probability calculation also omits a factor. Each counted curve model contributes \(h-1\asymp p\) affine points. Multiply the model count by \(h-1\), sum over the selected orders, then divide by \(p^3\).
- **Title and review status.** Add “conditional” to the title. At the first r08 vote count, add “one seat conditions on (6).” The lower statuses are accurate. The r14 red team found no fatal error. Carbon accepted the recurrence, while Fable’s dissent still applies through r23. Guard (29) remains open from r19’s right witness onward. Both r18 and r19’s left witness avoid it.
- **r04.** Keep the Schönhage–Strassen repair. Delete the claimed inverse-denominator bit length. For nodes \(0,\ldots,m\), each Lagrange denominator divides \(m!\). The larger estimate describes the Vandermonde determinant.
- **Conditional section.** Replace “has about \(L[.84432]\) base-ideal columns” with “uses cutoff \(L[.84432]\).” Qualify r23’s record bound with “with probability \(1-o(1)\).” The retained-rank lower bound remains open. “Very likely fails” accurately describes \(C_\sigma\), and the test leaves (38) open.
- **Novelty and citations.** Scope “new” to this descent and “some rows must need no private screen” to the analyzed charges. The NFS comparison is appropriately qualified. Correct the cited authors to Ramarathnam Venkatesan and Aude Le Gluher. [Lee–Venkatesan](https://arxiv.org/abs/1805.08873) · [Le Gluher et al.](https://arxiv.org/abs/2007.02730)

### Next steps

- Audit guard (29) to settle which coefficients survive. First milestone: tabulate simultaneous moduli in KeyBreak G.4, G.33 and G.37.