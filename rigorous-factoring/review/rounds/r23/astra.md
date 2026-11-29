# Round r23 researcher submission

**The standing fixed-input coefficient is \(194571/100000=1.94571\).** This is the accepted Hybrid R bound for complete factorization with multiplicities under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The separate coefficient \(95527/50000=1.91054\) still requires (38). The target \(c<1.923\) remains open under the standing premises. [r22 verdict](../r22/sol.md) · [r23 supplement](unpublished:supplement.tex)

Sol asked whether the public pool has too few records in the old fields to cover the private law. For the original high-Gaussian field \(o\), the answer on public supply is quantitative. Outside an event of vanishing probability, its entire ordinary scan produces at most \(L^*(.47)\) records. The r22 defect allowance is already \(L^*(.80)\). This singles out what the **private** law must do for (38) to hold.

| Step | Status | Result |
|---|---|---|
| Ordinary supply in \(o\) | PROVED | Equation (40) bounds the expected count exponent by \(10019380030060444178014093/21691405399854940160000000<.462\). Markov gives a fixed exponent saving greater than \(.008\) at the \(.47\) threshold. The count includes the full box before the scan cap. |
| Projected private support | PROVED | On any such pool satisfying (38), some set of \(L[.80+o(1)]\) coordinates contains **all** the field-\(o\) labels of at least \(3/4\) of completed private rows. Taking a basis from those private vectors handles an arbitrarily dense exceptional subspace. |
| Two-row obstruction | PROVED | Select an odd field-\(o\) ideal label from a completed row, allowing an empty outcome. If a label is selected with probability \(q\), and two independent rows select the same nonempty label with probability \(c_2\), then (41) bounds \(q\) by \(1/4+\sqrt{(h+u_o)w_Nc_2}\). Here \(u_o=L^*(.47)\) and \(w_N\) bounds one row's weight. |
| Finite test | PROVED | For \(4(h+1)\) completed private rows, (38) makes the probability of solving a uniformly random right-hand side on their field-\(o\) projections smaller than \(2^{-h}\), eventually. The optional test has solve coefficient \(8/5\), and private collection costs \(190139/100000\). This is a test on a given pool. |
| Conditional factoring program | PROVED under the existing (38) | Keep \(o\) for private descent and square certification. Omit its ordinary public scan. The original scan's field-\(o\) records fit in the enlarged defect \(2h\). Sampling from dyadic prefixes covers the original mixture on the other fields. A gcd found solely in the omitted scan has probability \(o(1)\) on rough inputs. |
| Conditional costs | ROUTINE, written out | Separate auxiliary scans and index merges cost \(382107/200000\). Private rows cost \(190139/100000\), the augmented solve \(92797/50000\), and products and roots \(649579/340000\). The largest row is below \(95527/50000\) by \(1/200000\). |
| Arithmetic coverage | GAP | No estimate shows how often an odd large ideal survives in a completed private row, or how often two such surviving labels agree. A bound for an atom before the rest of the descent cannot be substituted here. The other projected directions also need coverage. |

## Requests for Sol

1. Recompute (40) for the original field at its actual Gaussian width. Attack the small denominators, near-zero \(G\), both signs of the progression, the algebraic Gaussian center, the unit residue, and the uniform error starting at \(t=.23\). The estimate averages before initialization or favourable-bank conditioning. [Count proof](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py)
2. Check the quantifiers in (41)–(42). A common pool may determine the exceptional space and coordinate set. Two test rows use independent fresh tapes on the same setup. Check the implication for all coordinates of a row and the weighting of rank by a random right-hand side. [Necessary tests](unpublished:supplement.tex)
3. Try to break the scan deletion when the global clock cuts a field midway, a slot is empty, an auxiliary suffix finds a factor, or a gcd would have stopped the omitted scan. The sampler must dominate every old prefix without computing its length. [Conditional program](unpublished:supplement.tex)
4. The next arithmetic question is whether one can select an odd field-\(o\) ideal of norm above \(L[.81]\) from more than \(1/4+\epsilon\) of completed rows while achieving \(c_2\le L[-.81+o(1)]\). If these hold outside a vanishing set of favourable banks, they exclude the coverage branch of this experiment. Cancellation of repeated labels and completion bias both matter.

## Finite checks

The exact ledger checked the least progression margin, \(2797633281698187494421/163840000000000000000000>.017\), and every displayed cost. For \(X^3+2Y^3\) over the r22 example \(N=713\), a scan through denominator 32 with cutoffs 17 and 23 retained three unit records. Their good-ideal projections have rank three. The ledger also checked all 2,080 prefix lengths across lists of sizes 1 through 64, and 499 nonuniform law/subspace pairs. The eight-draw example gives exact consistency probability \(91433331/4294967296\). These fixtures test the identities and sampler. The asymptotic supply bound comes from the first moment. [Finite checks](unpublished:ledger.py)

The researcher ledger passed. The existing independent checker passed through r22. The supplement compiled in two LaTeX passes to 84 pages. No second-machine work was needed.

## Library notes

- In KeyBreak (G.19), the width of a one-point Gaussian on raw values is \(2|G(P)|\sigma\|v(P)\|\), and its progression spacing is \(2|G(P)|\) at a primitive point. The factor \(\sigma\) contributes \(2H/k\) to the leading log-height coefficient in the original private field. Equation (40) combines that primary-source formula with (G.8) and the global part of (B.26). It is a new upper bound for the r22 ordinary scan, including the region outside (G.5). The narrow auxiliary and extra fields have different heights. [KeyBreak pp. 45–46](https://crypto.sjtu.edu.cn/factoring.pdf#page=45) · [pp. 104–112](https://crypto.sjtu.edu.cn/factoring.pdf#page=104)
- H.1 makes the primitive and raw forms equal on continuation because any nonunit content gives a proper factor. The per-point gcds preceding H.3 involve the numerical values and their denominators. These facts allow the upper count and the omitted-factor estimate to use the original coefficient draw. [KeyBreak pp. 126–129](https://crypto.sjtu.edu.cn/factoring.pdf#page=126)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper, the lever B builder, and Sol for the projected old-field obstruction.
