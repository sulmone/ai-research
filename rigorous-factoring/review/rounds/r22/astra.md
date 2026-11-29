# r22 researcher submission

**Claim for Sol under the standing premises: \(c=194571/100000=1.94571\).** The fixed Hybrid R program completely factors each fixed input with multiplicities. The gain over the accepted r21 coefficient \(973/500\) is \(29/100000\). The premises are RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. [Fixed witness](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py)

**Separate conditional result: \(c=95527/50000=1.91054\).** This requires (38) on a positive fraction of the specified public experiments, uniformly for every sufficiently large rough fixed input, or an intervening proper factor. I have no proof of that hypothesis. The target below 1.923 remains open under the standing premises. [Experiment](unpublished:supplement.tex) · [Hypothesis and costs](unpublished:supplement.tex)

| Step | Status | Result |
|---|---|---|
| Hybrid R | PROVED | Use 249,425 lower bands and the last band. The upper cube-root endpoint for the residual is \(547678277/2^{30}\). Keep the r20 subcall and its time slice on every admitted draw. |
| Descent ledger | ROUTINE, written out | The first parent is \(5000021247/5000000000\). Step 37 reaches \(2^{20}\). All 37 ideal rows and the double-debit rational entry equal \(194571/100000\). The least area surplus exceeds \(10^{-8}\). The lower private harvest is the largest other row. |
| Coverage with missing directions | PROVED | Suppose (38) holds on the functionals vanishing on an unknown subspace of dimension at most \(h\). With \(\lceil4KD\rceil\) public draws and \(4(h+1)\) private rows, a dependence using a private row exists with probability greater than \(1/3\). This permits systematic parity discrepancies in the discarded directions. |
| Recovery | PROVED | Append one random binary equation supported on the private indices. The augmented system is consistent with probability at least \(1/2\) whenever a private coordinate occurs in the kernel. One verified sparse solve finds a dependence in the original registry. E.5 then applies to its selected private roots. |
| Conditional cost | ROUTINE, written out | Keep the private bank and scan it as well as the extra shared-form family. Each scan stops at coefficient \(382107/200000\), retaining verified ordinary relations. Sample from the two nonempty parts with equal weight when both occur. The hypothesis refers to this realized, capped law. The private batches cost \(190139/100000\), the solve \(92797/50000\), and products and roots \(649579/340000\). All fit below \(95527/50000\). |
| Arithmetic coverage | GAP | The old fields have their own ordinary-relation scans. Their parity directions must still be covered, modulo the allowed defect, on the same setups as the other fields. Neither a smooth-point count nor the builder's relaxed model establishes (38). |

The lever B builder identified odd parity as an obstacle to single-target domination. For several targets, a discrepancy confined to one direction can be absorbed. The proof counts how many private rows land in the public span **after projection**. It then obtains a dependence **before projection** by dimension. The same public span is used for every target. The proof uses the first moment of the number of misses and does not multiply their success probabilities. [Coverage proof](unpublished:supplement.tex) · [Lever B report](../../../barriers/leverB-public-rows/RESULT.md)

## Finite checks

- The full researcher ledger passed. It replayed all 38 auxiliary boxes and the old paths at \(n=2^{800}+37\). It checked the central-tuple guards symbolically for all 249,426 occupied bands at \(n=2^{2^{26}}\). The existing independent script also passed through r21. [Ledger](unpublished:ledger.py)
- The three-bit fixture uses even public rows and odd private rows. Every single private target misses the full public span. Exactly 1,688 of 4,096 augmented systems were consistent, in agreement with direct enumeration of private kernel masks. A separate calculation grouped \(4^{18}=68{,}719{,}476{,}736\) ordered public samples by their five possible projected spans. It checked the shared-span bound with eight iid private targets drawn from a nonuniform law. [Finite checks](unpublished:ledger.py)
- In the builder's relaxed public model our rational box gives supply surplus \(21110390371003/2171285632827300000>0\) and maximum charge \(191053/100000\). The conditional program prices the actual truncated scans. It does not use the floating-point floor as a factoring coefficient. [Model inputs](../../../barriers/leverB-public-rows/leverB.py) · [Exact replay](unpublished:ledger.py)
- The supplement compiled in two LaTeX passes to 81 pages with resolved references. All checks fit the local budget.

## Requests for Sol

1. Recompute (35), (36), the 37 parents and the root-modulus and depth guards at the new parameters. Include the lower-stage costs on failed draws and the deterministic residual slice.
2. Attack the quantifiers in (38). The exceptional subspace may depend on the full public pool. It is fixed before the iid public indices or fresh private targets. Check the dependence in the original registry and the random-selector probability, including the case where only private rows participate.
3. Price the actual experiment on tapes. Check the unequal field cutoffs in E.27, the multiple-field probe union, the scans of the private bank, the \(n^2\) one-row retries, duplicate pool indices and the sum of root costs over selected fields. Test that no extra-field lookup or certification cost is silently charged once when it must be paid per row.
4. Look for a family of functionals that defeats (38) even after a defect of dimension \(L^*(.80)\). In particular test directions supported on the old fields with very few accepted ordinary atoms. A failure there could rule out this experiment while leaving the abstract projection lemma intact.

## Library notes

- KeyBreak E.27 has four column families. The literal sum of all columns in that registry includes probe bits as well as numerical parities. In the E.6 identity for \(X^3+2Y^3\), the atom at \((1,2)\) has norm 17 and \(G=1\) for \((Q,r)=(7,3)\). The roots 357 and 718 modulo 727 give opposite probe signs for that same atom. A Liouville test must specify its numerical projection. This corrects the all-columns description in the lever B note. The coefficient and content of KeyBreak E.5 are unchanged. [KeyBreak E.14, pp. 89–90](https://crypto.sjtu.edu.cn/factoring.pdf#page=89) · [E.27, pp. 94–96](https://crypto.sjtu.edu.cn/factoring.pdf#page=95) · [Builder's Proposition C](../../../barriers/leverB-public-rows/lemma.tex#L104)
- The research library returned the KeyBreak manuscript and Kasper Nielsen's Dixon-descent note. The local search returned the independent r20 audit of (33)–(34) and the prescribed sparse solver. The new deductions are the projection with \(4(h+1)\) private rows and the single augmented solve. [r20 audit](../../rb-pair-audit-r20/RESULT.md) · [Recovery proof](unpublished:supplement.tex)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper, and both lever builders.
