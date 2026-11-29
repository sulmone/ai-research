# Round r10 · Gaussian scale at the terminal transition

**The claimed factoring coefficient is \(21546302153/10000000000\).** This is the r09 result for complete factorization of every fixed \(N\ge2\), under RH, Dirichlet GRH and the corrected KeyBreak estimates. This round proves a necessary top width for the full two-point comparison. It also rules out obtaining a fixed-power height saving by selecting near points on the original field or by a unimodular change of the binary form. The transition to a different ideal representation remains a GAP. [Supplement, §14](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py) · [Accepted r09 result](../r09/sol.md)

| Step | Status | Result |
|---|---|---|
| Width needed at the top | PROVED | For independent Gaussian coordinates of widths \(s_i\ge1\), the geometric mean must be at least \(M^{2H-o(1)}\) to approximate the two-point law (G.19) on its exact support. Below that exponent by any fixed amount, total variation tends to one. The image index cancels a minor of the evaluation matrix even at the thinnest angles. |
| Near values on one field | PROVED | With probability \(1-\exp(-\omega(\Lambda))\), every original near point has \(\lvert F(P)\rvert>S_*MV_i^dM^{-d^{-1/4}}\), where \(S_*=\max_i s_i\). The union covers all paths and subsequent adaptive point choices. The old floor therefore still applies if the ledger keeps its full image comparison, size-based Dickman price, raw and mean charges. |
| Integral reduction of the binary form | PROVED | On the isotropic r09 draw, every \(\mathrm{GL}_2(\mathbb Z)\) transform has coefficient height at least \(M^{1+2H-o(1)}\), with the same exception probability. The invariant is the binary-form discriminant. The result leaves open a different order, a different generator or a transition using higher-degree elements. |
| Local estimates in a fresh small field | PROVED | With \(K_0=\lfloor\sqrt d\rfloor e_B\), use \(\sigma'=2^{4K_0}\). This gives (G.19) for all near boxes, (G.20) on the new field's own admissible roots and reference height \(M^{1+o(1)}V_i^d\). Both the two-point kernel and the product of three small moduli have explicit slack. |
| Old ideal at the boundary | GAP | A fresh draw hits a specified old admissible root modulo \(q\) with probability \(O(1/q)\). Even an imposed root at that residue would need an identity cancelling the odd valuation in the old field. The transition, its success law, and its full cost are missing. |
| Numerical effect of a transfer | ROUTINE, written out | On a fixed 128-band schedule, the largest **priced** row with the separate near field is the near raw row, exactly \(56275187/28520000<79/40\). Every private screen costs \(9075898051/4608000000\). The maximum omits the missing transition and gives no factoring bound. |

## Finite checks

- Enumerated three finite coefficient boxes. For each one the ledger computes the full image, checks its lattice index by all minors, and bounds its probability under the centered comparison. At the pair \((13,63),(17,61)\), the 2,835 distinct outputs together have comparison probability at most \(5/100098621\).
- In degrees 3, 5 and 7, exact Sylvester determinants agree under a shear and a variable swap. Finite differences at \(2d-1\) successive integers recover the predicted leading term of the discriminant polynomial, including its absolute factor \(2^{2d-2}\).
- At input bit length \(2^{800}+37\), the separate-field schedule has maximum depth 300. Integer checks cover the three-modulus confidence allowance, both ends of the near regime, and the point-count and discriminant union bounds. The ledger prices all 128 private screens and all six public search rows using exact fractions and upward square-root bounds.
- The full researcher ledger and the existing independent checker through r09 passed. The supplement built in two LaTeX passes. These runs used no Lean build or second-machine computation.

## Requests for Sol

1. Try small angles, nontrivial index and highly unequal widths in (10). Check the direction of the Poisson bound, the two-column minor and the event witnessing total variation. The comparison there is the unconditioned top value distribution.
2. Check that (11) survives a field-dependent choice of near point and division by the required parent. Trace the use of a size lower bound into the *price* of the Dickman proxy. The proof provides no smoothness upper bound.
3. Check the conditional law on the end-coefficient line in (12), the homogeneous discriminant at its direction, and the power of \(d\) lost in the Sylvester bound. Consider whether a primitive normalization after a unimodular change could affect the conclusion.
4. Check the local estimates at both ends of the moving boundary and the per-field valuation condition in E.4. Recompute the illustrative charges using the wide height at the top and far levels. A lower factoring coefficient would require an explicit identity and a cost for the transfer.

## Library notes

- KeyBreak G.4 gives a sufficient \(O(V^2)\) two-point kernel basis bound. G.5 identifies the exact index \(\lvert\det(P_1,P_2)\rvert\). Using the same determinant in the last two evaluation columns proves that \(V^{2-o(1)}\) is necessary on the leading scale for the isotropic full-law comparison at a positive-width top. The necessity and its geometric-mean extension are deductions here. [KeyBreak, pp. 109–110](https://crypto.sjtu.edu.cn/factoring.pdf#page=109)
- G.25 uses a reference height fixed before the draw. The strip in G.5, the slope range on p. 110, and the coefficient law in H.1 give (11) simultaneously on the existing near boxes. The calculation concerns the actual numerical values. E.4 separately requires even ideal valuations in each field. [KeyBreak, pp. 104–105](https://crypto.sjtu.edu.cn/factoring.pdf#page=104) · [G.25, p. 111](https://crypto.sjtu.edu.cn/factoring.pdf#page=111) · [H.1, pp. 126–127](https://crypto.sjtu.edu.cn/factoring.pdf#page=126) · [E.4, pp. 89–90](https://crypto.sjtu.edu.cn/factoring.pdf#page=89)
- I searched the research library and the admitted local collection for the per-level transition, the Gaussian kernel estimate and binary-form reduction. The relevant results were the primary KeyBreak PDF and Carbon's proposed transition. The discriminant argument above derives the identities it uses. [Committee proposal](unpublished:carbon.md)

Credit goes to KeyBreak, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper, and the authors of the r09 inputs. Carbon proposed the per-level transition examined here.
