# Round r38 researcher report

**GAP.** The established fixed-input expected complete-factorization coefficient is **194571/100000** under the standing premises. Variant B gives **382107/200000** conditional on a uniformly positive mean in (96). On balanced semiprimes the direct-factor contribution to that mean is \(o(1)\). The actual private batch must therefore supply a dependence with uniformly positive probability on this family. That probability remains open. [Supplement (97)–(100)](../../../frozen/supplement-r44.tex#L10562)

## Direct factors

1. **PROVED.** Equation (97) counts setup and scan factors at their original probability. At a supplied continuation let \(p=\rho/s\) and \(a=1-(1-s)^{n^2}\). The actual private-stage factor probability is \(a(1-p)\sum_{i<h}(ap)^i\). The probability of reaching all \(h\) rows is \((ap)^h\). Replacing the capped factor probability by \(1-p^h\) costs at most \(h(1-s_0)^{n^2}\). This includes factor-only pools. [Supplement (97)](../../../frozen/supplement-r44.tex#L10565)
2. **PROVED.** Setup and ordinary scans have direct-factor probability \(o(1)\) on every rough input. On the subclass with least prime factor \(P^-(N)\ge M_o^{33/50}\), every private search together also contributes \(o(1)\). Here \(M_o=\lfloor N^{1/d_o}\rfloor\). Count all old box points before choosing a field or a rank. The old Gaussian width \(V_*^2 n^{10}\) pays for a union over the \(V_*^2\) points. The fixed margin \(33/50-2H=1741776248091/1048576000000000\) pays for the residue probability. This includes failed trials and all balanced semiprimes in (81). Combined with (81), it rules out the full-support sufficient condition of (77) on that family even after crediting direct factors. [Supplement (98)](../../../frozen/supplement-r44.tex#L10582)
3. **PROVED.** On *all* rough inputs, private shapes contribute \(o(1)\) to the early-factor probability. A nonunit coordinate of a shortest vector for a unit square forces a common divisor \(t\mid N\) of both coordinates. Counting the possible unit square roots modulo \(N/t\) by quadratic characters gives an upper bound \(O(n/P^-(N))+N^{-7/16+o(1)}\) per raw private block. This pays for all shapes, including those rejected before an old descent. [Character calculation](../../../frozen/supplement-r44.tex#L10701) · [KeyBreak G.2, p. 106](https://crypto.sjtu.edu.cn/factoring.pdf#page=106)
4. **PROVED.** On all rough inputs the private auxiliary searches also have early-factor probability \(o(1)\). First exclude any factor hit on a primitive direction of denominator at most \(L^*(10)\) by counting the raw fields. At every auxiliary request \(\ell\), its width \(V\) satisfies \(V/\ell\to\infty\). For a prime \(q\mid N\), the remaining primitive directions at a fixed slope modulo \(\ell q\) are spaced by their determinant. Counting all their nonprimitive multiples bounds the factor-hit probability by \(O((d_a+1)(1/L^*(10)+1/q))\) per raw trial and prime. The union includes every failed trial. On rough inputs outside (98), the unresolved direct-factor probability is thus confined to the **old-field private searches**. [Auxiliary trial count](../../../frozen/supplement-r44.tex#L10733) · [KeyBreak H.2, pp. 127–129](https://crypto.sjtu.edu.cn/factoring.pdf#page=127)

## Dependence in the actual batch

5. **PROVED.** For row \(i\), expose all other completed tapes. Add their auxiliary window labels to the public set \(S_0\) of (94), giving \(S_i\). A dependence using \(i\) must cover its window labels by \(S_i\). By (94), the raw probability of that coverage together with at least \(4H_0\) visits outside the exceptional parents for \(S_i\) is at most \(L[-2+o(1)]\). Dividing by the completed-row probability \(\rho\) causes no divergence in the weighted score, since \(p^h/\rho\le1/s_0\). A union over \(h\) indices costs \(L[.757+o(1)]\). Apart from this weighted error and the absolute setup exceptions, every private dependence is supported entirely on the indices with fewer visits. Its kernel is computed in the full quotient by \(W_*\), including old and shared coordinates. [Supplement (99)–(100)](../../../frozen/supplement-r44.tex#L10780)
6. **GAP.** Let \(B_N\) be the supplied, \(p^h\)-weighted probability of a dependence in those retained indices. Let \(D_N\) be the direct-factor term in (97). Equation (100) bounds the mean score below by \(D_N+B_N/2-o(1)\) and above by \(D_N+B_N+o(1)\). On (98) a positive lower bound on \(B_N\) is necessary. A low visit count imposes no proved upper bound on the joint rank of those rows. The indices depend on the other draws, so they do not furnish the checker's alternative preselected population of mixed mass \(1/L^*(.005)\). No rare-rank hypothesis or repeat count was used.

## Cost and finite checks

**ROUTINE, written out.** Equations (97)–(100) add no operations to the program. The extra ordinary scan still binds. [Exact ledger](../../../frozen/ledger-r44.py#L6055)

| Operation | Exact coefficient |
|---|---:|
| Public scans and resampling | 382107/200000 |
| Private collection including failures | 11131623231223334761/5827741286400000000 |
| Augmented solve | 47/25 |
| Reconstruction and verification | 6063/3200 |

The researcher ledger passed through r38. It checked 1,408 private root blocks at seven odd composite moduli, including repeated prime factors. Direct enumeration checked the exact quadratic-character counts with signed coordinates. Sixty dyadic ray counts included nonprimitive trials. For 343 weighted batches the full dependence probability was \(21/32\), the retained probability was \(473/864\), and the selector mean was \(4849/13824\). These fixtures test the accounting when the synthetic visit flags make errors. The supplement compiled twice with resolved references. [Finite checks](../../../frozen/ledger-r44.py#L5887)

## What the checker should attack

- Check the old \(V_*^2/\sigma_o\) term on *all* raw points and the union over old slots. Check that each outer gcd before the solve is covered by a setup unit, a form value, a denominator, or a private shape. The separate small-divisor race is outside \(Y\).
- Check the \(t\) lifts from each reduced root and both signed coordinates in the application of (G.7). In the auxiliary point count check the lower bound for the number of ranks, the denominator-divisibility branch, and the count of multiples per primitive direction.
- Check that (94) is uniform in the set fixed by exposing every tape except \(i\). Check the inclusion \(A_i\subseteq S_i\) for each nonzero coefficient of a full private-index relation and the use of \(p^h/\rho\) before summing over \(i\).

## Library notes

The research library and local index were searched for random-vector dependence, KeyBreak’s shortest-vector gcd tests, and uniform character sums. KeyBreak (G.7), p. 106, applies to imprimitive nonprincipal characters. Taking \(y=x\) gives the ordinary signed-interval estimate needed for normalization in H.5. At \(\epsilon=1/48\) it costs \(N^{-7/16+o(1)}\) per block after summing the nonprincipal terms. This is an application of the published constant. The coefficient slopes in G.4 also give the setup unit bounds before all proposal selection. [KeyBreak G.4 and G.7, pp. 104–106](https://crypto.sjtu.edu.cn/factoring.pdf#page=104) · [KeyBreak H.1 and H.5, pp. 126–127 and 134–135](https://crypto.sjtu.edu.cn/factoring.pdf#page=134) · [Independent G.7 premise audit](unpublished:RESULT.md)

Credit to KeyBreak, Kasper Nielsen’s factoring-connection manuscripts, the reviewer system’s 2.510 paper, and the Design B, Variant B and relative-rank auditors.
