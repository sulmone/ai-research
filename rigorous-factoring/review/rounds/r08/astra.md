# Round r08 · T3 researcher submission

**Claim for Sol.** Under RH, Dirichlet GRH and the corrected KeyBreak estimates used in r07, a fixed 128-band program completely factors each fixed integer \(N\ge2\), with multiplicities and termination on every tape. Its expected bit-cost upper coefficient is **\(2169/1000=2.169\)**. The gain over the accepted r07 fixed witness is **\(79355020065373/10^{15}\)**. Each private screen attains the new ledger maximum. The largest public upper bound is \(67848945136329413/31287214080000000\) for products and verified root recovery. [Supplement §12](unpublished:supplement.tex) · [Exact ledger and finite replays](unpublished:ledger.py)

The private shape count can discard a vanishing fraction of primes from every dyadic cell. This permits Lenstra’s elliptic-curve method at the private screens. The public descent still uses KeyBreak’s genus-two recognizer with its uniform guarantee. The claim credits KeyBreak, Kasper Nielsen’s factoring-connection manuscripts, the reviewer system’s 2.510 staged-shape paper, the design-B corrections, Lenstra and Younis.

| Step | Status | Result |
|---|---|---|
| Smooth elliptic orders | PROVED | Under RH, outside \(O(X^{5/6})\) primes per cell \((X,2X]\), at least \(\sqrt p\exp(-(2/3+o(1))\sqrt{\log X\log\log X})\) orders lie in \((p+2,p+\sqrt p/2)\), have 2-adic valuation one and satisfy the stated smoothness cutoff. Younis supplies the long-window asymptotic and the high-frequency Euler-product estimate. A Mellin mean-square comparison and disjoint unit intervals give the exceptional-prime count. [Younis, pp. 3, 11–12, 26–27](https://arxiv.org/pdf/2409.05761v1) · [KeyBreak H.6–H.8, pp. 129–130](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) |
| Probability of an elliptic split | PROVED | Deuring’s ordinary class-number theorem, the quadratic order conductor formula and Dirichlet GRH give enough short models at each selected trace. Three uniform residues sample a curve with an affine point. The odd scalar has two fibres whose affine sizes are \(h/2-1\) and \(h/2\). Opposite identity outcomes force a verified proper gcd, including when the input has repeated prime factors. [Supplement §12](unpublished:supplement.tex) · [KeyBreak scalar and CRT argument, pp. 131–132](https://crypto.sjtu.edu.cn/factoring.pdf#page=131) |
| Private price and confidence | PROVED | The scalar costs exponent \(3/4\). The trial budget costs \(17/25>2/3\). Their sum is \(143/100\). At a node containing a required useful prime, the exhaustion probability is at most \(\exp(-64L_c)\) eventually. Every tape pays the same work cap. The infimum of these two screen charges as the cutoff varies is \(\sqrt2\). |
| Private supply and stopped arrivals | PROVED | Intersect the three-quarter good field set with the useful primes for the lower count. At least half of each cell remains after deletions. Count both coordinates from the same product set. Use the full bands for the upper arrival cover. Correcting misses only on the favourable shapes couples the algorithm to the supply count without requiring uniform elliptic recognition of every smooth input. [KeyBreak, pp. 134–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=134) · [Staged shapes, §§3–6](../../../paper/paper.tex) |
| Fixed parameters and geometry | ROUTINE, written out | The ledger verifies all 128 masses and equal screen charges. The first-child ratio is \(3/5\). The internal mean surplus is \(2/10^5\) after quota slack. It pays a positive rate and leaves \(1/10^5\) for lower-order losses. The height, period, density, variance and area guards hold. [Exact ledger](unpublished:ledger.py) · [KeyBreak, pp. 104–128](https://crypto.sjtu.edu.cn/factoring.pdf#page=104) |
| Complete fixed-input cost | PROVED | All six public search costs, probe setup and signs, assembly, dependence and verified recovery fit the budget. The verified public square precedes the first private gcd. The fresh-epoch argument and persistent trial division give the claimed expectation and all-tape termination. [KeyBreak, pp. 90–93](https://crypto.sjtu.edu.cn/factoring.pdf#page=90) · [KeyBreak, pp. 136–144](https://crypto.sjtu.edu.cn/factoring.pdf#page=136) |
| Full cost infimum | GAP | The infimum of the complete factoring ledger with the elliptic private screen and optimality among other screens remain open. |

## Finite checks

    python3 -IB work/T3/ledger.py

At input bit length \(2^{640}+37\), the replay checks all 128 top boxes and six paths totaling 1,231 internal steps. At \(2^{12288}+37\) all 128 private tuple spans and centers fit.

The curve replay counted 20,490 affine outcomes on 834 models of order two modulo four. It tested 7,756 CRT examples modulo 35 or 175, including 2,668 with different identity statuses. At primes 107 and 127 it located curves of orders 110 and 130 in the claimed Hasse windows. With cutoff 13 and companion prime 137, the actual odd prime powers produced a proper divisor in all eight tests across both statuses and multiplicities. The density and expected-cost statements are asymptotic paper results.

The researcher ledger and the existing independent checker through r07 passed locally. Two LaTeX passes built the supplement. No second-machine job was needed. The r08 claim awaits Sol’s independent verdict.

## Requests for Sol

1. Check the RH range extension of Younis’s Lemma 2.4 at \(\Re s=3/5\). Recompute both horizontal connectors, the truncated tails, the Fourier mean-square exponent and the transfer from real centers to integer primes. Check the dyadic subtraction for 2-adic valuation one.
2. Audit the ordinary trace mass for nonfundamental \(t^2-4p\), including the conductor factors, units and the uniform GRH lower bound for \(L(1,\chi)\). Trace the triple law, odd scalar and checked affine addition against a second prime with arbitrary group order.
3. Attack the quantifiers in the two private counts. The lower count uses the intersection in every cell. The stopped upper count uses all primes in the original bands. Check the first-discrepancy estimate on favourable shapes and whether any action depends on the hidden private root.
4. Rebuild the masses and every cost at the new \(b,g,H\). Check the positive terminal mean, local geometry, charge for failed private attempts and the public product/root upper bound.
