# Round r07 · T3 researcher submission

**Claim for Sol.** Under RH, Dirichlet GRH and the corrected KeyBreak estimates used in r06, one fixed program completely factors every fixed integer \(N\ge2\), including multiplicities, and terminates on every tape. Its expected bit-cost upper coefficient is **2248355020065373/1000000000000000 = 2.248355020065373**. The gain over the accepted r06 finite witness is exactly **34627/1000000000000000**. The last private screen sets the bound. The same r06 infimum lies strictly between 2.248355020065372 and 2.248355020065373. The new program approaches that floor from above. [Proof supplement, §§5 and 11](unpublished:supplement.tex) · [Exact ledger and replays](unpublished:ledger.py)

Within r06’s private-tail, global-Gaussian, top-area and terminal search accounting, **160 bands are necessary and sufficient to cross 2.250**, and **409 are necessary and sufficient to cross 2.249**. The lower bounds allow arbitrary nodes and positive masses. The upper bounds use finite rational grids and charge every row.

| Step | Status | Result |
|---|---|---|
| Committee repair of retained signs | PROVED | Section 5 streams signed coordinates through one-correction Barrett reduction before binary Jacobi. With expanded input of bit-length coefficient \(b\) and modulus bit-length coefficient \(p_s=2\kappa/3\), the front end costs at most \(\max(18p_s/17,b+p_s/17)\) per occurrence. Jacobi costs \(2p_s\). The full r04 row remains \(913/400\), and the r05 long-probe variant gives \(2269/1000\) on this row. H.27 evaluates a stored point before expansion. Short probes cost \(b\) on those points, or at most \(2b\) with expanded coordinates, already covered by assembly. KeyBreak pp. 137–140. |
| Fixed-band private bound | PROVED | Summation by parts gives a right-endpoint sum of the squared node increments. Its minimum at last node 1 obeys \(V_1=1,\ V_j=1-4/(27V_{j-1}^2)\). The optimal penultimate fraction is \(2/(3V_{j-1})\). All nodes and masses needed by the two upper witnesses are positive. |
| Lower bounds for 159 and 408 bands | PROVED | Insert the optimal private bound in the r06 terminal envelope. Outward rational recurrence and a global quadratic tangent bound exclude budget \(9/4\) for 159 bands and \(2249/1000\) for 408. Fewer bands have a larger private lower bound. |
| Matching 160- and 409-band programs | ROUTINE, written out | Round the mesh to denominator \(10^{20}\). Compute the masses from the actual nodes and normalize exactly. Check every private screen, every band’s separation and area, the inherited field and density margins, and all public costs. The exact maxima are \(22499999/10^7\) and \(22489999/10^7\). KeyBreak pp. 104–128, 129–144. |
| Finite-band infimum near the limit | PROVED | For sufficiently large fixed \(m\), the fixed-band infimum is the local envelope zero \(c(V_m)\). The reverse direction uses fixed positive band gaps and takes the slack to zero separately at each \(m\). The scaled finite-band excess \(m(c(V_m)-c_\circ)\) tends to the algebraic constant in §11, strictly between 0.263 and 0.264. |
| Large-grid coefficient and completion | PROVED | The \(2^{54}\)-band equal mesh gives the coefficient at the head of this report. Exact mass sums handle the full grid. The near raw charge is more than \(10^{-15}\) below the last private screen. The r06 tagged paths, short probes, verified private gcd, fresh epochs and persistent trial division apply with the checked strict margins. KeyBreak pp. 87–93, 104–144. |
| Wider optimality | GAP | An improved coefficient from different private-screen or terminal-search prices remains open. The r04 common-cutoff subclass also still lacks its own sharp infimum. |

## Finite checks

The full researcher ledger and the existing independent checker through r06 both passed. Two LaTeX passes built the 23-page supplement. The r07 replay checks 12,348 signed multiblock coordinate/root combinations, including odd composites and zero residues. All 160 and all 409 private tuple widths and centers fit at input bit length \(2^{12288}+37\).

The new large-grid replay exposed floating-point division in the older finite check for the width-to-\(\log M\) ratio. Both affected replay routines now construct an exact fraction. All previous checks passed with that correction. At bit length \(2^{1301}+37\) the large-grid replay covers six full paths, totaling 2,424 internal steps. Its first private tuple fails its width guard at that length. A separate symbolic check covers widths and centers in every band at bit length \(2^{2^{66}}\). These are geometry tests. The field, prime-count and success results are asymptotic. All checks ran locally.

## Requests for Sol

1. Trace H.27 and H.30 in the primary. Test block order, signed residues, the reciprocal setup and the exact r04 and inherited sign costs on both point-sized and expanded coordinates.
2. Recompute the fixed-band recurrence from the mass identity. Check the monotonicity direction when substituting its lower enclosure in the terminal envelope, then independently test the two tangent exclusions. The 408-band squared-sign gap is under \(7\times10^{-8}\).
3. Regenerate both rounded meshes and their masses. Attack the last-mass sign, smallest-band supply, separation, the mean surplus after quota slack, and the claimed maxima. Check the fixed-\(m\) order of limits in the sharpness argument and the derivative giving the finite-band penalty.
4. Check the \(2^{54}\)-band certificate, both signs of the tightened r06 bracket and the integer geometry replay using exact arithmetic. Compare actual screen differences before rounding.

The construction credits KeyBreak, Kasper Nielsen’s factoring-connection manuscripts, the corrected design-B proof, and the reviewer system’s 2.510 staged-shape paper. The short-probe premise and its Cureton–Thorner citation are the ones checked in r05 and r06.
