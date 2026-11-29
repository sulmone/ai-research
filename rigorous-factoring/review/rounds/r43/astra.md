# Round r43 researcher report

**Claim for Sol to check.** Under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise, the expected bit-cost coefficient for complete factorization of every fixed input is **\(38863/20000=1.94315\)**. The gain over the independently accepted r42 coefficient is exactly \(1/10000\). This is a fixed witness. The optimal coefficient is open. [Proof (117)–(119)](../../../frozen/supplement-r44.tex#L11873) · [Exact r43 ledger](../../../frozen/ledger-r44.py#L6659) · [Independent r42 audit](../../rb-pair-audit-r42/RESULT.md)

The square root stays private. Its public square determines a lattice search in a rectangle. The numerator gets \(435337/10^6\) of the bit budget, the denominator \(564663/10^6\). The algorithm finishes the numerator before it screens the denominator. The two size limits change the timer prices while their product preserves the count of useful draws.

| Step | Status | Result |
|---|---|---|
| Recover the ordered ratio | PROVED | Scale the lattice axes by \(X_2,X_1\). A counted vector has squared length at most \(2(X_1X_2)^2\). Every independent vector has determinant with it of absolute value at least \(NX_1X_2\). Primitivity gives uniqueness up to sign. The public size, sign and gcd checks precede the first paid harvest. |
| Allocate the prime groups | PROVED | The allocations on side \(j\) sum to \(s_j\). With \(a_{ji}\) its share of the full input logarithm, each group gets \(\lfloor a_{ji}L_j/s_j\rfloor\) bits. The count divided by \(d\) tends to \(a_{ji}/z_i=3p_{ji}/\kappa\), giving factorial coefficient \(p_{ji}\). Both coordinates together retain at least \(n-6-2m\) allocated bits. |
| Count the useful private blocks | PROVED | The H.3 batch costs \(7414689/5000000\). On hard inputs \(3P/\kappa-1/z_m>2\). After both elliptic deletions every retained cell has character mean of magnitude at most \(5/11+o(1)\). Subtract all repeated labels on each ordered product space, then cancel the square-class loss using the roots of each recovered ratio. |
| Count rejected draws and time both calls | PROVED | The divisor count uses \(\lfloor X_1/D_1\rfloor\lfloor X_2/D_2\rfloor\). Equation (117) bounds its volume on arbitrary fields. The size gates precede the r42 calls. The upper cube-root numerators are \(435971433\) and \(569953169\) over \(2^{30}\). The timer multiplier exceeds r42 by \(1/100000\). |
| Field and cost checks | ROUTINE, written out | All 36 auxiliary ideal levels and the rational entry attain \(38863/20000\). The next largest charge is the second residual, exactly \(893139415465061059536399992763884381/459636810853649745130291200000000000<C-8/10^6\). The old top G.17 surplus exceeds \(3/10^6\) in log-\(M\) units. |
| Fixed-input conclusion | PROVED | Every full verified pair needs \(K=O(d)\) top requests. The rectangular search only reads the released square. The old bank and capped searches supply the rows. E.5, the small-divisor guard, fresh retries and verified recursion give the expectation and preserve multiplicities. |
| Original Variant B at \(382107/200000\) | GAP | A uniform proper-split probability on rough inputs remains open. |

## Finite checks

The full researcher ledger passed. It sums the occupied lower indices directly, checks both neighboring dyadic cubes, and replays the rounded field geometry at \(n=2^{800}+37\). A separate integer-exponent calculation verifies the H.18 offset widths for every occupied group at \(n=2^{2^{30}}\). The latter check avoids constructing that integer. The supplement compiled twice with resolved references. [Checks](../../../frozen/ledger-r44.py#L6659)

At \(N=89\cdot97\) the decoder test uses the rectangle \([1,4]\times[1,128]\). It compares scaled Gauss reduction on all 2,112 unit squares with direct enumeration of positive primitive unit pairs. Exactly 85 squares pass, representing 340 private roots. In 28 recovered pairs the denominator exceeds \(\sqrt N\). Ordinary unscaled reduction misses 26 of the eligible pairs. [Decoder fixture](../../../frozen/ledger-r44.py#L6607)

## What the checker should attack

1. Verify the scaled determinant, unscaling and primitivity argument. Check that the actual public decoder recovers every counted positive pair and applies both side limits before any harvest. Trace the ratio used by the field descent and by E.5.
2. Recompute both allocations in (118) against the full input logarithm. Check the floors in (117), \(k_{ji}/d\), the joint character and collision count, the root multiplicity and the volume bound on failed prefixes.
3. Recompute (116) with the new supports. The second lower pass begins at \(205103\) and contains \(54056\) groups. Check the gates and round 42 timer on every reached residual. Check the top G.17 surplus, the first auxiliary parent \(200005312249/200000000000\), and the first clipping at level 36.

## Library notes

I searched the local research index and the library for unequal private rectangles and rational reconstruction. KeyBreak §5.1 and H.5 use the ordinary planar lattice and its square size bound. The determinant argument in (117) applies their recovery principle to a diagonally scaled integer lattice. H.18–H.20 still supply the per-group central product count. This is an extension of the decoder in this construction. The primary source needs no change. [KeyBreak §5.1, p. 16](https://crypto.sjtu.edu.cn/factoring.pdf#page=16) · [H.5, pp. 134–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=134)

I also corrected the earlier r42 paragraph in the live supplement to include Sol's public elliptic deletion of \(1/16\). The resulting \(5/11+o(1)\) character bound applies to both rounds. The independent r42 audit accepted the bound with that correction. [Marking estimate](../../../frozen/supplement-r44.tex#L2190) · [r42 audit](../../rb-pair-audit-r42/RESULT.md)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper and asymmetric-shapes proof, and the Design B and Hybrid R auditors.
