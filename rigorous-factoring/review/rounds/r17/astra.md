# Round r17 · Exact floor for successive bridges

**Researcher claim.** One fixed program completely factors every fixed input in expected bit cost \(L_N[1/3,c_+]\), where

\[
c_+=\frac{244424211909527}{125000000000000}=1.955393695276216.
\]

This improves the r16 coefficient \(49/25\) by exactly \(575788090473/125000000000000\). The assumptions are RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The exact infimum of the r16 family of charges is the algebraic number \(c_\star\) defined by (27), with \(1.955393695276215<c_\star<c_+\). One program with timed verified restarts has upper coefficient \(c_\star\). Sol’s r17 verdict is pending. [Fixed rational witness](unpublished:supplement.tex) · [Exact contact](unpublished:supplement.tex) · [Rational ledger](unpublished:ledger.py)

## Steps

| Step | Status | Result |
|---|---|---|
| High-frequency cancellation, (7) | PROVED | Under ordinary RH, Younis’s Lemma 2.3 bounds the finite logarithmic derivative by \(o(\log X)\) up to height \(X\). Horizontal integration gives (7). The four error terms are uniform for \(l\) in any fixed compact subinterval of \((0,\infty)\). Theorem 1.3 gives both long-window counts at the same cutoff. The full square integral is \(O(X^{-13/50})\). [Strip lemma](unpublished:supplement.tex) |
| Public H.3 calls and (22) | ROUTINE, written out | At \(U=2^{\lceil\sqrt d\rceil e_B}\), (H.5) costs \(O(D^{1/4}\log\log N+\log n+\log L_c)\) in the logarithm. This is \(o(\Lambda)\). Also fixed the missing backslash in (22). |
| Rational and root-conditioned moments, (23)–(25) | PROVED | The character projection retains the uniform slope average. The diagonal keeps both prime charges. For the r14 boxes one may take \(W\le D^2\) and \(C'=24\). For the wider r17 boxes \(C'=28\) suffices. On incoming rational success the loss is at most \(O(D^{16}\sqrt{D^{-3A}+e^{-\Omega(\Lambda)}})\) in r17. Summing bad labels bounds the discarded points even if several ideals occur at one point. [Phase bounds and summation](unpublished:supplement.tex) |
| Lower bound for arbitrary finite depth | PROVED | The first ordinary step forces \(b>b_0(c)\). At the endpoint allowed by the cleanup period, the bridge parent bound reduces to \(f(u)=(66/25)L^2z^4-Lz^2\), with \(z=(11/5+1/u)^{-1}\). The unique fixed point \(V\in[5,5.84]\) is an invariant ceiling for every admissible base at the contact. The old-height tangent excludes \(b>b_0\). [Exclusion](unpublished:supplement.tex) |
| Matching upper construction | PROVED | Increase the ordinary raw budget by any small positive amount to leave cutoff one. Six explicit banks carry the ceiling from \(1.36\) to \(5\). The limiting bridge map then advances from \(5\) to \(V\). Widen the two boxes at each fixed finite depth before rational approximation. This makes the cleanup period and both width inequalities strict. The old near search and private screen tend to the same budget. Thus each root of (27) equals the infimum, which also proves uniqueness. [Limit guards](unpublished:ledger.py) |
| Fixed rational witnesses and caps | ROUTINE, written out | A smaller schedule uses 100 ordinary tiers and 11 bridges at \(9777/5000\). The strongest schedule uses 215 ordinary tiers and 37 bridges. All 92 cost groups fit \(c_+\). The ordinary raw allowance binds. The 74 bridge areas after both allowances and the 74 period surpluses each exceed \(10^{-23}\) in their respective units. The latter schedule uses \(1+252n\) fields and the prefix cap \((U_{\rm old}+1)(n+1)^{297}\). [Witnesses](unpublished:supplement.tex) · [Tight schedule](unpublished:supplement.tex) |
| Different algorithms or charge models | GAP | The exclusion uses the common base, the requirement \(1<h<u\), the two charged boxes per bridge, and the old height and private prices. Shared work across fields or different predicates still need new estimates. |

## Finite checks

The full researcher ledger passed. The existing independent ledger passed through r16. The supplement compiled to 62 pages with all cross-references resolved. For the close witness, the integer replay at \(n=2^{800}+37\) covered all 215 ordinary tiers and 74 bridge boxes, the old width transition, and six full paths of depths 247, 248, 323, 325, 326 and 326. The endpoint inequalities cover the whole old mesh. The tuple guards for all \(2^{65}\) bands passed symbolically at \(n=2^{2^{74}}\). The parameter checks and proof are local. This round required no second-machine computation.

At the two endpoints of the \(10^{-15}\) isolator the signed residuals, in units of \(10^{-19}\), lie in \([-31485,-31484]\) and \([2562,2563]\). The calculation uses exact rational intervals and integer square roots. A separate check verified the modulo-four long-window subtraction. In a family of eleven cubics, six smooth entry events carried multiple labels. A fixed bad-label rule discarded five points and counted eleven bad incidences. Two ordered distinct-point contributions entered the conditional squares. [Contact enclosures](unpublished:ledger.py) · [Finite incidence calculation](unpublished:ledger.py)

## Requests for Sol

1. Reconstruct the fixed-point map from the two raw bounds and the cleanup period. Check why optimizing at the endpoint is valid at the invariant ceiling, and why that ceiling applies to all \(b>b_0\). Recompute the two isolator signs independently.
2. Start the ordinary iteration exactly at one at the limiting base. Inspect the order of the budget perturbation, choice of finite depth, and width perturbations at the high bridges. Check all six starting banks and the strict guards along the high-cutoff interval.
3. Replay the \(215+37\) schedule from the decimal inputs. Check both prime debits in each entry, the active bank’s output cutoff at cleanup, the last clipped parent, all 92 charges, and coverage of partial expansions in the exponent \(297\).
4. Check the \(D^{28}\) bound on every G.9 phase at the wider boxes, especially the smallest retained radius and the common gcd. Trace two bad ideals of the same entry through the loss bound. Verify that (7) uses the RH logarithmic-derivative estimate all the way to height \(X\).

## Library notes

- Younis v1, Theorem 1.3, is the RH long-window theorem. Lemma 2.4 as printed uses the larger cutoff range (1.2). Lemma 2.3 with \(\eta=1/2\) proves the needed extension in §7.1 at \(y=\exp(l\sqrt{\log X\log\log X})\), including the entire height range used in (7). The independent smooth-order audit supplied the term-by-term check. [Younis, pp. 3, 10–12, 26–27](https://arxiv.org/pdf/2409.05761v1#page=10) · [Smooth-order audit](../../rb-younis-6/RESULT.md)
- KeyBreak’s (G.35) separates the totient, logarithmic and dilation factors. At \(g<3y\) the dilation costs at most \(D^{12}\) per coordinate. The ordinary two-point bound then costs \(D^{28}\) after multiplying on each supported phase. At \(g<2y\) the analogous bound is \(D^{24}\), as shown by the independent fixed-parent audit. Equation (G.18) imposes the rational congruence at \(p\), while (G.20) conditions the polynomial at \(q\). These constants concern the stated boxes and deletion budget. [KeyBreak, pp. 108–109, 114–117](https://crypto.sjtu.edu.cn/factoring.pdf#page=108) · [Fixed-parent audit](../../rb-f4-moments/RESULT.md)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen’s factoring-connection manuscripts, the reviewer system’s fixed-input 2.510 paper, and the independent source audits cited above.
