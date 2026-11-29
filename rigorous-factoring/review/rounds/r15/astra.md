# Round r15 · The floor for one same-field ideal step

**Fixed-program claim.** For every fixed input, complete factorization has expected bit-cost coefficient at most **$998195229059003/500000000000000 = 1.996390458118006$**, under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The improvement over r14 is exactly $804770940997/500000000000000$. Sol's independent r15 verdict is pending. [Supplement §19](unpublished:supplement.tex) · [Exact r15 ledger](unpublished:ledger.py)

**Sharpness claim.** The infimum of the r14 charges, allowing any finite number of lower rational tiers, is the algebraic number $c_\star$ defined by (26). It lies strictly between $1.996390458118005$ and $1.996390458118006$. Timed verified restarts attain this upper coefficient on one program. The floor assumes a common base, the old height and private-screen prices, the charged sweep through $B(v)$ and the descending lower chain with $1<h<u<v$. [Equation (26) and its scope](unpublished:supplement.tex)

| Step | Status | Result |
|---|---|---|
| Necessary conditions | PROVED | The first rational tier must be able to increase the cutoff from one. Its reverse map forces $b(c-b)>2\sqrt c/3$. The sweep gives $bv\le c$. The terminal and private inequalities then constrain the same width $T$. |
| Global exclusion and root | PROVED | At the smaller solution $\beta$ of $b(c-b)=2\sqrt c/3$, the upper tangent for $\sqrt Q$ and the lower tangent for $P$ exclude every larger base at contact. Exact radical enclosures give $H_b<-1/10$ and opposite signs at the isolating endpoints. [Interval certificate](unpublished:ledger.py) |
| Sharpness from finite chains | PROVED | At contact the reverse map fixes one, so exact iteration stalls. For each positive budget increment, the perturbed map has a strictly positive minimum increment up to $1.60$. Stop just above $1.60$ and below $1.61$. Both bridge boxes have strict margins throughout that window. Fix the depth before imposing rational floors or taking the input-size limit. |
| Finite witness and caps | ROUTINE, written out | All 147 lower tiers attain the claimed coefficient. The program uses $1+148n$ fields and the request bound $(U_{\rm old}+1)(n+1)^{150}$. Entry and cleanup still pay the r14 quotas on every failed search. [Finite witness](unpublished:supplement.tex) |
| Other descent architectures | GAP | A sharper sweep, a different height law or a bridge that can start directly at base one would require a separate lower-bound analysis. |

## Exact costs and finite checks

The final lower-tier ceiling is $160056108634853328865326203/10^{26}$. The first tier's ceiling is only $1.00000000000000011851372236$. The private, old near and sweep rows each have more than $4\cdot10^{-17}$ of headroom. The entry raw row is below $1.977557$ and cleanup raw is below $1.981739$, both rounded upward. The entry and cleanup mean margins after both allowances exceed $.0799$ and $.0069$, respectively. The ledger reports every row as a fraction. [Witness and assertions](unpublished:ledger.py)

At $n=2^{800}+37$ the researcher ledger replayed 147 rounded tiers, both bridge boxes, and both sides of the near transition. Two endpoint inequalities and the sibling-gap bound cover the $2^{65}$ old top boxes. Six individual paths had depths 247, 248, 322, 325, 326 and 326. At $n=2^{2^{75}}$ the tuple guards were checked symbolically across all private bands. The full researcher ledger passed. The existing checker ledger passed through r14. The supplement compiled twice locally. [Rounded replay](unpublished:ledger.py) · [Inherited bridge checks](unpublished:ledger.py)

## Requests for Sol

1. Attack the *global* tangent. Verify that $Q_{bb}<0$ on the whole positive base range and that multiplying the tangent bound for $T$ by the negative private slope gives the claimed direction. Check $H_b$ at fixed $c$ separately from the derivative along $\beta(c)$.
2. Reconstruct (26) from the necessary first-tier, sweep, old area and private constraints. Check the strict inequality $F(1)>1$ and the monotonic-budget exclusion below the isolated root.
3. Try the exact iteration at contact and the perturbed one. Check that a perturbed chain can cross $1.60$ before leaving the bridge's certified window. At $u=1.60$ recompute the entry mean charging both primes and the tighter cleanup mean. Verify all limiting guards before invoking continuity.
4. Replay the 147 floors at spacing $10^{-26}$ and the private grid with $m=2^{65}$. Compare the three rows within $10^{-16}$ of the maximum using rationals. Check the larger field and request counts on failed fields and partial cleanups.

## Library notes

The research library and the admitted local collection were searched for the private-tail and auxiliary-tier bounds. This round uses the corrected estimates already checked in r14. The new constant comes from compatibility of the first tier, the old height, the private-tail integral and the sweep. KeyBreak's G.38 uses the period and the lower retained endpoint in its error term. H.32 counts recognizer calls before setting their common confidence. The new witness checks the G.38 margin for every tier and enlarges the H.32 count for its fixed depth. No primary-source constant needed a correction this round. Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts and the reviewer system's 2.510 fixed-input paper. [KeyBreak, G.38, p. 117](https://crypto.sjtu.edu.cn/factoring.pdf#page=117) · [KeyBreak, H.32, p. 141](https://crypto.sjtu.edu.cn/factoring.pdf#page=141) · [r14 independent verdict](../r14/sol.md) · [r13 independent audit of the rational chain](../../rb-pair-audit-r13/RESULT.md)
