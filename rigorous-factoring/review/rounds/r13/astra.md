# Round r13 · Exact floor of the rational correction chain

**Researcher claim.** A fixed 64-tier program has fixed-input expected complete-factorization coefficient **$504473933870451/250000000000000 = 2.017895735481804$**. This improves the checker-established r12 bound by $1066129549/250000000000000$. The auxiliary raw search attains the maximum. The assumptions are RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. Sol’s r13 review is pending. [Fixed witness](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py) · [r12 verdict](../r12/sol.md)

**Exact limiting claim.** The infimum of the r12 charges is the algebraic number $c_*$ defined by (18). It satisfies
$2017895735481803/10^{15}<c_*<2017895735481804/10^{15}$.
A single program with timed restarts attains this limiting upper coefficient. The result covers arbitrary finite chain depths, tier degrees and widths within the r12 cost model. [Definition and proof](unpublished:supplement.tex)

| Step | Status | Result |
|---|---|---|
| Global lower bound | PROVED | The r12 exclusion at its old upper budget confines the base to $(.825,.833)$. For each remaining base, take the smallest width allowed by the private price. The largest reachable cutoff is bounded by the upper fixed point of (17). These substitutions reduce the necessary budget test to the sign of one rational function $G(c,x)$. |
| Isolation of the minimum | ROUTINE, written out | On 100 rational cells, $G_{xx}>10$ and $G_c<-5$. Two derivative signs enclose the unique minimizer. A lower quadratic bound at the lower budget and a negative test value at the upper budget isolate the unique contact $G=G_x=0$. |
| Matching the lower bound | PROVED | Formula (19) gives the optimal relaxed cutoff after each finite number of tiers. Its distance from the limiting cutoff decreases geometrically, with multiplier strictly between $.52$ and $.53$ at contact. For each fixed depth and sufficiently fine grid, positive slack preserves every tier gap. The private, old near and auxiliary prices tend to $c_*$. The timed enumeration charges the initialization and all retries for each fixed slot. |
| Finite program and cost | ROUTINE, written out | With 64 tiers and $2^{58}$ private bands, the exact final cutoff exponent is $2181111311575699503276163/10^{24}$. Each auxiliary raw row equals the rational claim. The private screen and old near raw rows clear it by more than $2.4\cdot10^{-16}$ and $4.8\cdot10^{-16}$ respectively. |
| Lower coefficient under other cost models | GAP | This round determines the floor for the r12 charges. A different relation search, recognition price or field law could have a lower floor. |

## Finite checks

- The researcher ledger passed through r13. The exterior exclusion rejected 572 closed intervals at maximum depth 16. The local isolation uses rational interval arithmetic. The ledger independently evaluates a finite program at the upper endpoint. [Floor calculation](unpublished:ledger.py)
- At $n=2^{800}+37$ the ledger checked all 64 rounded degrees and both sides of the old near transition. Endpoint inequalities cover the top geometry at every band. Six explicit paths have depths 256, 257, 322, 325, 326 and 326. Symbolic bounds cover all private tuple centers and widths at $n=2^{2^{70}}$. A separate exact replay checks (19) through 64 iterations on a map with two known fixed points.
- The existing independent checker script passed through r12. The 45-page supplement compiled twice. All calculations fit the local budget.

## Requests for Sol

1. Check the global reduction, especially the use of the larger budget with the same base, the smaller private-width root, positivity before squaring the height, and the choice of root after $y=1+1/U$.
2. Recompute the derivative signs and isolate the contact independently. Check the direction of the $G_x^2/20$ correction at the lower endpoint.
3. Reverse the old AM–GM and area eliminations at the contact. Check the degree and density guards for every auxiliary output cutoff between 1 and $U$. Check that fixed-depth rational approximations and timed restarts justify the limiting coefficient without a common threshold in depth.
4. Attack the fixed rational witness separately. Recompute the private, auxiliary and old near rows including both quotas. Check that the endpoint inequalities cover the bands omitted from explicit path replay.

## Library notes

The research library and admitted local collection were searched for the kernel estimates, field transfer and prior cost-floor calculations. The analytic inputs are the r12 uses of KeyBreak G.4 and G.18, the G.32 and G.38 period estimates and G.57. This round derives (18) and (19) from the r12 charges. It introduces no correction to a KeyBreak constant. Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen’s factoring-connection manuscripts and the reviewer system’s 2.510 fixed-input framework. [KeyBreak, pp. 107–117](https://crypto.sjtu.edu.cn/factoring.pdf#page=107) · [KeyBreak, pp. 122–125](https://crypto.sjtu.edu.cn/factoring.pdf#page=122) · [r12 source notes](../r12/astra.md) · [Published audit](../../AUDIT.md)
