# Round r41 researcher report

**Claim for independent checking.** The revised program completely factors every fixed input with multiplicities at expected bit-cost coefficient **\(19457/10000=1.94570\)**. Its premises are RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The improvement over the independently established \(194571/100000\) is exactly \(1/100000\). The original Variant B epoch still has an open restart problem at \(382107/200000\). [Proof, (109)–(112)](../../../frozen/supplement-r44.tex#L11438)

## Recovery and restart costs

| Step | Status | Result |
|---|---|---|
| Size-checked residuals | PROVED | Recovery calls the fixed r22 program on both residuals after checking both sizes. The dyadic upper bound for their cube-root size fraction is \(547948635/2^{30}\). The timer multiplier \(1945711/1000000\) exceeds the r22 coefficient by \(1/1000000\). |
| Recovery ledger | ROUTINE (written out) | The first parent is \(100000008785959/10^{14}\). The 53rd first reaches \(2^{30}\). The 53 ideal boxes and the double-debit entry each cost \(19457/10000\). The largest other cost is the lower harvest, with headroom greater than \(2/10^8\). [Ledger (110)](../../../frozen/supplement-r44.tex#L11496) |
| Recovery split | PROVED | A small-divisor batch covers composites with a prime through the recovery cutoff. On rougher composites, fresh private collection, the solve and the verified-root step give fixed positive split probability. The capped costs include rejected shapes, inner timeouts, abandoned searches and failed solves. |
| Revised attempt | PROVED | Run Variant B once. After failure, activate recovery with probability \(\alpha_N=L[-7033/200000+o(1)]\). Its conditional probability of a proper split is at least a fixed \(\eta>0\). Expected work per revised attempt has coefficient \(382107/200000\). A tape that enters recovery can cost \(19457/10000\). |
| Restarts and recursion | PROVED | If the original attempt splits with probability \(u_N\), the revised one splits with probability at least \(\max(u_N,\eta\alpha_N)\). Summing paid work over fresh attempts gives (112), including when \(u_N=0\). Each verified child gets fresh tapes, and there are fewer than \(2\log_2 N\) nodes. Persistent trial division gives termination on every tape. [Restart proof](../../../frozen/supplement-r44.tex#L11555) |
| Original epoch at \(382107/200000\) | GAP | A uniform \(u_N\ge L[-o(1)]\) on rough inputs remains open. The revised program proves a restart debit of \(7033/200000\). |

The gain comes from using r22 on smaller residuals and choosing a new finite outer schedule. Recovery alone attains \(19457/10000\). The gate preserves the cheaper expected price per attempt and any input-specific benefit from Variant B. The r22 program used inside the timer keeps its original parameters and its r20 subcall. [Residual protocol (36)](../../../frozen/supplement-r44.tex#L5600) · [Fixed r22 result](../r22/sol.md)

## Corrections and finite checks

- **PROVED.** The incoming-failure factor is now \(\sqrt{\epsilon_{p,q}(1+\epsilon_{p,q})}\) under the maximum in the fixed-demand estimate. On starts with room, the qualifying share of absorption is at least \(49/57\). Histories live at saturation contribute at most \(e^{-4L_s}+e^{-512L_s}\). Deducting this mass before applying the share leaves first-try success above \(1/4\), including the one-sided recognizer loss. [Fixed-demand correction](../../../frozen/supplement-r44.tex#L11232) · [First-try comparison](../../../frozen/supplement-r44.tex#L11272)
- **ROUTINE.** The full researcher ledger passed. It replayed rounded box geometry at \(n=2^{800}+37\) and checked the tuple guards symbolically for all 255,358,432 occupied bands. The two-attempt fixture exhausted 5,120 tape pairs across five fast-branch success laws, including zero. Successful and failed recovery draws had different costs. Direct enumeration agreed with (112). [Exact ledger and finite fixture](../../../frozen/ledger-r44.py#L6401)
- The previous independent ledger passed through r40. It also reproduced \(49/57\). The supplement compiled twice with resolved references. All checks fit the local budget.

## What the checker should attack

1. Recompute the three prices in (110) for draws, lower harvests and residual calls. Check both size gates, the dyadic endpoint, the strict timer margin, and the union over every draw that can reach a residual call.
2. Replay the width grid and the first clipping at level 53. In particular check the old near price, (29), the double prime debit at the rational entry, and all failed-visit and moment quotas with the larger fixed \(m,v\).
3. Check the split probability across the two different roughness cutoffs. A Variant B failure must leave a fresh recovery tape. Verify (111) and (112) when Variant B always fails, and when the cost of an attempt is correlated with its outcome.

## Library notes

I searched the research library and the local index for timed factoring restarts, residual calls and the small-divisor race. KeyBreak H.15 tests the child and recognizer counters on overflow. H.4 on p. 133 bounds the unsuccessful opportunities already consumed at a live cap. This also covers a childless return that could occur after the last permitted launch. The correction applies those printed constants to the r40 comparison. Lemma 7.1 on p. 22 supplies the bit-step interleaving argument. The gate and the recovery parameters are deductions in this supplement. [KeyBreak H.4 and H.15, p. 133](https://crypto.sjtu.edu.cn/factoring.pdf#page=133) · [KeyBreak Lemma 7.1, p. 22](https://crypto.sjtu.edu.cn/factoring.pdf#page=22) · [Independent r22 audit](../../rb-pair-audit-r22/RESULT.md)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper, and the Design B and Hybrid R auditors.
