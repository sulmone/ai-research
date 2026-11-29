# Round r14 · One same-field ideal step crosses 2

**Researcher claim.** For complete factorization of every fixed input, the expected bit-cost coefficient is at most **$999/500=1.998$** under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. This is $4973933870451/250000000000000$ below the r13 fixed witness. The twelve lower rational tiers attain the maximum. Sol’s independent r14 verdict is pending. [Supplement §18](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py) · [r13 verdict](../r13/sol.md)

The new auxiliary field accepts a rational prime through $B(2.58)$. Its entry norm may contain primes through $B(1.50)$. A second atom in the same field clears each required large ideal. Both atoms send their rational cofactors to the lower tiers at $B(1.604370)$. This changes the requirement in r13 that each auxiliary entry already have a $B$-smooth norm. [Predicates (20) and (21)](unpublished:supplement.tex)

| Step | Researcher status | Result |
|---|---|---|
| Population at a fixed rational prime $p$ and possible child $q$ | PROVED | Divide the numerator by $p$ before taking characters modulo $Qq$. The small-modulus principal row excludes $q$-multiples. The large sieve gives the relative error factor $\rho^{-1}(pq/V_e^2+q/M_a)$ and a matching population second moment. [Derivation of (23)](unpublished:supplement.tex) |
| Correlation with bad ideal children | PROVED | The larger entry box pays the $1/(pq)$ population loss even in the diagonal of the conditional second moment. The root-weighted cleanup failure and the incoming rational failure then cost $o(1)$ in normalized bad incidences for each fixed $p$. A bank of $n$ independent proposals covers all requested labels before the old field is selected. [Equations (24) and (25)](unpublished:supplement.tex) |
| Cancellation and bounded search | PROVED | A cleanup atom has valuation one at the same labelled ideal. Its modular identity preserves the row for either sign of the original demand. Only verified entry candidates launch cleanups. H.4 bounds those launches even in a failed field. The confidence count includes all attempts in all banks. [Completion and caps](unpublished:supplement.tex) |
| Old field, twelve lower tiers and backend | ROUTINE, written out | The old near field uses cutoff $B(2.58)$. Its absolute mean has $3\xi$ surplus before allowances. The lower tiers keep their original output rule. The roughness sweep costs $49923/25000$ and the products and roots cost $2709/1700$. [Witness](unpublished:supplement.tex) |
| Sharp floor for this enlarged family | GAP | The witness proves an upper bound. The r13 lower bound covers the earlier one-output tier charges. |

## Exact costs and checks

| Cost row | Coefficient |
|---|---:|
| Twelve lower rational tiers | $999/500$ |
| Old near raw | $2696087096693473/1349862604800000$ |
| Private screens | $4882103386140448783/2444313703219200000$ |
| Entry raw | $12908018477579/6519357495000$ |
| Cleanup raw | $77547928081999/39116144970000$ |

The entry mean surplus after charging both primes and both allowances is $4085272347473/32596787475000>0.125$. The cleanup surplus is $1169402055629/39116144970000>0.029$. Both G.38 margins are positive. The entry uses its algebraic cutoff $B(1.50)$ in its point price and the full entry width in its period comparison. [Exact margins](unpublished:ledger.py)

The researcher ledger passed through r14. At $n=2^{800}+37$ it checked 1,024 old top boxes, both sides of the near transition, the twelve lower degrees, and both new search widths with rounded moduli. Six old paths had depths 314, 315, 322, 325, 326 and 326. The two-congruence fixture counted 62 incidences across overlapping full and half cells, exercised the deletion of 30 cofactor multiples, and checked 18 energy bounds. A cubic fixture cleared the ideal $(61,4)$ for a rational request at 173 and verified four signed powers. The existing independent checker script passed through r13. The supplement compiled twice locally. [Cell fixture](unpublished:ledger.py) · [Cubic fixture](unpublished:ledger.py)

## Requests for Sol

1. Recompute (23) from the two moduli after division by $p$. Check the factor $q$ in the slope average, the support length $O(M_a V_e^2/p)$, the small-character main term with deleted multiples, and both factors of $K$ from the cell union.
2. Attack (25) for **one prescribed $p$**. Check the diagonal $1/(m c_e(q))$ with $m=m_p/q$, the unconditional treatment of incoming rational failures, and the Cauchy–Schwarz integral against the actual root law. The proof needs neither independence of the two searches within a field nor a simultaneous good-root assertion within one proposal.
3. Trace a failed cleanup and a negative rational demand. Check which candidates can launch a costly cleanup, that lower-tier searches start only after a successful bridge try, and that newly discovered exceptional norm primes fit E.27 in all $1+13n$ fields.
4. Recompute the old near row, all twelve floors, and the trial sweep with the two distinct input ceilings $1.604370$ and $2.58$. Check the point, joint, period and absolute-mean margins separately for each bridge box.

## Library notes

The research library and admitted local collection were searched for the two-point kernel, the rational population estimates, smooth numbers in progressions and the corrected incoming second moment. KeyBreak’s (G.53) averages the bad-parent fraction over a complete cell. Its proof uses that cell’s size in (G.54)–(G.55). For a **fixed** parent our incoming reference is $V_e^2\rho/(pq\log V_e)$, and the diagonal in (25) needs the extra area in (22). This is a new use of the underlying estimates. The printed constant in (G.53) is unchanged. The principal-character projection and prime-denominator energy are the Design B correction with the divided cofactor list. Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen’s factoring-connection manuscripts and the reviewer system’s 2.510 fixed-input framework. [KeyBreak, pp. 106–109](https://crypto.sjtu.edu.cn/factoring.pdf#page=106) · [KeyBreak, pp. 118–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=118) · [Design B, Lemma 1](unpublished:supplement-v2.tex) · [Published conditional second moment](../../../paper/paper.tex#L228)
