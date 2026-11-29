# Finite ledger results for rounds 10–23

All standing fixed-program coefficients pass. Every priced row matches the frozen ledger at its rounding precision. The narrowest gap is in r17. Bridge 37’s entry search is about 1.3951 × 10⁻²⁴ below the coefficient. Round 10 carries the r09 fine grid. Round 23 carries the r22 program.

## Standing coefficients

Headroom is the coefficient minus the greatest strictly smaller cost. The binding column counts ties for the maximum. Decimal cost and headroom columns are rounded for display. The fraction shown for r11 is exact, as are the other coefficients. [Exact rankings](ranking.tsv) · [Inherited rows](carry-margins.tsv)

| Round | Coefficient | Binding rows | Tightest other cost | Headroom |
|---|---:|---:|---|---:|
| 10 | 2.1546302153 | 2⁴⁴ | Shape draws 2.154630215299955386323 | 4.461368e-14 |
| 11 | 40878769/19065000 | 1 | Auxiliary raw search 2.14131838447416732232 | 0.002860425 |
| 12 | 2.0179 | 30 | Private screening 2.01789707989694473636 | 0.000002920103 |
| 13 | 2.017895735481804 | 64 | Private screening 2.01789573548180375256 | 2.474448e-16 |
| 14 | 1.998 | 12 | Private screening 1.99733093985057688031 | 0.0006690601 |
| 15 | 1.996390458118006 | 147 | Private screening 1.99639045811800595958 | 4.042025e-17 |
| 16 | 1.96 | 30 | Old near search 1.95851940959653603012 | 0.001480590 |
| 17 | 1.955393695276216 | 215 | Bridge 37 entry search 1.955393695276215999999998605 | 1.395125e-24 |
| 18 | 1.946435 | 41 | Private screening 1.94642884735492387450 | 0.000006152645 |
| 19 | 1.946427657089793 | 113 | Private screening 1.94642765708979281727 | 1.827313e-16 |
| 20 | 1.946427657089792817269 | 120 | Private screening 1.946427657089792817268732841 | 2.671590e-22 |
| 21 | 1.946 | 34 | Lower-band screening 1.94554647640576420473 | 0.0004535236 |
| 22 | 1.94571 | 38 | Lower-band screening 1.94570512227700281884 | 0.000004877723 |
| 23 | 1.94571 | 38 | Lower-band screening 1.94570512227700281884 | 0.000004877723 |

The old near raw search binds in r11. Ordinary rational tiers bind in r12–r17. The rational entry and every ideal cleanup level bind in r18–r23. Each of the three alternative fixed witnesses also passes.

| Alternative | Coefficient | Binding rows | Tightest other cost | Headroom |
|---|---:|---:|---|---:|
| 17, smaller program | 1.9554 | 100 | Bridge 11 entry search 1.955399986048337149275 | 1.395166e-8 |
| 18, smaller program | 1.9465 | 23 | Private screening 1.946473965785209509057 | 0.00002603421 |
| 19, original guards | 1.94643271 | 60 | Old top recognition 1.946432704818373980829 | 5.181626e-9 |

## What Lean proves

- Each fixed schedule has a greatest rational ledger charge equal to the stated coefficient. Lean counts the ties and identifies the largest remaining charge. Each cost theorem gives its exact headroom. The 1,395 cost entries include all 598 ordinary tiers, 110 bridge searches, 422 one-bank cleanup levels and seven one-bank entries across the 15 witnesses. [Cost rows](margins.tsv) · [Auxiliary geometry](geometry.tsv)
- The grid theorem checks the normalized sum of squared indices, band separation at every index, and the common lower-band screening price. The source’s two recognition square roots use adjacent rational endpoints on its decimal grid. The r21 and r22 residual cube roots use adjacent endpoints on the 30-bit dyadic grid. Lean transfers the rational upper charges to the real roots. [Schedules](Schedules.lean)
- The finite integer examples use the degree-scale parameter (n=2^{800}+37). Lean checks rounded field degrees, ceiling recurrences, entry debits, period and mean inequalities. For the local root-modulus guard it checks the depth, both moduli and the moment allowance. The public-pool, CRT, group-order and sparse-solve fixtures in the Python replays illustrate the source arguments. [Guard inventory](guards.tsv.gz) · [Frozen replays](reference/)
- Each printed minimum for the ordinary tiers or the one-bank area debit equals the minimum of the corresponding list in Lean. The bridge entry and cleanup guard fractions match individually. The r13 printed headrooms match exactly. [Printed equalities](PrintedMargins.lean) · [Source comparisons](comparison.tsv) · [Printed guard comparisons](printed-guards.tsv)
- The r09 build reproduces the archived exact values and axiom output. Its maximum and runner-up apply to r10. The r22 ranking gives the r23 maximum and runner-up directly. [Round 10](Round10.lean) · [Round 23](Round23.lean)

## Exclusions and rational root brackets

| Round | Finite statement checked |
|---|---|
| 12 | The 1,862 frozen leaves cover [1/4, 1.01789] at budget 2.01789. Lean proves that every real base and every finite chain satisfying the relaxed recurrence (17) violate the old height or private price requirement. The independent 463-leaf partition passes its own rejection tests. |
| 13 | At 2.0179 the 572 frozen exterior leaves and the 112 audit leaves cover [1/4, .825] and [.833, 1.0179]. The reduced model forces .825 < b < .833. In all 100 interior cells, Gₓₓ > 10 and the budget derivative < −5. The Gₓ signs bracket x in (.84105578, .84105579). The anchor tests bracket the limiting coefficient in (2.017895735481803, 2.017895735481804). |
| 15 | The sweep-contact residual has opposite signs at 1.996390458118005 and 1.996390458118006. The derivative and limiting field, ordinary-tier and bridge guard enclosures pass. |
| 16 | At 1.955 the 1,024 cells bound the parent polynomial on the full interval. Its largest cell upper bound is below 5.842, inside the invariant ceiling 5.85. The independent derivative test gives a maximum below 5.831. The terminal height/private-price tests also reject the limiting budget. |
| 17 | At 1.95539 the parent enclosure is below 5.83601 and the invariant ceiling is 5.8362. The stationary-cutoff map on [5, 5.84] has derivative between 0 and 1/2. Lean checks all 64 outward rounding steps for each endpoint budget and the budget strip. The residual brackets the contact in (1.955393695276215, 1.955393695276216). |
| 18 | At 1.94642765 the unchanged-cutoff branch fails the private-price test. On the increasing branch the intercept is below −2 × 10⁻⁸ and the tangent slope is below −.94. |
| 19 | Equation (30) has opposite residual signs at 1.946427657089792 and 1.946427657089793. The unchanged-cutoff exclusion, derivatives and limiting guards pass on the budget strip. |

The coverage theorems include the shared endpoints, so they apply between sampled coordinates. The contact results certify finite interval arithmetic for the source’s equations. Identification of the analytic infima, uniqueness arguments using calculus, the reductions to the cost model, and timed-restart arguments still rely on the paper proofs. [Chain exclusion](ChainExclusion.lean) · [Bridge invariant](BridgeRange.lean) · [Frozen leaves](leaves.tsv) · [Audit leaves](audit-leaves.tsv) · [Contact signs](contact-guards.tsv)

## Source qualifications

Round 10’s separate-field subtotal is 56275187/28520000. Its transfer of the old ideal has no price. The r20 conditional sampler gives 1.937642213371009990601261. The r22 and r23 public-pool rows have maximum 1.910535, with headroom 1/200000 to the conditional target 1.91054. Public-row coverage (38) remains open. [Supplementary rows](supplementary-margins.tsv) · [Supplementary comparisons](supplementary-comparison.tsv)

The r16 ledger includes two slack allowances. Its single-allowance price is 1.9599 and the printed budget is 1.96. In r17, shape draws differ from private screens by exactly the price of one grid step. In r18 the correct order after the auxiliary ties is private screening, shape draws, then old near search. These qualifications agree with the pair audits. The factoring claims retain their analytic assumptions, including the corrected KeyBreak estimates, the short-probe premise and the local root-modulus assumption where used.

## Verification and prior work

The auxiliary raw price includes the auxiliary recognition tests, which have zero additional leading exponent under the source’s charge model. The old-field recognition prices appear separately.

All 16 replayed entries matched their archived output byte for byte. They comprise the r09 primary ledger and second checker, the r10 entry in the r11 source, and the 13 frozen r11–r23 entries. Comparisons use the exact printed price when the source prints a price and the exact printed margin when it prints a margin. The independent pair audits use their own radical precision. Their far and top recognition costs agree on their respective grids. Round 19’s audit prints a rational enclosure after an additional decimal rounding step. [Independent price comparisons](audit-prices.tsv) · [Source inventory](SOURCES.sha256)

Both this project and its r41–r44 model use `decide +kernel` for closed arithmetic. Neither uses `native_decide`. Algebra, induction and order lemmas combine the closed checks. The axiom allow-list is `propext`, `Classical.choice` and `Quot.sound`. All 7,724 reports from 70 job modules passed the allow-list. The inherited r09 package also reproduced its five canonical axiom reports. The first 69 modules took 6 minutes 5 seconds. The printed-minima module took another 4 minutes 8 seconds. Peak resident memory was 5,049,368 KiB. Regeneration reproduced all 74 generated proof sources and tables byte for byte. No floating-point comparison determines the verdict. [Axiom output](AXIOMS.txt)

The r09 Lean package supplied the prior fine-grid proof and toolchain pin. The r41–r44 project supplied the build, axiom checker and rational comparison pattern. Each r11–r23 pair audit supplies the independent ranking for its round. The r12, r13 and r16 audits also supply alternative exclusion calculations. The r13 and r15 contact calculations and the r17 and r20 cross-checks are prior work. Their more precise algebraic isolators remain separate from the frozen-ledger brackets proved here. The named repository contains no r10 pair-audit directory. The r10 round sheet and §14 of the frozen r11 supplement record the transfer gap. All 13 round-specific audits, their reports, and the source versions are listed in the digest inventory. [Source digests](SOURCES.sha256)

- Old-field cancellation and rational tiers. [r11 audit](../review/rb-pair-audit-r11/RESULT.md) · [r12 audit](../review/rb-pair-audit-r12/RESULT.md) · [r13 audit](../review/rb-pair-audit-r13/RESULT.md)
- Same-field and successive bridges. [r14 audit](../review/rb-pair-audit-r14/RESULT.md) · [r15 audit](../review/rb-pair-audit-r15/RESULT.md) · [r16 audit](../review/rb-pair-audit-r16/RESULT.md) · [r17 audit](../review/rb-pair-audit-r17/RESULT.md)
- One-bank cleanup and its limiting floor. [r18 audit](../review/rb-pair-audit-r18/RESULT.md) · [r19 audit](../review/rb-pair-audit-r19/RESULT.md) · [r20 audit](../review/rb-pair-audit-r20/RESULT.md)
- Recursive residual calls and the conditional public pool. [r21 audit](../review/rb-pair-audit-r21/RESULT.md) · [r22 audit](../review/rb-pair-audit-r22/RESULT.md) · [r23 audit](../review/rb-pair-audit-r23/RESULT.md)


The build steps are in [BUILD.md](BUILD.md). The regeneration steps are in the [README](README.md).
