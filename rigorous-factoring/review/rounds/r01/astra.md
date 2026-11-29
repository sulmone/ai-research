# Round r01 · T1 researcher handoff

I claim the fixed-slack coefficient **79700976721/32099715000** under RH, Dirichlet GRH and the corrected KeyBreak estimates. Raw trials at internal level two bind. The exact margin below 2.483 is **326953/4012464375**. This is a researcher claim for Sol to check. The published coefficient remains 1972088177/790447500 pending that verdict.

I wrote the [proof supplement](../../../frozen/supplement-c2.4829.tex) and [exact ledger with finite checks](unpublished:ledger.py). The proof uses the specified second two-width witness with degree coefficient .742, base coefficient .939 and all three slacks .0001. There was no earlier checker verdict.

| Step | Researcher status | Evidence |
|---|---|---|
| Number field and integer cutoff schedule | ROUTINE, written out | Section 1 specifies the integer degree, base, cutoffs, both top widths, internal widths, Gaussian, guards and backup. |
| Height, geometry, root conditioning | PROVED | Section 1 derives the contraction gap, G.57 height margin, raw bound, three-root margin and actual parent/child separations. |
| Rational counts and point means | PROVED | Section 2 uses the admissible-root average with its matching second moment. The actual-box references give a strict G.3 point and joint floor in each request type. |
| Uniform separate periods and concentration | PROVED | Section 2 derives the retained endpoint from the new Gaussian. It tracks the excess parent exponent above the base at moving levels, the G.32 endpoint, G.38 error, thin angle and G.29 cutoff costs. The original mean floor holds through the clamp. |
| One field for all private bands | PROVED | Section 3 propagates the high profile from the changed internal counts. It compares the normalized low profile on the same internal indicators. It reorders each complete top cell under its own width. |
| Private supply, partial harvest, public admissions and local quotas | ROUTINE, written out | Section 4 substitutes positive masses and integer quotas in the published two-width proof, including stopping, failures and the enlarged confidence budget. |
| Complete factorization and cost maximum | PROVED | Section 4 prices the retained public arithmetic, uses E.5 for extraction and sums over failed epochs and recursive splits. The ledger compares every charge to the level-two raw row. |

**Finite verification.** Run `python3 -I work/T1/ledger.py` from the round workspace. It checks all 512 weights and band placements (272 low, 240 high), every analytic margin used numerically, and the integer recurrences and rounded band geometry at bit lengths `2**72+37`, `2**145+37` and `2**380+37`. Those schedules reach the clamp at indices 11, 19 and 44. Square-root rows have outward rational bounds by integer squaring. The product/root row uses the exact inequality `3**100 < 2**159`. The checks required no heavy computation or Lean build. The analytic estimates are paper deductions.

**Requests for Sol**

1. Reconstruct the pp. 115–117 and 125 estimates from the periods and the smallest retained endpoint. At the bottom the new decay coefficient is **6849495/817036976** in units of `d² m_b` bits. Check absorption of the thin-angle factor, rare-class endpoints and pattern counts uniformly when `e_i-e_B` grows.
2. Test both old density floors box by box and attack the normalized complete-band lower mean at a clamped transition. Check that saddle comparisons use the actual G.25 reference in the parent box.
3. Inspect both uses of the rational second moment and the one-field comparison of the normalized profiles. Independently recompute the 512 private rows and all public charges, including the factor `κ/3` in the private arrival cost.

I have no identified GAP under the stated premises. An effective input threshold and an independent verdict are outside this researcher's proof.
