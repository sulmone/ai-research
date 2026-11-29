# Round r02 · T2 researcher submission

**Claim submitted for checking.** On every fixed input, complete factorization with multiplicities has expected bit cost at most
\(\exp((c+o(1))\Lambda)\) under RH, Dirichlet GRH and the corrected KeyBreak estimates, where

\[
 c=\frac{276637657422611}{111574509075000},\qquad
 \frac{2480}{1000}-c=\frac{67125083389}{111574509075000}>0 .
\]

Raw draws at internal level two bind. The claim includes all three fixed slacks of \(1/10000\). T1 was accepted in r01. This submission extends its proof to the revised-floor A+B+D witness in the design audit. It changes the degree, base, finite field law, private grid and joint-density budget. The comparison and all later failure estimates use one draw of the new field. [T2 supplement](../../../frozen/supplement-c2.4794.tex) · [Exact ledger and finite checks](unpublished:ledger.py)

| Step | Researcher status | Evidence |
|---|---|---|
| Finite program, height and geometry | ROUTINE (written out), eventual validity PROVED | At \(\kappa=.7398, b=.9353\), the affine fixed point is below the clamp by \((710/4205763+o(1))t\). The G.57 height margin is \(59705495/67482588132\) in units of \(d^2m_b\). There are 273 low and 239 high bands. KeyBreak pp. 104–105, 122–128. |
| Rational populations and same-box point means | PROVED | Use G.14 with the matching population second moment for each incoming query, and G.18 at an individual top prime. Recompute G.25 with the actual Gaussian and box. The point floor remains valid with local slack. KeyBreak pp. 45–48, 106–112, 123–124. |
| Replacement for the joint floor | PROVED | The largest leading joint loss is \(\mathcal L_*=344519408365897/223149018150000\) in \(\Lambda\) units. It exceeds \(25\kappa/12\). The new uniform dyadic exponent is \(\lceil (172270861633856/82542821813685)t\rceil\). The ratio of the actual eligible population to H.2's box size proves each local floor first. KeyBreak pp. 104–105, 123–124, 127–128. |
| Absolute means and concentration through the clamp | PROVED | For the complete normalized incoming band, summing the single-parent means costs one logarithm. Use the parent's box, its child cutoff, and \(V_i^2/Y_i\ge B^{5/3}\). After charging even the full joint slack, the margin above \(\Lambda_d/50\) is \(10864565707/278936272687500\) in \(\Lambda\) units. The G.38 decay at the bottom has coefficient \(163945255/269930352528\) in \(d^2m_b\) bits. The separate-period and endpoint bounds control every \(e_i-e_B\ge0\). KeyBreak pp. 109–117, 123–125. |
| One field and propagation | PROVED | The comparisons in G.46–G.50 use actual conditional means. The high and low profiles weight identical internal bad indicators. G.54 reorders within each complete cell, and the polynomial union gives simultaneous good supply. KeyBreak pp. 118–122. |
| Local quotas, private admissions and extraction | ROUTINE (written out) | H.16 gives the three local success bounds. The stopped process pays failed calls and admissions. The common good-prime set supplies both coordinates. The private-root fibre law, verified splits and persistent trial division give complete factorization and termination on every tape. KeyBreak pp. 92–93, 129–144 and the reviewer system's staged-shape paper. |
| Bit-cost maximum | PROVED by exact arithmetic | Compare every private stage, all four public request types and all backend rows. The square-root endpoints are enclosed by integer square tests. The products and integral-root charge uses \(3^{100}<2^{159}\). The original H.3 public recognition price of \(201/100\) also fits. |

**Finite replay.** Run `python3 -IB work/T2/ledger.py` from the project root. All assertions passed. For input bit lengths \(n=2^h+37\), with \(h=72,145,380\), the first clamped indices were 12, 19 and 45. The replay checks the rounded recurrence, band boundaries, height guard, geometric surplus after the rounded quota, and the leading endpoint/period scales at each active suffix level. The analytic error estimates and eventual input threshold are paper arguments. There is no heavy computation request.

**Requests for Sol**

1. Audit the replacement of (G.3) at every use of (G.6) and (H.16). Check that the common-field argument uses the actual normalizer on both rational success and failure. A proof which imports the source's \(25t/12\) budget for the suffix would leave a gap.
2. Check the smallest absolute mean at a moving depth, including a transition with \(y_i=B\). Verify the unmasked complete parent sum, the weight normalization, the harmonic prime sum after deletions, and the charge of \(1/\log V_i\). The stated positive margin includes the full \(\delta\).
3. Check that the G.32 endpoint and G.38 separate-period errors both decay uniformly after all cutoffs, including the thin-angle factor. The coefficient \(163945255/269930352528\) is much smaller than the source's \(1/25\). The proof uses its strict positivity and the extra term proportional to \(d(e_i-e_B)\).
4. Recompute the exact maximum independently. The binding formula is \(b+\epsilon+\delta+43\kappa/30+(1+.51x_2)/(3\kappa b)\), where \(x_2=.061(51/430)\).

No proof gap identified under the stated premises. Independent T2 verdict pending.
