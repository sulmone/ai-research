**(1) Independence from conditional inputs**
No—the $194571/100000$ bound uses none of those as unproved inputs. In `supplement-r22.tex`:
- **Lines 17–20 & 2201–2232 ("Fixed Hybrid R witness"):** Prove $1.94571$ under the Section 18 (`\ref{sec:bank-floor}`) standing premises alone, re-parameterizing Section 20's (`\ref{sec:recursive-residual}`, lines 2005–2105) recursive residual program.
- **Lines 1805–1864:** The point-order bounds `(31)–(32a)` are *proved* unconditional theorems ("independent of this numerical improvement", line 1803) establishing lower-bound obstructions, not unproved inputs.
- **Lines 1906–2003 & 2234–2434:** The public-row sampler `(33)/(34)` and hypothesis `(38)` ("Open hypothesis", lines 2383–2396) belong exclusively to the separate conditional mixed-row program targeting $1.938$ / $1.91054$ ($<1.923$).

**(2) Soundness of Hybrid R size-gate**
Yes, sound. Before invoking the proved r20 subroutine ($C_{20}<1.947$), exact division and $a \le 2^{L_m} \le N^\mu$ are checked on *both* cofactors (lines 2036–2047, 2213). Every eligible input has expected cost $\le L[C_{20}\mu^{1/3}+o(1)]$; $n$ deterministic slices of $L^*[1.947 u_+]$ bound timeout exhaustion by $2R_{\text{shape}}2^{-n}=o(1)$ and charge failed draws via stopped arrivals `(36)`, while preserving E.5 root hiding (lines 2051–2085).

**(3) Final vote:** **1.94571 (r22–r23)**. (Prior hesitation resolved now that r22/r23 are inline.)

### Next steps
1. **Derive the exact algebraic infimum of the Hybrid R family:** Formulate the contact equations for $(b,\kappa,T,s/m)$ under `(35)–(36)` and `(28)–(29)`. *Payoff:* Pinpoints the true floor of recursive-residual schedules below $1.94571$. *First milestone:* Rational interval bracket of width $10^{-12}$ isolating the zero-slack Hybrid R root.
2. **Test hypothesis (38) via the r23 collision inequality (41):** Estimate the two-row collision sum $c_2 = \sum_i p_i^2$ on good-ideal projections in `(0.81, 0.84432]`. *Payoff:* Either refutes `(38)` for the r22–r23 pool or guides a viable public-row sampler toward $1.91054$. *First milestone:* Asymptotic upper/lower bound on $c_2$ in a single-level model of completed private rows.
3. **Repair the `[CT]` citation in `supplement-r22.tex` (line 2448):** Replace `Hexagon 2610.00200v2` with the exact Cureton–Thorner identifier matching the Lean check. *Payoff:* Clears the sole bibliography defect. *First milestone:* Clean TeX build with updated SHA-256 manifest.