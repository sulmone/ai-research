# Round r01 · T1 independent check

I checked the supplement against the supplied KeyBreak PDF (SHA-256
2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9),
the published two-width supplement [B], its closure review, and the
2.510 paper [R]. Page numbers below are KeyBreak's printed pages.
The verdict uses the stated RH, Dirichlet GRH and corrected KeyBreak premises.

**Finite schedule and field — ROUTINE, written out, with eventual
validity PROVED.** Pages 104–105, 109–110 and 122–128. The least odd degree
changes the real threshold by less than two for large inputs. The affine
fixed point lies \((160/140609+o(1))t\) below the clamp. The rounding loss
is at most \(1/(1-r)\), so strict decrease and logarithmic depth hold.
At each fixed level \(e_i/\log_2 M\to x_1r^{i-1}\). At moving depths
the parent, child and box width bit lengths have bounded ratios.

The G.57 height margin is \(6972165/204259244\) in units of \(d^2m_b\).
The raw guard leaves \(241/1000\) in units of \(n\). The suffix child
denominator gap is at least \(13491t/31906-O(1)\) before the clamp and
\(e_B/3\) at the clamp. The level-one own-parent gap is \(61/500000\)
in \(\log M\) units. The exact band checks give 272 low and 240 high
bands and strict disjointness and separation at both widths. The
largest conditioned root modulus uses at most three primes at most
\(Y_1\). Top private parents impose a rational congruence only.
The Gaussian root margin is \(67/200\) in \(\log M\) units. H.1's
finite sampler and original-law setup rejection apply at the new scale.

**Rational populations and point densities — PROVED.** Pages 38–39,
45–48, 105–112 and 123–124, and [B, Lemma 1]. For ordinary and
incoming counts, Parseval divides by \((Q-1)(q-1)\). The twists cancel
\(q-1\) after the large sieve. Injection of \((r_0,s')\) into residues
modulo \(Qq\) gives the two sampling-window denominators. Averaging
the root row adds \(1/q\). Factor recovery in the disjoint intervals
gives energy \(O(Mq\,m(q))\). For an individual top prime the divided
convolution has length \(O(MV^2/p)\) and uses only the \(Q\)-character
sieve. Each cell cuts energy by \(K^2\), costs \(K^4\) at its squared
threshold and costs \(K^2\) across the union. This recovers the averaged
failure bound and matching population second moment. The excluded
slope contributes zero in both.

The G.12/G.17 progression margins below \(-1/4\) are at least
\(283/8000\) in \(\log M\) units before the mesh and density losses.
In the suffix \(q/V^2\le B^{-5/3}\), leaving
\(1392889859/1283988600\) in \(\Lambda\) units after inverse rational
density. Both top own-parent powers are strict, including \(1/500\)
at the high width. G.6 uses spacing \(2|G(P)|\) after dividing by
the root. The saddle ratio uses the actual same-box G.25 reference.
The saddle displacement costs \(O((1+\log q)^2/(\log X\log y))\) in
the log ratio in addition to the B.27 ratio error. The height guard
only bounds the density loss. The smallest point and joint floor
margins are \(371/75000\) and \(135770089/64199430000\) in \(\Lambda\)
units. The H.2 box bound uses the modulus of the actual request.

**Separate periods and clamp concentration — PROVED.** Pages 64–68,
109–117 and 125, and [B, Lemma 2]. Write \(L=d^2m_b\) and \(E=e_i-e_B\).
The suffix log endpoint and period have leading terms
\((1+2v_H)\kappa^{-3}L+d((4/3)e_B+sE)\) and \(\kappa^{-3}L\),
respectively. Fixed-power losses in the log widths are \(O(t+E)\).
The inverse mesh has log \(o(t)\). Subtracting \(15/32\) times the
endpoint from \(33/32\) times the period gives
\[
-\frac{6849495}{817036976}L-\frac{153}{640}dE+o(L+dE).
\]
This controls G.38 including division by the density. In the thin
ellipse the error contains \(m_r^{33/32}\vartheta\). The bound by
\(\max(m_r,m_r\vartheta)^{33/32}\) has the same leading period because
\(m_r\vartheta=2|G(P_r)|b_1b_2/q\). The extra \(4k'\) in the G.32
rare-class term costs \(O(t+E)\) bits, against positive decay
\((21559038/7294973)L+(51/100)dE+o(L+dE)\). At the fixed changed
boxes the corresponding leading decays are \((15/32)d\log_2 V\)
and \(d\log_2 V\).

The angle and root divisor cancel in \(L_r/(2ym_rY)\), whose
logarithm is bounded below by \((d-3)\log V-O(d+\log Y+\log y)\).
It grows uniformly through the clamp. The inner and outer grid
bounds use the same per-tile phase count. The G.35 dilation costs
\(O(\log y)\) in its logarithm, including the content and angle
factors, and the saddle converts this to a polynomial in \(D\).
The thin phase error has no rare-class inverse density. The small
radius tail \(O(y^{-2C_R})\) is absorbed by taking a fixed \(C_R\)
after the density bound.

After pattern and avoidance division the log endpoint remains
comparable to \(d\log y\) and the relative interval exceeds
\(y^{-5/12}\). C.19–C.20 cost \(D^{-1/3+o(1)}\).
The logs of \(U_c\) and \(B_\nu\) are \(o(L+dE)\) including
when \(E\) grows. The \(E_\nu\) terms in G.31–G.32/G.38 have
no separate-period multiplier. Their factorial decay beats
\(m_0\Lambda_d\), as do the endpoint decay and finite-law error.
C.8–C.9 use the common content and fourth norms of conditional
means. For thin pairs, the signed mixed terms can be dropped.
G.9 bounds the indicator product, and the rational strip fraction
is \(O(1/K)\). The diagonal needs only the inverse mean.

At the clamp the normalized complete-band mean is at least
a constant times \(R\,c(q)/\log P\). The harmonic sum over the
complete cell cancels the per-parent \(1/P\). The deletion of primes
dividing \(NG(P)\) removes a vanishing fraction. The reference is in
the parent box with \(y=B\), and the geometric factor is at least
\(V_i^2/Y_i\ge B^{5/3}\). Even using the old joint floor, the margin
above the required \(\Lambda_d/50\) is \(649/111300\) in \(\Lambda_d\)
units. At the changed boxes the geometric factors have fixed
positive powers of \(M\). This supplies the mean lower bound used
by the proxy moment, residual estimate and second-moment bound.

**One field and both rational second-moment uses — PROVED.** Pages
118–122 and [B, Lemma 3]. On own rational success, replace the own
normalizer by its deterministic equivalent up to constants before
dropping the parent mask. At an incoming internal query, the
arbitrary-environment mean has factor \(R/m(q)\) for the same
population. Root flatness and Cauchy–Schwarz against the matching
rational second moment give the square root of the incoming failure
bound. On rational success truncate at a constant times the propagated
profile and charge the excess using its own tail and second moment.
This keeps the recursion linear in the next bad mass. Iteration
costs \(jD^{O(j)}\), which fits the stated error margins.

Backward induction gives the same original-law internal bad indicator
for either top mark. Both profiles lie between \(1/q\) and a fixed
power of \(D\) times \(1/q\). This controls both the change of weights
and the change of normalizer. The top aggregate rational failure uses
the matching second moment for its own complete-cell population
\(m_J\). On success the cell normalization cancels the prime-count
logarithm, and Cauchy–Schwarz against the internal bad mass costs one
square root. The polynomial cell union uses the same field throughout.

**Admissions, costs and extraction — ROUTINE, written out, with the
cost bound PROVED.** Pages 92–93 and 127–144, [R, Sections 2–6 and 9]
and the final sections of [B]. Positive masses with
\(\sum_a\alpha_a z_a=1\) give the central tuples with
\(2k_a/d\to\alpha_a\). The common product set gives the same-class
pairs, the share-a-prime bound is negligible, and the determinant
bound gives distinct canonical ratios. The reciprocal divisor cover
charges the entire fresh-block arrival probability. Stirling gives
\(\kappa\alpha_a/3\) for the pair of factorials in each band because
\(d\log d\sim(\kappa/3)\Lambda\). The earlier bands' factorials cancel
their full contributions, leaving the stated tail sum.

The local caps count trials and opportunities on failed work.
Their geometric and Chernoff bounds allow the conditional child
union bound. The enlarged H.31–H.32 budgets price confidence, and
the stopped admission caps price the actual searches. Partial
harvest uses the pre-H.14 specified-prime estimate at positive
slack. The checker also verifies that the unmodified H.3 exponent
\(201/100\) on public recognition would leave every recognition row
below the winner. Only retained occurrences enter dense arithmetic
and the expanded height. E.17 and irreducible parity reduction
supply the integral power-basis root case. The padded private
stage, separate records and public continuation preserve E.5.
The first private gcd, conditional epoch bound, persistent trial
divisor and verified splits give the expected bound for full
factorization and termination on every tape.

**Independent arithmetic.** The checker at
[work/T1/check-sol.py](unpublished:check-sol.py) checks all 512
private rows, all public and auxiliary rows, the exact band geometry
and the numeric margins. It encloses square roots above by integer
bisection and uses \(3^{100}<2^{159}\) for the products and root row.
The raw row at level two attains the leading parameters
\(43\kappa/30\) and \((1+v_2)/(3\kappa b)\), with the quota and
admission slacks charged. The independent maximum is
\(79700976721/32099715000\). The headroom below \(2.483\) is
\(326953/4012464375\). Astra's ledger also passed, including the
three finite schedule checks. The round had no heavy check request
or output under results/r01-*. The positivity checks are asymptotic.

VERDICT: ESTABLISHED 79700976721/32099715000
