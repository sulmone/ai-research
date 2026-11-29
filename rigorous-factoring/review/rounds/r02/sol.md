# Round r02 · T2 independent check

I checked the T2 proof and ledger against the supplied KeyBreak PDF
(SHA-256 `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`),
the published two-width proof [B] and its closure review, the staged-shape
paper [R], and the r01 transfer. Page numbers below refer to KeyBreak.
The verdict uses the submission's RH, Dirichlet GRH and corrected KeyBreak
premises. The round specifies no heavy check, and `qb` contains no results.

**Finite schedule and field — ROUTINE, written out, with eventual validity
PROVED.** KeyBreak pp. 104–105, 109–110, 122–128. The degree rounding
is bounded by two, so \(\Lambda_d\sim\kappa\Lambda\). The affine fixed
point is below the clamp by \((710/4205763+o(1))t\). The accumulated
ceiling error is bounded by \(1/(1-r)\). Each active step decreases
eventually, and \(j=\Theta(\log D)\) because the unrounded excess must
fall from order \(n/d\) to order \(t\). For fixed \(i\), the base and
additive terms vanish relative to \(\log M\), leaving \(x_i=x_1r^{i-1}\).
The exact recurrence inequality for the suffix includes a clamped child.

The G.57 height margin is \(59705495/67482588132\) in \(d^2m_b\) bit
units. It absorbs the width ceiling and the polynomial overhead.
The raw-value guard has leading slack \(241/1000\) in \(n\) units.
The unclamped suffix child gap is \(134107t/318114-O(1)\), and the
clamped gap is at least \(e_B/3\). The 512 bands split 273 low and
239 high, with strict band and width gaps before integer rounding.
The level-one own-area power is \(61/500000\) in \(M\) units.
The product of distinct primes in the coefficient conditioning is
at most \(Y_1^3\). The top parent divides the rational form and adds
no polynomial-root condition. The Gaussian margin \(2v_H-3x_1=67/200\)
absorbs \(20A^2t=o(\log M)\). The kernel basis bounds and H.1 then
give the required image comparison and conditional finite-law error.

**Rational populations and same-box point means — PROVED.** KeyBreak
pp. 38–39, 45–48, 106–112, 123–124 and [B, Lemma 1]. For an
ordinary or aggregate query, unique recovery gives the product
convolution energy \(O(Mq\,m(q))\). Summing over admissible slopes
uses the injection into the unit group. Dividing by \(q\) gives the
root average. Each cell reduces energy by \(K^2\), costs \(K^4\) in
the squared threshold and contributes to a union of size \(K^2\).
The same principal term and square error prove the matching G.14
second moment for the full population. An individual top prime has
the divided convolution and only the \(Q\)-character sieve of G.18.
G.12 and G.17 leave margins below exponent \(-1/4\) of at least
\(4987/32000\) internally and \(283/8000\) at the top before lower
order factors. At fixed boxes the own and incoming errors gain
strict powers of \(M\). In the suffix the inverse rational density
leaves \(9598219011713/8925960726000\) in \(\Lambda\) units from
\(q/V_i^2\le B^{-5/3}\). The \(q/M\) term has a strict \(M\)-power.

In G.6 the divided progression spacing is \(2|G(P)|\), and its
reciprocal cancels the spacing factor in the Gaussian mass. The
rational predicate and eligible parent units give the G.27 unit
condition. The actual G.25 reference gives the pointwise mean and
the B.27–B.28 saddle ratios. The height cap bounds the uniform loss
exponent. The ratios use the actual normalizer throughout.

**Joint floor and absolute mean — PROVED.** KeyBreak pp. 104–105,
111–117, 123–124, 127–128 and 132–134. Summing the point lower bounds
over the actual rational population and applying H.2 to a nonempty
box cancels its request modulus. The remaining \(1/\log V\) costs
\(o(\Lambda)\). The suffix joint loss is
\(344519408365897/223149018150000\), above the old \(25\kappa/12\)
budget by \(1181968284419/446298036300000\). All four local floors
hold with the stated ceilings. The uniform floor is their weakest
bound, with exponent \(\lceil(172270861633856/82542821813685)t\rceil\).
The point floor remains valid with margin \(151/31250\) in
\(\Lambda\) units after slack at its worst row. G.6 takes the revised
joint floor, and H.15–H.16 use the local floors for each request.

For the incoming internal mean the parent box and its child cutoff
determine the reference. G.48 uses the complete sum before applying
the denominator mask. Normalized weights in a cell have a fixed lower
bound. Since \(\log\ell/\log y_i\) is bounded, finitely many B.27
comparisons and B.28 give \(c(q\ell)/c(q)\asymp
\ell^{1-\beta(2X/q,y_i)}\gg1\), including \(y_i=B\).
Deleting primes dividing \(NG(P)\) removes at most \(O(n)\) choices.
The remaining prime sum costs \(1/\log P\). It therefore yields
\[
\log\mu\ge\log(V_i^2/Y_i)-(\mathcal L_*+o(1))\Lambda.
\]
That remainder includes both the prime-denominator and parent-cell
logarithms. The geometric term is at least \(5\log B/3\) and
increases with \(e_i-e_B\). Even with the full quota slack and ceiling,
the fixed margin above \(\Lambda_d/50\) is
\(10864565707/278936272687500\) in \(\Lambda\) units. At level one
and the top, strict powers of \(M\) cover the analogous mean bounds.

**Separate periods and concentration — PROVED.** KeyBreak
pp. 109–117 and 125 and [B, Lemma 2]. Write \(L=d^2m_b\) and
\(E=e_i-e_B\). For G.38 the separate log period has leading term
\(L/\kappa^3\) up to \(O(t+E)+o(L)\). The log value scale has leading
terms \((1+2v_H)L/\kappa^3+d((4/3)e_B+sE)\). The mesh and fixed
cutoffs cost \(o(L+dE)\) in the logarithm since \(t+E=(L+dE)/d\).
Subtracting \(15/32\) times the endpoint from \(33/32\) times the
period gives
\[
-\frac{163945255}{269930352528}L-\frac{153}{640}dE+o(L+dE).
\]
The thin-angle contribution satisfies the same leading bound because
\(m_r\vartheta=2|G(P_r)|b_1b_2/q=O(MV^3)\).
For G.32 the extra \(4k'\) costs \(O(t+E)\). Its leading decay is
\((150065578102/50611941099)L+(51/100)dE\).
In each estimate half the minimum of the two positive coefficients
is a valid eventual decay constant multiplying \(L+dE\). This
retains room for the \(o(L+dE)\) terms. The fixed changed boxes
instead have decay of order \(d\log V\).

In the thin ellipse, the same phase pairs count sites on inner and outer
tiles. The ratio \(L_r/(2ym_rY)\) tends to infinity uniformly after
cancelling the angle and root divisor. Thus every divided full tile
has the interval length needed in G.9. The logarithm of the G.35
dilation is \(O(\log y)\), so its saddle cost is polynomial in \(D\).
A fixed radius cutoff chosen after the point-density lower bound
covers both tails. Pattern and avoidance divisions leave
\(\log X'\asymp d\log y\) and a relative mesh above \(y^{-5/12}\).
The C.19–C.20 displacement errors are \(D^{-1/3+o(1)}\).
The pattern sizes have log \(o(L+dE)\), and the factorial error beats
\(m_0\Lambda_d\) without a period multiplier. The endpoint and
finite-law errors also fit after an \(m_0\)-th root. The common-content
estimate bounds fourth moments of conditional means. For the signed
thin residual, discard the negative mixed terms and use G.9 and the
G.8 proxy second moment. The strip fraction is \(O(1/K)\), and the
diagonal costs \(O(1/\mu)\). This recovers G.10 at the actual mean.

**Propagation on one field — PROVED.** KeyBreak pp. 118–122 and
[B, Lemma 3]. Own rational success permits replacing the inverse
conditional mean by a constant times its deterministic equivalent
before extending the positive incidence sum. Incoming rational
failure costs the square root of the error by root flatness and the
matching G.14 population moment. On incoming success the actual
normalized mean restores the propagated weight by the same-box
saddle ratio. Truncation at a constant times that profile and
conditional Cauchy–Schwarz on the excess give a linear recursion.
The pass-through mass is already in the next profile. The iteration
loss \(jD^{O(j)}\) fits both error scales. These steps use the actual means and profile normalizers. Backward induction gives
identical internal bad indicators for both top profiles. Comparing
their weights and normalizing masses costs a fixed power of \(D\).
In G.54 the factor \(|J|\asymp P/\log P\) cancels via
\(\rho_J\asymp\rho_P/\log P\) in the same cell. The incoming
aggregate has its own matching second moment. Cauchy–Schwarz costs
one square root of the internal bad mass. The polynomial cell union
then gives a simultaneous good supply on the original field draw.

**Admissions and completion — ROUTINE, written out.** KeyBreak
pp. 90–93, 129–144 and [R, §§2–6, 9], with [B]'s local quotas.
H.16 follows by summing the local point floor and using the joint
floor and goodness thresholds. The same capped trials count all
failures. The conditional child union and capped opportunity tails
close H.4 at each depth. The central tuple argument applies to the
positive masses with \(\sum_a\alpha_a z_a=1\). Same-class pairs of
products from the common good set yield the inverse shape bound
after the shared-prime exclusion. The reciprocal divisor cover uses
the full permitted bands and the fresh-block probability. Its
first-band class balance costs exponentially little by GRH.
The stopped arrival cap gives the earlier-band factorial rebates.
The conservative call bound enters confidence through its bit length. The
partial harvest bound applies to designated small primes of a
nonsmooth input. The first-error coupling covers both coordinates
and the public predicates. Separate padded root records preserve
E.5 through verified public lifting. The first private gcd,
conditional epoch bound, persistent trial divisor and verified
splits then give the expected cost for complete factorization.

**Bit-cost maximum — PROVED by exact arithmetic.** The independent
[checker]\(../../work/T2/check-sol.py\) solves for the private masses
by summation by parts and checks all 512 private rows, the shape and
tree counts, four pairs of public rows and all backend rows. It
also checks the original \(201/100\) public recognition price.
Square roots are enclosed above by integer square tests. The script
uses \(3^{1000}<2^{1585}\) to bound the product and root row.
The H.22 probe bit length has coefficient \(2\kappa/3\). H.6 prices
the fourth power for construction and the third for each retained
evaluation. Only retained occurrences enter the matrix and expanded
height. [R]'s elimination and integral lifting cover verification
and failed reconstructions at those heights. The total requests per
admitted tree and the confidence factors cost \(\exp(o(\Lambda))\).
The fixed level-two limits give the binding raw row, with both
admission and quota slacks charged. The exact headroom below 2.480
is \(67125083389/111574509075000\). Astra's ledger also passed,
including its three finite recurrences.

VERDICT: ESTABLISHED 276637657422611/111574509075000
