# Round r04 independent check

The conditional fixed-input expected bit bound is
\(\exp((913/400+o(1))\Lambda)\) for complete factorization with
multiplicities. The program terminates on every tape. The bound uses
RH, Dirichlet GRH, and the corrected KeyBreak estimates transferred in
T2 and r03. The cost improvement over r03 is \(61/1200\).

I checked KeyBreak’s printed pages against the PDF with SHA-256
`2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`,
and checked the transfers against the revised design-B proof, T2 and
the staged-shape paper. Both Python ledgers passed. The independent
script reproduces r03 and computes all r04 cost rows and margins with
rationals. Its finite replays include 512 top bands at each of three
input bit lengths, the two sides of the near/far split, terminal
excesses 1 through 5, and 1,990 reciprocal boundary cases.
There was no `results` directory in this checkout.
[Independent checker](unpublished:check-sol.py)
· [Submission](unpublished:supplement.tex)

## Proposal arithmetic and pair law — PROVED

KeyBreak pp. 87–89, 136–138 and 142–144. Integer interpolation works
with \(2Q_0-1\) products at input length \(\lceil s/Q_0\rceil+C_{Q_0}\).
Evaluation and interpolation have fixed matrix sizes. Clearing their
fixed denominators, recombining the products, and copying work arrays
cost \(O_{Q_0}(s)\) by scans. With \(a=18/17\),
\((2Q_0-1)^ {17}<Q_0^{18}\). The ratio of recursive cost to \(s^a\)
tends to \((2Q_0-1)/Q_0^a<1\). Choose a fixed base threshold to bound
it below one and absorb the scan cost by induction. Operand signs
take one further scan.

The reciprocal is computed once per odd candidate by quadratic
division. For \(0\le z<2^{2s}\), the reciprocal quotient is below the
true quotient by at most one after taking floors. A shift computes its
floor and one subtraction restores the remainder. Coefficients and
scalar residues stay below \(p\), so every modular product satisfies
this input bound. Initial reductions of the original coefficients of
\(f\) cost polynomial time in \(n\) and \(s\). Addition and subtraction
need at most one modular correction when both inputs are normalized.
The independent boundary checks include 906 correction subtractions.

Binary powering uses \(O(s)\) modular operations per scalar power
and \(\operatorname{poly}(d)O(s)\) per polynomial power. Multiplication
and reduction modulo an already monic polynomial need no inverse.
Outside exponent loops, normalize a divisor once, then remove one
leading term at every division step. Check an inverse by multiplying
the Fermat candidate by the original coefficient. Over primes this
returns the field inverse for a unit. Over composites a passed check
still certifies an actual inverse. Reject a failed check or a degree
or split violation. Euclidean degree decreases, the split tree cap,
and the attempt caps thus bound all inverse and division counts by
polynomials in \(n,d\) on every tape. Sorting, root and product checks,
and the capped scalar draws fit the same bound. This gives
\(\operatorname{poly}(n,d)(s+1)^{1+a}\) per candidate, including the
quadratic reciprocal setup.

H.24 charges \(\operatorname{poly}(n,d)S^*\) candidates. Their total
power is \(2+a=52/17\). At a true probe, monic normalization preserves
the zeros and the gcd with \(X^p-X\) gives the same sorted root list.
Identical scalar blocks give identical successful split tests and
timeouts. An ideal accepted pair still has probability
\(2/(d2^{S^*})\) per proposal because the final uniform index ranges
over all \(d\) positions. At the first false composite pass, H.25 has
already charged the disagreement, regardless of subsequent inverse
or root tests. The upper bound covers work on that branch. H.23's
simultaneous separation and the acceptance and exhaustion bounds in
H.25–H.26 therefore transfer. The factorial in H.22 gives
\(\log S^*=(2\kappa/3+o(1))\Lambda\). The construction row is
\(104\kappa/51=4849/2125\).

## Finite schedule, field and density — PROVED and ROUTINE

KeyBreak pp. 45–48, 104–117 and 122–128, design B Lemmas 1–2,
and T2 §§2–3. The exact degree test differs from its positive
real threshold by less than two. Hence \(\log_2 M=(\kappa^{-3}+o(1))L\)
also for \(\kappa>1\). For the integer recurrence the excess after
\(h\) steps is between \(r^hE_1-1/(1-r)\) and \(r^hE_1\) until
clamping. The depth is \(\Theta(\log D)\). For excess 1 through 4 the
child is at \(B\). The width ceiling increases both geometric gaps.
The own area grows by at least \((2g-1)e_B+(2s-1)E\) in bit logs.
The width over the child has bit-log gap at least
\((g-1)e_B+(s-r)E\). At the top, a ceiling of \(v\log_2 M\) is
computed by integer power comparisons with a fixed denominator.
All floor and ceiling shifts in the band tests cost \(O(1)\) bits.

The 158, 180 and 174 top bands have minimum width-over-child power
\(1/25000\), separation power \(154474907071/4096000000000000\),
individual area power \(24292867/800000000000\), and incoming area
power \(1899/20000\), all in \(M\) units. The G.17 error has a
further saving of \(151278601/5120000000000\) past \(M^{-1/4}\).
This last comparison uses the cofactor lower endpoint
\(M^{1+v-z_h+o(1)}\), and the largest child modulus \(M^{x+o(1)}\).
Dividing by the main term incurs inverse density, the cell loss,
and logarithmic factors whose combined log is \(o(\log M)\).
The G.12 internal comparison saves \(386929/3200000\) past the
same power. The individual G.18 terms are \(\ell/V^2\) and \(1/M\).
The incoming aggregate uses \(q/V^2\) and \(q/M\). Its product
energy is the count of pairs since each distinguished prime is
recoverable in its own range. The matching second moment and
root-averaged failure bound follow by the same normalization in
G.14–G.18. The internal variance term \(q/V_i^2\) has positive decay
\(2970917886683/2653708500000\) after inverse rational density, in
\(\Lambda\) units. The \(q/M\) term saves at least \(1-x\) in
\(M\) units. The cell union and \(K^4\) fit these fixed gaps.

The G.57 height guard has gap \(4984720795/1868224212\) in \(L\)
units. The raw size guard has gap \(1513/6250\) in \(n\) units.
The Gaussian conditioning gap \(2v_H-3x=23123/100000\) in \(M\)
units absorbs \(20A^2t=o(L)\). The two-point kernel norm bound
uses \(\sigma/V^2\ge n^{10}\) throughout. A top private parent
supplies a rational residue only. Coefficient conditioning uses at
most three compatible small prime equations, all at moduli at most
\(Y_1\). The H.1 size, content and gcd checks transfer on the one
original Gaussian field law before acceptance.

Write \(p=b\kappa^2\) and \(H_b=g+(1+2v_H)/p\). The algebraic
endpoint ratio after division of its bit log by \(d\) is bounded by
\((H_be_B+sE+o(t))/(e_B+rE+O(1))\) in child-log units.
This is at most \(H_b+o(1)\) uniformly since \(H_b>s/r\).
Below or at \(\lfloor\sqrt d\rfloor e_B\), the rational width log
is \(o(\log M)\). Above it, \(e_B/E=O(d^{-1/2})\) and the
algebraic ratio is at most \(s/r+o(1)\). The rational log scale
there is at most \(1+sx+o(1)\) in \(M\) units. At a top
width it is at most \(1+o(1)\) after removing the private prime.
All relevant saddle parameters are bounded between positive
constant multiples of \(d\), so \(u\log u=u\log d+O(d)\) uniformly.
The near, far, and maximum top joint losses are respectively
\(3959016908389/2653708500000\), \(147091876391/116763174000\),
and \(8754194928184/6293933134875\). The near loss is largest.
The printed point and joint floors still hold with the quota slack.

For the absolute mean use the actual parent box in the incoming
test. As defined in G.9 and G.48, the normalization **divides the
weights by their maximum**. Thus the normalized weights lie in
\([c_0,1]\) for a fixed \(c_0>0\) within the cell. G.6's Gaussian
mass cancels its progression spacing. The point mean for a surviving
parent \(\ell\) is comparable to \(c_i(q\ell)/\ell\).
The saddle displacement is bounded by
\(O((1+\log\ell)^2/(\log X\log y))=o(1)\) by B.27–B.28.
Consequently this density ratio is comparable to
\(\ell^{1-\beta}\ge1\) before division by \(\ell\).
Deleting the \(O(n)\) prime divisors of \(NG(P)\) leaves
\(\gg P/\log P\) terms in a complete cell. Summing costs one
logarithmic factor. The ordinary rational population contributes the
other logarithmic factor. With the full quota slack, the two absolute
means clear \(\Lambda_d/50\) by \(868144979/2653708500000\) in
\(\Lambda\) units. H.2's upper bound for the nonempty lattice box
cancels the modulus factor when passing to the joint request density.

The log-period majorant is \(\log_2 M+O(t+E)\). At an internal step
the retained value log is at least
\(((1+2v_H)\kappa^{-3}+o(1))L+d(ge_B+sE)-O(t+E)\).
In G.38 the savings on \(L,dE\) are
\(759016908389/2989158739200,153/640\). In G.32 they are
\(1959016908389/1401168159000,51/100\), including \(4k'\).
All four numbers are positive. Since \(t+E=(L+dE)/d\), any fixed
padding powers of the cutoffs cost \(o(L+dE)\). The top comparison
has value log of order \(d\log V\) and period log \(O(\log M)\).
The G.9 thin tile uses the same separate-period majorant since
\(m_r\vartheta=2|G(P_r)|b_1b_2/q\). Its minimum divided length
grows uniformly by the evaluation norm and the bounded logarithmic
ratios of the cutoffs. The mesh and pattern divisions preserve
\(\log X'\asymp d\log y\) and a relative cell length above
\(y^{-5/12}\). The log-displacement estimate is
\(D^{-1/3+o(1)}\). The factorial remainder has no period multiplier
and its negative log dominates \(m_0\Lambda_d+A\log D\).
Thus the positive period coefficients survive the high-moment root.
G.8 centers the proxy at the actual mean. The G.10 nonthin residual
uses the common-content fourth moments. For thin pairs the two
negative mixed terms may be dropped and G.9 and the proxy second
moment control the remaining terms. The strip fraction is \(O(1/K)\)
and the diagonal costs \(O(1/\mu)\). These give the required
conditional tails and relative second moments.

## Field supply, admissions and verification — PROVED and ROUTINE

KeyBreak pp. 118–122, 129–144, design B Lemma 3, and the staged-shape
paper §§2–6 and 9. Replace the inverse own mean by its comparable
deterministic bound on rational success before extending the positive
incidence sum in G.46. Restore each cell’s normalization after G.48.
The same saddle ratio identifies the restored mean with its active
profile. Cauchy–Schwarz with the matching population moment gives
the square root of the incoming rational failure bound. On success
truncate at a constant times the profile and apply the conditional
tail to the excess. Pass-through is included in the next profile.
The resulting linear recurrence can pay \(jD^{O(j)}\).
All three profiles use the same internal indicators by backward
induction in the common field and child lists. Their normalized
weights differ by at most \(D^{2C}\) since the original weights are
between \(1/q\) and \(D^C/q\). For G.54, with
\(T=V^2/\log V\) and \(m_J=T\rho_J/q\), the per-point weight
\(P/(|J|T\rho_Pc(1))\) is comparable to \(1/(q m_J c(1))\).
Indeed \(|J|\asymp P/\log P\) and \(\rho_J\asymp\rho_P/\log P\).
One square root of the internal bad mass and a polynomial union of
complete cells give three-quarter supply across all widths on the
same draw.

Summation by parts gives positive private masses with
\(\sum_h\alpha_hz_h=1\). Central tuple spans are
\((2+o(1))E_h^{\rm priv}/l_h\), which fit the fixed-fraction bands.
The two coordinates use the same good product set. The square-class
pair lower bound dominates pairs with shared primes since the first
prime log is of order \(L\), whereas \(\log 2^{\omega(N)}\)
and the log inverse product density are both \(o(L)\).
For upper arrivals the reciprocal divisor cover uses the full
permitted bands. Its first-band balance applies since
\(k_1E_1^{\rm priv}\asymp n\). The exponential moment for stopped
arrivals bounds overflow while charging failed screens, with the
earlier-band factorial rebates. The three slacks are fixed at
\(1/100000\). The H.4 candidate, opportunity, and child caps give
the conditional success and cost bounds on the actual search tree.
The conservative call bound includes both private coordinates and
all stages via \(1+2mR_s+2P_{\rm raw}\) as in T2.
Its bit length keeps the recognition confidence factor polynomial.

The Jacobi reduction, powers-of-two rule, swaps, and ordered
subtractions preserve the sign. Each positive odd subtraction
forces a bit shift before another subtraction. The sum of operand
bit lengths decreases on every shift. This gives \(O(s)\) scans of
\(O(s)\) bits, in addition to the quadratic initial reduction.
At a true probe the sign agrees with Euler's criterion for each
permitted atom. The H.25 first-error event accounts for a composite
table entry and the same quadratic cost applies there. Only retained
occurrences read the probe table. Trial work and failed trees use
their own quotas and local records. Verified square extraction,
including duplicate rows, preserves the private root fibre of E.5.
The first private gcd thus has conditional split probability at least
one half on public success. The fresh-epoch bound gives a geometric
expectation. Persistent trial division covers finite exceptional
sizes and all tapes, and exact prime and divisor checks with
\(O(n)\) recursion nodes cover multiplicities.

## Cost maximum — PROVED

The independent ledger prices every private stage and each public
recognition and raw row. It encloses square roots upward and uses
\(3^{100}<2^{159}\) for the product and root bound. Binary dependence
costs \(5b/2\); assembly costs \(2b\). The near raw row is
\(6056826551809/2653708500000\), and construction is
\(4849/2125\). The runner-up is the final private screen at
\(1318708235595798586695367/577753254339282000000000\).
Its strict gap to the retained-sign cost is
\(13567433612578304633/577753254339282000000000\).
The largest charged coefficient is \(b+4\kappa/3=913/400\).

## Lower bounds for the specified ledger — PROVED

KeyBreak pp. 111–117, 123–125, 136–138 and 142–144, and the staged-shape
paper §7. Integration of \(3wT(w)\) gives the private mass identity,
including atoms at both endpoints. The bound \(T(w)\le3(u-2w)\)
holds between nodes and \(T(w)\le3(u-2w_1)\) before the first node.
Integrating the improvement \(18w(w_1-w)\) over \([0,w_1]\)
subtracts \(3w_1^3\). Since \(t_0\le u/2\), this implies
\(u^3\ge8/3\) and \(3y^3\le h_u(t_0)-1\).

At the terminal step the stipulated charges give
\(J\ge\kappa g/3+(2+2H)/(3\kappa b)\). Write
\(A_0=(2+2H)/(3\kappa b)\). The necessary inequalities are
\(g\le3(u-A_0)/\kappa\) and
\((2b-\kappa/3)g\ge b+A_0+\kappa/50\).
Since \(g>0\), the latter forces a positive coefficient of \(g\).
Substitute the upper bound for \(g\), then use
\(H\ge3\kappa t_0^2/4\). This yields
\(t_0^2\le2b(c-b)-(c\kappa+\kappa^2/50+4/\kappa)/3\).
The top recognition row gives
\(u\ge 2H/(9y^2)+(201/100)y\). The same area requirement gives
\(t_0^2\le6y^2(u-(201/100)y)/\kappa\).

In each closed rectangle, clipping the upper \(\kappa\) endpoint
uses the upper \(U=c-b_{\min}\), so every feasible point remains.
The projected midpoint \(c/2\) gives the upper bound on \(b(c-b)\).
The penalty in \(\kappa\) is convex, with monotone derivative.
Its endpoint minimum or the sum of termwise minima bounds it
from below. Clipping \(T\) at \(U/2\) preserves the range where
\(h_U\) increases. Clipping the **argument of the maximum** at
\(2U/(3\tau)\) is valid because this maximizes
\(y^2(U-\tau y)\) on the nonnegative line. When the cube-root
upper bound lies below that point, the polynomial is increasing
throughout the full feasible interval. Use \(\kappa_{\min}\) in the
denominator and round both radicals upward. The two closed children
cover their parent, including the shared edge. The independent
implementation reproduces 230 leaves at depth 25 for \(4659/2000\)
with original construction, and 759 at depth 27 for \(4563/2000\)
with free construction. A second pass using convex tangent bounds
and finer outward rounding closes both budgets as well.

The analytic legacy comparison follows from the separately stipulated
G.38 period convention. Its last-step charge is
\(16/(15\kappa b)\), and the old H.6 caps \(\kappa\) at \(3c/8\).
Thus \(c u(c-u)\ge128/45\). At \(c=571/250\), the rational
\(13867/10000\) is above \(c/2\) and below \((8/3)^{1/3}\).
The cubic expression already falls below \(128/45\) at that
rational and decreases over the remaining feasible \(u\).
These are exclusions for the stated accounting classes. The
new construction's certified ledger interval has width exactly
\(1/1000\). Its sharp infimum remains open.

VERDICT: ESTABLISHED 913/400
