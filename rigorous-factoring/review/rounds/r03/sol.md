# Round r03 independent check

The round establishes the conditional fixed-input expected bit bound
\(\exp((7/3+o(1))\Lambda)\) for complete verified factorization with
multiplicities. The premises are RH, Dirichlet GRH, and the corrected
KeyBreak estimates used in T2. I checked KeyBreak’s printed pages in the
144-page PDF with SHA-256
`2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`,
the revised design-B proof, the staged-shape paper, and the relevant T2
transfer. Both Python ledgers passed. There is no `results` directory.
The finite checks cover arithmetic, rounding, and small sign cases.

## Terminal-step floor — PROVED

KeyBreak pp. 45–48, 106, 115–117, 123–125, 132–138. With the stipulated
separate-period majorant, the terminal-step log period is charged at
\((1+o(1))\log M\), because \(\log V=O(\log B)=o(\log M)\).
The ratio required by (G.38) at \(\epsilon_G=1/32\) is
\((33/32)/(15/32)=11/5\). Root and parent divisions and the padding
change the endpoint by \(o(\log M)\) on the log scale. The rational
endpoint has log ratio \(1+o(1)\). For an endpoint with ratio \(h\),
\(u\log u/\Lambda\to h/(3\kappa b)\) at cutoff \(B\). Thus the
specified sum of losses costs at least \(16/(15\kappa b)\). The
maximum of this row and the schoolbook increment \(2\kappa\) is at least
\(2\sqrt{8/(15b)}\), by the geometric mean. Including admission, AM–GM
on \(b,\sqrt{8/(15b)},\sqrt{8/(15b)}\) gives \(3(8/15)^{1/3}\).
For any fixed \(0<\epsilon_G<1/4\) the endpoint ratio is strictly
above two, which gives the stated weaker floor \(3(1/2)^{1/3}>7/3\).

For sharpness, put \(a^3=8/15\). At \(k=a\) the schoolbook
parameters give \(1+2v_H+ga^3=11/5\) and \(J_*/a=2\). Each
fixed rational \(k>a\) has positive base period decay since \(g>0\).
The exact checks enclose \(a\) between \(81096/10^5\) and
\(81097/10^5\). The nonbinding cost rows are below \(3(81096/10^5)\)
throughout this enclosure, even at the largest allowed slacks. The
other geometric and density margins extend to \(k=a\). Take the
large-input limit for each fixed program first, then let \(k\) decrease
to \(a\) and the slacks decrease to zero. The raw and schoolbook sign
rows both tend to \(3a\). The infimum concerns the specified ledger.
An optimum for the new program remains open and is independent of the
upper bound.

## Finite schedule and field — ROUTINE, written out

KeyBreak pp. 104–105, 109–110, 122–128 and design B, Lemma 2. Degree
rounding is bounded by two and gives \(t\log 2\sim\kappa\Lambda\).
The internal excess drops from order \(n/d\) to zero. After \(h\)
steps it is between \(r^h E_1-1/(1-r)\) and \(r^h E_1\) while
the schedule is active. This gives \(j=\Theta(\log D)\). At
\(E=1\) the child is exactly at \(B\), and the ceiling on width
improves both geometry inequalities. The ratio \(V_i/y_i\) has
bit-log at least \((g-1)e_B+(s-r)E\). The own-box area has bit-log
relative to \(Y_i\) at least \((2g-1)e_B+(2s-1)E\).

The 124, 151, and 237 bands satisfy the strict per-band inequalities
on both dyadic endpoints. The smallest width has \(v-x=1/1000\)
and \(2v-x=33/500\). The latter is the incoming area power in \(M\)
units. Its minimum individual area power \(2v-z_h\) is
\(290860939/85264000000\). These powers absorb endpoint rounding and
inverse density. Using the largest width for the field gives a
(G.57) height gap of \(55409/34300\) in \(L=d^2m_b\) units and
a raw guard gap of \(57/200\) in \(n\) units. The coefficient law
uses at most three compatible small prime conditions, all at most
\(Y_1\). A private parent fixes a rational residue. The conditioning
power \(2v_H-3x=119/500\) absorbs \(20A^2t=o(L)\), and
\(\sigma/V^2\ge n^{10}\) covers the image estimate at every queried
width. The size and content guards give the same setup and factor
exits as T2. All remaining prefactors in these guards are lower order.

## Density, absolute means, and moments — PROVED

KeyBreak pp. 45–48, 106–117, 123–125 and design B, Lemmas 1–2.
Write \(p=b\kappa^2\) and \(H_b=g+(1+2v_H)/p\). In the point
ratio the floor in the child changes its exponent by less than one,
and the ceiling in the width changes the numerator after dividing
by \(d\) by at most one. The uniform error is \(o(1)\) since
the denominator is at least \(e_B\asymp t\). For
\(E\le\lfloor\sqrt d\rfloor e_B\), the width log is
\(O(\sqrt d\,t)=o(\log M)\), and the algebraic ratio is at most
\(H_b+o(1)\). For larger excess, \(e_B/E=O(d^{-1/2})\) and
the ratio is \(s/r+o(1)\) uniformly. There the rational endpoint
costs at most \((1+sx)/(3\kappa b)\). At the top the cofactor has
log ratio in \([1+v-z_h-o(1),1+o(1)]\) in \(M\) units. The
algebraic ratio tends to \(v/x\). Since all saddle parameters are
between fixed positive multiples of \(d\), the Dickman logarithmic
errors are uniformly \(o(\Lambda)\). The largest joint loss is
\(J_*=532909/363300\).

The separate individual and aggregate rational populations use
design B’s product energy and matching second moment. A distinguished
prime is recovered from its product with the smooth cofactor. In an
incoming aggregate it is unique in the specified parent cell. For
an individual top request the (G.18) variance terms are
\(\ell/V^2+1/M\). The aggregate terms are \(q/V^2+q/M\), with
\(q\le Y_1\) at the top. Every top power is strict. The internal
(G.12) exponent is below \(-1/4\) by at least \(611/4000\)
before subleading terms. The (G.17) margins are positive at every
private band. The internal root-variance power after inverse density
has coefficient \(2680681/2595000\) in \(\Lambda\) units for its
\(q/V_i^2\) term. Its other term has power at least \(1-x\) in
\(M\) units. Cell unions, \(K^4\), and logarithms fit these gaps.

In (G.6) the divided-progression spacing cancels against the Gaussian
mass. The qualifying rational count and the (H.2) box-size bound
cancel the request modulus in the joint density. For the incoming
mean the normalized complete sum uses the parent box before the
(G.48) denominator mask. The weights within one cell have bounded
ratio. The point mean for each further admissible parent prime
\(\ell\) has factor \(c_i(q\ell)/\ell\). The same-box saddle
comparison gives \(c_i(q\ell)\asymp c_i(q)\ell^{1-\beta}\)
with a uniform lower bound by a constant times \(c_i(q)\), since
\(\log\ell/\log y_i=O(1)\). Summing surviving primes costs one
\(O(\log P)\) factor after removal of the divisors of \(NG(P)\).
The rational population supplies the other logarithmic factor.
Thus both internal absolute means have the lower bound with geometry
\(V_i^2/Y_i\) and loss \(J_*+o(1)\) in \(\Lambda\) units.
The fixed gap above the required \(\Lambda_d/50\), after the full
quota slack, is \(60733/18165000\) in \(\Lambda\) units. It
absorbs the logarithms and integer rounding even for \(E=1\).

In (G.38) the bit-log decay has coefficients \(8961/98000\) on
\(L\) and \(153/640\) on \(dE\). In (G.32) they are
\(425818/214375\) and \(51/100\) after the extra \(4k'\).
Taking half the smaller coefficient in each pair gives fixed
eventual decay per \(L+dE\). At the three top widths the endpoint
log is of order \(d\log V\), with period log \(O(\log M)\).
For G.9 the product \(m_r\vartheta\) has the same \(O(MV^3)\)
majorant as \(m_r\). Design B’s tile comparison cancels the angle
and root divisor in \(L_r/(2ym_rY)\), which tends to infinity by
the Gaussian scale times the evaluation norm. The bounded logarithmic
ratios keep the dilation in (G.35) polynomial in \(D\).

The mesh and fixed-power losses have log \(o(L+dE)\).
The pattern divisions have log at most \((\log D)^{O(1)}\log y\),
so \(\log X'\asymp d\log y\) and the relative mesh still exceeds
\(y^{-5/12}\). The displacement squared divided by
\(\log X'\log y\) is \(D^{-1/3+o(1)}\). The factorial remainder
has no period multiplier and its negative log dominates
\(m_0\Lambda_d+A\log D\) by a growing ratio. These bounds preserve
the relative pattern comparison and proxy centering in (G.8).
For the thin residual the two mixed terms are nonpositive. The
remaining two terms use G.9 and the proxy second moment. Their strip
fraction times any fixed power of \(D\) is negligible at the chosen
\(K\). The diagonal costs \(O(1/\mu)\), with the absolute mean
margin above. Together with the common-content fourth moments on
nonthin pairs, this gives the stated conditional tail and relative
second moment on all queried boxes.

## One field, admissions, and completion — PROVED and ROUTINE transfer

KeyBreak pp. 118–122, 129–144, design B, Lemma 3, and the
staged-shape paper §§2–6 and 9. The (G.46) extension bounds the inverse
own mean on rational success before enlarging the positive incidence
sum. On incoming success the restored actual mean matches the
propagated profile by the saddle ratio. On failure the matching
rational population moment and root flatness bound its contribution
by the square root of the rational failure bound. Truncation at a
constant multiple of the profile gives a linear recursion, with
pass-through already in the next profile. Its iteration cost is
subleading. The three initial profiles have weights between \(1/q\)
and \(D^C/q\), so their normalized measures differ by at most
\(D^{2C}\). Backward induction at a fixed field gives the same
internal bad indicator for all profiles. The actual top-cell means
use their respective widths. In (G.54) the prime-cell size cancels
against the incoming rational density’s \(1/\log P\) factor.
One square root of the internal bad mass and a polynomial union over
complete cells give simultaneous three-quarter supply on one draw.

All 512 masses are positive and normalize to one. The central
tuples fit the allotted bands because their spans are asymptotic to
\(2E_h^{\rm priv}/l_h\). Their same-class product count uses the
common good set for both coordinates, with shared-prime pairs
removed. The upper cover charges all permitted divisors in earlier
bands and applies the square-class balance to the full first band.
The stopped arrival bound includes failed screens and gives the
earlier-band factorial rebates. The local raw, opportunity and child
caps give H.4 by the conditional child union and opportunity tails.
The conservative number of calls enters confidence through its bit
length. H.6 and recognition errors are charged once up to the first
disagreement. The private records remain separate through the
verified public square, including duplicate rows. The E.5 fibre
argument gives proper factor probability at least one half at the
first private gcd, conditional on that public success. The fixed
positive epoch success bound gives a geometric expectation. The
persistent trial divisor covers all tapes and finite exceptional
sizes. The verified recursion has \(O(n)\) nodes with multiplicities.

## Retained characters and cost maximum — PROVED

KeyBreak pp. 136–139, 142–144. Jacobi and Euler give the same sign
at a true odd probe on every permitted atom. Initial reduction, sign
adjustment for powers of two, reciprocity, and ordered subtraction
preserve the symbol. A positive subtraction of two odd numbers is
even and forces a shift before the next subtraction. Each shift
decreases the sum of bit lengths. Swaps and subtractions never
increase it, so there are \(O(S)\) scans of length \(O(S)\) for
an \(S\)-bit modulus. Zero numerator returns one times the stored
sign for denominator one, and zero otherwise. The same bound handles
nonunits and any odd composite admitted by the prime test. A composite
table entry is charged in (H.25), and the final square and factor
checks are exact on these tapes too. The probe table is shared by
reference and evaluation is delayed to completed rows.

The factorial in (H.22) gives \(\log S^*\sim(2\kappa/3)\Lambda\).
The other factors and the probe count have logs \(O(\log n)\).
H.6 still charges \(\operatorname{poly}(n)(S^*+1)^4\), because
there are \(\operatorname{poly}(n)S^*\) proposals and each uses
cubic bounded powering. The (H.27) replacement is quadratic per
retained occurrence, giving \(b+4\kappa/3=1219/600\). The
recognition calls and sparse failure work are covered by their
separate quotas. Assembly, dependence, and products with integral
lifting use the established bounds at coefficient \(b\) for column
count, occurrences, and expanded height.

The [independent checker](unpublished:check-sol.py) solves the
private normalization by summation by parts, tests each band and
recomputes all cost rows. It encloses the recognition radicals from
above and uses the integer comparison \(3^{100}<2^{159}\) for the
product and root row. With the exact admission, quota and private
recognition slacks, the largest raw row is \(5295226/2270625\).
The largest private row is
\(364796287830651971/156372524010000000\), with strict gap
\(72934859348029/156372524010000000\) to the construction row.
All other rows are smaller. The maximum charged coefficient is
\(8\kappa/3=7/3\), below \(2.479\) by exactly \(437/3000\).

VERDICT: ESTABLISHED 7/3
