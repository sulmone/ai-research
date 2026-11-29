# Audit of the smooth-order estimate (6)

**PROVED under ordinary RH.** Almost every prime in each sufficiently large dyadic interval has enough smooth orders in the required half-Hasse window. The transfer to that window has mean square \(O(X^{-13/50})\), including the contour joins and tails. This is stronger than the \(O(X^{-1/5})\) used in the supplement. One threshold works across all dyadic cells of a fixed program. [Frozen r08, §12](../../frozen/supplement-c2.169.tex) · [Younis, arXiv v1](https://arxiv.org/html/2409.05761v1)

An actual private draw can contain an exceptional prime. The proof counts a family of successful draws whose required primes all lie in the good set. On other draws the algorithm can miss a prime and still fits its budget. With fresh coins and the stated call cap, the probability that a private miss spoils the comparison in an epoch is \(o(1)\).

This settles the smooth-order input for the coefficients from **2.169** in r08 through **1.998** in r14. The class-number step uses Dirichlet GRH separately. The factoring bounds retain their other paper premises. The audited per-trial guarantee in r08 is \(2^{-(2/3+o(1))k_Y}\). The fixed trial exponent \(17/25\) leaves enough margin. A literal finite lower bound \(2^{-2k_Y/3}\) does not follow by deleting the error term.

## 1. Primary results and hypotheses

Write \(\Psi(w,y)=\#\{n\le w:P^+(n)\le y\}\), \(u=\log w/\log y\), \(r=\Psi(w,y)/w\), \(E=\log(u+1)/\log y\). Write \(\alpha=\alpha(w,y)\) for the positive saddle point minimizing \(w^\sigma\zeta(\sigma,y)\). All logarithms below are natural unless a base is indicated.

**Theorem 1.3.** Assume RH for the Riemann zeta function. Fix \(1/2<\theta\le1\). There are \(K(\theta)>2\) and a function \(f_\theta(w,y)\) independent of \(h\). Uniformly for \(w^\theta\le h\le w\) and \((\log w)^K\le y\le2w\), the density \(D=(\Psi(w+h,y)-\Psi(w,y))/h\) satisfies both
\[
 D=\alpha r\bigl(1+O_\theta(\min\{u^{-1}+(h/w)E,E\})\bigr),\qquad
 D=f_\theta(w,y)+O_\theta\bigl(r[w^{-1/K}+(h/w)E+y/(w\log w)]\bigr).
\]
For each \(L>2\) the paper also gives the range \((\log w)^L\le y\le2w\) for some \(\theta(L)<1\). We use only the first density estimate with \(\theta=7/10\). The unconditional Theorem 1.1 takes \(17/30<\theta\le1\) and requires \(y\ge\exp(C(\theta)(\log w)^{2/3}(\log\log w)^{4/3})\). The cutoff in (6) lies below this range. [Younis, Theorems 1.1 and 1.3, pp. 2–3](https://arxiv.org/pdf/2409.05761v1#page=2)

**Lemma 2.4 as printed.** Fix sufficiently small \(\epsilon>0\). Write \(\lambda_{\rm VK}=c_1/[(\log X)^{2/3}(\log\log X)^{1/3}]\), with \(c_1\) the small absolute constant in (1.11). Choose \(\lambda_{\rm VK}\le\eta\le1/2\), and put \(s_j=\sigma_j+it\), where
\[
 1-(1-\epsilon)\eta\le\sigma_1<\sigma_2<1+1/\log y,\qquad
 \frac{\log(u+1)y^{1-\sigma_1}}{\epsilon^2(\log y)y^{1-\alpha}}\le |t|\le X .
\]
Here \(u,\alpha\) are evaluated at \(X,y\). Require no zeta zero in \(\Re s>1-\eta,\ |\Im s-t|<10y^\eta\). For \(y\le X\) in the smoothness range (1.2), and \(X\) sufficiently large in terms of \(\epsilon\), the conclusion is
\[
 |\zeta(s_1,y)|\ll |\zeta(s_2,y)| X^{\epsilon(\sigma_2-\sigma_1)} .
\]
The printed lemma uses the local zero-free hypothesis and the larger cutoff. Section 7.1 takes \(\eta=1/2\) under RH and extends the proof to \((\log X)^K\le y\le X^{1-2\epsilon}\), with \(K\ge10/\epsilon^2\) and \(\theta\ge1/2+10\epsilon\) in its theorem application. The following calculation checks the error terms at the heights actually used here. [Younis, Lemmas 2.2–2.4, pp. 9–12](https://arxiv.org/pdf/2409.05761v1#page=9) · [§7.1, pp. 26–27](https://arxiv.org/pdf/2409.05761v1#page=26)

## 2. Uniform transfer for a fixed cutoff exponent

Fix \(l>0\), put \(t_X=\sqrt{\log X\log\log X}\), \(y=\exp(l t_X)\), \(\Delta=X^{-1/4}\), \(\delta=X^{-1/2}/64\). The claim (6) has \(l=3/4\). Fix a smooth \(0\le\psi\le1\) supported in \((1,2)\), positive and bounded below on \([4/3,5/3]\). Define
\[
 A_a(x)=\frac{1}{ax}\sum_{\substack{P^+(h)\le y\\h\equiv2\bmod4}}
          \psi\!\left(\frac{\log(h/x)}a\right),\qquad
 K_a(s)=\int\psi(v)e^{asv}\,dv .
\]
The cutoff \(y\) stays fixed as the center \(x\) varies over \([X,3X]\). This matters both when subtracting counts and when taking the Fourier transform.

**Long window.** Let \(b=x e^{4\Delta/3}\) and \(H=x(e^{5\Delta/3}-e^{4\Delta/3})\asymp X^{3/4}\). Count smooth integers in \((b/2,(b+H)/2]\) and subtract those in \((b/4,(b+H)/4]\). Since \(y\ge2\), the difference counts precisely the required congruence class on the interior interval. Both scaled lengths exceed the respective starting points to the power \(7/10\) eventually. For all \(w\) in the resulting fixed range \(w\asymp X\), \(y\) exceeds every fixed power of \(\log w\) and is below \(w\). Formula (1.5) gives \(1-\alpha=O(\log(u+1)/\log y)=o(1)\). Theorem 1.3 at \(h=w\) gives \(\Psi(2w,y)=(2+o(1))\Psi(w,y)\). Thus \(r(b/2,y)/r(b/4,y)=1+o(1)\), where \(r(w,y)=\Psi(w,y)/w\). The two counts are \((1+o(1))(H/2)r(b/2,y)\) and \((1+o(1))(H/4)r(b/4,y)\). Their difference is \((1/4+o(1))Hr(b/4,y)\).

The unconditional global estimate (1.7), attributed by Younis to Canfield–Erdős–Pomerance, gives \(\log r=-(1+o(1))u\log u\) for \(u\to\infty,\ y\ge(\log w)^{1+\epsilon}\). Here \(u=(l^{-1}+o(1))\sqrt{\log X/\log\log X}\) and \(\log u=(1/2+o(1))\log\log X\). Multiplication by the minimum interior bump and division by \(\Delta x\) leave
\[
 \inf_{X\le x\le3X} A_\Delta(x)\ \ge\ r_X
   =\exp\bigl(-(1/(2l)+o(1))t_X\bigr).
\]
One may take the errors as upper envelopes over the scaled interval. Every sequence of centers there satisfies the same range, \(u\to\infty\) uniformly, and \(\log w=\log X+O(1)\). The doubling estimate is a long-window step. [Younis, (1.5), (1.7) and Theorem 1.3](https://arxiv.org/html/2409.05761v1) · [KeyBreak, analogous subtraction (H.6)–(H.8)](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

**High frequencies.** Take \(\sigma=3/5,\ \beta=1+1/\log X,\ T=X^{1/20}\). Fix sufficiently small \(\epsilon<1/100\) once. On \(v\in[\sigma,\beta]\) and \(T\le |t|\le X\), put \(\eta=1/2\). RH excludes zeros from the open rectangle even if a zero lies on its left boundary. We have \(v\ge(1+\epsilon)/2\) and \(\beta<1+1/\log y\). The lower height in Lemma 2.4 is at most \(X^{o(1)}<T\), by \(\alpha<1\), \(y=X^{o(1)}\) and \(y^{1-v}\le y^{2/5}\).

For an explicit uniform justification, insert \(z=y,\eta=1/2,s_0=v+it\) in Lemma 2.3. It bounds \(\left|\sum_{n\le y}\Lambda_{\rm vM}(n)n^{-s_0}\right|\) by the following sum, up to fixed constants.
\[
 \frac{y^{2/5}+1}{T},\quad
 O_\epsilon((\log(X+2))^{b_\epsilon}),\quad
 \frac{(\log y)^2}{y^{\epsilon/2}},\quad
 O_\epsilon\!\left(\frac{[(\log(X+\sqrt y+2))^{b_\epsilon}+2]\log(2\sqrt y)}
                         {y^{\epsilon/4}}\right),
 \qquad b_\epsilon<1 .
\]
The first is \(X^{-1/20+o(1)}\). The last two are \(o(1)\) because \(\log y/\log\log X\to\infty\). The second is \(o(\log X)\) even when \(|t|=X\). Passing to the finite Euler product's logarithmic derivative costs \(O(1)\) uniformly, since the missing prime powers are bounded by \(\sum_p(\log p)p^{-6/5}/(1-p^{-3/5})<\infty\). Thus the derivative in absolute value is at most \(\epsilon\log X\) eventually, throughout the segment. Integrating from \(\beta+it\) to \(v+it\) proves the ratio bound, including equality of endpoints. The absolute product on the right edge is at most \(\zeta(\beta)\ll\log X\). With \(F(s)=2^{-s}(1-2^{-s})\zeta(s,y)\), we obtain
\[
 |F(v+it)|\ll(\log X)X^{\epsilon(\beta-v)}\le X^{1/50}
\]
eventually. Only \(\zeta\) occurs in the zero hypothesis. The global comparison at all these heights follows directly from Lemma 2.3, including heights beyond the Perron truncation chosen for Younis's own theorem. [Younis, Lemma 2.3 and (2.5)](https://arxiv.org/html/2409.05761v1)

**Mellin shift and square integral.** The Dirichlet series of \(F\) counts precisely the smooth numbers divisible by two exactly once. For \(\Re s=\beta\), absolute convergence and inversion of the smooth bump give
\[
 A_a(x)=\frac1{2\pi i}\int_{(\beta)}x^{s-1}F(s)K_a(s)\,ds .
\]
Both kernels satisfy \(K_a(v+it)\ll_j(1+a|t|)^{-j}\) by integration by parts, uniformly on this strip. For \(|t|\le T\) their difference is \(O(\Delta(1+|t|))\), by integrating the width derivative of \(e^{asv'}\) for \(v'\) in the fixed bump support. On the strip \(x^{v-1}\ll1\). Apply \(j=8\), truncate at \(\pm X\), and move only the segments \(T\le|t|\le X\). The finite Euler product is holomorphic for \(\Re s>0\). The error bounds below are amplitudes except in the last row.

| Piece | Bound | Reason |
|---|---|---|
| Central part on \(\beta\) | \(O(X^{-3/20}\log X)\) | Integrate \(\Delta(1+|t|)\log X\) up to \(T\). |
| Two inner horizontal joins | \(O(X^{-9/50})\) | Strip length is bounded. Use \(X^{1/50}\Delta(1+T)\) for the difference. |
| Two outer horizontal joins | \(O(X^{-4+1/50})\) | The smaller width has \(\delta X=\sqrt X/64\). |
| Right-line tails | \(O(X^{-3}\log X)\) | Integrate \((\delta t)^{-8}\log X\) for \(t\ge X\). |
| New vertical segments, squared in \(dx/x\) | \(O(X^{-13/50})\) | Factor out \(x^{\sigma-1}\), bound its square on the cell, and use Plancherel in \(\log x\). |

For the last row extend the frequency integrand by zero off the two segments. The Fourier integral over the entire log line has squared norm bounded by \(O(X^{2/50})\int(|K_\delta|^2+|K_\Delta|^2)dt\). The integral is \(O(\delta^{-1}+\Delta^{-1})=O(X^{1/2})\). The cell factor is \(X^{2(\sigma-1)}\). Hence the exponent is \(-4/5+2/50+1/2=-13/50\). The cell has log length \(\log3\), so each uniform amplitude in the first four rows can be squared. Their squares are smaller, even with the logarithms. The triangle inequality gives the **full** estimate
\[
 \int_X^{3X}|A_\delta-A_\Delta|^2\,\frac{dx}{x}
 \ll_{l,\epsilon,\psi} X^{-13/50}\ll X^{-1/5}.
\]
All constants and thresholds are independent of \(X,x,t,v\) and the dyadic index once \(l,\epsilon,\psi,\theta\) are fixed. No Dirichlet-character estimate or independence of neighboring intervals enters this calculation.

**Real centers to primes.** The bad set \(A_\delta<r_X/2\) has ordinary length \(O(X^{37/50}r_X^{-2})\) by Chebyshev and \(dx\le3X\,dx/x\). Even the relaxed estimate gives \(O(X^{4/5}\exp((1/l+o(1))t_X))=O(X^{5/6})\). Keeping \(37/50<4/5\) absorbs the \(o(t_X)\) and also yields \(O(X^{4/5}\exp(t_X/l))\), including the brief's \(4/3\) when \(l=3/4\).

Each integer center \(p\in(X,2X]\) with **no** good real center in \([p,p+1)\) costs a disjoint unit of this length. For every other center choose a good \(x\) there. For large \(X\), \(xe^\delta-p\ge X\delta>2\), while \(xe^{2\delta}-p\le1+3(2X+1)\delta<\sqrt p/2\). The support lies strictly inside the specified window. Each term has weight at most one, so the count is at least \(\delta x r_X/2\gg\sqrt p\,r_X\). This proves (6) with \(h\equiv2\bmod4\), \(P^+(h)\le\exp(lt_X)\) and exponent \(1/(2l)\), uniformly over surviving centers. In particular it applies to primes without sampling real centers at the primes or assuming a prime number theorem in the short window.

## 3. Exceptional primes, counted shapes and the epoch error

**Supply.** For a favorable field use each complete dyadic cell of the central tuple construction. The inherited supply gives at least three quarters of its eligible primes at once. Deleting \(O_l(X^{5/6})\) out of \(\asymp X/\log X\) costs a fraction \(O_l(X^{-1/6}\log X)\). Divisors of the input and prior tuple choices cost another \(O(n+\sum k_h)\) primes. The smallest private cell is a fixed positive power of \(M\) up to rounding, so both fractions tend to zero uniformly and at least half remain. Choose only these survivors for the lower count. Replacing 128 by 1024 in \(P'\) costs \(O(\sum k_h)=o(\Lambda)\) in its logarithm. [Frozen r08, §§4, 12](../../frozen/supplement-c2.169.tex)

Use the same product set \(\mathcal A\) for both coordinates. Cauchy–Schwarz over at most \(I=2^{\omega(N)}\) square classes gives at least \(|\mathcal A|^2/I\) same-class pairs. For \(X_0=\sqrt N/4\) and smallest permitted prime \(Z_-\), the number sharing a divisor is \(O((\sum k_h)|\mathcal A|X_0/Z_-)\). This is negligible because \(\log I=O(d^2)\), \(\log(X_0/|\mathcal A|)=O(\Lambda)\), and both are \(o(\log Z_-)\). The resulting coprime pairs give distinct ratios by the determinant bound. This use of the same subset avoids any hypothesis about how exceptional primes distribute in square classes. For the upper bound on arrivals, a stage passes only with verified distinct divisors in the full bands. Its reciprocal divisor cover and first-band character estimate still apply to every draw. [Inherited T2 admission proof and confidence count](../../frozen/supplement-c2.4794.tex)

**Which prime needs a success guarantee?** Every required private prime on a counted shape survived the intersection. On arbitrary shapes, even an exceptional prime can be a divisor that the actual implementation would need in order to advance. Such shapes contribute zero to the guaranteed supply. The comparison repairs misses only on counted shapes, and these repairs insert genuine divisors. It makes no decision on behalf of the actual implementation about membership in the analytic good set.

For a surviving \(p\), the ordinary trace \(p+1-h\) is nonzero and the discriminant has size \(\asymp p\). The separate class-number bound under Dirichlet GRH supplies \(\gg p^{3/2}/\log^2 p\) models per selected \(h\). Each has \(h-1\asymp p\) affine points. The trace fibers are disjoint, and a model with a specified affine point has exactly one sampling triple. Dividing by \(p^3\) loses only logarithmic factors from the order-density exponent. Conditional on the range event, CRT makes the triple at a second prime independent. It can be fixed first, including a singular reduction which exposes a gcd. At the useful prime the odd scalar has a two-element image. Each identity status occurs on more than a third of the affine points for large \(p\). The range event has probability at least \(1/8\). Thus a node containing this prime and any different prime has split probability at least \(2^{-(1/(2l)+o(1))k_Y}\), even if the second prime is exceptional. Trial division handles the smaller factors and exact primality and prime-power tests handle single-prime nodes. We used \(X\le Y\) and \(k_Y\log 2\ge t_Y\), with \(k_Y=\lceil\sqrt{\operatorname{bit}(Y)\operatorname{bit}(\operatorname{bit}(Y))}\rceil\). The uniform \(o(1)\) holds since the smallest relevant cell goes to infinity. [Frozen r08, §12](../../frozen/supplement-c2.169.tex) · [KeyBreak H.3](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

**Resummation.** Fix \(t'>1/(2l)\), and choose \(0<\gamma<t'-1/(2l)\). Eventually the trial success is at least \(2^{-(1/(2l)+\gamma)k_Y}\). At least \(2^{t'k_Y}L_c\) budgeted fresh trials then give exhaustion probability at most \(\exp(-L_c\,2^{(t'-1/(2l)-\gamma)k_Y})\le e^{-64L_c}\). This bound applies conditionally at each unresolved node containing any still-required prime. Splits recurse into both branches. There are fewer than \(2n\) nodes since the number of prime leaves counted with multiplicity is at most \(n\). Charge the first exhausted node that loses a required prime. The per-coordinate call error is at most \(2n e^{-64L_c}\), with no extra multiplier for the number of required primes.

Couple along the common history, exposing the current field, shape and past coins before the next test. There are at most two coordinate calls per stage, \(m\) stages per attempt and \(R_s\) attempts. Summing conditional first-discrepancy probabilities gives \(2mR_s\,2n e^{-64L_c}\). For an explicit bound put \(Q=Q_{\rm rec}\ge 2mR_s\), \(L_c=\operatorname{bit}(2048Q(n+2))\). Since \(L_c\ge\log_2(2048Q(n+2))\), the error is at most
\[
 2nQ\,[2048Q(n+2)]^{-64/\log 2}=o(1).
\]
This uses the actual size inside the bit length. A statement that \(L_c\) is polynomially bounded alone would be insufficient. Public errors have their own calls in the same conservative count. [T2, final admission formulas](../../frozen/supplement-c2.4794.tex) · [KeyBreak (H.32)](https://crypto.sjtu.edu.cn/factoring.pdf#page=141)

## 4. What changes in the later rounds

The analytic paragraph containing (6) and (7) is byte-identical in frozen r08, frozen r09 and the T3 snapshots for r11–r14. R08 §12 already proves the fixed-\(l\) extension. R09 applies it at new rational values and to **public top** algebraic opportunities. That public application needs a new supply argument.

Take the union \(S_l\) of the deterministic exceptional primes over canonical dyadic cells, including all small initial cells. For dyadic \(U\), summation over \((2^jU,2^{j+1}U]\) gives \(\sum_{q\in S_l,\ q>U}1/q\ll_l U^{-1/6}\). R09 takes \(U=2^{\lceil\sqrt d\rceil e_B}\). An exceptional \(q>U\) could divide a smooth candidate, including with even valuation. Mark every raw point with such a divisor \(q\le Y,\ q\nmid N\). Its denominator is a prime above \(Y\), and its rational value is the private parent \(p>Y\) times a \(B\)-smooth number, so both are units at \(q\). After fixing the rational environment, the **original** coefficient law gives divisibility probability \(O(1/q)\) by G.20. The expected marked count is \(O_l(|R|U^{-1/6})\). The top mean is at least \(|R|\exp(-O(\Lambda))\) on rational success. Since \(\log U/\Lambda\to\infty\), Markov bounds loss greater than \(\tau_p/8\) by \(\exp(-\omega(\Lambda))\). Averaging over parents, applying Markov at fraction \(1/16\), and taking the polynomial cell union preserves half-cell supply after the private deletions. Each surviving parent retains at least \(\tau_p/8\) unmarked good candidates. The argument precedes field acceptance. [Frozen r09, §13, (8)](../../frozen/supplement-c2.15463.tex)

On an unmarked smooth public input all prime factors above \(U\) are good. After those primes are recovered, every exhausted cofactor is \(U\)-smooth and H.3 applies at cutoff \(U\). On arbitrary inputs a public acceptance requires a verified complete list. First-error coupling now repairs missed unmarked smooth inputs at the top. The per-test bound \((2n+4n^2)e^{-64L_c}\) covers the split tree and H.3 calls. R09 enlarges the budget by allowing \(4(n+1)^2\) subcalls per test and uses the enlarged count for \(L_c\). The same bit-length calculation absorbs the whole epoch. Internal public tests retain H.3. Later auxiliary requests for a prescribed prime use separate field-supply arguments and bounded H.3 tests on the relevant cofactors. They do not require (6) at that prescribed prime. [Frozen r09, §13](../../frozen/supplement-c2.15463.tex) · [Cumulative r14, §§15–18](../../frozen/supplement-r14.tex)

| Round | Factoring coefficient in scope | Consequence of this audit |
|---|---:|---|
| r07 baseline | \(2.248355020065373\) | Predates (6). |
| r08 | \(2.169\) | Private lower supply and missed-list coupling pass at \(l=3/4,\ t'=17/25\). Public H.3 is uniform. |
| r09 | \(2.155,\ 2.1546302153\) | Private and public top uses pass. Fixed pairs are \((.7071,.7072)\) and \(l=t'=.707106781186548\). The §13 limiting coefficient lies between \(2.154630215299\) and \(2.154630215300\). |
| r10 | \(2.1546302153\) carried forward | Its separate-field subtotal \(56275187/28520000\) omits the old ideal's valuation transfer. The independent gap persists for that subtotal. R10 is documented in §14 of the r11 snapshot and in its own saved report. |
| r11 | \(40878769/19065000\) | Keeps the old private and public top screens with \((.7071,.7072)\). The rational correction uses separate auxiliary tests. |
| r12 | \(2.0179\) | Same old tests at \((.70710678,.70710679)\). The 30-tier construction adds no density requirement to (6). |
| r13 | \(2.017895735481804\), also the §17 limiting upper coefficient \(2.01789573548180375163975\ldots\) | Fixed witness uses \(l=t'=.70710678118654752441\). Its exact \(2lt'-1\) is positive. Each approximating finite program fixes its parameters before the input limit. |
| r14 | \(999/500=1.998\) | Same old tests at \(l=t'=.70711\). The new entry and same-field cleanup use H.3. |

The fixed trial surplus may be extremely small. Its positivity suffices separately for each program. The restart argument for the limiting coefficients compares against each fixed approximant before taking an infimum. It needs neither a common threshold for varying \(m,l,t'\) nor a success bound at \(2lt'=1\). The table states the consequence for this analytic dependency. Other cost rows and the field constructions retain their respective reviews. [r09](../rb-pair-audit-r09/RESULT.md) · [r10](unpublished:sol.md) · [r11](../rb-pair-audit-r11/RESULT.md) · [r12](../rb-pair-audit-r12/RESULT.md) · [r13](../rb-pair-audit-r13/RESULT.md) · [r14 submitted checker report](unpublished:sol.md)

## Evidence, prior work and reproduction

- **Paper proof.** The estimates above establish (6), its fixed-\(l\) variant, and the claimed exceptional-set and confidence interfaces under their stated premises. The pinned bridge audit identifies the ordinary RH declaration as §2's only zero hypothesis. The class-number estimate, full-band character bound, corrected KeyBreak estimates and short-probe results enter elsewhere. [Pinned Lean interface](unpublished:RESULT.md) · [Hypothesis audit](unpublished:RESULT.md)
- **Prior work.** Younis supplies the long-window theorem and the Euler-product bounds. KeyBreak H.6–H.8 already use the doubled-density and parity argument at another scale. The earlier r08 audit already derived the vertical exponent and checked the joins. The committee requested an independent check of the uniformity and the exceptional-prime interface. The r09 audit already identified the additional public deletion argument. The earlier r08 bibliography also records Lenstra's ECM trace count and Lenstra–Pomerance's recognizable-prime precedent. All search hits, including unused leads, are listed in the search log. [Earlier r08 audit and prior art](../rb-pair-audit-r08/RESULT.md) · [Earlier H.3 audit](unpublished:RESULT.md) · [Committee verdict and next steps](../committee-r08/r1/fable.md) · [Search log](unpublished:SEARCH.md)
- **Exact checks.** From this job directory run `OMP_NUM_THREADS=2 taskset -c 64,65 python3 -IB check.py`. The script checks the entire analytic paragraph byte for byte in six sources, the contour exponents and \(2lt'-1>0\) with exact fractions for all listed witnesses. The common 4,200-byte paragraph has SHA-256 `f481b6e6f299428c25e56355e0f5eb7d1464585b2714f6d36b078702769c3ec6`. The r08 and r09 source-file hashes begin `7de6f1b7c37744e9` and `4db41ccc589367b3`. The r10 handoff was checked in the cumulative r11 source and saved r10 reports. [Check script](check.py) · [r10 handoff](unpublished:astra-final.md)
- **Verification limits.** The analytic result is a paper proof. No finite simulation or formal Lean replay was used to infer the density. The argument leaves the effective crossover, a guarantee for every private prime, and the exact boundary trial budget open. There is no change to Younis's theorem.

## Library notes

Both notes are stored on Younis's version-matched primary page. The service verified each supporting quotation. [Younis, v1](https://arxiv.org/html/2409.05761v1)

| Kind | Note ID |
|---|---|
| Prior work, Theorem 1.3 and §7.1 | `c75b1912becb0ff98834c181889682a769880e98f97522365e282e95f6a2064a` |
| Verdict, conditional proof of (6) | `3a14b83b620bac497fe1b3b89c3982d831b37e3272b9bafcab05c90a1d65ac9a` |
