# Review of the smooth-order estimate

**SIX-CONFIRMED.** Both routes prove (6) under ordinary RH. The alternative can replace the proof of Proposition 5 in §8.1. It counts a smaller family of orders and permits fewer exceptions. The finite replay confirms the example. The analytic conclusions follow from the proofs below. [Short verdict](CODEX-FINAL.md) · [Reviewed proof](../reviewer-order-window/paper.tex)

## A. Original argument

Put $t_X=\sqrt{\log X\log\log X}$, $y=e^{\lambda t_X}$, $\beta=1+1/\log X$, $\sigma=3/5$, $T=X^{1/20}$. Keep $y$ fixed throughout each cell. The bounds hold uniformly on any fixed compact subinterval of $0<\lambda<\infty$. [Paper §8.1](../../paper-t3/paper.tex) · [Frozen §12](../../frozen/supplement-c2.169.tex)

**PROVED — hypotheses, four terms and (7).** In Younis’s Lemma 2.3 take $z=y\ge2$, $\eta=1/2$ and a sufficiently small fixed $0<\epsilon<1/100$. For $\sigma\le v\le\beta$ and $T\le |t|\le X$, $s_0=v+it\ne1$ and $(1+\epsilon)/2\le v<1+1/\log y$. RH excludes every zero with $\Re s>1/2$ and $|\Im s-t|<10\sqrt y$, also when $|t|=T,X$. The lemma bounds the von Mangoldt sum through $y$ by four terms. With its fixed $b=b(\epsilon)<1$, their uniform majorants are

| Term | Majorant | Size |
|---|---|---|
| Pole | $(y^{2/5}+1)/T$ | $X^{-1/20+o(1)}$ |
| Local log derivative | $O_\epsilon((\log(2X))^b)$ | $o(\log X)$ |
| Truncation | $O((\log y)^2/y^{\epsilon/2})$ | $o(1)$ |
| Remaining contour | $O_\epsilon(((\log(X+\sqrt y+2))^b+2)\log(2\sqrt y)/y^{\epsilon/4})$ | $o(1)$ |

The omitted powers in the finite Euler product’s log derivative cost at most $\sum_p(\log p)p^{-6/5}/(1-p^{-3/5})<\infty$. Horizontal integration of the real part of the log derivative gives $|\zeta(v+it,y)|\le\zeta(\beta)X^{\epsilon(\beta-v)}$. The multiplier $2^{-s}(1-2^{-s})$ selects $v_2(h)=1$ and is bounded on the strip. Thus $|F(v+it)|\ll(\log X)X^{\epsilon(\beta-v)}\le X^{1/50}$ eventually. This derivation covers the full height $X$ directly. [Younis v1, Lemma 2.3](https://arxiv.org/html/2409.05761v1#S2) · [r17 lemma](../../frozen/supplement-r17.tex)

**PROVED — long window.** Let $b_0$ and $H\asymp X^{3/4}$ be the base and length of the interval where the bump stays above a positive constant. After division by $j=2,4$, the base $w=b_0/j\asymp X$ and $w^{7/10}\le H/j\le w$. Both bases satisfy $(\log w)^{K(7/10)}\le y\le2w$. Theorem 1.3 gives density $\alpha(w,y)\Psi(w,y)/w$ with relative error $O(\log(u+1)/\log y)=o(1)$, $u=\log w/\log y$. Equation (1.5) gives $\alpha=1+o(1)$. Taking length $w$ in the same theorem gives $\Psi(2w,y)=(2+o(1))\Psi(w,y)$. The quarter-scaled count is therefore $(1/2+o(1))$ times the half-scaled count. Their difference gives exact 2-adic valuation one. By (1.7) the log-density is $-(1+o(1))u\log u=-(1/(2\lambda)+o(1))t_X$. The bump and normalization $1/(\Delta x)$ change only a constant in the resulting lower bound $r_X$ for $A_\Delta$. [Younis v1, Theorem 1.3 and (1.5), (1.7)](https://arxiv.org/html/2409.05761v1#S1)

**PROVED — Mellin sign and joins.** Substitution $h/x=e^{av}$ in the Mellin transform gives $a\int\psi(v)e^{asv}\,dv$. Division by $ax$ leaves $x^{s-1}F(s)K_a(s)$ in the inversion integral. Hence
\[
\int |K_a(\sigma+it)|^2dt=(2\pi/a)\int |\psi(v)|^2e^{2a\sigma v}dv\asymp a^{-1}.
\]
There is no pole in the shift. For $\Delta=X^{-1/4}$ and $\delta=X^{-1/2}/64$, the central amplitude on $\beta$ is $O(\Delta(1+T)^2\log X)=O(X^{-3/20}\log X)$. The inner joins keep $K_\delta-K_\Delta=O(\Delta(1+T))$ and cost $O(X^{-9/50})$. Eight integrations by parts give $K_a\ll(1+a|t|)^{-8}$. Each outer join at height $X$ costs $O(X^{-4+1/50})$, and the right-edge tails cost $O(X^{-3}\log X)$. Square these pointwise errors on $[X,3X]$ in $dx/x$. On the new verticals, bound $x^{\sigma-1}$ on that interval, then apply Plancherel on the full log line to the truncated Fourier integral. The squared exponent is $2(\sigma-1)+2/50+1/2=-13/50$. The red-team report’s own substitution gives the same positive $1/2$. Fable’s outside read used $X^{-6/5}$ for the squared prefactor. The normalization gives $X^{-4/5}$. [Red-team calculation](../redteam-t3/committee/carbon.md) · [Fable outside read](../fable-outside-read-1129/fable-factoring.md)

**PROVED — integer and prime centres.** Chebyshev at $r_X/2$ and $dx=x\,d\log x$ give bad length $O(X^{37/50}r_X^{-2})=X^{37/50+o(1)}$. Disjoint intervals $[n,n+1)$ wholly bad each cost one unit. For any other $n$ choose a good $x$ there. The lower displacement is at least $X\delta>2$ eventually. The upper one is at most $1+(\sqrt2/32+o(1))\sqrt n$. Thus the entire bump lies in the open half-Hasse window and counts at least $\delta x r_X/2$ distinct orders. Restricting centres to primes proves (6).

## B. Independent prime-product argument

**PROVED — statement.** Fix $0<\theta<1$ and a compact positive $\lambda$ interval. Outside a common set of at most $X^{1-\theta+o(1)}$ integers $n\in[X,2X]$, there are at least $X^\theta\exp(-(1/(2\lambda)+o(1))t_X)$ distinct $h\in(n+2,n+n^\theta/2)$. Each is twice a squarefree product of $k\sim\log X/\log y$ distinct odd primes in $(y^{1-o(1)},y]$. The following checks give the uniform errors. [Bundle, Theorem 1](../reviewer-order-window/paper.tex)

**PROVED — one-prime transform.** Set $L=\log(X/2)$, $d=\log\log X$, $k=\lceil(1+2/d)L/\log y\rceil$, $a=L/k$, $w=a/d$. Then $a-w\sim\log y$, $a+w\le\log y$ and $w\to\infty$. In Green’s Theorem 7.1 take scale 2 and test $W(v)=g_t(2v)$, where $g_t(r)=r^{-1-it}\phi((\log r-a)/w)/w$. Its support is eventually above 1. Linearity allows this complex test. The pole gives $\widehat\nu(t)=e^{-ita}\widehat\phi(wt)$. At each RH zero the amplitude $w^{-1}\phi((u-a)/w)e^{-u/2}$ and its second derivative have $L^1$ norm $O(e^{-(a-w)/2})$. Integrate against $e^{i(\gamma-t)u}$ to gain $(1+|\gamma-t|)^{-2}$. Summation with the local zero count gives $O(e^{-(a-w)/2}\log(2+|t|))$. Trivial zeros give a convergent geometric tail. For higher prime powers, there are $O((1+a)e^{(a+w)/2})$ candidates, each of weight $O((1+a)e^{-a+w})$. Thus $|\widehat\mu-\widehat\nu|\le E=\exp(-a/2+O(w+\log\log X))$ for all $|t|\le X^2$. This includes the mass estimate at zero. [Green, Theorem 7.1](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf#page=44)

**PROVED — low frequencies and continuous lower bound.** Below $T_0=e^{a/8}$, telescoping costs $kE(1+E)^{k-1}$ per frequency. A union bound for colliding pairs costs $\binom{k}{2}\max b_p(1+E)^{k-1}$ since $\sum b_p^2\le(\max b_p)\sum b_p$. Here $\max b_p\le e^{-a+o(a)}$. Multiplication by $2T_0$ gives $L^1$ error $e^{-3a/8+o(a)}$. Inversion against a multiplier bounded by one makes this $o(1/(w\sqrt k))$ pointwise. The continuous convolution is symmetric unimodal. At least $3/4$ of its mass lies within $2w\sqrt k$ of $ka$ by the variance bound. Its central radius-three interval holds $O(1/w)$ by the convolution supremum bound. The mass between these radii forces the density at radius three, and hence everywhere closer, to exceed $c/(w\sqrt k)$. This covers $\log(x/2)+[\delta,2\delta]$ for $X\le x\le2X+1$.

**PROVED — distinctness and smoothing before Plancherel.** On $T_0\le |t|\le X^2$, six integrations by parts bound the pole transform by $O((wT_0)^{-6})$. Hence $|\widehat\mu|\le e^{-a/2+o(a)}$. In the signed permutation expansion of the ordered distinct sum, a length-$j$ cycle contributes $H_j=\sum b_p^j e^{-ijt\log p}$. Indeed, each fixed tuple receives the sum of signs over permutations preserving its equal-index blocks. This sum is one for distinct indices and zero if any block has size at least two. For $j\ge2$, $|H_j|\le(1+E)(\max b_p)^{j-1}\le e^{-ja/2+j\,o(a)}$ since $j-1\ge j/2$. The error per unit of $j$ is uniform. Summing at most $k!$ products gives $X^{-1/2+o(1)}$ since $ka=L$ and $\log k!=o(L)$. The continuous product satisfies this bound too.

Smooth with the reflected density of width $\delta=X^{\theta-1}/64$. Its Fourier multiplier has modulus $|\widehat\psi(\delta t)|$. The middle-range squared norm is $O(X^{-1+o(1)}/\delta)=X^{-\theta+o(1)}$. Above $X^2$ both masses are bounded, so four integrations by parts give pointwise tail $O(\delta^{-4}X^{-6})$. Only the middle range needs Chebyshev. Multiplying its squared norm by $O(Xw^2 k)$ gives ordinary bad length $X^{1-\theta+o(1)}$.

**PROVED — normalization, window and compact uniformity.** Unique factorization gives precisely $k!$ orderings per integer. On the bump, $\prod b_p\le (Ca/w)^k/\prod p\ll(Ca/w)^k/X$. The kernel height is at most $\|\psi\|_\infty/\delta$. Dividing the density lower bound by these weights yields
\[
\#h\gg \frac{X\delta}{w\sqrt k\,k!}\left(\frac w{Ca}\right)^k.
\]
Stirling gives $\log k!=(1/(2\lambda)+o(1))t_X$. The remaining log losses are $O(k\log(Cd)+\log(w\sqrt k))=o(t_X)$. For $x\in[n,n+1)$, $x\delta>2$ eventually and $1+x(e^{2\delta}-1)\le 1+(2^{1-\theta}/32+o(1))n^\theta<n^\theta/2$. Every missed unit interval costs its full length. The measures, thresholds and windows can be chosen using only $X,k,\theta$. There are $O(\sqrt{\log X})$ possible $k$ on the compact range, so the union preserves the exceptional exponent.

## C. Replacement

**PROVED.** With $\theta=1/2$ and $\lambda=3/4$, take $n=p$. Every counted order is $2\bmod4$ and $y$-smooth. Replacing $\sqrt X$ by $\sqrt p$ in the lower bound costs at most $\sqrt2$, absorbed into the uniform $o(t_X)$. The exceptional bound $X^{1/2+o(1)}$ fits $O(X^{5/6})$. Union the prime exceptions over the paper’s dyadic cells. Even if Proposition 5 is read for every real $X$ with one global set, on each fixed cell $(D,2D]$ one can use cutoff $\exp(\lambda t_{D/2})$. This corresponds to parameter $\lambda t_{D/2}/t_D=\lambda(1+o(1))$ at scale $D$, within a fixed positive compact range. Whenever $X<p\le2X$ in that cell, $X\ge D/2$, so its cutoff suffices. Only a bounded number of cells meet $(X,2X]$ and $t_D/t_X\to1$ uniformly. This replacement supplies the order-count input. The later class-number and factoring-cost estimates rely on their own premises.

## D. Finite control and reproduction

**ROUTINE — exact enumeration and replay.** All five manifest digests passed. The isolated checker enumerates $11\cdot10\cdot9=990$ ordered triples. Its 165 distinct orders each occur six times. I independently counted unordered triples, sieved the prime centres, and selected the first order at least $n+3$. Testing it against $n+\lfloor\sqrt{n-1}/2\rfloor$ reproduced 4,186 hits among 20,001 integers and 447 among 1,941 primes. The checker’s rational exponent assertions are exact. Its four modulo-five character transforms and finite Parseval comparisons at each of four frequencies agree to absolute tolerance $10^{-12}$. These tests exercise the predicates and multiplicities on this instance. [Checker](../reviewer-order-window/check.py) · [Matched output](../reviewer-order-window/EXPECTED.txt)

Run the following command in this folder.

    taskset -c 70 bash replay.sh

The script checks the digests, runs Python with -IB and one thread in a fresh network namespace, and compares all 227 bytes with cmp. It rebuilds with latexmk and shell escape disabled under the same limits. The rebuilt PDF has four pages. Its extracted text matches the supplied version byte for byte under pdftotext. [Replay script](unpublished:replay.sh) · [Rebuilt paper](unpublished:paper.pdf)

## Prior reviews and primary-source checks

The r08 audit and dedicated Younis audit had already accepted the transfer. Round 17 states the full strip lemma explicitly. The Opus red-team report called for that lemma. Carbon’s outside read recovered the exponent. Fable’s outside read left the height and uniformity open. Sections A and B give separate checks. The bundle cites Soundararajan and *Existence of Smooth Numbers in Short Intervals* as related work. Priority of the narrow-band squarefree refinement remains open here. [r08 audit](../rb-pair-audit-r08/RESULT.md) · [Dedicated audit](../rb-younis-6/RESULT.md) · [r17 audit](../rb-pair-audit-r17/RESULT.md) · [r17 in the paper](../../paper-t3/rounds/r17.tex) · [Opus report](../redteam-t3/opus/REPORT.md) · [Carbon outside read](../carbon-outside-read-1129/carbon-cont-2.md)

## Library notes

The folder-only instruction places this job’s findings here. No shared note IDs were issued. The exact quote checker matched all four source passages against Younis v1 HTML, each once. Original-text offsets were 8349 (Theorem 1.3 including both ranges), 13137 (1.5 with its range), 14172 (1.7 with its range), and 30311 (entire Lemma 2.3 including all four terms). The theorem explicitly assumes “the Riemann Hypothesis is true.” Green’s Theorem 7.1 test hypotheses matched at offset 64784. Sections A and B record the corresponding verdicts. [Younis v1](https://arxiv.org/html/2409.05761v1) · [Green](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf#page=44) · [Search log](unpublished:SEARCH.md)
