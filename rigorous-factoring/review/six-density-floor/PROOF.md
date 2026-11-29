# A lower bound on the density throughout the radius-three interval

Appendix A is correct as written. If the width is at least 24 times the peak height of the fixed test density, the claim holds with constant $1/8$. Section 8.1 obtains its main term by a different count.

## What the two proofs say

Appendix A specifies the shape before introducing the measure.

> Fix a nonnegative, even, smooth unimodal density $\phi$ supported in $[-1,1]$.

It then makes the following inference.

> The central interval of radius 3 has mass $O(1/w)$. By unimodality the density everywhere within 3 of the centre is consequently at least $c/(w\sqrt k)$. Thus for $X\le x\le 2X+1$ and $z=\log(x/2)$, $D_{\nu^{*k}}(z)\gg 1/(w\sqrt k)$.

[Appendix A, choice of density](../../paper-t3/paper.tex) · [Radius-three claim](../../paper-t3/paper.tex) · [Reviewer's original note](../../review/reviewer-order-window/paper.tex#L54)

Section 8.1 states its main-term claim in these words.

> With the  
> Canfield--Erd\H{o}s--Pomerance estimate this gives  
> $A_\Delta(x)\ge r_X=\exp(-(1/(2l)+o(1))t_X)$ uniformly on $[X,3X]$.

The frozen version for $l=3/4$ says

> Uniformly for $X\le x\le3X$ we first have  
> $A_\Delta(x)\ge r_X=\exp(-(2/3+o(1))t_X)$.

On the part of the long window where its weight is bounded below, §8.1 counts smooth multiples of two and subtracts smooth multiples of four. The scaled intervals have bases comparable to $X$ and lengths comparable to $X^{3/4}$. Younis's Theorem 1.3 under RH, with exponent $7/10$, supplies the local densities. The same theorem at length equal to the base gives the doubling ratio for the global count. The second count is $(1/2+o(1))$ times the first. The global smooth-number estimate gives the stated exponent. No probability density $\nu^{*k}$ enters this argument. The $w$ used as a counting argument in §8.1 is unrelated to the width $w$ below. [§8.1](../../paper-t3/paper.tex) · [Frozen r14, actual location](../../frozen/supplement-r14.tex#L1688) · [Younis v1, Theorem 1.3 and equations (1.5), (1.7)](https://arxiv.org/html/2409.05761v1#S1)

## Finite inequality

Write $M=\|\phi\|_\infty$, $B=\|\phi'\|_\infty$. Let $V_i$ be independent with the given density $\phi$. The sum of $k$ independent samples from $\nu$ has the law of $L+w\sum_{i=1}^k V_i$, since $ka=L$. Denote its density by $f$ and put $g(t)=f(L+t)$.

**Shape.** Every positive superlevel set of an even density decreasing weakly in $|t|$ is a centred interval up to its endpoints. By the layer-cake formula, the density is an integral of its superlevel indicators. For intervals of radii $b,c$, their indicator convolution at $t$ is the length of their overlap after translation. It is
$$
\max(0,\min(2b,2c,b+c-|t|)).
$$
Tonelli's theorem therefore makes the convolution of two such densities even and nonincreasing on the positive axis. Induction gives this property for $g$. Continuity gives the pointwise version including the endpoints. This proof allows plateaus and uses precisely the symmetry and unimodality already stated. [Classical closure theorem, Purkayastha (1998), Theorem 2.1](https://doi.org/10.1016/S0167-7152(98)00013-3)

**Mass outside the inner interval.** The variance is $kw^2\operatorname{Var}(V_1)\le kw^2$. Convolution with a probability measure gives $\|g\|_\infty\le M/w$. Put $R=2w\sqrt{k}$. Chebyshev puts mass at least $3/4$ in $[-R,R]$. The mass in $[-3,3]$ is at most $6M/w$. For $R>3$, the density on $3\le |t|\le R$ is at most $g(3)$. Consequently
$$
2(R-3)g(3)\ \ge\ \int_{3\le |t|\le R}g(t)\,dt
\ \ge\ \tfrac34-6M/w.
$$
Since $1=\int_{-1}^1\phi\le2M$, the condition $w\ge24M$ implies $R\ge24>3$. The right side is then at least $1/2$. Dividing by the length, and using $2(R-3)\le4w\sqrt k$, gives
$$
\boxed{\inf_{|t|\le3}f(L+t)=g(3)\ge\frac1{8w\sqrt k}\qquad(w\ge24M).}
$$
Here the mass between the two radii supplies the endpoint bound. Chebyshev's estimate for total mass near the centre alone only gives a bound on the peak.

**Derivative and the alternative argument.** Differentiate the first scaled factor under convolution with the other $k-1$ probability factors. For $k=1$ this is just the chain rule. For every $k\ge1$,
$$
\|f'\|_\infty\le B/w^2.
$$
The mass in $[-R,R]$ also gives $g(0)\ge(3/4)/(2R)=3/(16w\sqrt k)$. Therefore $g(t)\ge3/(16w\sqrt k)-3B/w^2$ for $|t|\le3$. The same constant $1/8$ follows if $w\ge48B\sqrt k$. This verifies the derivative reasoning in the brief as a second proof. The printed mass argument already works under the simpler condition $w\ge24M$.

## Width, rounding and the smoothing window

All logs are natural. Put $m=\log X$, $d=\log m$, $s=\sqrt{m/d}$, $L=m-\log2$, $\lambda=3/4$. Appendix A takes
$$
\log y=\lambda\sqrt{md},\qquad
k=\left\lceil(1+2/d)L/\log y\right\rceil,\qquad
a=L/k,\qquad w=L/(kd).
$$
Thus $k\sim s/\lambda$, $w\sim\lambda s$ and $\sqrt k/w\sim\lambda^{-3/2}s^{-1/2}\to0$. There is also an explicit sufficient size test. For $d\ge2$, $s\ge1$, $L\ge m/2$, and $k\le(8/3)s+1\le4s$. Hence $w\ge s/8$. The mass proof applies whenever $d\ge2$ and $s\ge192 M$. For the derivative proof, $w/\sqrt k\ge\sqrt s/16$, so $s\ge(768B)^2$ suffices when $d\ge2$. These bounds include the ceiling in $k$. The width estimates also hold asymptotically uniformly on fixed positive compact ranges of $\lambda$, with size thresholds adjusted to their endpoints.

For $\theta=1/2$, $\delta=1/(64\sqrt X)$. With $z=\log(x/2)$ the actual kernel samples $z+\delta v$, $1<v<2$. For all $X\ge1$ and $X\le x\le2X+1$,
$$
0\le z+\delta v-L\le\log(2+1/X)+1/(32\sqrt X)
\le\log 3+1/32<3.
$$
Since $\int\psi=1$ and $\psi\ge0$, integrating the floor in $D_{\nu^{*k}}(z)=\int\psi(v)f(z+\delta v)\,dv$ preserves its constant. This part uses only the stated hypotheses on $\phi,\psi$. RH enters other parts of estimate (6).

## Numerical test density and error controls

The paper leaves the test function free. For reproducibility choose the density of $V=\sum_{j\ge1} U_j$, where the independent $U_j$ are uniform on $[-2^{-j},2^{-j}]$. The series stays in $[-1,1]$. Its characteristic function, in angular frequency, is
$$
H(t)=\prod_{j\ge1}\operatorname{sinc}(t/2^j),\qquad
\operatorname{sinc}(u)=\sin(u)/u,\quad \operatorname{sinc}(0)=1.
$$
The first $m_0$ factors bound its absolute value by $2^{m_0(m_0+1)/2}|t|^{-m_0}$ for any $m_0$. Fourier inversion gives a smooth density. The finite convolutions are even unimodal by the interval calculation above. Their transforms converge pointwise to $H$ and, from the second factor onward, are dominated by $\min(1,8/t^2)$. Inversion gives uniform convergence of the densities, preserving their shape.

The first uniform has density one on its interval. The rest of the sum has the law of $V/2$. Thus $\phi(0)=1=M$ and
$$
\phi'(x)=2\phi(2x+1)-2\phi(2x-1).
$$
Both values are in $[0,1]$ and $|\phi'(1/2)|=2$, so $B=2$ exactly. The variance is $\sum_j4^{-j}/3=1/9$.

For finite $k$, the script periodizes the density of $\sum V_i$ with period $2P>2k$. Its support fits within one period. At the queried points inside this period, Fourier series inversion therefore gives the original density $p_k$. With $t_n=\pi n/P$,
$$
p_k(v)=\frac1{2P}+\frac1P\sum_{n\ge1}H(t_n)^k\cos(t_nv),\qquad
f(L+t)=p_k(t/w)/w.
$$
The minimum on the target interval occurs at $v=3/w$. For the slope, the script evaluates $|p'_k|$ at one standard deviation and computes an upper estimate over the entire period by summing $t_n |H(t_n)|^k/P$. This also bounds the original slope on its support. Dividing by $B$ gives the fraction of the proved derivative bound.

With cutoff $T=\pi N/P$, the first two sinc factors bound $|H(t)|\le 8/t^2$. The integral test bounds the omitted series, with $j=0$ for density and $j=1$ for slope, by
$$
\frac{T^{j+1}}{\pi(2k-j-1)}(8/T^2)^k.
$$
The code enlarges $T$ until each scaled Fourier tail is below $10^{-16}$. For each retained frequency, cutting the product at $J$ changes $H(t)^k$ by at most $kt^2 4^{-J}/18$. This follows by telescoping, $1-\operatorname{sinc}(u)\le u^2/6$, and the geometric sum. A second period and a longer product check both point evaluations. All printed values use floating point. These truncation bounds and repeat checks do not certify floating-point roundoff.

For the large-$k$ illustration set $\sigma=1/3$. The Gaussian of variance $kw^2\sigma^2$ gives
$$
w\sqrt k\, f(L+3)\ \approx\ \frac{\exp(-9/(2kw^2\sigma^2))}{\sqrt{2\pi}\sigma},
\qquad
\frac{w^2\sup|f'|}{B}\ \approx\ \frac{e^{-1/2}}{B\sqrt{2\pi}\,k\sigma^2}.
$$
The last three rows of the output evaluate these Gaussian formulas only. The proof of the floor uses neither approximation.
