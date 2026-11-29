# Cost audit of the factoring designs

**The lowest cost I found is 2.479398383341 with fixed positive slacks.** It combines the narrower first internal box from A, the two top widths from B and a specific parameter change from D. Raw trials at descent level two bind. A second tuple keeps KeyBreak’s original density floors and gives **2.482918515663**. Both are conditional design costs. The changed field and the two top widths still need a common-field proof.

**Pursue B first as the proof milestone.** Its 512-stage schedule keeps the field law and gives **2.494700897277** at zero slack. With all three slacks set to \(10^{-4}\), its largest row is **2.494900897277**, below **2.495**. Its new proof step concerns the fraction of bad parents across two search widths in one sampled field.

**D alone offers a smaller target at higher proof cost.** A rational five-parameter choice gives **2.492019631777** with strict margins, including the bottom-level period estimate. It decreases the degree coefficient, base coefficient, and private ceiling. Raising all three as Carbon suggests gives an infimum of **2.508177536244** in the single-box ledger below. Reaching the proposed **2.46–2.49** range here also uses A. The five parameters alone do not specify a free optimization of all descent recurrences.

| Proposal | Private screening | Maximum at zero slack | Binding operation and verdict |
|---|---:|---:|---|
| Revision 3, 128 stages | 2.508554287423 | 2.509025611327 | Algebraic recognition. Independent ledger and reviewer replay agree. |
| A, two narrower boxes, specified grid | 2.503974033427 | 2.503974033427 | Private screening. Its infimum over grids at these limits is 2.503700213985. |
| B, A with two top widths | 2.438539274739 | 2.494700897277 | Raw trials at level two. The proposed finite grid reaches the public floor. |
| C, original width, \(U\uparrow17/30\) | 2.504753766608 infimum | 2.509025611327 | Original algebraic recognition. A finite 512-stage example costs 2.505154484751 privately. |
| C, unconstrained ceiling | 2.493580571764 infimum | Infeasible at this width | Its optimum is \(0.670117776055\). The top variance bound fails. |
| A+C, high width \(0.279\) | 2.503359693988 | 2.503359693988 | Private screening. The continuous infimum is 2.503057567763. |
| A+B+C, same high width | 2.438200729309 | 2.494700897277 | Level-two raw trials. Raising the ceiling buys no further overall gain. |
| D, explicit rational witness | 2.485376403538 | 2.492019631777 | Level-one raw trials. Requires new uniform density budgets and a changed field law. |
| E, one prescribed \(q\le B\) | 2.508554287423 | 2.509025611327 in the optimistic ledger | The claimed raw-row reduction is false even with free sampling. |
| F, recognizer early abort | 2.508554287423 | 2.508557731538 best possible on the unchanged rows | Raw trials bind if the recognizer meets the threshold. The current justified maximum remains 2.509025611327. |

These numbers price expected bit operations for complete factorization of each fixed input in \(L_N[1/3,c]\). The decimals are rounded to nearest. A displayed upper target such as 2.495 includes room above the computed value. The earlier independent review accepts revision 3 under Dirichlet GRH and the corrected KeyBreak inputs. Its verdict concerns the original geometry. [Revision 3 audit](unpublished:RESULT.md) · [KeyBreak source, pp. 104–125, 126–143](https://crypto.sjtu.edu.cn/factoring.pdf)

## Row definitions and baseline

Let \(k=d/D^{1/3}\) denote the limiting degree coefficient, \(b=\log B/\Lambda\) the limiting base coefficient, and \(M=\lfloor N^{1/d}\rfloor\). Use \(x_i=\log_M Y_i\), \(v_i=\log_M V_i\) for limiting exponents. Initially \(k=3/4,\ b=19/20,\ x_0=5/9,\ L=v_0=17/60,\ r=51/430,\ x_i=x_0r^i\) at each fixed level. The affine terms in G.1 matter again near the bottom.

For search in a fixed upper box with child cutoff \(M^x\), G.25 has \(\log X=d\log V+O(\log M+\log n)\). Thus the algebraic inverse-density coefficient is \(a=kv/(3x)\). The bounded parent/root divisions do not change this leading term. The G.6 local comparison uses the *actual* \(X\), including the Gaussian width. Replacing \(X\) by a loose height bound inside a saddle-point ratio is invalid. A rational cofactor of size \(M^s\) has inverse-density coefficient \(s/(3kb)\). Set \(R=1/(3kb)\) and \(g_k(x)=2\sqrt{2x/(3k)}\). The two public rows per level are

\[
 b+a+R s,\qquad b+a+g_k(x).
\]

Internally \(s=1+v_i\). The top quota uses \(s=1\), since the parent exceeds its own box by a fixed power. For a band with lower exponent \(l\), the sharper \(s=1+v-l\) also works. The top uniform charge of one is the convention in A and in the explicit single-box D optimization. A varying level approaching the clamp uses the uniform G.13 bound \(a\le 43k/30\) for the original internal recurrence. The rational sizes and test cutoffs decrease down the cascade. Their worst values in any unchanged suffix occur at its first level, which attains the quoted algebraic coefficient there.

Revision 3 uses global quotas. Its two rows are \(b+43/40+5926/12255\) and \(b+43/40+2h\), \(h=\sqrt{(40/81)(51/430)}\). The second combines the uniform quota with the top cutoff. The remaining rows, retained in all comparisons, are setup \(b\), prime probe construction \(8k/3\), retained evaluations \(b+2k\), binary dependence \(5b/2\), and products/integral root \((1+\log_2 3)b\). Dense assembly costs at most \(2b\). The probe bit-length coefficient \(2k/3\) comes from \((2d)!\) in H.22. At the baseline the five rows are \(0.95,2,2.45,2.375,2.455714375685\). Omitting the last two when optimizing \(b,k\) would give a different problem.

For a fixed private grid take positive masses \(a_j\), \(\sum z_j a_j=1\), and tails \(A_j=\sum_{t\ge j}a_t\). This \(a_j\) is a prescribed factor count per degree. The private rows are \(b+kA_j/3+g_k(z_j)\). Set \(z_0=0\). Summation by parts proves the exact finite-grid lower bound
\[
 C_m=b+\frac{k/3+\sum_j(z_j-z_{j-1})g_k(z_j)}{z_m}.
\]
Choosing \(A_j=3(C_m-b-g_k(z_j))/k\) attains it whenever the final mass is positive. The script checks every weight, the normalization, and equality of every row using fractions. The stage-limit integral with lower endpoint \(l\) and upper endpoint \(u\) gives
\[
 F_k(l,u)=b+\frac{k}{3u}+\frac{2g_k(u)+l\,g_k(l)/u}{3}.
\]
It is sharp as an infimum when the derivative is negative through \(u\). One takes fixed positive margins and a fixed finite grid first, then takes an infimum over designs. The candidate's exact finite private row is \(16855569684563/6719236561500\). [Stage-limit draft](unpublished:paper.tex) · [Independent stage-limit audit](unpublished:RESULT.md)

Before the optional public count slack, revision 3's raw and algebraic rows at \(\delta=\eta=10^{-4}\) are 2.508657731538 and 2.509149812607. Giving the public count an additional \(\epsilon=10^{-4}\) gives private \(\le2.508724554090\), raw 2.508757731538 and algebraic 2.509249812607, up to rounding. This accounts for the two conventions in the committee notes. Slacks add \(\delta+\epsilon\) to raw trials, \(\delta+\epsilon+\eta g_k(x)/2\) to algebraic tests, and at most \(\epsilon+\eta g_k(z_m)/2\) to private screening.

## A, B and C

Keep the original field law, including \(\sigma=V_{0,\mathrm{old}}^2 n^{10}\), the degree, base and every child cutoff. Change the first internal search width to \(Y_1^{0.501}\) for A and B. Use \(M^{0.279}\) at the top for A. B uses \(M^{0.18}\) when the prescribed band's **upper** exponent is at most 0.35. Every complete dyadic subband inherits its prescribed width. Dyadic rounding is harmless for the fixed strict gaps below.

| Search region | \(a\) in the quota | Raw row | Recognition row |
|---|---|---:|---:|
| Top at 0.279 | \(43(0.279)/(40L)\) | 2.476395080839 | 2.492584434856 |
| Top at 0.18 | \(43(0.18)/(40L)\) | 2.100777433781 | 2.116966787797 |
| Level one | \((43/40)(0.501/0.51)\) | 2.489309705522 | 2.172723117882 |
| Level two and deeper | \(43/40\) suffices | 2.494700897277 | 2.082407688785 |

In the final line the exact maximum is \(b+43/40+(1+Lr^2)/(3kb)\). Both columns use level two for their worst row. For A and B take 512 equally spaced rational \(w_j\), \(z_j=w_j^2/2\), and lower fraction \(65535/65536\). A starts at 0.7471, B at 0.6325, and both end at 1.05408. For A+C and A+B+C change the last point to 1.0563, giving \(z_m=0.557884845<0.558\). For C alone use start 0.753 and end 1.0644. These represent actual positive-mass grids with disjoint bands. The full-slack maxima for A and A+C are 2.504144305427 and 2.503530113988. B and A+B+C both fit below 2.495.

For C, differentiate the private formula at the original \(k\). The derivative has the sign of \(-1/4+(4/9)(u\sqrt{2u}-L\sqrt{2L})\). The free stationary point is
\[
 u_*=\left(L^{3/2}+\frac9{16\sqrt2}\right)^{2/3}=0.670117776055\ldots .
\]
The terminal mass tends to zero there. Approach from below. At \(17/30\), the private infimum is 2.504753766608. Carbon gave approximately 2.50599. At \(u_*\), \(2L-u_*=-0.103451109388\). Also the G.17 exponent is \(-0.219494211079\), above the reported \(-1/4\) margin. The latter exponent is still negative. The decisive failure is \(p/V_0^2\), which grows by a fixed power. The cofactor gets *smaller* as \(u\) rises. A width of 0.279 restricts the combined ceiling to 0.558, even if the old Gaussian is wider.

### Constraint audit for the changed regions

1. **Rational counts, G.3 and G.12/G.17 as equation numbers.** For an internal ordinary parent of exponent \(x_i\), the G.12 error has power \([33x_i-15(1+v_i)]/32\). It is \(-0.416273619186\) at the changed level one. The conservative bound \((33x_1-15)/32<-0.40\) suffices farther down. For a top band ending at \(u\) in a box of width \(v\), the G.17 power is \([33x_1-15(1+v-u)]/32\). It is at most \(-0.271164001938\) for the 0.279 box through \(5/9\) and \(-0.321111918605\) for the 0.18 box through 0.35. It stays below \(-0.2700\) at 0.558 in the high box and below \(-0.2679\) at \(17/30\) in the original box. The polynomial mesh and inverse densities are \(M^{o(1)}\). Restrict internal root statements to admissible residues. The individual top count uses G.18 and no progression modulo the private parent.
2. **Geometry and mean, G.13, H.1–H.2.** For every band, the lower exponent exceeds both its own box exponent and \(x_1=17/258\). Its upper exponent is below one, hence \(p<Q\). The denominator is prime, above \(B\), below the parent and above all child roots. The \(B\)-smooth cofactor gives uniqueness and primitivity. The smallest top cofactor at the old ceiling has exponent \(1+0.279-5/9>0.7234\) in the high box. The low box gives \(1+0.18-0.35=0.83\). The largest is below \(M\). Individual mean and variance require \(2v-u>0\). Incoming counts require \(2v-x_1>0\), \(1-x_1>0\). The low individual margin is at least 0.01, and the high one at least 0.0024444 at the old ceiling. The new level-one margin is \(2v_1-x_1=0.002x_1>0\). Also \(v_1>x_2\). Thus these \(M\)-powers pay the inverse densities, \(K^4\operatorname{polylog}N\) and the \(e^{\Lambda_d/50}\) mean. At the deep end the original clamp, \(V_i>2B,\ V_i\ge33Y_{i+1}\), and \(V_i^2/Y_i\ge B^{5/3}\) apply. There \(5b/3-(25/12+1/50)k>0\). Use the actual band's \(p\) in H.2's exact sampler, with local failure for an empty box. The original single \(Y_0\) comparison must be rewritten for each top range.
3. **Algebraic counts, G.4–G.10 and G.13.** All changed widths are below the old maximum. Its Gaussian still smooths both-point kernels and covers three roots with \(2L>3x_1\). The old G.57 allowance \(15/4-(1+2L)/k^3=59/1620>0\) and the raw-value bound \(v<1/2\) suffice. At each changed level \(v,x>0\) are fixed. The divided endpoints obey \(\log_M X_*=dv+O(1)+o(d)\), while \(m_r\), \(m_r\vartheta\) are \(O(MV^3)\) and \(4k_{\rm det}=O(V^2)\) in G.32, where \(k_{\rm det}=|\det|/q\). Thus \((33/32)\log_M m_r-(15/32)\log_M X_* \le -(15/32)dv+o(d)\). Fixed powers of \(Y,y,n\), mesh and density factors are lower order. The \(4k_{\rm det}m_r/X_*\) endpoint term also decays. The unmultiplied factorial tail \(E_\nu\) in G.38 retains the original cutoff hierarchy. The deep bottom retains the original separated-period bound \(-49/960<-1/25\) in \(d^2m_b\) bits. These checks apply to the thin-pair G.9 bound and ordinary and complete-band G.10 tails. G.26 has \(u_{\rm smooth}\asymp d\). Local root unit factors and the finite-law spacing correction in G.6 still matter.
4. **Propagation, Propositions G.11 and G.12.** Recompute \(T_i,c_i,\gamma_{i,e}\) in the actual box. On its rational-good event, use \(1/\tau\ll1/\bar\tau\) before dropping restrictions. At the top \(\bar\tau_p=(V^2/\log V)\rho_p c_0/p\). Reordering G.54 inside one complete band makes \(|J|\asymp P/\log P\) cancel against \(\rho_J\asymp\rho_P/\log P\) in G.55. Never put different widths in one reordering. For B the two top reference densities differ. Start G.40 with the sum of the two profiles \(q^{\gamma_0(v)-1}\), or run the deterministic weighted induction twice. The common upper profile majorizes each incoming bound, has polynomial mass by G.26, and preserves the factor-two within-band comparison. Internal goodness depends on the field, counts and deletions, independently of those proof weights. G.14 handles the rational-bad incoming term in \((g,s)\). G.9–G.10 handle the correlated remainder in the conditional coefficient law. Markov and a polynomial union then concern the same \(g,F\) and the same bad children. No independence between bands or conditioned fields enters. This reduction is the proof obligation to check in a revised G.1.
5. **Quotas and success, G.3 as a density floor, H.15–H.16.** For each type with losses \(a,Rs\), use dyadic exponents \(\lceil(a+\delta)t/k\rceil,\ \lceil(a+Rs+\delta)t/k\rceil\), since \(t\log2\sim k\Lambda\). Keep \(q_s=128L_s,\ r_s=4096\,2^{a_{\rm den}}(q_s+L_s),\ r_A=4096\,2^{a_A}L_s\). G.6 gives the point floor and the rational count gives the joint floor. On a good request \(D\ge\tau/4,\ D\le Z\le2\tau\). Hence \(D/Z\ge1/8,\ Z/|\Omega|\ge2^{-a_{\rm den}}/4,\ D/|R|\ge2^{-a_A}/4\). This pays bad and successful trials through local caps and the H.4 induction. Keep the enlarged H.30–H.32 confidence budget and the public tree count. Uniform integer ceilings or a slightly looser rational approximation cost an arbitrarily small fixed slack.
6. **Private supply and upper caps.** Both coordinates use the identical product set \(\mathcal A\) of the prescribed good primes. The square-class count is \(\sum_c|\mathcal A_c|^2\ge|\mathcal A|^2/I\), \(I=2^{\omega(N)}\). The noncoprime correction is at most \(K_0X|\mathcal A|/Z_{1,-}\). On \(B\)-rough inputs \(\log I=O(d^2)\) and \(\log(X/|\mathcal A|)=O(\Lambda)\), both \(o(\log Z_{1,-})\). The GRH reciprocal-divisor cover for upper admissions uses all permitted primes in the first band. Its lower exponent and weight are strictly positive at every fixed grid. Fixed widths admit the central H.18 tuples eventually, including at fraction \(65535/65536\). The box and quotas depend only on the released parent, its public band and level. The cap still includes failed attempts, and equal public rows retain separate private records. Different sets for the two coordinates could occupy disjoint square classes.

**Proof rating.** A and the feasible part of C use the existing analytic estimates with new numbers. B and A+B+C additionally need the stated common-field, two-width corollary at Dirichlet-GRH strength. The steps above identify the estimates to reuse. The grid certificates do not prove that corollary. The unconstrained C point requires a different individual-parent count or geometry. No argument here shows that a stronger L-function hypothesis would cure its counting deficit. [Revision 3 geometry and supply](unpublished:paper.tex) · [Band-by-band source map](unpublished:TOP-BANDS.md) · [G.10 audit](unpublished:RESULT.md)


## D. Joint optimization and the bottom of the cascade

KeyBreak §8 explicitly leaves optimality open. Even its original H.9 rows admit a strict improvement. Set \(b=0.949\) instead of \(0.950\), changing \(e_B/t\) accordingly, and keep the original degree, private counts, upper geometry and H.15 quotas. The clamp still terminates, \((1+v_1)/(3kb)+43/40<(25/12)k\), the bottom mean still exceeds \(e^{\Lambda_d/50}\), and the G.38 bottom coefficient remains below \(-1/25\). Both leading H.9 rows fall by 0.001. The original recognition maximum moves from 2.966445739383 to 2.965445739383. This gives a counterexample to parameter optimality for the original rows. [Source §8 and G.13](https://crypto.sjtu.edu.cn/factoring.pdf) · [Earlier G.13 arithmetic](unpublished:RESULT.md)

KeyBreak §2.2 describes the unconditional construction with \(V_i=Y_i^6\) and a pool of top fields. The GRH specialization is §7.2 and Appendices G–H. Revision 3 §2 gives the applicable private-band geometry. Applying all three parameter prescriptions simultaneously would already exclude the baseline.

**Model choice.** G.1 specifies integer schedules. It does not define a five-variable optimization. For a reproducible D, keep the internal box slope \(s=51/100\), base term \(247/300\), height allowance \(H_t=15/4\), and cutoff recurrence from level one onward. Choose \(k,b,v,x,u\) at the top. Here \(x=x_1\), \(u\) is the private ceiling, and \(v\) is the top width exponent. Set \(\sigma=V_{\max}^2 n^{10}\) from the dyadically rounded maximum box. The private lower endpoint approaches \(v\). The uniform top rational quota charges a cofactor up to \(M\). Use one top width in standalone D. Round the degree to an odd integer above \(k(n/m_b)^{1/3}\), set \(e_B=\lceil(b/k)t\rceil,\ e_1=\lfloor xn/d\rfloor\), and use the candidate's central tuples. Replace the top-only H.1/H.2 tests by the maximum actual box and actual private bands. Retain the finite backup. An altered affine recurrence, independently inflated Gaussian, or sharper first-band rational quota is a different optimization.

Put \(A=43/30,\ R=1/(3kb)\). The full standalone D objective includes the backend, the private envelope up to the admissible end, and
\[
 b+kv/(3x)+R,\quad b+kv/(3x)+g_k(x),\quad
 b+Ak+R(1+sx),\quad b+Ak+g_k(rx).
\]
These are top raw and recognition, then first internal raw and recognition. The lower cascade fits within the internal bounds. For finite grids substitute \(C_m\) for the private infimum.

**Constraints.** Apply the six common checks above with these \(k,b,v,x\), and replace the old Gaussian and deep bottom estimates as follows.

- Require \(v<1/2,\ v>x,\ 2v>3x,\ u<\min(1,2v)\), lower private endpoints \(>v,x\), and \((33x-15(1+v-u))/32<-1/4\). Internally \(2s>1,\ sx>rx\), and the G.12 powers are below \(-1/4\). At the bottom \(s+247/300=4/3\). Denominators exceed \(2B\) and \(33Y_{i+1}\) eventually. For unclamped steps the gap is at least \((4/3-400/1290)b/k-1125/1290+o(1)\) in units of \(t\), positive at these tuples. The H.1 finite Gaussian, value and initialization checks use these strict gaps, \(4V_{\max}<M\), and \(\log_2 M\sim d^2m_b/k^3\).
- The affine fixed point must lie below \(e_B\), so \(b/k>m=1125/890=225/178\). G.57 requires \((1+2v)/k^3<H_t\). The internal \(u_{\rm smooth}/d\le43/10+o(1)\) follows from this allowance and the unchanged integer recurrence through the clamp. Each parent box uses its true G.25 density. For revised top floors allow \(kv/(3x)+\delta\), even when \(v/x>4.3\). G.26 needs fixed positive upper and lower bounds on \(u_{\rm smooth}/d\). Fix the G.29 truncation constants after fixing the density bound.
- G.38 puts a lower limit on the retained endpoint. At \(e_i=e_B+o(t)\), in units \(d^2m_b\), the separate period has upper coefficient \(1/k^3\). The retained endpoint has lower coefficient \((1+2v)/k^3+(4/3)b/k\). The \(O(e_i+e_B)\) losses from parent divisions and padding vanish on this scale. A strict sufficient condition is
\[
 [33-15(1+2v+(4/3)bk^2)]/(32k^3)<0 .
\]
  Larger \(e_i\) improves it. The endpoint gains \(d\,s(e_i-e_B)\) bits while the period gains only \(O(e_i-e_B)\). The same comparison controls \(m_r\vartheta\). The \(4k_{\rm det}m_r/X_*\) term is smaller. Any fixed negative constant here absorbs the normalized \(D^{-4A_{\rm KB}}\) target, mesh factors and inverse densities. The printed \(-1/25\) is one sufficient numerical witness. Near the new boundary use the calculated negative constant.
- At the bottom require \(5b/3>Ak+R+k/50\). Where \(\log_M V_i=o(1)\), the rational loss is \(R+o(1)\). Where it is bounded away from zero, the geometric margin is of order \(\log M\). Splitting at a sufficiently small fixed exponent makes this uniform. In G.15 the inverse rational density contributes at most an \(O(1/d)\log Y_i\) term in addition to its intercept. The geometry has negative slope \(1-2s\), so its worst bound is at the bottom, where \(5b/3>R\). These bounds cover own and incoming roots and the ordinary and complete-band means for G.10. To retain the printed (G.3) budgets and \(43d/10\) top cap, also impose \(v/x\le4.3,\ Ak+R(1+sx)<25k/12,\ 5b/3>(25/12+1/50)k\). The printed point floor fits since \(43/30<36/25\).

### Exact solution in the specified family

Write \(p=bk^2,\ t'=k^3\). On the closure of the strict feasible set, the clamp and height checks give \(t'\le p/m,\ 1+2v\le H_t t'\). The separate period gives \(v\ge v_-(p)=\max(0,3/5-2p/3)\). Consequently \(p\ge p_*=(11/5)/(H_t/m+4/3)=22/43\). At fixed \(p\), the two raw rows alone are bounded below by
\[
 p/(t')^{2/3}+(t')^{1/3}\left(A+\frac{1+s x(p)}{3p}\right),
 \qquad sx(p)^2/p+3A x(p)=v_-(p).
\]
At the least allowed \(v\) one raw row grows with \(x\) and the other falls. Their crossing gives the lower bound. Use \(x(p)=0\) if \(v_-=0\). The expression decreases with \(t'\le p/m\), because \(A+(1+sx)/(3p)<2m\) for \(p\ge22/43,\ x\le(3/5)/(3A)\). At \(t'=p/m\) it increases with \(p\). Up to a positive factor its derivative is \(m+A-2(1+sx)/(3p)+s x'\), and implicit differentiation gives \(x'\ge-2/(9A)\). The rational bounds above give a strictly positive derivative on both pieces. The minimum on the closure is therefore at
\[
 k_*=(p_*/m)^{1/3},\quad b_*=mk_*,\quad v_*=3/5-2p_*/3,\quad x_*=x(p_*).
\]
Here \(k_*=0.739714110385,\ b_*=0.935031881104,\ v_*=0.258914728682,\ x_*=0.059394929243\). The two raw rows tie at **2.491822214433**. Top recognition is 2.472616669563. Private screening tends to 2.483081136254 near \(u=2v_*\), with positive final mass. A finite grid suffices below the raw floor. The remaining rows and bottom mean have strict slack. Increase \(k,b\) slightly with \(b/k>m\), hold \(v,x\) near these values, and use \(u<2v\). This restores strict height, period and clamp margins. The result is the exact infimum of this particular ledger.

Retaining (G.3) **and** the \(43d/10\) cap gives \(x\ge v_-/4.3,\ 3p(25/12-A)\ge1+s v_-/4.3\). The least \(p\) is
\[
 p_o=\frac{1+s(3/5)/4.3}{3(25/12-A)+s(2/3)/4.3}.
\]
Use \(k=(p_o/m)^{1/3}, b=mk, v=v_-(p_o),x=v/4.3\). The derivative argument applies to the first internal raw row using this linear \(x(p)\) on the positive piece. Other rows fit. The infimum is **2.502093036171**, with first internal raw binding. This version retains the original density certificates while charging the searches with local quotas.

Two strict witnesses \((k,b,v,x,u)\) are \((.7398,.9353,.259,.05942,.516)\) and \((.74755,.94510,.2482,.05775,.495)\). The latter retains the source floors and cap. With 512 bands set \(z_j=(3k/2)w_j^2\), so \(g_k(z_j)=2w_j\). Use \(w\) from .484 to .6815 for the first tuple, .471 to .664 for the second, and lower fraction \(65535/65536\). Their maxima are 2.492019631777 and 2.502287153951. First internal raw trials bind. At the first tuple the clamp, G.57, G.38 and bottom mean margins are 0.000215667156, 0.000884754077, 0.000607361319 and 0.001916472938, respectively. [Joint ledger](joint.py)

**Carbon's proposed direction.** At \(b=.97\) with the other source parameters, the raw row rises to 2.518587469032. Products alone cost 2.507413625700. Here \(s_R\propto1/b\). The fixed upper-level algebraic smoothness argument has no leading dependence on \(b\). If \(b\ge.95,\ k\ge.75\), even the internal raw row without its positive \(sxR\) term is at least \(.95+1.075+1/(3\cdot.75\cdot.95)=2.492836257310\). Both partial derivatives are positive in this quadrant.

If \(u\ge5/9\) also, \(v\ge5/18\). The exact revised-floor directional optimum is the crossing of \(b+Ak+R(1+sx)\) and \(b+kv/(3x)+g_k(x)\) at \(k=.75,\ b=.95,\ v=5/18\). For \(x\ge0.1\) the first row is already too high, with \(x<v<1/2\). For \(x\le0.1\) both rows increase with \(k,b\), and the second increases with \(v\). At their lower endpoints one increases with \(x\) and the other decreases on that interval. The unique crossing has \(x=0.064298007297\) and value **2.508177536244**. The other rows fit. Approach \(u=5/9,\ v=5/18\) from the feasible side. With the original \(43d/10\) cap the infimum is **2.508249467338** at \(x=v/4.3\). The ledger isolates the crossing with 220 exact rational bisections.

### Combining D with A and B

Standalone D's first internal box binds. Keep its affine deep recurrence and use \(Y_1^{.501}\) at level one. Set \(v=.259,\ x=.061,\ u=.516\). For the two-width version use .18 below the same .35 switch. The width exponent for the Gaussian stays .259. All level-two and deeper boxes remain affine.

| Degree and base \((k,b)\) | Top geometry | Private | Largest public row | Full maximum at three \(10^{-4}\) slacks |
|---|---|---:|---:|---:|
| (.742,.939), original floors suffice | Single | 2.489627464982 | 2.482718515663 | **2.489795514982**, private |
| (.742,.939), original floors suffice | Two widths | 2.437031191618 | 2.482718515663 | **2.482918515663**, level-two raw |
| (.7398,.9353), revised joint floor | Single | 2.485376403538 | 2.479198383341 | **2.485544553538**, private |
| (.7398,.9353), revised joint floor | Two widths | 2.432934935710 | 2.479198383341 | **2.479398383341**, level-two raw |

Use \(z=(3k/2)w^2\), 512 bands, and the same lower fraction. The first \(w\) is .484 for a single width and .425 for two widths. The last \(w\) is .6805 at \(k=.742\) and .6815 at \(k=.7398\). At the smaller \(k\), the high-top, level-one and level-two raw rows are 2.464080204658, 2.473430754595 and 2.479198383341. Their recognition rows are 2.451252179066, 2.138456424846 and 2.051295243198. The low top is cheaper in both columns.

For the old-floor tuple the largest joint loss is 1.543718515663, below \(25k/12=1.545833333333\). Check the original floor on each actual box. Pairing the larger deep algebraic loss with the larger level-one rational scale would lose this certificate. Both tuples pass G.57, the uniform G.38 bottom inequality, G.12/G.17, the mean floor, the changed level-one geometry and the finite band inequalities. The two-width cases require the same finite-profile G.12 extension as B. These are exact finite-grid cost comparisons at the specified tuples. Global optimization of this enlarged family is open.

**Proof rating.** The small original-row change \(b=.949\) uses the existing estimates with new numbers. The joint witnesses need a reparameterized G.1/G.13 corollary at Dirichlet-GRH strength. In particular the changed Gaussian enters every reference density and the near-bottom separate-period estimate. The cost certificates and these reductions leave independent review of the resulting fixed-input theorem open. No new non-Dirichlet hypothesis was identified.

## E. One medium rational prime

Put \(t_q=\log q/\log B\le1\), \(u_R=\log X/\log B\asymp d\). Even with free conditional sampling, removing \(q\) gains at most \(\rho(u_R-1)/\rho(u_R)\) in the proposed density calculation. This ratio is asymptotic to \(u_R\log u_R\).

Let \(e^\xi=1+u\xi\) and \(I'(\xi)=(e^\xi-1)/\xi=u\). In the saddle expression for \(\rho(u)\), the main log term \(-u\xi+I(\xi)\) has derivative \(-\xi\). Take its finite difference over one unit. Since \(\xi'=1/I''(\xi)=O(1/u)\), the difference is \(\xi(u)+O(1/u)\). The square-root prefactor ratio tends to one. The relative errors at the two endpoints tend to zero. The quotient is therefore \((1+o(1))e^{\xi(u)}\sim u\log u\). Monotonicity bounds every smaller shift. This argument avoids differentiating an uncontrolled approximation error. The smooth-number/Dickman comparison is uniform at these scales. [Weingartner, Theorem 1 and Lemmas 1–2](https://arxiv.org/html/2606.07785v4) · [Gorodetsky, introduction and (1.2)](https://arxiv.org/html/2211.08973v6)

The change in \(\log(1/\rho)/\Lambda\) is \(O(\log d/\Lambda)=o(1)\). Thus the optimistic row set is exactly the baseline set at leading order, with \(s_R=5926/12255\). Even its raw row stays 2.508557731538. A real sampler would still need admissibility and deletions for \(q\), weights for points divisible by several eligible primes, and G.3/G.14 counts, G.6/G.10, G.12 and H.16 on its sample law. An \(M^{o(1)}\) multiplier in the modulus preserves a strict power margin. That arithmetic supplies none of those distribution statements. Existing estimates refute \(s_R<.38\) by the specified mechanism.

## F. Early abort in algebraic recognition

If a uniform recognizer changed \(2\) to \(2-\rho_e\), the objective would be the maximum of the unchanged private, raw and backend rows and \(b+43/40+(2-\rho_e)h\). The threshold is \(\rho_e=2-s_R/h=0.001933285255\ldots\). At or above it the gain is **0.000467879789**. Even free calls cannot beat the raw row. H.3 and partial harvest alone supply no such speedup.

For a two-stage prefilter let \(s_1\) be the cheap-test price, \(t\) the exponent saved in the number of expensive calls, and \(\ell\) the exponent lost in useful completions. Its optimistic rows are
\[
 b+s_A+s_R+\ell,\quad b+s_A+\ell+s_1,\quad b+s_A+\ell-t+2h,
\]
plus the untouched rows. To reach the raw floor one needs \(\ell=0,\ s_1\le s_R,\ t\ge2h-s_R\). The optimum of this relaxed ledger is the raw floor. Neither proposal gives proved parameters realizing it.

The admission upper bound must support public caps even on bad fields. The useful-yield lower bound must hold on the same rational-good, root-conditioned field population after screening. Preserve enough \(D\) candidates with good children, or prove the altered deletion and G.12 estimates and then new H.16 quotas. A cheap detector of small factors proves neither count. Also cap all first-stage tests and survivors, and enlarge the H.32 union bound. The private sets stay identical. A new GRH-grade distribution or recognizer lemma is needed. Whether Dirichlet GRH suffices for a particular prefilter is open. No stronger-than-GRH necessity follows. The committee's separate multi-field heuristic would need an additional joint smoothness input and has no role in these costs.

## Research order, evidence and reproduction

1. **B, with A as its one-width proof step.** The field law stays fixed. B buys 0.014324714050 in the zero-slack ledger. The proof step with the largest consequence is G.12's common-field, two-profile transfer.
2. **D plus A, then B.** The one-width old-floor tuple gives a sub-2.490 target. Its two-width version gives a sub-2.483 target. The revised-floor tuple gives the strongest target, sub-2.480. Check the changed field's G.38 and G.10 estimates through the clamp before treating any as a theorem.
3. **C** supplies private margin but no standalone improvement in the maximum. **F** has a small conditional gain and needs a new yield estimate. **E** loses its claimed gain in the Dickman calculation. No numeric proof probabilities were used.

The baseline inputs come from the corrected KeyBreak audit. The admissible-root restriction in G.3, the progression spacing and inequality direction in G.6, and the nonempty-box condition in H.2 matter here too. F3 treated abstract transfer. Later audits address the analytic inputs. The round-one designs are from Astra, Carbon and Fable. [Astra](unpublished:astra.md) · [Carbon](unpublished:carbon.md) · [Fable](unpublished:fable.md) · [KeyBreak corrections](../committee-keybreak/VERDICT.md) · [F3 transfer](unpublished:RESULT.md)

The priority audit identifies Pomerance's rigorous early abort for Dixon, Kleinjung's ordered cofactor tests, Bernstein–Lange batch NFS and Le Gluher–Spaenlehauer–Thomé's heuristic parameter optimization. Lee–Venkatesan's square-congruence result has a different output condition. These precedents do not supply F's retained-good-child bound or improve E's leading rational density. [Priority audit and primary links](unpublished:RESULT.md) · [Revision 3 prior-work comparison](unpublished:PRIOR.md) · [Search record](unpublished:SEARCH.md)

Run from this folder. The primary PDF has SHA-256 **2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9**. The ledger uses exact fractions for finite grids and rational checks, and 76-digit decimal evaluations for radicals and logarithms. The D optima follow from the inequalities above. The reviewer replay runs in a fresh network namespace with read-only mounts and compares stdout byte for byte.

~~~sh
export OMP_NUM_THREADS=4
taskset -c 38-41 python3 -BI ledger.py
taskset -c 38-41 python3 -B joint.py
bash replay.sh
~~~

[Finite and continuous ledger](ledger.py) · [Joint parameter and combination checks](joint.py) · [Isolated reviewer comparison](unpublished:replay.sh) · [Timestamped status](unpublished:STATUS.md)

