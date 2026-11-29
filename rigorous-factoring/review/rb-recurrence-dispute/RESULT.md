# Verdict

**SOUND.** The fixed r15–r20 programs meet the disputed supply conditions under their stated analytic premises. At r20 the full 119-step loss is at most \(D^{358}\) times the local error. Its polynomial part is at most \(D^{-A}\). The proof keeps the parent and its children on the same field draw.

The largest stack uses 252 **banks**. It draws \(n\) proposals per bank and keeps one original field, for a count of \(1+252n\). Uniformity concerns the proposal law within each bank and the finite list of bank geometries. A bank may use different proposals for different requested primes. The prior r18 audit already treated the internal recurrence. The argument below makes its exponents explicit. [r18 audit](../rb-pair-audit-r18/RESULT.md) · [Primary, pp. 118–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=118)

| Piece | Verdict | What establishes it |
|---|---|---|
| Fixed-parent and fixed-child moments, including the diagonal | PROVED | Both primes enter the entry population. The ordinary pair exponent is 24 or 28. |
| Complete parent bands at the new widths | PROVED | Their normalized tests have large means, a relative second moment bounded by a constant, and a \(D^{-3A}\) tail. |
| Mass transfer on a common field | PROVED | A deterministic inverse mean permits reindexing. Truncating each band separately gives a linear bound against the actual child indicator. |
| Exponents through the base and entry | ROUTINE | The induction and its single final square root are written out below. |
| Box hypotheses on the fixed schedules | ROUTINE | Exact rational reconstruction of every auxiliary box and separate sandbox replays of all six frozen round functions. |
| Simultaneous old-field and bank supply | PROVED | Per-cell Markov on the old field, and a union over numerical requests after amplification in each bank. |

The scope is the dispute below 1.998. This uses RH, Dirichlet GRH, the corrected KeyBreak inputs and the inherited screening and short-probe premises of the frozen programs. The r19/r20 old-field guard (29) belongs to the prior r19 audit. The bad-mass argument uses the auxiliary bank's own full Gaussian padding. [r19 audit](../rb-pair-audit-r19/RESULT.md) · [Frozen r20](../../frozen/supplement-r20.tex)

## 1. Local inputs for one ideal step

Set \(n=\operatorname{bit}(N)\), \(D=\log N/\log\log N\), \(\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}\), and \(B(x)=2^{\lceil xe_B\rceil}\). Write \(B=B(1)\). Fix the whole schedule. In a deep bank use \(A=(j_{\rm old}+\nu+10)^3\), where \(j_{\rm old}=\Theta(\log D)\) is the maximum old path depth. Then \(A\log D=o(\log K)=o(\Lambda)\) for the rational mesh \(K\) in G.3. Each bank draws the rational environment \(g_0=(Q,r_0)\) and then a single polynomial \(F\) from its finite law. All expectations below precede conditioning on successful initialization.

For the ideal box with child exponent \(y=h_i\) and active parent ceiling \(h=h_{i+1}\), put \(Y=B(y),\,H=B(h),\,V=B(g)\). Write \(J=C-b-2\xi,\ k=4/(3bJ),\ R=J/4\). Then
\[
g=3((J-R)y-R)/k,\qquad a=(kg/3+R)/y=3J/4,\qquad a+R=J .
\]
Let \(T=V^2\rho/\log V\), with \(\rho\) the rational density in this box, and \(c(z)=\widehat\rho(2X/z,Y)\) at its G.25 algebraic reference. We use the following local estimates.

1. For an own query at \(\ell\le H\) or an incoming query at \(q\le Y\) let \(t\) be the single prescribed prime. The reference population is \(m(t)=T/t\). On rational success the population is comparable to \(m(t)\) and obeys the cell and strip bounds. Under the rational environment and a uniform slope, the admissible failure probability is bounded by
   \[
   \epsilon(t)\ll K^4\operatorname{poly}(n)\rho^{-1}(t/V^2+t/M_a).
   \]
   The second moment of the admissible count divided by \(m(t)\) is \(O(1+\epsilon(t))\). The same character variance gives both statements. The area inequality \((2g-h)b\ge J+3\xi\) pays the \(\rho^{-1}\) in the first term. Also \(\log t=O(e_B)=o(\log M_a)\). Hence \(\epsilon(t)\le e^{-c\Lambda}\) uniformly for some schedule-dependent \(c>0\). G.20 gives root mass at most \(C_0/t\) per admissible slope, and zero at the excluded slope.
2. At a rational-good parent, the actual conditional own mean \(\tau_{\ell,u}\asymp T c(\ell)/\ell=\bar\tau(\ell)\), uniformly in its root \(u\). At a child query on rational success, normalize the weights in a complete parent band \(I=(P_0,2P_0]\) by their maximum. Their minimum is bounded below by a positive constant (see §2). The band contains \(\gg P_0/\log P_0\) primes after removing divisors of \(N G(P)\) at any eligible point \(P\). Those divisors remove only \(O(n)\), while \(P_0\ge Y\). By G.28, summing \(c(q\ell)/\ell\) gives a point mean \(\gg c(q)/\log P_0\). The own mean and each normalized band mean therefore have log at least \(((2g-h)b-J-o(1))\Lambda\). For the band use \(T/q\) eligible points and \(q\le Y\le H\). All these means eventually exceed \(D^{6A}\).
3. For either normalized test write \(Z\) for its count, \(\mu\) for its actual conditional mean and \(\widetilde Z\) for the G.33 proxy. A point test \(f_P\) lies in \([0,1]\). In a band only one parent above \(Y\) can leave a \(Y\)-smooth quotient. For \(a_P=E f_P\), the proxy satisfies \(\|d_P\|_2\le2a_P\). The residual diagonal costs at most \(5/\mu\) after normalization. On distinct thin pairs the G.9 upper bound and the strip count give \(O(D^{C_1}/K)\) for a fixed \(C_1\). The nonthin G.37 calculation uses both residuals at their **shared gcd**, with the two separate-period errors paid by G.38. The full-gcd fourth-moment estimate includes exceptional band parents dividing the determinant quotient, with normalized fourth norm \(O(\log P_0\,\ell^{-1/4})\) per such divisor. Their sum is negligible. This yields
   \[
   E[(Z-\widetilde Z)^2]/\mu^2
     \ll D^{-4A+O(1)}+D^{C_1}/K+5/\mu,\qquad
   \|\widetilde Z-\mu\|_{1000A}\le D^{-1/4}\mu .
   \]
   Markov on the proxy and Chebyshev on the residual, each at \(\mu/4\), give \(\Pr(|Z-\mu|>\mu/2)\le D^{-3A}\) eventually. The \(L^2\) triangle inequality in the same display gives \(E[Z^2]\le 4\mu^2\) eventually. This last constant permits the explicit iteration below. It also explains why an absolute mean below the original G.10 floor \(e^{\Lambda_d/50}\) suffices here. [Quantified diagonal](../../frozen/supplement-r20.tex) · [Primary, pp. 114–117](https://crypto.sjtu.edu.cn/factoring.pdf#page=114)

**Uniformity of the pair bound.** Write \(s\) for a number with \(g<sy\). On radii \(Y^{-4}\le r\le n\), the phase content \(d_0\) divides \(|\det|/t\), so \(d_0\vartheta\le V^2\le Y^{2s}\) eventually. In G.35 the tile length is \(rT_P/(C_0\vartheta)\) and the endpoint is \(8n^{11}T_P\). The argument of the dilation factor is at most \(Y^{6+2s}\) eventually. At the trial saddle \(1-\log D/\log Y\), primes in \((Y/2,Y]\) contribute \(\gg D\) to the saddle equation, while \(\log(2X)=O(D^{2/3}\log\log N)=o(D)\) in each fixed box. Thus \(Y^{1-\beta}\le D\). The dilation costs \(D^{6+2s}\). The logarithm and the totient ratio cost at most \(D\) each. Multiplying the two coordinate bounds on a phase gives \(O(D^{16+4s})\) relative to the two ordinary densities. The phase multiplicity cancels. The omitted mass \(O(Y^{-8}+e^{-\Omega(n^2)})\) is negligible relative to the density product by \(8yb>2a\). This proves the asserted \(C'=16+4s\) in **(25)**. It is an exponent of \(D\).

For a semismooth band in an internal box, a smooth content introduces an extra \(\ell\le H\le Y^2\) in the dilation and retains the weight \(1/\ell\). A nonsmooth contributing content has exactly one parent to the first power. Its missing reciprocal costs \(O(\log P_0)\) against the summed band density. These are fixed powers of \(D\): allowing the extra \(D^2\) and \(\log P_0\le D\) per coordinate suffices for the thin-pair polynomial. The bound \(E[Z^2]\le4\mu^2\) above is for the **whole normalized count** on rational success. It avoids charging a thin-pair exponent each time a child is passed on. In G.32 and G.38 the positive leading surpluses in units \(d_a^2 m_b\) are \(gb/k\) and \([15(1+gbk^2)-33]/(32k^3)\), respectively. Prime divisions, the semismooth \(H^{15/32}\), and the fixed radius powers have log \(O(e_B+\log n)=o(\log M_a)\). The Gaussian log padding of order \(\sqrt{d_a}e_B\) dominates \(A^2d_a m_b+\log(B(v)^3V^2n^{O(1)})\) even at the largest fixed \(v\). These comparisons keep the point, proxy and relative progression estimates on the actual single-root law. [Fixed-parent proof](../rb-f4-moments/proof-ready.tex) · [Complete-band transfer](../rb-pair-audit-r18/RESULT.md)

## 2. Linear recurrence on the same field

Index stages from entry toward the base. At one stage let \(B_i(\ell)\) denote the deterministic profile on the current primes and \(W_i=\sum_\ell B_i(\ell)\), excluding divisors of \(N\). Start with \(B_{\rm in}(q)=q^{-\beta(2X_e,B(v))}\). For \(B<q\le Y\) set
\[
 L_I(q)=q^{-\beta(2X/P_0,Y)}\sum_{\ell\in I}B_i(\ell),\qquad
 B_{\rm next}(q)=B_i(q)+\sum_I L_I(q).
\]
The sum runs over complete active dyadic parent bands in \((Y,H]\). Powers of two for both endpoints ensure completeness. Each profile is a positive sum of powers with exponent in \([-1,0]\), so it varies by at most two on one band. The saddle bound and \(\sum_{m\le Y}1/m\le1+\log Y\le D\) give \(W_{\rm in}\le D^2\) and \(W_{\rm next}\le(1+D^2)W_i\). For each band this uses its own total parent weight. Summing charges each active parent once.

1. **Define bad mass before traversing any tree.** Let \(\mathcal R_{\ell,u}\) denote the polynomial root event. Define \(\delta_i=W_i^{-1}\sum_{\ell,u}B_i(\ell)E[1_{\mathcal R_{\ell,u}}1_{\rm bad_i}]\). A terminal state has bad indicator zero. A pass-through copies its child indicator. At an active state require rational success, at most \(2\tau\) total candidates and at least \(\tau/4\) surviving candidates. All indicators are functions of the same environment and polynomial. Use zero unnormalized mass on an empty domain.
2. **Charge a deleted point at its parent.** Outside own rational and concentration failure, the original count is at least \(\tau/2\). If fewer than \(\tau/4\) survive, the bad children account for at least \(\tau/4\) formal incidences. Count all distinct offending labels per point, allowing overcount. On rational success replace \(B_i(\ell)/\tau_{\ell,u}\) by at most \(C_0v_\ell\), where \(v_\ell=\ell B_i(\ell)/(T c(\ell))\). Now positivity permits summation over every parent. Own failures have normalized contribution \(O(e^{-c\Lambda}+D^{-3A})\) by §1 and the root-slope average. Within \(I\) the ratio of the largest and smallest \(v_\ell\) is bounded by the profile comparison and the fixed-cutoff saddle ratio.
3. **Reindex at one child root \((q,s_q)\).** For \(\ell\in I\), \(\ell>Y\ge q\). Each rationally eligible point at the child slope with \(\ell\nmid b_P\) determines the unique parent slope \(a_P/b_P\bmod\ell\). Divisibility of \(F(P)\) supplies its root. On the child root the resulting sum for band \(I\) is bounded by
   \[
   S_I=\sum_{P\in\mathcal R_i(g_0,q,s_q)}
             \sum_{\ell\in I}v_\ell\,1_{\{0<|F(P)|/(q\ell)\in S_Y\}} .
   \]
   Here \(S_Y\) denotes the positive \(Y\)-smooth integers, so the quotient must be integral. The inequality drops the parent denominator mask. The conditional mean on incoming rational success is comparable to
   \[
   \frac{T}{q}\sum_{\ell\in I}\frac{v_\ell}{\ell}c(q\ell)
   =\frac1q\sum_{\ell\in I}B_i(\ell)\frac{c(q\ell)}{c(\ell)}
   \asymp L_I(q).
   \]
   Both densities are from this parent box. G.49 follows by the saddle comparison B.27–B.28; the change of saddle times \(\log q\) is \(O((\log q)^2/(\log X\log Y))=o(1)\). This summation over a complete parent band explains the single prime debit inside the bank. [G.39–G.49](https://crypto.sjtu.edu.cn/factoring.pdf#page=118)
4. **Treat incoming rational failure.** Even there, the pointwise conditional mean is at most \(C_0 L_I(q)R_i/m(q)\), with \(R_i\) the actual incoming count in the parent box. Drop any child indicator for this upper bound. Use the root mass \(O(1/q)\) for each slope, then Cauchy–Schwarz over \(g_0\) and a uniform slope. The matching population second moment gives \(O(\sqrt{\epsilon(1+\epsilon)})\). Summing \(L_I(q)\) over bands and primes costs at most \(W_{\rm next}\). After decreasing \(c>0\), the total is \(O(W_{\rm next}e^{-c\Lambda})\).
5. **Truncate each band on incoming rational success.** Fix \(g_0,\mathcal R_{q,s_q}\) and put \(U=1_{\rm bad_{next}(q,s_q)}\). Let \(\mu_I=E[S_I\mid g_0,\mathcal R_{q,s_q}]\). Scaling the normalized complete-band test back to \(v_\ell\) preserves its relative tail and square bound. Split at \(3\mu_I/2\). Conditional Cauchy–Schwarz gives
   \[
   E[S_I U]\ \le\ \tfrac32\mu_I E[U]
       +(E S_I^2)^{1/2}\Pr(S_I>3\mu_I/2)^{1/2}
    \ \le\ C_0 L_I(q)\big(E[U]+D^{-3A/2}\big).
   \]
   The incoming-good event depends only on the rational environment and the specified slope. After root integration and positive summation, the bounded term is at most \(C_0W_{\rm next}\delta_{\rm next}\); the tail is \(O(W_{\rm next}D^{-3A/2})\) by G.20. Truncation **before** adding the bands avoids any exponent for their number. Pass-through contributes at most \(W_{\rm next}\delta_{\rm next}\) because the next profile contains the copied weight. This proof works for an arbitrarily correlated \(U\). [G.50–G.52](https://crypto.sjtu.edu.cn/factoring.pdf#page=120)

All constants in these inequalities are uniform over the numerical primes, admissible slopes and rational-good environments where the inequalities are used. There are finitely many schedule geometries. Take the maximum of their multiplicative constants and thresholds, and the minimum of their positive rational-error exponents. The root integration and the sum over bands introduced no factor for the number of field proposals.

## 3. Explicit loss through 119 levels and at entry

Let \(e=D^{-3A/2}+e^{-c\Lambda}\). Dividing §2 by \(W_i\) and using the weight ratio gives, eventually,
\[
 \delta_i\le C_2(1+D^2)(\delta_{\rm next}+e)
           \le D^3(\delta_{\rm next}+e).
\]
The bottom has only own errors and obeys the same inequality with zero terminal mass. Starting there and keeping the inhomogeneous term at every step gives
\[
 \delta_{\rm in}\le e\sum_{r=1}^{\nu}D^{3r}
 \le \nu D^{3\nu}e\le D^{3\nu+1}e
 \quad(D\ge\nu).
\]
At \(\nu=119\) the amplification power is 358. The net polynomial exponent is \(358-3A/2\le-A\), since \(A\ge129^3=2{,}146{,}689\). The same comparison \(3\nu+1\le(\nu+10)^3/2\) covers every listed depth. Also \((3\nu+1)\log D=o(\Lambda)\), hence \(\delta_{\rm in}\le D^{-A}+e^{-c'\Lambda}\) for some \(c'>0\). The comparison is on the **product** of the amplification and the local error.

At entry fix the numerical rational prime \(p\) before the draw. For \(q\ne p\), the slope map \((r_0-Qs_q)p^{-1}\bmod Qq\) retains the two congruence restrictions. Only \(q\) conditions the polynomial. The population is \(m=V_e^2\rho/(pq\log V_e)\); the variance bound uses \(pq/V_e^2+q/M_a\). The normalized square in (25) is
\[
 O\!\left(D^{16+4s}(R'/m)^2+
                \frac{R'/m}{m c_e(q)}\right).
\]
On rational success \(R'/m=O(1)\). The entry margin \((2g(v)-2v)b-J\ge3\xi\) pays the diagonal. At \(q=p\), homogeneity gives \(F(P)\equiv(b_P/Q)^{d_a}N\bmod p\), a unit on a continuing rough input. At the other roots Cauchy–Schwarz in the measure \(B_{\rm in}(q)1_{\mathcal R_{q,s_q}}\,d\Pr\), summed over \(q,s_q\), costs \(O(W_{\rm in}D^{(16+4s)/2}\sqrt{\delta_{\rm in}})\) on incoming success. For deep entry \(s=2\), giving \(O(D^{14}\sqrt{\delta_{\rm in}})\). Incoming failure adds \(O(D^2e^{-\Omega(\Lambda)})\). Both tend to zero. This is the one final square root. Markov, own concentration, and the H.1 factor/initialization alternatives give a usable entry or a factor with probability at least \(1/2\) per full proposal for every fixed \(p\), with a common threshold in the schedule. [F4](../rb-f4-moments/RESULT.md) · [Frozen entry argument](../../frozen/supplement-r18.tex)

## 4. Exact schedule checks

The table gives extrema across both entry and cleanup boxes. Width slack is \(s-g/y\); radius slack is \(8by-2a\). Net area subtracts the joint price **and both** raw allowances. Its prime debit is \(h\) for an internal ideal, \(u_i+h_i\) for a bridge entry, and \(2v\) for a deep entry. The inequalities in the table are conservative rational lower bounds. The checker uses fractions for every comparison; decimal output is for reading. [Independent check](check.py) · [Computed extrema](checks.out)

| Schedule | Ordinary tiers | Bridge or deep boxes, including entry | \(s\) | Width slack \(>\) | Radius slack \(>\) | Net area \(>\) | G.38 surplus \(>\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| r15 | 147 | 2 | 2 | .0666 | 4.20 | .00695 | .0433 |
| r16 | 30 | 10 | 3 | .323 | 4.50 | .00675 | .0149 |
| r17 first | 100 | 22 | 3 | .119 | 4.49 | \(8.64\,10^{-7}\) | \(1.57\,10^{-6}\) |
| r17 final | 215 | 74 | 3 | .119 | 4.49 | .00475 | \(2.02\,10^{-22}\) |
| r18 first | 0 | 23 | 2 | .267 | 5.08 | \(1.012\,10^{-8}\) | .127 |
| r18 final | 0 | 41 | 2 | .267 | 5.08 | \(1.011\,10^{-11}\) | .127 |
| r19 original | 0 | 60 | 2 | .267 | 5.08 | \(1.000003\,10^{-12}\) | .127 |
| r19 local | 0 | 113 | 2 | .267 | 5.08 | \(1.000040\,10^{-22}\) | .127 |
| r20 | 0 | 120 | 2 | .267 | 5.08 | \(1.000076\,10^{-22}\) | .127 |

For the last five schedules the checker starts at one, applies (28) with the printed mesh floor and final clip, and tests every generated box. The first hits of \(v\) are 22, 40, 59, 112 and 119. At r20 the minimum net area occurs at cleanup 20. With \(\xi=10^{-22}\), its value is \(1.0000766095\ldots\,\xi\). Thus the local mean grows exponentially in \(\Lambda\) even at this box. The input threshold may be extremely large. For each of the four stacked schedules we also generated every ordinary tier by (14), including its floor. All 492 ordinary tiers satisfy \(g<2y,\ 8by>2a\), the positive area and period margins, and the point and joint floors. Their algebraic tests are ordinary with output \(y=1\).

## 5. Stacked banks and the old draw

For an ordinary tier, fix a requested \(p\) and use (15) on its own field. Its population variance pays \(p/V^2+1/M_a\), and its algebraic test has no coefficient-root condition at \(p\). The own mean exceeds \(D^{6A}\) by the single-debit area. At a bridge, entry and cleanup share a field. Its rational output exponent is the previous bank ceiling \(u\); the rational cost is \(1/(3kbu)\). The cleanup has no nonterminal ideal child. Its normalized bad mass is \(O(D^{-3A}+e^{-c\Lambda})\) by the root sum and its own concentration. At a fixed rational entry retain both \(p,q\) in the population as in §3. The masking inequality \(b>1/(3kbu)\) absorbs the omitted multiples of \(q\) even when the rational smoothness cutoff exceeds \(q\). The worst ordinary-pair exponent across these banks is 28. The entry loss on incoming success is therefore \(O(D^{16}\sqrt{D^{-3A}+e^{-c\Lambda}})\) using \(W\le D^2\). Each tier's usable-proposal probability eventually exceeds or equals \(1/2\). For r15–r17 take \(A=(j_{\rm old}+10)^3\) as stipulated. [r15](../rb-pair-audit-r15/RESULT.md) · [r16](../rb-pair-audit-r16/RESULT.md) · [r17](../rb-pair-audit-r17/RESULT.md)

Let \(t\) be the number of ordinary tiers and \(d'\) the number of bridges. A fixed numerical prime misses all \(n\) independent full proposal tapes in its bank, on a continuing epoch, with probability at most \(2^{-n}\). The union over bank and prime has upper bound
\[
 \left(tB(u_0)+\sum_{i=1}^{d'} B(u_i)\right)2^{-n}
 \le(t+d')B(v)2^{-n}=o(1).
\]
Here \(u_0\) is the last ordinary ceiling, \(v\) the largest ceiling, and \(\log B(v)=O(v\Lambda)=o(n)\) for the fixed program. Deep entry has the single-bank bound \(B(v)2^{-n}\). The union covers the whole menu before the old field or a higher bank selects a prime. Correlations between requests or different prime-coverage events are allowed. The good proposal index may depend on the prime. Independence is used in the \(n\)-tape amplification.

On the original field, each prescribed private cell has expected bad fraction \(D^{-\Omega(A)}+e^{-\Omega(\Lambda)}\) from its own path's internal induction and top estimate. Markov at \(1/4\), then the union over \(D^{O(1)}\) cells on the **same draw**, give simultaneous three-quarter supply with probability \(1-o(1)\). Intersect this event and the old favorable events with auxiliary coverage by subtracting the uncovered probability. Lower-bank coverage applies even to the rational demands produced by whichever good higher proposal was selected. Signed ideal obligations are cleared in their own field. Only rational demands go to a lower bank. Induction on the bank index completes each covered demand, with the stated fresh search tries and epoch-abort caps. [Old path argument and bridge construction](../../frozen/supplement-r20.tex)

As a count check, \(1+(t+d')n\) gives \(1+148n,1+35n,1+111n,1+252n\) for the four stacks. A path introduces at most \(t+2d'\) powers of \(n+1\). Prefixes cost at most \((1+t+d')U_{\rm old}(n+1)^{t+2d'}\), including the final stack's \(253U_{\rm old}(n+1)^{289}\). The deep schedule uses \(1+n\) fields and at most \((\nu+1)(1+q_s M_c)^\nu\) nodes per full try. Each fixed description thus charges failed prefixes by a polynomial times its largest raw quota. For timed restarts the upper coefficient is bounded by that of each fixed slot, before taking the infimum over slots. A schedule whose depth grows with the input would require separate bounds. [Stack counts](../../frozen/supplement-r17.tex) · [Deep counts](../../frozen/supplement-r18.tex)

## Prior work, limits and reproduction

KeyBreak G.11 already proves the linear recurrence for its own geometry, including pass-through and arbitrarily correlated bad children. Its G.12 treats a top parent band. The F4 audit supplies the fixed numerical parent version and its explicit pair powers. The r18 pair audit explicitly proves the single-root reindexing and pass-through at the new widths, the r19 audit carries it to its two schedules, and the r20 audit recomputes the 119-step geometry. Fable correctly identified the scope of F4. The assertion that no other audit covered the extension is contradicted by the r18 report, especially its ruling on p. 63. Astra and Carbon's conclusion on the stated dispute agrees with the bandwise proof here. [Primary](https://crypto.sjtu.edu.cn/factoring.pdf#page=119) · [r18](../rb-pair-audit-r18/RESULT.md) · [r19](../rb-pair-audit-r19/RESULT.md) · [r20](../rb-pair-audit-r20/RESULT.md) · [Fable](../committee-r20/r1/fable.md) · [Astra](../committee-r20/r1/astra.md) · [Carbon §(c).3](../committee-paper-2.0/carbon-review.md)

The source search also located Brox's U40 argument, which credits KeyBreak G.6 for deterministic-profile truncation in a different construction. Other hits were copies, research-status summaries, an arXiv listing and an unrelated discrete-logarithm paper. The proof above uses the primary PDF, the corrected local estimates and the frozen schedules. The probability bounds are analytic deductions. We computed the schedule inequalities exactly. A numerical first valid \(N\) and independent proofs of the external analytic premises remain outside this finding. [Search log](unpublished:SEARCH.md) · [U40 source](https://raw.githubusercontent.com/JoseBrox/Factoring_after_Google/c474b1f517fb27b55313952d2c9ea1d7e5e123ae/docs/keybreak_u40_proof.md)

From this folder the following commands reproduce the checks. The second command runs the corresponding round function in **each** frozen ledger inside a fresh read-only, no-network sandbox. All six passed. I also compared each round's disputed section with its cumulative r20 version. The r18 differences concern the ordering of old cost rows. The other five compared sections match. The 12 frozen TeX and ledger digests matched the frozen manifest. The primary PDF SHA-256 was `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`.

~~~sh
OMP_NUM_THREADS=1 taskset -c 74-75 python3 -IB check.py
OMP_NUM_THREADS=1 taskset -c 74-75 ../../swarm/capped.sh 6G dispute-replay bash replay-ledgers.sh
taskset -c 74-75 sha256sum ../../factoring/F3/src-manuscript/sjtu.pdf
(
  cd ../../../publish/release-1.1/frozen
  taskset -c 74-75 rg '(supplement|ledger)-r(1[5-9]|20)\.' SHA256SUMS | taskset -c 74-75 sha256sum -c -
)
~~~

## Library notes

Local records only, under the job's folder-only write instruction. Shared note IDs created: none. Both primary anchors passed exact quote checking on page ID `eb0cfba39f09d5218bbdaa59c0b114cd27d39cb59cad6d053be7ee00e41f91db`.

| Kind | Primary anchor | Record |
|---|---|---|
| Prior-work finding | “The first term is pass-through.” | KeyBreak (G.40) copies the inactive profile. Its root-weighted recurrence already handles a single field at multiple levels. |
| Verdict on transfer | “An arbitrarily correlated child-bad indicator can be inserted” | rb-recurrence-dispute establishes the transfer to the frozen auxiliary boxes under the stated inputs. Bandwise truncation gives eventual amplification at most \(D^3\) per ideal level and at most \(D^{358}\) overall at r20. |
