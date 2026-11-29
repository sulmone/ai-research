# Independent audit of the T2 factoring supplement

**ESTABLISHED, conditional on Dirichlet GRH (including RH) and corrected KeyBreak.** The fixed-slack coefficient is **276637657422611/111574509075000**, or **2.479398383341** rounded. Raw draws at internal level two set the largest budget. The improvement over audited T1 is **0.003520132322** rounded. I recomputed all 512 private stages, all four public request types, and the setup and backend costs. The supplement builds to **10 pages**. [Independent ledger](audit.py) · [Exact results](audit.out) · [Compiled supplement](unpublished:supplement.pdf)

The new field requires a weaker joint-density floor. Two separate checks make that change work. First, even at the last active level, the expected count clears the threshold for concentration. The surplus after the full quota slack is about **0.00003895** in units of \(\Lambda\). Second, the error from each progression period still decays exponentially there. I give both bounds below for levels that move with the input. A fixed-level limit alone would miss this part of the proof.

For each fixed integer \(N\ge2\), the program returns its verified prime factorization with multiplicities and terminates on every tape. Under the stated premises its expected bit cost over its own random tape is at most
\[
 \exp((c+o(1))\Lambda),\qquad
 \Lambda=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
 2.480-c=\frac{67125083389}{111574509075000}>0 .
\]
This is an asymptotic, paper-level upper bound. The first input size for the fast-epoch guarantee and the practical running time remain undetermined.

## Rulings by printed page

PROVED marks a deduction under the stated premises. ROUTINE marks a transferred step whose argument is supplied below. Page references in the last column are to the primary PDF read in place. [T2 source](../../frozen/supplement-c2.4794.tex) · [KeyBreak primary](https://crypto.sjtu.edu.cn/factoring.pdf)

| T2 | Ruling and step | KeyBreak pages |
|---|---|---|
| 1 | ROUTINE for the parameterized finite schedule. The theorem stated on this page follows from the subsequent steps. | 104–106, 122, 126 |
| 2 | PROVED for the clamp, band ordering, height, single Gaussian law and root conditioning. | 104–105, 109–110, 122–128 |
| 3 | PROVED for the actual reference, the rational counts and second moment, and the thin strip at both top widths and all internal levels. | 38–39, 45–48, 106–108, 111, 123–124 |
| 4 | PROVED for the separate periods, rare-class endpoints, ellipse counts and progression spacing. Use a strictly smaller decay coefficient after absorbing remainders. | 109–117, 125 |
| 5 | PROVED for the point means, four local floors and the replacement for the printed joint floor. | 45–46, 104–105, 111–113, 123–124, 127–128 |
| 6 | PROVED for the absolute mean in the moving suffix, finite pattern estimates and signed second moment. | 63–69, 112–117, 119–120, 124–125 |
| 7 | PROVED for concentration, propagation and simultaneous supply in one field. | 116–122 |
| 8 | ROUTINE for the local caps, central prime products, partial harvest and first-band class balance. | 127–136, with the published staged proof §§2–6 and Appendix A |
| 9 | ROUTINE for the stopped process and private extraction. PROVED for the bit ledger and resulting expectation. | 90–93, 98, 132–143, with the staged proof §9 |
| 10 | ROUTINE for attribution. The design, base proof and prior T1 result are identified below. | Bibliography |

## 1. Field, boxes and finite guards

Write \(n=\operatorname{bit}(N),\ m_b=\operatorname{bit}(n),\ D=\log N/\log\log N,\ t=dm_b,\ L=dt,\ \Lambda_d=t\log2\). The least admissible odd degree differs from \((\kappa^3 n/m_b)^{1/3}\) by at most two eventually. Thus \(d\sim\kappa D^{1/3},\ \Lambda_d\sim\kappa\Lambda,\ \log_2 M=(\kappa^{-3}+o(1))L\). Here \(\kappa=.7398,\ b=.9353,\ r=51/430,\ s=.51,\ h=247/300\). The width parameter \(h\) in this report differs from KeyBreak's symbol for \(2H+1\).

For the unclamped recurrence the fixed point is \(e_*=(247e_B+1125t)/1137\). The gap \(e_B-e_*=(710/4205763+o(1))t\) tends to infinity. After \(u\) steps the rounding correction to \(e_*+r^u(e_1-e_*)\) lies between zero and \(1/(1-r)\). Before clamping the one-step decrease is at least \((1-r)(e_B-e_*)-1\). The time to bring an excess of order \(dt\) down to order \(t\) is \(\Theta(\log D)\). At fixed \(i\), \(e_i/\log_2 M\to x_i=.061r^{i-1}\). Uniformly while active, \(r e_i\le e_{i+1}\le e_i\). The finite program computes the integer bounds before sampling and rejects a failed guard.

At level one let \(v_1=.501x_1\). Then \(2v_1-x_1=61/500000\) and \(v_1>x_2\). At level two the width exponent tends to \(v_2=sx_2\). Both widths lie below \(V_*\) eventually, and the remaining affine widths decrease. For \(i\ge2\) put \(E=e_i-e_B\). Direct substitution gives
\[
 2\log_2 V_i-e_i\ge 5e_B/3+(2s-1)E .
\]
The width exceeds the clamped child by at least \(e_B/3\) bits. Against the affine child its least surplus is at \(E=0\), at least \((134107/318114)t-O(1)\). These imply \(V_i>2B,\ V_i\ge33y_i,\ V_i^2\ge Y_i\). The ledger tests \(\max(z_{a-1},v,x_1)<fz_a<z_a<\min(.516,2v)\) at every stage. It finds **273 low** and **239 high** bands. The minimum gap including band thickness is \(3207033/1048576000000>0\). This provides room for integer rounding. With the appropriate private ceiling, the two top own-area powers are at least .010 and .002. The two incoming powers are .299 and .457. Only the assigned top width enters a cell's denominator range. [Private bands](private.tsv) · [KeyBreak pp. 104–105, 123, 126–128](https://crypto.sjtu.edu.cn/factoring.pdf#page=126)

G.57 has leading bit coefficient \((1+2v_H)/\kappa^3\) on scale \(L\), with \(v_H=.259\). The gap to \(15/4\) is \(59705495/67482588132\). Factors polynomial in \(n\), the \(2^d\) factor and rounding the width inside \(V_i^d\) cost \(o(L)\) bits. The upper bound \(T_H+d\log_2 V_*\) clears \((n-1)/2\) by \((.241+o(1))n\) bits in the required direction. Hence \(|F(P)|\le\sqrt N\), rational values are below \(N\), and \(n+1\) bounds all child incidences including an identity edge. Also \(4V_*<M,\ 2H+1,C_F<N\) eventually. The positive power \(2v_H-3x_1=.335\) absorbs \(20A^2t=o(\log M)\), with \(A=(j+10)^3\). Together with \(\log\sigma\gg d+\log n\) these give the remaining H.1 tests.

The one- and two-point kernel bases on p. 109 have norms \(O(V^2)\), and \(\sigma/V^2\ge n^{10}\). The product of at most three prime moduli for coefficient congruences is at most \(Y_1^3\). A private prime imposes its condition on \(G(P)\). G.19–G.20 therefore give probability comparable to \(1/q\) for an admissible root and conditioned finite-law error \(O(Y_1^3 e^{-n^{10}})\). The affine center stays at \(F_0(P)/q\). All these estimates use the original draw. On a continuing rough input the derivative unit test excludes at most one supported value of one coefficient as \(2H+1<N\). Its probability is \(O(1/\sigma)\) plus sampler error. Together with the prime search timeout this gives setup rejection without a factor of probability \(o(1)\). [KeyBreak pp. 109–110, 122–127](https://crypto.sjtu.edu.cn/factoring.pdf#page=109)

## 2. Reference densities and rational counts

For each actual parent box use \(X=16(n+2)^{12}\sigma MV^d\) and \(c(u)=\Psi(2X/u,y)/(2X/u)\), including the last transition. At the low top, high top and first internal box, \(\log_y(2X)/d\) tends to \(v_L/x_1,v_H/x_1,v_1/x_2\), respectively. Each is strictly below \(4.3\). In the affine suffix the height slack and recurrence give
\[
 \log_2(2X)\le d(se_i+he_B+15t/4)\le 4.3d e_{i+1}.
\]
The second bound survives the maximum with \(e_B\). Conversely \(\log V\gg\log y\), \(\log Y+\log V=O(\log y)\), and \(\log y\ge c_0 d\log D\). Thus after root and parent divisions and any fixed-power geometric padding the smoothness parameter lies in \([c_1d,c_2d]\) with fixed positive endpoints. B.26–B.28 imply \(\gamma=1-\beta=O(\log D/\log y)=O(1/d)\). The \(O(d+\log n)\) shift between the point and reference log scales costs a bounded density factor. For \(2^e<\ell\le2^{e+1}\), applying B.27 at the smaller endpoint then moving its saddle by B.28 gives
\[
 c(q\ell)/c(\ell)\asymp q^{1-\beta(2X/2^e,y)},\qquad q\le y.
\]
The log error from moving the saddle is \(O((1+\log q)^2/(\log X\log y))=O(1/d)\). This also gives the ratio \(c(q)/c(1)\) at a top width. The height cap above serves only to bound the loss exponent.

Let \(X_R=MV/8,\ T=V^2/\log V\). Normalize the whole rational interval count by \(X_R\) internally, giving \(\rho\). At an individual top prime divide interval and normalizer by \(p\), giving \(\rho_p\). In a complete unit prime cell \(J=(P,2P]\), B.26–B.27 and prime counting give \(\rho_p\asymp\rho_P,\ \rho_J=\sum_{p\in J}\rho_p/p\asymp\rho_P/\log P\). There are at most \(O(n)\) deleted primes dividing \(N\), negligible for \(P\ge B\). Each rational mesh interval meets B.26 since \(K^{-1}\gg B^{-5/12}\) for \(K=\lceil\exp(D^{1/6}(\log\log N)^2)\rceil\). RH gives enough denominator primes per cell since \(K\log^2 V=o(\sqrt V)\).

For modulus \(q\), set \(m=T\rho/q\), using \(\rho_J\) in a top aggregate. At the excluded slope set both the population and its bad-event indicator to zero. G.11–G.12 and G.17 estimate the principal \(Q\)-component on the other slopes. The main-term relative error uses \(K\rho^{-1}q^{33/32}/X_R^{15/32}\), with \(\rho_P,X_R/P\) at the top. Conservative decay exponents in \(M\) are \(12987/32000,10437/32000,2283/8000\), respectively internal, low and high. Each exceeds \(1/4\). Both inverse density and mesh have logarithm \(o(\log M)\).

For the nonprincipal component, the product convolution has energy equal to the pair count. The primes above \(B\) identify the denominator and, in a top cell, the private parent uniquely by their disjoint ranges. The length is \(O(MV^2)\) and the energy \(O(Mq m)\). The primitive-\(Q\) large sieve B.19 and Parseval pay for the \(q-1\) twists with the orthogonality denominator. For fixed \(Q\), reducing \(r_0-Qs'\) first modulo \(Q\) and then modulo \(q\) recovers \((r_0,s')\). Divide the resulting root sum by \(q\). A mesh pair gains \(K^{-2}\) in energy and costs \(K^4\) in squared threshold. Union over \(K^2\) cells leaves
\[
 \bar e\ll K^4\operatorname{polylog}(N)\rho^{-1}(q/V^2+q/M),\qquad
 \mathbb E_{g,s'}[(R/m)^2\mathbf1_{\rm adm}]\ll 1+\bar e.
\]
The second inequality adds the square of the principal term. A single private prime uses only the \(Q\)-sieve with divided length \(O(MV^2/p)\), giving the same error prefactor with \(\rho_p\) and \(p/V^2+1/M\). In the suffix \(q/M\le M^{x_1-1+o(1)}\) and \(q/V^2\le B^{-5/3}\). The inverse rational density there costs at most \(((1+v_2)/(3\kappa b)+o(1))\Lambda\). It leaves \(9598219011713/8925960726000\) in \(\Lambda\) units before the \(o(\Lambda)\) mesh and logarithmic losses. Thus every bad-count estimate is \(e^{-\Omega(\Lambda_d)}\) on its stated average. On success the determinant strip about an eligible point meets \(O(K)\) cells in the numerator/denominator coordinates. The count above gives \(O(R^2/K)\) ordered thin pairs. [KeyBreak pp. 38–39, 45–46, 106–108, 123–124](https://crypto.sjtu.edu.cn/factoring.pdf#page=107)

## 3. Both progression estimates on the moving suffix

For distinct primitive points let \(k'=|\det(P_1,P_2)|/q\), \(m_r=2|G_r|k'\), \(\vartheta=b_1b_2/|\det|\), with \(q=1\) for an individual top parent. G.21–G.22 give \(k'\) supported phase pairs and their common content. Both \(m_r\) and \(m_r\vartheta=2|G_r|b_1b_2/q\) are \(O(MV^3)\). The rare-class endpoint factor in G.32 is \(4k'm_r\), with \(4k'=O(V^2)\).

The Gaussian value scale is \(T_r=2\sigma|G_r|\|v(P_r)\|/q\). The slopes stay in \([1/6,11/12]\), so \((V/2)^{d-1}\le\|v(P_r)\|\ll V^{d-1}\). Start at \(\sigma M V^d\). To obtain a lower endpoint or retained length \(X_*\), allow \(O(d+\log n+\log Y+\log y+\log V)\) bits for root division, parent division, angular loss, radius cutoffs and near-zero deletion. The mesh loses a further \(o(\log y)\) bits. At the three fixed changes the GRH term has log at most \(-(15/32)d\log V+O(\log M+d+\log n)\) before the pattern losses.

At any affine level put \(a_0=\kappa^{-3}\), \(a_1=(1+2v_H)a_0\). Direct bounds in bits are
\[
 \log_2\max(m_r,m_r\vartheta)\le(a_0+o(1))L+O(t+E),\qquad
 \log_2 X_*\ge(a_1+o(1))L+d[(4/3)e_B+sE]-O(t+E+d+\log n).
\]
Since \(t+E=(L+dE)/d\), the remainders are uniform, including along sequences with \(E/t\to\infty\). Subtracting the endpoint and period exponents yields the following upper bounds.

| Error factor | Logarithmic bound in bits, up to \(o(L+dE)\) |
|---|---|
| \(\max(m_r,m_r\vartheta)^{33/32}/X_*^{15/32}\), G.38 and the angle factor in G.9 | \(-[163945255/269930352528]L-(153/640)dE\) |
| \(4k'm_r/X_*\), G.32 | \(-[150065578102/50611941099]L-(51/100)dE\) |

For example, the first intercept equals \([15(a_1+(4/3)b/\kappa)-33a_0]/32\). Each bound is at most \(-c_0(L+dE)\) eventually, taking **half** the smaller of its two positive coefficients. This is the precise reading of the leading decay quoted on T2 p. 4. Any remaining fixed power of \(Y,y,V,n\), including the additional \(Y^{15/32}\) for a semismooth test and the inverse mesh in G.38, fits these margins. KeyBreak p. 125 used \(1/25\) at its original parameters. The argument uses strict decay and supplies no need for that particular constant.

For G.9 the sine of the angle of the scaled evaluation rows is comparable to \(1/\vartheta\) by their last two coordinates and bounded slope derivative. At radius \(R_0\) the scaled minor axis has order \(R_0/\vartheta\). Use full square tiles of side \(R_0/(C_0\vartheta)\) with large fixed \(C_0\). Tiles meeting the half-sized ellipse lie inside the full ellipse. Outer covering tiles have total area comparable to the full ellipse. In the original coordinates their side lengths satisfy, uniformly for \(y^{-C_R}\le R_0\le n\),
\[
 \frac{L_r}{2ym_rY}\gg\frac{\sigma(V/2)^{d-1}}{V^2Y y^{C_R+1}}\longrightarrow\infty .
\]
The \(k'\) Cartesian phase pairs give \((1+o(1))k'L_1L_2/(m_1m_2)\) sites per tile. This same multiplier cancels on dividing the outer total by the inner count. A divided full interval still has length above \(2y\). For smooth content use the extra parent division when required. Nonsmooth contributing content specifies one exceptional parent. Use B.37 off zero and B.29 near zero. The G.35 dilation has log \(O(\log y)\), hence its power \(1-\beta\) costs only \(D^{O(1)}\). The progression error contains \(m_r^{33/32}\vartheta\), bounded by \(\max(m_r,m_r\vartheta)^{33/32}\). The ellipse integration weights its site count. The small- and large-radius tails cost \(O(y^{-2C_R})+e^{-\Omega(n^2)}\). Fix \(C_R\) after the density lower bound so their cost is negligible relative to the product of the point densities. [KeyBreak pp. 48, 109–117, 125](https://crypto.sjtu.edu.cn/factoring.pdf#page=115)

## 4. Density floors and the absolute mean

For a point on a coefficient root, the divided progression has spacing \(2|G(P)|\). Its central Gaussian mass per site is comparable to that spacing divided by \(T_P\), and the progression count cancels the spacing. The center displacement relative to \(T_P\) is \(O(2^d\operatorname{poly}(d)/\sigma)=o(1)\). On eligible points, roughness of \(N\) and unit private parents give \((G(P),N)=1\). The odd-unit correction in G.27 has bounded log deviation tending to zero. Here the primes of \(G(P)\) enter as avoidances. B.26 on a central interval gives the lower bound. B.29 on shrinking intervals and Gaussian decay on growing annuli give the matching upper bound. Thus the point mean is comparable to \(c(q)\), or to \(c(q\ell)/\ell\) for a further parent \(\ell\nmid 2G(P)\). A parent dividing \(G(P)\) contributes zero.

Write \(R_b=1/(3\kappa b)\). The algebraic loss in units of \(\Lambda\) is bounded by \(a+o(1)\) and the rational loss by \(R_b s_R+o(1)\). These follow uniformly from \(-\log\rho_D(u)=(1+o(1))u\log u\) and \(d\log d\sim\kappa\Lambda/3\). For \(u/d\) in a fixed compact positive interval, replacing \(u\log u\) by \((u/d)d\log d\) costs \(O(d)\). At the top \(X_R/p<M\). In the suffix monotonicity gives \(V_i\le V_2,\ y_i\le Y_3\).

| Request | \(a\) | \(s_R\) | Upper leading \(\log_M y\) |
|---|---|---|---|
| Low top | \(\kappa v_L/(3x_1)\) | 1 | \(x_1\) |
| High top | \(\kappa v_H/(3x_1)\) | 1 | \(x_1\) |
| Internal one | \(\kappa v_1/(3x_2)\) | \(1+v_1\) | \(x_2\) |
| Internal two onward | \(43\kappa/30\) | \(1+v_2\) | \(x_3\) |

Let \(\mathcal L_i=a+R_bs_R\). Its maximum is the suffix value \(\mathcal L_*=344519408365897/223149018150000\). It exceeds \(25\kappa/12\) by \(1181968284419/446298036300000\). With \(\delta=.0001\), the replacement uniform exponent per \(t\) is \(U_D=(\mathcal L_*+\delta)/\kappa=172270861633856/82542821813685\). Every row still satisfies \(a+\delta<36\kappa/25\), with minimum margin \(151/31250\) in \(\Lambda\) units. [All four exact floors](quotas.tsv)

Here is where the lower bounds enter. On rational success there is a primitive eligible point. H.2 gives \(|\Omega|\le32V^2/p'\) for that request modulus \(p'\). Summing the point means over its actual population gives \(\tau/|\Omega|\gg\rho c(p')/\log V\) internally and \(\gg\rho_p c(1)/\log V\) at a private parent. The \(p'\) cancels on division. Uniform density estimates and \(\log\log V=O(\log n)=o(\Lambda)\) prove the G.6 joint lower bound with local exponent \(u_D=\lceil(\mathcal L_i+\delta)t/\kappa\rceil\). They give the point bound with \(u_A=\lceil(a+\delta)t/\kappa\rceil\). The weakest joint guarantee is \(2^{-\lceil U_Dt\rceil}\). H.15–H.17 can therefore use the local floors. G.39–G.55 use the actual means, a fact used below.

**Absolute count.** For an incoming internal query retain its parent's \(X,y=Y_{i+1}\), also at low depth. Use G.48's full positive sum before the denominator mask. In a complete parent cell the normalized weights have a constant positive lower bound. Since \(\log\ell/\log y=O(1)\), split \(\ell\) into a bounded number of factors at most \(y\). B.27 on the successive endpoints and B.28 give \(c(q\ell)/c(q)\asymp\ell^{1-\beta(2X/q,y)}\gg1\). The saddle-displacement log cost is \(O((1+\log\ell)^2/(\log X\log y))=O(1/d)\). Deleting the \(O(n)\) primes dividing \(NG(P)\) still leaves \(\gg P/\log P\) primes in \((P,2P]\). Their tests are disjoint. Summing \(c(q\ell)/\ell\) therefore costs at worst one factor \(\log P\) in the point mean. This also supplies the complete-band point-density floor \(e^{-C\Lambda_d}\) for some fixed \(C\).

The population contributes \(\gg V_i^2\rho/(q\log V_i)\). For either an ordinary request or a required normalized incoming count, \(q\le Y_i\). Thus
\[
 \log\mu\ge \log(V_i^2/Y_i)-(\mathcal L_*+o(1))\Lambda .
\]
Both logarithmic factors, \(\log P\) and \(\log V_i\), fit in the uniform remainder after taking logs. The minimum affine geometric budget is at \(E=0\). Even charging the full slack gives
\[
 5b/3-(\mathcal L_*+\delta)-\kappa/50
   =10864565707/278936272687500>0 .
\]
Rounding and \(\Lambda_d/\Lambda\to\kappa\) preserve \(\mu\ge e^{\Lambda_d/50}\) for all sufficiently large inputs and all levels at once. The ordinary request at a clamped child cutoff is included. The child-root range \(B<q\le y\) is empty once \(y=B\). At the fixed boxes the geometric powers in §1 dominate the \(O(\Lambda)\) losses, including the extra \(\log P\) in an incoming top aggregate. The normalized probability floor and this absolute-count requirement are distinct conclusions of the calculation. [KeyBreak pp. 105, 111–117, 119–120, 123–124, 127–128](https://crypto.sjtu.edu.cn/factoring.pdf#page=124)

## 5. Finite patterns, covariance and concentration

Take \(m_0=1000A,\ z=R_{\rm cap}=D^{8A}\) and relative value mesh \(\eta_0=D^{-10A}/(C_gdK)\). Choose the fixed truncation constants after the uniform point-density lower bound. G.29 gives \(\log(U_c E_{\rm cut})=O(\log(2z)(\Lambda_d+A\log D))\). Its ratio to \(\log y\) is polylogarithmic in \(D\), even for \(y=B\). Additional forced content divides \(k'\) with \(\log k'=O(\log y)\). All divided log endpoints consequently stay comparable to \(d\log y\). The relative mesh exceeds \(y^{-5/12}\). In C.19 both the squared log displacement divided by \(\log X'\log y\) and the linear term divided by \(u\) are \(D^{-1/3+o(1)}\) or smaller. The logarithmic factors in C.20 cost \(D^{o(1)}\). Its Rankin tail absorbs \(\eta_0^{-1}\).

With \(\nu=\lceil(\log Y/\log\log N)A^4(\log D)^4\rceil\), the endpoint count has \(\log B_\nu=(\nu+1)\log(1+z)=o(d\log Y)\). At a fixed upper box this can exceed \(\log M\). Its charge is against a value-cell length with a margin of order \(d\log V\). In the suffix \(d\log Y=O(L+dE)\) uniformly. Thus \(U_c B_\nu\), the inverse densities, extra fixed-power padding and \(m_0\Lambda_d=o(L)\) fit §3. The factorial bound \(-\log E_\nu\ge\nu\log(\nu/(e\sum_{p\le z}1/p))\) dominates \(m_0\Lambda_d+A\log D\) by a factor tending to infinity, already at \(\log Y\asymp t\). In G.31–G.32 and G.38 this error has no period multiplier. Compatible classes cancel in the relative count, including for a single rare class. C.21 and the near-zero and Gaussian tails control deleted mass. On a deleted pattern the normalized zero proxy has deviation one. Finite-law error stays negligible after division by the density and an \(m_0\)-th root.

G.8 centers the retained proxy at each actual point mean. On a full cell its defining conditional expectation cancels under the global unit law. G.31 transfers this to the supported progression. Weight variation multiplies the positive test-plus-proxy sum. The remaining score term \(m_0\gamma\log(2z)=D^{-1/3+o(1)}\) allows the weaker \(D^{-1/4}\) relative moment bound. For nonthin pairs G.37 couples the two conditional residual means by the same content \(\Delta\) with weight \(\varphi(k'_\perp/\Delta)/k'_\perp\). C.8–C.9 apply to the free prime valuations. The probability of exceptional content is \(O(\log(2k')/(z\log z)+\log\log(3z)/R_{\rm cap})\), and the distinguished conditional probability is \(\gg1/\log(2z)\). Use fourth moments of the **conditional means**. Minkowski treats regular parents, and the parents dividing \(k'_\perp\) cost \(O(\log(2k') B^{-1/4})\) in fourth norm. The normalized principal error is then \(D^{-4A+O(1)}\). Gaussian variation on a nonthin cell is \(O(\eta_0n^2 K+\eta_0^2 n^2K^2)\), paid against the positive majorant.

For a thin pair, drop the two nonpositive mixed terms in the signed residual. G.9 bounds the test product including its relative tail. Conditional Cauchy–Schwarz and G.8 bound the proxy product. The within-box comparable point means and §2's strip count give \(O(D^C/K)\) after division by \(\mu^2\). On the diagonal the indicator has second moment at most its mean and the proxy has second moment \(O(a_P^2)\), costing \(O(1/\mu)\) in total. The absolute mean in §4 pays for this term even at the bottom. Minkowski and Markov for the proxy sum, followed by Chebyshev for the residual, give failure at most \(D^{-3A}\) and relative second moment \(D^{O(1)}\). These statements hold on the corresponding rational-good environment under its one-root law, or unconditioned at a single private prime. [KeyBreak pp. 63–69, 112–117, 125](https://crypto.sjtu.edu.cn/factoring.pdf#page=116) · [Earlier signed thin-pair argument](unpublished:G10-THIN-REVIEW.md)

## 6. Propagation on the original field draw

Start G.40 at the high-width profile \(B_{1,H}(q)=q^{\gamma_H-1}\). For each internal parent use \(T_i=V_i^2\rho_i/\log V_i\), its own \(c_i\) and the saddle at \(2X_i/2^e\). G.40 carries over pass-through mass and adds \(q^{\gamma_{i,e}-1}\sum_{\ell\in J_e}B_i(\ell)\) in each active cell. Within-cell weight ratios are at most two. Since \(y^\gamma(1+\log y)\le D^C\), summing over child primes gives \(W_{i+1}\le D^C W_i,\ W_1\le D^C\). Root flatness bounds the mass in G.42.

On own rational success, \(1/\tau_l\ll\ell/(T_i c_i(\ell))\). Use this inequality **before** extending the positive incidence sum over parents. Dropping its denominator mask gives the complete G.48 upper bound. Under a child root the weights are \(\ell B_i(\ell)/(T_i c_i(\ell))\), of bounded ratio in a cell. Restore their common factor after applying the normalized test. G.49's same-box ratio yields the corresponding contribution to \(B_{i+1}(q)-B_i(q)\) on incoming rational success. A polynomial union of cell tails and the triangle inequality for second norms give G.50. On incoming rational failure the pointwise estimate gains the factor \(R/m(q)\). Integrating against root mass \(O(1/q)\) and using the **incoming** rational second moment in §2 costs \(O(\sqrt{\bar e^{\rm in}})\). On success truncate at a constant times the active profile. Conditional Cauchy–Schwarz on the excess costs \(D^{-3A/2+O(1)}\). Terminal/factor exits have zero bad indicator. Adding the identity edges gives
\[
 \delta_i\le D^C(\delta_{i+1}+\bar e^{\rm own}+\sqrt{\bar e^{\rm in}}+D^{-3A/2}),
 \qquad\delta_j=0 .
\]
Iteration costs \(jD^{O(j)}\), which fits both \(D^{A/2}\) and \(e^{o(\Lambda_d)}\). Thus \(\delta_{1,H}\le D^{-A}+e^{-c_1\Lambda_d}\).

Both widths use identical internal boxes, original-law means, eligibility and child lists. Backward induction identifies their bad indicators even on unvisited labels. Both top profiles lie in \([1/q,D^C/q]\). Comparing weights and their normalizing sums costs at most \(D^{2C}\). In a single top cell first charge the individual rational failures and ordinary tails. Only on success replace \(1/\tau_p\) by \(O(p/(T\rho_pc(1)))\). In G.54 each point has one rational parent. Its averaged inverse-mean weight is comparable to \(P/(|J|T\rho_Pc(1))\). Since \(|J|\asymp P/\log P\) and \(m_J=T\rho_J/q\), the weight times \(m_J c(q)\) is comparable to \(c(q)/(q c(1))\asymp q^{\gamma_v-1}\). The prime logarithms cancel inside this cell. On failure use this aggregate's rational second moment. On success G.9 bounds the pair sum and \(m_Jc(q)\ge M^{2v-x_1-o(1)}\) absorbs the diagonal. Cauchy–Schwarz costs one square root of the internal bad mass. The mean bad fraction per cell is \(D^{-\omega(1)}\). Markov at \(1/4\) and the polynomial union over at most \(512E_{512}\) cells give a single draw with at least three quarters good unit primes in **every** cell, with probability \(1-o(1)\). [KeyBreak pp. 118–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=119) · [Two-width proof](../../paper/supplement-two-widths.tex)

## 7. Admissions, failed work and extraction

**Local search.** On a good request, \(D_l\ge\tau_l/4,\ D_l\le Z_l\le2\tau_l\). Section 4 gives the three H.16 bounds \(D_l/Z_l\ge1/8,\ Z_l/|\Omega|\ge2^{-u_D}/4,\ D_l/|R|\ge2^{-u_A}/4\). H.2 assigns equal mass to each point and accepts a rank with probability at least one half in a nonempty box. An empty box fails locally. Put \(K_t=2\sum k_a, M_c=n+1, L_s=\operatorname{bit}(64K_t M_c)\). At most \(M_c\) children each fail with conditional probability at most \(1/(16K_tM_c)\) in the backward induction. H.17 includes an immediate factor as a success. Hence a rational opportunity succeeds with probability at least \(2^{-u_A}/8\), a launched candidate with probability at least \(1/32\), and a raw trial gives candidate or factor with probability at least \(2^{-u_D}/512\). Charge each algebraic call before invoking it. The respective caps \(4096\,2^{u_A}L_s,128L_s,4096\,2^{u_D}(128L_s+L_s)\) give tails \(e^{-512L_s},e^{-4L_s},e^{-129L_s}\). The last uses conditional Chernoff with virtual successes after stopping. Their sum closes the induction. The same counters bound failed work on every tape. [KeyBreak pp. 127–128, 132–134](https://crypto.sjtu.edu.cn/factoring.pdf#page=133)

**Supply and screening.** The masses are positive and \(\sum_a z_a\alpha_a=1\) exactly. For each of the fixed 512 stages \(t_a/d\to\alpha_a/2,\ k_a\sim t_a,\ l_a=\operatorname{bit}(t_a)\to\infty\). From the ceilings, \(0\le t_aE_a-L_a<E_a\), hence \(S_a=k_aE_a-L_a\sim k_a E_a/l_a\). The integer \(J_a=\lfloor2(S_a+k_a)/k_a\rfloor\) gives \(S_a\le\lfloor k_aJ_a/2\rfloor\le S_a+k_a\). Also \(J_a\sim2E_a/l_a\), so \(2l_a(J_a+1)\ge E_a\) and \(J_a+1\le\lfloor E_a/65536\rfloor\) eventually. All central tuples then lie in permitted cells. Symmetry and unimodality give at least \((J_a+1)^{k_a}/(1+k_aJ_a)\) central tuples. Each cell has \(\gg2^e/E_a\) good choices after removing previous primes. Multiplication, the central index bound, and division by \(k_a!\) give the H.20 lower count \(2^{L_a}/[4(n+2)^2(128k_al_a)^{k_a}]\). Disjoint bands multiply their counts.

Use the same product set \(\mathcal A\subset[1,X_s]\), \(X_s=\sqrt N/4\), for both coordinates. There are at least \(|\mathcal A|^2/I\) same-class pairs, \(I=2^{\omega(N)}\). The common-prime exclusions cost at most \(K_t X_s|\mathcal A|2^{-\lceil fE_1\rceil}\). This is negligible because \(\log I=O(d^2)\) on a rough input, \(\log(X_s/|\mathcal A|)=O(\Lambda)\), and \(E_1\asymp L\). The determinant bound \(2X_s^2<N\) and primitivity give distinct square ratios and their canonical vectors. Their \(I\) private antecedents cancel the class divisor. This gives the inverse good-shape budget \(P'=2^{10(513)}(n+2)^{2048}\prod_a(128k_a l_a)^{2k_a}\) on a favorable field.

The H.14 argument before its smooth-input specialization applies to any designated remaining prime \(z_y<p\le y\). Conditional on another prime's residues, CRT keeps the useful \(p\)-component uniform. A proper split suffices. With trial exponent \(1+\eta\), \(\eta=.0001\), exhaustion at a node containing such a prime costs at most \(e^{-64L_c}\) eventually. Exact prime, power and small-divisor handling covers the other cases. Continue on unresolved siblings and keep certified factors. Fewer than \(2n\) nodes give the stated partial-harvest bound on nonsmooth inputs, at tape cost \(L_y[1/2,2+\eta]\operatorname{poly}(n)L_c\). Both coordinates must certify the required band count to advance. Complete squarefree lists with exactly the prescribed counts are required before trees. [KeyBreak pp. 129–135](https://crypto.sjtu.edu.cn/factoring.pdf#page=132) · [Staged proof §§2–3 and Appendix A](../../paper/paper.tex)

**Admission upper bounds.** Use every permitted unit prime. For the first band \((W,Z]\) its reciprocal mass tends to \(\log(1/f)>0\). The same limit is below one in each band. Under Dirichlet GRH partial summation bounds every nonprincipal reciprocal character sum by \(O(W^{-1/2}\log^2(NZ)+\log N/W)\). On the circle of radius \(W^{1/3}\) its linear contribution to the Euler polynomial's logarithm is \(o(1)\). The higher powers cost \(O(W^{2/3}\sum_{m>W}m^{-2})=o(1)\). The absolute degree-\(k_1\) coefficient is \(O(W^{-k_1/3})\). For the principal character the reciprocal coefficient is at least \((\sum 1/p-k_1/W)^{k_1}/k_1!\). Its inverse has log \(O(d\log d)\), whereas \(k_1\log W\asymp\log N\). Orthogonality gives each class weight at most twice the uniform share.

For each admissible pair of absolute coordinates \(x,y\le X_a=\lceil\sqrt{2N}\rceil\), majorize its indicator by \(X_a^2/(xy)\) and sum over witnessed divisors. Enlarge the residual ranges first. Fixing all other choices prescribes the class of the first coordinate's first-band divisor. Class balance cancels the possible \(I\) roots. Four signs, two residual harmonic sums and reciprocal divisor sums \(\le1/k_h!\) give the bound on arrival from a **fresh block**, through tree arrival at \(a=513\),
\[
 q_1=1,\quad q_a=\min\left(1,\frac{8X_a^2(n+1)^2}{2^n\prod_{h<a}(k_h!)^2}\right).
\]
With \(R_s=32(C+1)P'\) blocks, stopped marks have \(\mathbb E2^J\le(1+q_a)^{R_s}\le2^{2R_s q_a}\). The cap \(\lceil2R_sq_a\rceil+\operatorname{bit}(n)+\operatorname{bit}(513)+12\) costs \(O(1/n)\) overflow probability in total. On the favorable field each live ideal attempt gives a row or factor with probability at least \(1/(8P')\). Conditional Chernoff gives \(C+1\) rows or a factor with failure \(e^{-\Omega(C+1)}\) before subtracting overflow. For first-error coupling use \(T_{\rm all}=K_t R_s(q_s M_c+1)^{j+2},\ P_{\rm raw}=T_{\rm all}\max r_s,\ Q_{\rm rec}=1+2(512)R_s+2P_{\rm raw}\). H.31 uses the enlarged scalar count. H.32 with \(\operatorname{bit}(2048 Q_{\rm rec}(n+2))\) applies once over all adaptive recognitions. These counts enter confidence through polynomial bit lengths. The sharper tree-admission cap prices actual search. [KeyBreak pp. 136–142](https://crypto.sjtu.edu.cn/factoring.pdf#page=140) · [Staged proof §§4–6](../../paper/paper.tex)

**Extraction.** Public operations retain \(C+1\) completed rows, including duplicates with distinct private records. Conditioning on the public transcript through a verified square leaves the selected nonempty product of private roots uniform in its fibre by E.5. CRT gives a proper factor with probability \(1-2^{1-\omega(N)}\ge1/2\) for the first private gcd, also on nonsquarefree inputs after prime-power preprocessing. Earlier factor exits succeed directly. Combining the favorable original draw, the setup, probe and scalar bounds, admissions and recognition coupling leaves an absolute positive conditional success probability per fresh large epoch. Summing its per-tape cost over the geometric tail gives the expected split bound. Persistent trial division advances after every failed epoch, so finite exceptional inputs and exceptional tapes terminate. Every split and prime output is verified. There are \(O(\log N)\) nodes with multiplicities. A fixed arbitrarily small allowance at all sufficiently large nodes and a constant on the remaining finite range give the claimed expectation for the whole tree. [KeyBreak pp. 92–93, 140–143](https://crypto.sjtu.edu.cn/factoring.pdf#page=141)

## 8. Exact cost certificate

The independent script computes the interior mass from the step in \(w\). It sums the squares of that arithmetic progression in closed form to solve for the last mass. It verifies normalization a second time by summing all 512 products \(z_a\alpha_a\). At stage \(a\), Stirling and \(2k_h/d\to\alpha_h\) cancel the completed stages' contributions to \(\log R_s\) against the two factorials in \(q_a\). The arrival coefficient is at most \(b+\epsilon+(\kappa/3)\sum_{h\ge a}\alpha_h\). The empty tail applies to tree arrivals. The two coordinate calls add \((2+\eta)w_a\) to the stage exponent, since \(w_a^2=2z_a/(3\kappa)\). Consecutive fixed-slack screening coefficients increase by exactly \(\eta(w_{a+1}-w_a)\). Stage 512 therefore has the largest private charge,
\[
 212454789717949622083/87318449828820000000\approx 2.433103085710,
\]
rounded to twelve decimal places. Each admitted tree charges at most \(\exp(o(\Lambda))\) requests even on failure, since \((j+2)\log(q_s M_c+1)=O((\log n)^2)\). [512 private rows](private.tsv)

On the public side raw draws cost \(b+\epsilon+\delta+a+R_b s_R\), with rational recognition at \(B\) contributing \(o(\Lambda)\) in the log. Algebraic recognition costs \(b+\epsilon+\delta+a+(2+\eta)\sqrt{2x/(3\kappa)}\), using the local child ceiling \(x\) and \(\log\log y\le(2/3+o(1))\log\log N\). All three slacks equal \(1/10000\). The table rounds upwards to six places. Exact dyadic enclosures in the certificate also verify the original H.3 price of \(201/100\) for each public type.

| Request | Raw | Algebraic recognition |
|---|---:|---:|
| Low top | 2.144913 | 2.132109 |
| High top | 2.464281 | 2.451476 |
| Internal one | 2.473631 | 2.138665 |
| Internal two onward | **2.479399** | 2.051499 |

| Other operation | Coefficient or certified upper bound |
|---|---:|
| Shape generation, before screening | \(34557039152774197/21829612457205000<1.583035\) |
| Tree admissions | \(b+\epsilon=.9354\) |
| Setup and base sieve | \(b=.9353\) |
| Probe construction | \(8\kappa/3=1.9728\) |
| Retained probe evaluations | \(b+2\kappa=2.4149\) |
| Matrix assembly | \(2b=1.8706\) |
| Binary dependence | \(5b/2=2.33825\) |
| Products and integral square root | \((1+\log_2 3)b<2.417723\) |

F.3 and H.22 give \(S^*=(2d)!(T^*)^4\) with \(T^*,t^*\) polynomial in \(n\). The probe bit length has log coefficient \(2\kappa/3\). H.6 charges its fourth power for construction and H.27 its cube per retained occurrence. Only \(K_t(C+1)(M_c+1)^{j+2}\) retained occurrences enter evaluations and expanded heights. H.30 gives coefficient \(b\) for that count, for the height bound and for \(C\). Failed trees keep sparse records. Assemble the dense matrix once, then use the staged proof's verified \(O(C^{5/2}\operatorname{poly}(n))\) left-dependence algorithm, including at deficient rank. Product expansions cost at most one Karatsuba-height charge per occurrence up to polynomial factors. The monic transform remains irreducible modulo two. E.17 puts the cleared root in the integral order. For unit targets any two roots modulo \(2^t\) agree up to sign modulo \(2^{t-1}\) for \(t\ge3\). Reduction is in a field and one of their sum and difference has valuation exactly one. The bounded lift, restoration of the common power of two, and final exact square test cost \(2^{O(d)}\operatorname{poly}(n)(1+L_{\rm height})^{1+\log_2 3}\), including failed reconstructions. Probe timeouts and these deterministic bounds also price bad fields. [KeyBreak pp. 90–91, 98, 136–142](https://crypto.sjtu.edu.cn/factoring.pdf#page=136) · [Staged arithmetic §9](../../paper/paper.tex)

At fixed level two \(v_2/x_3=43/10\) and the rational scale is \(1+v_2\). The maximum budget equals \(b+\epsilon+\delta+43\kappa/30+(1+v_2)/(3\kappa b)=c\). This identifies the largest upper-bound row. [Exact public and auxiliary rows](public.tsv) · [Computed margins](audit.out)

## Sources, finite checks and reproduction

- The primary is the November 26, 2026 KeyBreak PDF, SHA-256 **2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9**. KeyBreak credits Kasper Nielsen's factoring-connection work. I used the earlier corrected-source verdict for admissible root averaging, discrete spacing, the upper-bound reading of G.27, nonempty sampling and the E/H routines. The G.10 input audit and the reviewer's signed thin-pair note supply the source-level moment corrections. The moving-range calculations in §§2–5 above use T2's field. [Primary](https://crypto.sjtu.edu.cn/factoring.pdf) · [Corrected-source verdict](../committee-keybreak/VERDICT.md) · [G.10 inputs](unpublished:RESULT.md)
- The staged paper supplies partial harvest, admissions and public arithmetic, SHA-256 **1b0a0550f5ab88322d39bdd32744d8f07206243edb649532c49cf8fbd30aace9**. The published two-width supplement supplies the method of comparing profiles, SHA-256 **ebc9eed894a2c280d0d67419878941d87e2be6a21c4def48f8abf8a78feb5e21**. Their earlier audits cover their original parameter choices. [Staged audit](unpublished:RESULT.md) · [Two-width audit](unpublished:RESULT.md)
- The design audit already gave the T2 parameter witness and projected coefficient. T1 established the older-floor tuple. The snapshot contains the T2 researcher submission and the Sol check. Its twelve manifest entries matched, including T2 TeX SHA-256 **57fdc407b86c651d449b53d42b39375c92d2cccfdb39f4ce5257332e8e5c20b3**. The independent script imports neither submitted checker. The search log lists every returned prior-work hit, including duplicate and overview hits. [Design](../rb-design/RESULT.md) · [T1](../rb-t1-audit/RESULT.md) · [Astra](unpublished:astra.md) · [Sol](unpublished:sol.md) · [Search record](unpublished:SEARCH.md)
- The arithmetic comparisons use exact fractions, integer square brackets for radicals and the bit length of \(3^{100000}\) for \(\log_2 3\). Floating point is used only to display decimals. The three finite bit lengths \(n=2^h+37\), \(h=72,145,380\), reach their first clamp at levels **12, 19, 45**. I checked rounded heights, the bands, and the quota and leading-period inequalities at every active suffix level of those examples. **All three still fail the first private-band guard** \(J_1+1\le\lfloor E_1/65536\rfloor\). The eventual guard proof uses \(l_1\to\infty\). These are finite schedule checks. No run measured factoring time or tested analytic error probabilities. [Independent output](audit.out)
- The TeX build ran inside bwrap in a fresh network namespace. It mounted the source read-only, disabled shell escape and persisted only the build directory. Both pdfTeX and pdfinfo report ten pages. The checks ran on CPU 57 in the job's 6 GiB scope. [Build wrapper](unpublished:compile.sh) · [Compiler log](unpublished:compile.stdout) · [Timestamped status](unpublished:STATUS.md)

Run from this folder. The Python script uses the standard library and rewrites the three TSV tables.

~~~sh
export OMP_NUM_THREADS=1
(cd snapshot && taskset -c 57 sha256sum -c ../SNAPSHOT.SHA256SUMS)
taskset -c 57 sha256sum ../../factoring/F3/src-manuscript/sjtu.pdf
taskset -c 57 python3 -IB audit.py > audit.out
mkdir -p build
bash compile.sh > build/compile.stdout
taskset -c 57 pdfinfo build/supplement.pdf
~~~
