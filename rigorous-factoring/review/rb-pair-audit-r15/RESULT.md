ESTABLISHED under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The fixed r15 program gives an expected bit-cost coefficient of **998195229059003/500000000000000 = 1.996390458118006** for complete factorization of each fixed input. The improvement over the audited r14 witness is exactly **804770940997/500000000000000**. All 147 lower rational searches tie at the largest charged bound. The private screens come second. [Independent cost calculation](audit.py) · [Exact rows](audit.out) · [R14 audit](../rb-pair-audit-r14/RESULT.md)

**The claimed floor also holds for the specified family of charges.** I eliminated two variables and isolated the same contact by a separate polynomial calculation. It gives
\[
  1.996390458118005959567836786569643112
  < c_\star <
  1.996390458118005959567836786569643113 .
\]
A finite chain stalls if started exactly at contact. Each positive increase in its raw budget allows a finite chain to reach the bridge. A single program with timed, verified restarts has upper coefficient \(c_\star\). This floor assumes the common base, the old height and private prices, a charged divisor sweep and one same-field bridge with \(1<h<u<v\). Optimality for other algorithms and the practical crossover remain open. [Independent polynomial certificate](contact.gp) · [Root enclosure](contact.out)

Here \(\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}\). The assertion is an upper bound \(\exp((c+o(1))\Lambda)\) on expectation over the program's own random bits as \(N\) grows. The output consists of verified prime factors with multiplicities. The fallback terminates on every tape. This is a conditional paper proof with exact arithmetic checks. The finite replays test integer geometry.

## Rulings by page

The r15 supplement compiled twice to 52 pages in a network-isolated sandbox. A diff against the independently audited r14 source changes the date, opening claim and §19. The two frozen r14 reports match their earlier copies. Page references below use the printed page numbers. [Compiled supplement](unpublished:supplement.pdf) · [Frozen TeX](../../frozen/supplement-r15.tex) · [KeyBreak primary](https://crypto.sjtu.edu.cn/factoring.pdf)

| Supplement page | Ruling on the new material | Primary or audited input |
|---|---|---|
| 1 | **PROVED.** Fixed-input upper bound and family infimum, subject to the stated premises. | KeyBreak E.5, pp. 91–93, H.8–H.9, pp. 139–144. The prices come from the staged supplements. |
| 2–48 and opening of 49 | Inherited §§1–18. The open floor at the end of §18 describes r14's status. Its bridge proof transfers using the new margins below. | [R13](../rb-pair-audit-r13/RESULT.md) · [R14](../rb-pair-audit-r14/RESULT.md) |
| 49 | **PROVED.** Scope of the enlarged family and definition (26). The last lower tier must cross one, and the old sweep must reach \(B(v)\). | [Earlier rational tier costs, §16](unpublished:supplement.pdf) · [R14 sweep and cleanup](../rb-pair-audit-r14/RESULT.md) |
| 50 | **PROVED.** Three necessary constraints, global tangent exclusion, existence and algebraicity of the root, contact equalities and failure of the unperturbed iteration to advance. **ROUTINE.** Interval signs and elimination are given below. | KeyBreak B.26–B.29, pp. 45–46, G.18, p. 108, G.25, p. 111 supply inputs to the earlier charge calculations. The optimization is new. |
| 51 | **PROVED.** Finite perturbations cross into the usable bridge window. Coverage, caps, extraction and the restart argument preserve the exponent. **ROUTINE.** The 147 floors, all analytic guards, private mass normalization, cost ranking and finite checks are given below. | KeyBreak G.18–G.38, pp. 108–117, G.41–G.57, pp. 118–125, E.27, pp. 95–96, H.2–H.4, pp. 127–134, H.25–H.35, pp. 137–143. |
| 52 | References. **GAP** outside the claimed family for a stronger optimality result. | Earlier short-probe, staged-shape and two-width results identified below. |

## Why the floor is global in this family

Let \(j=c-b\). Suppose a rational tier takes parents through \(B(z)\), returns cofactors through \(B(w)\), and uses degree coefficient \(k\) and width \(g\). Its raw loss is \(L=kg/3+(1+1/w)/(3kb)\). Its two charges require \(L\le j\) and \((2g-z)b\ge L\). In particular \(2b-k/3>0\). Inserting the largest allowed \(g\), then completing the square in \(1/k\), gives
\[
 z\le 6j/k-2(1+1/w)/(bk^2)-j/b
 \le F(w)=\frac{9bj^2w}{2(1+w)}-\frac jb .
\]
This increasing upper bound applies even to a tier that uses less than its full budget. If \(F(1)\le1\), induction bounds the last ceiling by one. Therefore \(F(1)>1\), or \(9b^2j^2>4c\). In the stated isolating interval this implies \(b>\beta(c)\), the smaller root of \(b(c-b)=2\sqrt c/3\). The sweep tests consecutive divisors, with polynomial bit work per division. Its explicit charge is \(bv\le c\). [Original tier equations (14)–(17)](../../frozen/supplement-r15.tex)

The old near search uses \(J_o=\kappa g/3+(1+2H+1/v)/(3\kappa b)\), with \(J_o\le j\) and \(J_o\le(2g-1)b\). The largest width allowed by the first inequality is the most favorable for the second. Substitution and \(H\ge3\kappa T^2/4\) give
\[
 T^2\le 2bj-\frac{c\kappa+2(1+1/v)/\kappa}{3}
 \le 2bj-\frac{2}{3}\sqrt{2(c+b)}=Q(c,b).
\]
The last step uses AM–GM and \(1/v\ge b/c\). For private nodes \(0=w_0<\cdots<w_m=T\), let \(S_i\) be the mass tail. Normalization gives \(\sum\Delta(w_i^2)S_i=2/3\). The screen bound gives \(S_i\le3(j-\tau w_i)\), with \(\tau\ge\sqrt2\). The increasing integrand gives \(\sum w_i\Delta(w_i^2)\ge\int_0^T w\,d(w^2)=2T^3/3\). Combining these yields \(j\ge P(T)=2/(9T^2)+2\sqrt2 T/3\). [Private normalization and terminal height](../rb-pair-audit-r13/RESULT.md)

For \(D_0=\sqrt{2(c+b)}\), \(Q_{bb}=-4+2/(3D_0^3)<0\) for every \(b\ge0\) here. All feasible bases lie in the interval \(Q>0\). Put \(b_0=\beta(c)\), \(T_0=\sqrt{Q(c,b_0)}\). Concavity bounds \(T\) above by the tangent of \(\sqrt Q\) at \(b_0\). Convexity bounds \(P(T)\) below by its tangent at \(T_0\). Since \(P'(T_0)<0\), inserting that upper bound on \(T\) gives a **lower** bound on the private price. Thus
\[
 j-P(T)\le H(c,b_0)+H_b(c,b_0)(b-b_0),\qquad H(c,b)=c-b-P(\sqrt{Q(c,b)}).
\]
The interval calculation rationalizes \(\beta\) and bounds each radical by integer square roots on a \(2^{-160}\) grid. Across the entire isolator it gives \(-.110<H_b<-.109\), \(2.708<H_c<2.709\), and \(-1.134<\beta'<-1.133\). Thus the derivative along \(\beta\) is positive. The endpoint residuals are negative with magnitude between \(2717936964\) and \(2717936965\) times \(10^{-24}\), and positive with magnitude between \(114522461\) and \(114522462\) times \(10^{-24}\). At the unique zero all \(b>b_0\) violate the private inequality, including bases far from contact. Budget monotonicity then excludes every smaller budget. [Exact interval sign checks](audit.out)

**Independent algebraic isolation.** Set \(x=\sqrt2T_0\). The contact has \(j=(4+6x^3)/(9x^2)\), \(9b^2j^2=4(b+j)\), and \(9(2bj-x^2/2)^2=8(2b+j)\). Subtracting four times the second equation from the third gives \(b=(32j+9x^4)/(72jx^2)\). Substitution leaves, with \(y=x^3\),
\[
 19683 y^5-371790 y^4-511488 y^3-69120 y^2+147456y+32768=0 .
\]
The unsquared contact has \(0.79<x<0.80\) from the radical enclosure. The Sturm count in that \(x\)-interval is one. The rational function \(b(x)+j(x)\) has no pole or stationary point there. Exact bisection followed by evaluation at both endpoints yields the 36-place bracket above. This argument also identifies the intended branch after squaring. [PARI/GP source](contact.gp) · [Result](contact.out)

## Approaching the floor

At contact take \(v=c/b\), \(\kappa=\sqrt{2(1+1/v)/c}\), \(H=3\kappa T_0^2/4\), \(g=(1+j/b)/2\). Substitution in the old near equations gives \(J_o=(2g-1)b=j\). The private price and sweep also equal \(c\). The fixed-point identity is
\[
 (1+w)(F(w)-w)=(w-1)(j/b-w),\qquad j/b>1.61 .
\]
Thus the exact iteration stays at one. Holding \(b\) fixed, increase \(j\) by \(\delta>0\). On \([1,1.60]\), \(\partial_j F\ge9bj/2-1/b>0\). For each fixed small \(\delta\), the continuous increment has a strictly positive minimum on that interval. Iteration therefore crosses 1.60 in finite time. Since \(F(1.60)<1.61\) strictly, continuity in the budget and monotonicity in \(w\) keep the first crossing below 1.61.

At the equality parameters \(g_abk_a^2=1+1/w\). On \([1,1.61]\) the interval checks give \(g_a>1\), \(k_a^{-3}<15/4\), positive point and joint floor margins and \(15(2+1/1.61)>33\). The bridge has \(k_a=1.05\), \(h=1.50\), widths 2.90 and 1.55. At \(u=1.60\), its most expensive rational output in the window, entry and cleanup have mean margins greater than .0798276 and .0068592 before allowances. Both joint prices are below \(j\). Both widths exceed their required primes, the unit mask saves a positive rate, and both period margins are positive. The old limiting near equality coexists with strict far, top, height, period, backend and last-private-mass inequalities. [Limiting checks](audit.py)

Fix \(\delta\) and this finite depth before rounding. All increases and both endpoint separations now have fixed positive slack. Rational approximation of the parameters, a sufficiently fine floor grid, and then sufficiently small positive quota allowances preserve them. Formula (14) reserves \(3\xi\) of area. Choose the old \(g\) by its corresponding \(3\xi\) formula. The positive last mass follows from \(j>\sqrt2T_0\). Finite private meshes and rational elliptic parameters with \(2lt'>1\) approach the limiting private price. These fixed programs approach the contact as \(\delta\downarrow0\).

Enumerate their finite descriptions, reserve slot one for trial division, and run fresh verified attempts for the first \(n=\operatorname{bit}(N)\) slots at doubling time budgets. Decoding, setup, timeout and output verification are timed. For each fixed slot with expected verified time \(E\), stages of length at least \(4E\) fail conditionally with probability at most \(1/4\) by Markov. The doubled costs times the survival probabilities sum to \(O((1+E)\operatorname{poly}(n+\log(2+E)))\). Slot one ensures termination on exceptional tapes. Take the input-size limsup first for each fixed description, then the infimum. Each fixed program takes the maximum of its finitely many thresholds. The restart proof allows that maximum to depend on its slot. [Restart construction](../../frozen/supplement-r15.tex#L1462)

## Fixed witness, supply and charge ranking

All decimals defining the program were read as exact rationals. Put \(J=c_+-b-2\xi\), \(\xi=10^{-21}\). At each child \(w\), the quadratic above is maximized at \(a=1/k=3bJ/[2(1+1/w)]\). I floored \(6Ja-2(1+1/w)a^2/b-(J+3\xi)/b\) on the \(10^{-26}\) grid. The first increment is \(11851372236/10^{26}\). All 147 increments are positive. The first ceiling above 1.60 is the last one, exactly \(160056108634853328865326203/10^{26}\). At all tiers I recomputed the point, rational and joint loss, mask, areas, two density floors, G.32, G.38 and G.57. [All ceilings and minimum margins](audit.out)

| Box | Mean surplus after two allowances, in \(\Lambda\) units | G.32 margin in local units | G.38 margin in local units |
|---|---:|---:|---:|
| Minimum over 147 lower tiers | \(>10^{-21}\) | \(>.7051\) | \(>.1310\) |
| Bridge entry, fixed \(u\) | \(>.0799185\) | \(>2.1125\) | \(>.5043\) |
| Bridge cleanup, fixed \(u\) | \(>.0069501\) | \(>1.1291\) | \(>.04336\) |
| Old near, at zero excess | \(10^{-21}\) exactly | \(>1.1914\) | \(>.2136\) |

**Transfer to KeyBreak.** Write \(B(z)=2^{\lceil z e_B\rceil}\). For an auxiliary width \(g\), degree coefficient \(k\) and algebraic cutoff \(B(y)\), the point loss is \((kg/3+1/(3kb))/y\). The rational loss is \(d_R=1/(3kbw)\) at output cutoff \(B(w)\). They use the G.25 reference \(16(n+2)^{12}\sigma M V^d\) at the actual width. The RH interval estimate applies on the divided mesh since \(\log K_{\rm mesh}=o(\Lambda)\). At a fixed parent \(p\), no field root is conditioned at \(p\). Removing a possible denominator \(p\) costs one prime. Each allowed prime denominator dividing a product determines its cofactor, so the convolution energy costs at most \(O(n)\) times the pair count even with overlapping prime ranges. The divided endpoint, \(p/V^2\) and \(1/M\) in G.18 give the lower-tier variance comparison. [KeyBreak pp. 45–46, 107–111](https://crypto.sjtu.edu.cn/factoring.pdf#page=108)

Entry at a prescribed \(p\) and ideal prime \(q\) has reference population proportional to \(V_e^2\rho/(pq\log V_e)\). The unit deletion at \(q\) fits because \(b>d_R\). The large sieve on the divided support, the slope average and the cell union in (23) cost \(K_{\rm mesh}^4\operatorname{poly}(n)\rho^{-1}(pq/V_e^2+q/M_a)\). The same normalized count has bounded second moment on admissible slopes. In (25) the diagonal keeps both debits \(v+h\) at entry. Cleanup pays \(h\). The two bridge rows in the table use those debits. The \(O(1/q)\) root probability in G.20 and Cauchy–Schwarz on the same weighted field/root measure give vanishing bad-cleanup mass. On rational failure use the first moment and the corresponding unconditional count second moment. On rational success use the bounded incidence second moment. This supplies usable entries for each fixed \(p\), even when entry and cleanup depend on the same field. [KeyBreak pp. 108–109, 118–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=121) · [R14 fixed-parent proof](../rb-pair-audit-r14/RESULT.md)

The local unit in the period columns is \(d_a^2\operatorname{bit}(n)\) bits. The lower endpoint has log at least \(\log M_a+d_a\log V-o(\log M_a)\). Separate periods, including the angle-adjusted bound, have log at most \(\log M_a+O(e_B)\). G.32's extra determinant costs \(O(e_B)\). Taking \(15/32\) of the endpoint log less \(33/32\) of the period log gives \((15gb/k-18/k^3)/32\) in G.38. The Gaussian log \(4\lfloor\sqrt{d_a}\rfloor e_B\) covers the two-point kernel, the root equations and the finite-law padding, and is \(o(\log M_a)\). The count and G.38 margins absorb the mesh, inverse densities and finite pattern losses on their respective scales. The factorial tail in G.38 has no period factor. The positive mean surplus pays for \(5/\mu\) in the corrected diagonal bound since \((j_{\rm old}+10)^3\log D=o(\Lambda)\). Nonthin pairs retain their common gcd in G.37. On thin pairs use G.9 for the indicator product and G.8 for the proxy product in the signed residual. [KeyBreak pp. 112–117, 125](https://crypto.sjtu.edu.cn/factoring.pdf#page=125) · [R06 diagonal](../rb-pair-audit-r06/RESULT.md) · [Reviewer's thin-pair proof](unpublished:G10-THIN-REVIEW.md)

In the old field the excess \(E\) maps to \(\lfloor.32 E\rfloor\); the log width is \(\lceil g e_B+.51 E\rceil\). The width and area excess slopes are .19 and .02. The near height/child ratio decreases since \(.32(g+(1+2H)/(\kappa^2b))>.51\). Beyond \(\lfloor\sqrt d\rfloor e_B\) it tends uniformly to \(.51/.32\). The near predicate uses rational cutoff \(B(v)\). Its bottom area exceeds its joint loss by \(3\xi\) exactly. The old G.12 and G.17 margins exceed .2838 and .1526 in \(\log M\) units. At the top \(z_i=3\kappa(iT/m)^2/2\), \(v_i=(1/2+1/(100m))z_i\), \(f=1-1/(2m)\). The minimum own area \(2v_i-z_i=z_m/(50m^3)\) at \(i=1\) exceeds \(2.2309\,10^{-61}\). This is fixed for the program. The sibling separation follows from \(fi^2-(i-1)^2\ge f\). The G.17 test is affine in \(i^2\). These checks cover all \(2^{65}\) bands. Using the same parent box for each count and its conditional mean preserves the G.46–G.55 bad-mass transfer and the old common-field supply. The private reciprocal cover counts admissions from a fresh attempt, including partial harvest and failure. [KeyBreak pp. 118–125](https://crypto.sjtu.edu.cn/factoring.pdf#page=119) · [Staged private proof](../../paper/paper.tex) · [R09 elliptic screens](../rb-pair-audit-r09/RESULT.md)

**Cost ranking.** For private spacing \(t=T/m\), the mass before the last band is \(3\tau t\) per band, \(\tau=l+t'\). I solved for the last mass using \(\sum_{i<m}i^2=(m-1)m(2m-1)/6\) and the normalization \(\sum 3w_i^2 A_i/2=1\). Both masses are positive. One tail decrement reduces the screen charge by \(\tau t\), exactly its increase in recognition price. All private screens therefore tie. The shape draw has price \(\tau t\) below the first screen. Sorting the 20 cost groups as exact rationals, with outward upper bounds on the two radical recognition rows, gives the following order. [Exact ranking and gaps](audit.out)

| Charged operation | Coefficient, rounded | Distance below the maximum, rounded |
|---|---:|---:|
| Lower-tier raw search, each of 147 | **1.996390458118006000000000** | 0 |
| Private screen, each of \(2^{65}\) | 1.996390458118005959579749 | \(4.04202511\,10^{-17}\) |
| Old near raw | 1.996390458118005959571023 | \(4.04289771\,10^{-17}\) |
| Roughness sweep | 1.996390458118005959567837 | \(4.04321629\,10^{-17}\) |
| Initial shape draws | 1.996390458118005959558158 | \(4.04418416\,10^{-17}\) |
| Cleanup raw | 1.981738712914 | .014651745204 |
| Entry raw | 1.977556804522 | .018833653596 |

The lower-tier program literally budgets \(2^{\lceil(J+\xi)d_am_b/k_a\rceil+10}L'\) trials per field visit. With request coefficient \(b\) this yields \(b+J+\xi\). The published comparison allows \(b+J+2\xi\) and binds at \(c_+\). All stated values are upper charges. The old near, far and top raw rows add \(b+2\xi\) to their own joint losses. Per-call recognition adds zero in the near range, \(2.01\sqrt{2r x_m/(3\kappa)}\) in the far range and \(\tau\sqrt{2x_m/(3\kappa)}\) at the top, on top of the corresponding point loss and common prefix. All six fit. Entry and cleanup use H.3 at cutoffs with \(O(\Lambda)\) bit length, of per-call cost \(\exp(o(\Lambda))\) even on a failed predicate. [KeyBreak H.2–H.4](https://crypto.sjtu.edu.cn/factoring.pdf#page=128) · [Round 15 rows](audit.out)

## Every-tape costs and extraction

There are \(1+148n\) fields. Independent proposal tapes give failure probability at most \((147B(u)+B(v))2^{-n}=o(1)\) for a continuing epoch with an uncovered label. This union covers adaptive choices in advance. Use \(W'=(U_{\rm old}+1)(n+1)^{150}\), with the enlarged column count in \(U_{\rm old}\). A bridge emits at most \((n+1)^2\) signed rational occurrences. Each lower expansion has at most \(n\) children per occurrence. The geometric sum covers partial expansions as well. Thus \(\log W'\le(b+o(1))\Lambda\) at this fixed depth. A bridge try costs its entry quota plus at most \(q_sM_c\) cleanup quotas, because only verified entry candidates launch cleanups. Failed tries and exhausted fields pay these caps. Both recognizers on every attempted block fit H.32 after replacing 12 by 147 and using \(W'\). \(L'=\operatorname{bit}(1024(W'+1))\) and all enlarged H.25 and H.32 confidence parameters are polynomial in \(n\). This pays for the first adaptive error once over an epoch. [KeyBreak H.15, p. 133](https://crypto.sjtu.edu.cn/factoring.pdf#page=133) · [H.25 and H.30–H.32](https://crypto.sjtu.edu.cn/factoring.pdf#page=140)

| Operation | Operand sizes and charge |
|---|---|
| Probe construction and evaluation | H.22's original \((2d)!\) would make the probe **bit length** exponential in \(\Lambda\). The r09 premise gives \(S^*=128(T^*)^3\) with \(T^*=\operatorname{poly}(n)\) from the maxima of all field bounds. H.24's capped prime, powering and root searches across polynomially many fields and probes have coefficient zero. The binary irreducible-polynomial search costs \(2^{O(d_{\max})}=\exp(o(\Lambda))\). A retained atom has polynomial bit length. H.27 therefore costs coefficient \(b\). Failed trees keep references to the probe table. [KeyBreak pp. 136–138](https://crypto.sjtu.edu.cn/factoring.pdf#page=137) · [Short-probe audit](../rb-probe/RESULT.md) |
| Sorting, assembly and dependence | Columns \(C\), retained occurrences \(A_{\rm occ}\) and expanded coefficient bit length \(L\) each have upper coefficient \(b\). The added fields, signed multiplicities and partial branches stay within these caps. Sorting public labels and cancelling by parity costs \(A_{\rm occ}\exp(o(\Lambda))\). Each sparse matrix-vector product sorts and merges at most \((C+s_A)\operatorname{poly}(n)\) bits with \(s_A\le C\exp(o(\Lambda))\). \(O(\log C)\) observers each use \(O(C)\) products and \(O(C^2)\) scalar recurrence work. Assembly, expanded sign allowance and the verified dependence each fit \(2b=1.529760689989402806409214\). A failed matrix or sparse solve is charged. [KeyBreak E.27, H.30](https://crypto.sjtu.edu.cn/factoring.pdf#page=140) · [R09 sparse solve](../rb-pair-audit-r09/RESULT.md) |
| Multiplication, root and gcd | Cleared operands have at most \(\operatorname{poly}(n)(1+L)\) bits. The fixed-arity multiplier has exponent \(18/17\). Expansion costs at most \(A_{\rm occ}(1+L)^{18/17}\operatorname{poly}(n)\). The integral-root routine scans \(O((1+L)\operatorname{poly}(n))\) precisions with \(2^{O(d_{\max})}\) overhead, including failed lifts and the exact square check. Both fit \(35b/17=1.5747536514596793595\ldots\). Shared rational powers, reduction modulo \(N\), output verification and the final gcd fit as well. [Staged proof §9](../../paper/paper.tex) · [R04 arithmetic](../rb-t3-audit/RESULT.md) · [KeyBreak original Table 2](https://crypto.sjtu.edu.cn/factoring.pdf#page=143) |

Signed substitutions preserve E.3. Each odd good large ideal gets a cleanup of valuation one at the same field, prime and root. Its remaining divided norm is \(B\)-smooth. Each surviving exceptional large norm prime divides that field's exceptional integer. E.27 pays for late shared columns by the sum of their field-specific bit lengths. Signed rational children go strictly down in **tier index**, including a repeat of the same prime. Each retained row keeps its own private root. The sparse solve supplies a verified nonempty dependence with conditional probability at least \(7/16\) on a completed matrix. After public verification E.5 gives conditional split probability at least \(1/2\). Fresh epochs thus have a fixed positive conditional success probability, so their failed work has a geometric expectation. Persistent trial division handles every tape, and there are \(O(n)\) verified recursive nodes. [KeyBreak E.1–E.5 and E.27](https://crypto.sjtu.edu.cn/factoring.pdf#page=85) · [H.33–H.35 and recursion](https://crypto.sjtu.edu.cn/factoring.pdf#page=141)

## Finite checks and reproduction

At bit length \(n=2^{800}+37\) I checked the least odd degrees, log heights, areas, separate periods and integer quotas of all 149 auxiliary boxes. Entry uses two individually rounded prime debits. The bounds \(\lfloor(n-1)/d\rfloor-1\le\log_2 M\le n/d\) cover the old top endpoints and rounded sibling gaps. I tested both sides of the moving near boundary and iterated the six specified paths starting at both enclosures. The depths were **247, 248, 322, 325, 326, 326**. At \(n=2^{2^{75}}\) the symbolic checks give \(z_1>2^{-133}\) and \(\min_i A_i/\kappa>2^{-67}\). For \(n=2^e\) at that exponent, the degree bound \(n^{1/4}<d\le n^{1/2}\) gives \(E_i^{\rm priv}\ge 2^{e/2-135}\), \(t_i\ge2^{e/4-71}\). Thus \(E_i^{\rm priv}\ge12m\) and \(\operatorname{bit}(t_i)\ge24m\). The §9 span \(J_i+1\le6 E_i^{\rm priv}/\operatorname{bit}(t_i)+3\) fits, and its defining floor places its center in the prescribed slot range. Neither input length supplies an effective analytic threshold. [Independent finite checks](audit.py)

Both frozen checkers finished in network-isolated bwrap. The separate Python and PARI/GP checks use no submitted code. No end-to-end factorization or Lean proof was run. The SHA-256 of the primary PDF is **2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9**. The r15 TeX hash is **d20b9974f085c76954e35a0dffdbf56395fc20a8211c67eda4608d530eee7a6b**. [Researcher replay](../../code/checks-t3/ledger-r15.out) · [Checker replay](unpublished:check-sol.out)

Run these commands from the job folder.

~~~sh
export OMP_NUM_THREADS=1
set -o pipefail
taskset -c 71 ../../swarm/capped.sh 6G r15-independent python3 -IB audit.py | diff - audit.out
taskset -c 71 ../../swarm/capped.sh 6G r15-projection gp -fq contact.gp | diff - contact.out
bash compile.sh && bash compile.sh
bash replay.sh
~~~

## Prior work and library notes

KeyBreak supplies the underlying populations, root laws and certification. Its manuscript acknowledges Kasper Nielsen's factoring-connection work. The staged private-shape paper and two-width supplement supply the admissions, shared-field propagation and backend changes. T1, T2 and T3 r03/r04 established earlier conditional constants. R05–r09 added band paths, the smaller mean requirement, short probes, elliptic screens and sparse dependence. R11–r13 supplied signed rational transfer, finite chains and the earlier floor restricted to rational-only outputs. R14 introduced the prescribed-parent entry and same-field ideal cleanup. R15 optimizes the resulting family and changes the witness. The reviewer's weighted-variance and thin-pair notes explain which signed, weighted moment the inherited proof needs. [T1](../rb-t1-audit/RESULT.md) · [T2](../rb-t2-audit/RESULT.md) · [T3](../rb-t3-audit/RESULT.md) · [Corrected KeyBreak verdict](../committee-keybreak/VERDICT.md) · [Weighted-variance review](unpublished:FOLLOW-G10.md) · [Search inventory](unpublished:SEARCH.md)

The folder-only instruction keeps the two notes here. No shared library note IDs were created. Both anchors passed exact quote checking on primary page ID **eb0cfba39f09d5218bbdaa59c0b114cd27d39cb59cad6d053be7ee00e41f91db**.

| Kind | Primary anchor | Local note |
|---|---|---|
| Prior work | “There is no coefficient-root condition at p.” Offset 270475. [KeyBreak p. 108](https://crypto.sjtu.edu.cn/factoring.pdf#page=108) | rb-pair-audit-r15 uses G.18 at a fixed rational parent and r14's extra admissible root at the ideal prime. The entry variance pays both prime debits. |
| Verdict | “We keep every occurrence with its multiplicity.” Offset 211620. [KeyBreak p. 86](https://crypto.sjtu.edu.cn/factoring.pdf#page=86) | rb-pair-audit-r15 establishes the fixed upper coefficient 998195229059003/500000000000000 under the stated premises and confirms (26) for this charged family. The 147 levels change the request count by a fixed polynomial factor in bit length. |

