ESTABLISHED under RH, Dirichlet GRH, and the corrected KeyBreak and short-probe results used in r07. The fixed 128-band program has expected bit-cost coefficient **2169/1000** for complete factorization. All 128 private screens attain this upper bound. The gain over the r07 fixed witness is exactly **0.079355020065373**.

The cheaper elliptic-curve test can miss some primes. Each private band still retains enough primes to build both coordinates of a successful row. Failed tests also fit the budget. The public descent keeps its uniform genus-two test. [Frozen submission, §12](unpublished:supplement.pdf) · [Independent calculations](audit.out)

| Largest charges | Coefficient |
|---|---:|
| Private screens, stages 1 through 128 | **2.169000000000** |
| Products and verified root, submitted upper bound | 2.168583785148 |
| Near-base raw draws | 2.168116204844 |
| All initial shape draws | 2.163246484375 |
| Top public recognition | 2.159885890886 |

Decimals are rounded. The exact gap to the second distinct ledger value is $13022203190587/31287214080000000$. Its rank depends on the arithmetic bound. Using $3^{200}<2^{317}$ in the same Karatsuba proof gives a product/root upper bound of $2.585b=2.164397329964\ldots$. Near-base raw draws then rank second. Both rankings give the same theorem. [Independent script](audit.py) · [All rows and margins](audit.out)

For each fixed integer $N\ge2$, the algorithm returns its prime factors with multiplicities and terminates on every tape. Its expected bit cost over its own randomness is at most $\exp((2.169+o(1))\Lambda)$, where $\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}$. The estimate is asymptotic in the input size. The practical crossover and the optimal coefficient remain open.

## Page rulings

I compared the frozen TeX to the independently audited r07 snapshot. The changes are the opening claim and §12 with its references. I built the 27-page supplement twice in a network-isolated sandbox. The first column gives its printed pages. KeyBreak references use printed pages in the primary PDF. [Compiled supplement](unpublished:supplement.pdf) · [KeyBreak primary](https://crypto.sjtu.edu.cn/factoring.pdf) · [Independent r07 audit](../rb-pair-audit-r07/RESULT.md)

| Pages | New step | Ruling and source |
|---|---|---|
| 1, 2–23 before §12 | New headline and inherited base | PROVED under the stated inputs. The unchanged §§1–11 include the tagged paths, revised diagonal, short probes and staged arithmetic. The r07 optimization is unnecessary for the new upper bound. [r05](../rb-pair-audit-r05/RESULT.md) · [r06](../rb-pair-audit-r06/RESULT.md) |
| 23 | Smooth orders with one factor of two in a long window | PROVED. Apply the RH theorem twice with the same cutoff. The interval lengths and local density ratio justify subtraction. [Younis Thm. 1.3](https://arxiv.org/pdf/2409.05761v1#page=3) · [KeyBreak H.6–H.8](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) |
| 23–24 | Transfer to the Hasse window outside exceptional primes | PROVED. Both horizontal joins, the tails, the squared integral and the conversion from real to prime centers have slack. [Younis Lemma 2.4](https://arxiv.org/pdf/2409.05761v1#page=11) · [RH extension §7.1](https://arxiv.org/pdf/2409.05761v1#page=26) |
| 24 | Convert ordinary traces to models and sampled points | PROVED. Lenstra's weighted count includes the primitive discriminant term even when the conductor exceeds one. Each affine point has one preimage triple on its model. [Lenstra §§1.4–1.6, pp. 653–656](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=6) |
| 24–25 | Odd scalar, verified split, confidence, work and one-screen infimum | PROVED. Gcd branches preserve the reductions even at repeated prime factors. The trial surplus pays for a full compressed factor tree. [KeyBreak H.13–H.14](https://crypto.sjtu.edu.cn/factoring.pdf#page=131) |
| 25–26 | Private supply, upper bound on arrivals, coupling of missed lists | PROVED. Use the same restricted set on both sides for supply and all band primes for arrivals. Couple only errors on counted shapes. [KeyBreak H.18–H.20](https://crypto.sjtu.edu.cn/factoring.pdf#page=134) · [Staged proof §§3–6](../../paper/paper.tex) |
| 26 | Set 128 masses, retune the common field and price the calls | ROUTINE, derived below. Strict margins hold at the moving last level and in the smallest first band. [KeyBreak G.3–G.55](https://crypto.sjtu.edu.cn/factoring.pdf#page=105) · [Field and sampling guards](https://crypto.sjtu.edu.cn/factoring.pdf#page=122) |
| 26 | Completion, multiplicities and fixed-input expectation | PROVED. The public square is verified before the first use of the retained roots. Failed epochs have bounded work. [KeyBreak E.5](https://crypto.sjtu.edu.cn/factoring.pdf#page=92) · [H.8–H.9](https://crypto.sjtu.edu.cn/factoring.pdf#page=140) |
| 26–27 | Finite examples, scope, references | ROUTINE. Counts reproduced below. GAP for the sharp full-program infimum and optimality over other screens. Neither is needed for 2.169. |

## Smooth orders at prime centers

Fix one dyadic cell $(X,2X]$, $t_X=\sqrt{\log X\log\log X}$ and $y=\exp(3t_X/4)$. Keep this $y$ throughout. Inside the long bump of relative width $\Delta=X^{-1/4}$, count on the subinterval where its weight is bounded below. After division by two or four, its length is still $\asymp X^{3/4}$. Younis's Theorem 1.3 applies with $\theta=7/10$. The saddle tends to one and the relative error tends to zero uniformly. Applied at length equal to the starting point, it gives $\Psi(2v,y)/\Psi(v,y)=2+o(1)$. Thus the multiples of four account for $(1/2+o(1))$ of the even smooth numbers before subtraction. The global estimate gives $u\log u=(2/3+o(1))t_X$ uniformly for $v\asymp X$. The normalized long count is at least $r_X=\exp(-(2/3+o(1))t_X)$. This is the parity argument of H.6–H.8 at a different scale. [Younis pp. 3–4](https://arxiv.org/pdf/2409.05761v1#page=3) · [KeyBreak pp. 129–130](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

For short width $\delta=X^{-1/2}/64$, the Dirichlet series is $F(s)=2^{-s}(1-2^{-s})\zeta(s,y)$. Mellin inversion of the normalized bump gives kernel $K_a(s)=\int\psi(v)e^{asv}dv$ and factor $x^{s-1}$. Put $\beta=1+1/\log X$, $\sigma=3/5$, $T_0=X^{1/20}$. In Younis's Lemma 2.4 take $\eta=1/2$ and small fixed $\epsilon<1/100$. The required open rectangle excludes the critical line. The permitted right endpoint exceeds $\beta$. The lower height bound is at most $X^{o(1)}$, since $y=X^{o(1)}$, and $y^{\epsilon/2}$ dominates every fixed power of $\log X$. In the proof, the pole term is $O(y^{1-\sigma}/T_0)=X^{-1/20+o(1)}$. These checks give the §7.1 extension here for $T_0\le |t|\le X$. The ratio of Euler products is $O(X^{\epsilon(\beta-v)})$ at $v+it$. The absolute Euler product on the right edge is $O(\log X)$. Hence $|F(v+it)|\ll X^{1/50}$ throughout the shift. [Younis pp. 11–12 and 26–27](https://arxiv.org/pdf/2409.05761v1#page=11)

The low integral of the difference costs $O(X^{-3/20}\log X)$ since $|K_\delta-K_\Delta|\ll\Delta(1+|t|)$. The inner joins cost $O(X^{-9/50})$ each. Eight integrations by parts give $K_a\ll(1+a|t|)^{-8}$. The outer joins cost $O(X^{-4+1/50})$ each, and the right-line tails $O(X^{-3}\log X)$. The finite Euler product has no poles on the strip. On the shifted line Plancherel in $\log x$ gives squared error bounded by
$$
X^{2(3/5-1)+2/50}O(\delta^{-1}+\Delta^{-1})=O(X^{-13/50}).
$$
The low integral and connector bounds must also be squared. The combined squared error on $[X,3X]$, with measure $dx/x$, is $O(X^{-1/5})$.

The ordinary length on which the short count falls below $r_X/2$ is $O(X^{4/5}/r_X^2)=O(X^{5/6})$. Each discarded integer center consumes a disjoint unit interval. For any surviving prime $p$, take a good $x\in[p,p+1)$. The window $(xe^\delta,xe^{2\delta})$ starts above $p+2$ and ends below $p+\sqrt p/2$ eventually, uniformly for $X<p\le2X$. Its count is at least $\delta x r_X/2$ since the bump is at most one. This proves (6), including its uniform exponent. No prime count on an interval of length $\sqrt p$ enters this transfer.

## From a trace to a verified split

Each selected order $h$ gives a nonzero ordinary trace $t=p+1-h$, with $D=t^2-4p<0$ and $|D|\asymp p$. Lenstra counts each isomorphism class with weight $1/|\mathrm{Aut}|$. Multiplication by $p-1$ counts its short models. Write $D=f_0^2D_0$ with $D_0$ fundamental. Retaining the primitive forms of discriminant $D$ gives weighted mass at least
$$
\frac{\sqrt{|D|}}{2\pi}L(1,\chi_{D_0})\prod_{\ell\mid f_0}(1-\chi_{D_0}(\ell)/\ell).
$$
The product is $\gg1/\log(2p)$ by the Mertens product. Partial summation of the GRH prime-power sum $O(\sqrt v\log^2(2|D_0|v))$ bounds the tail of $\log L(1,\chi_{D_0})$ past $V=\log^8(3p)$ by $O(V^{-1/2}\log^2(2pV))$. Higher prime powers in the initial segment cost $O(1)$, and the prime harmonic sum is at most $\log\log V+O(1)$. Hence $L(1,\chi_{D_0})\gg1/\log\log(3p)$. This supplies $\gg p^{3/2}/\log^2 p$ models **per order**, including the conductor and the extra units at fundamental discriminants $-3,-4$. [Lenstra §§1.3–1.7](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=6)

After three words pass the range test, $A,x_0,y_0$ are uniform modulo the composite $a$. They determine $B=y_0^2-x_0^3-Ax_0$. Each model contributes exactly $h-1\asymp p$ triples modulo $p$. Sum the disjoint order fibres from (6) and divide by $p^3$. The resulting useful-curve probability is at least $\exp(-(2/3+o(1))t_X)$. The range event costs at most eight in inverse probability.

For cutoff $Y$, H.3's bit-length ceilings give $k_Y\log 2\ge t_Y$ eventually and $k_Y\log 2\sim t_Y$. Thus $z=2^{\lceil3k_Y/4\rceil}\ge y$ in every assigned cell. The H.13 odd scalar includes every odd prime power required by $h/2<16a^2$. Its image on the selected group is the subgroup of order two. Of the affine points, $h/2-1$ map to the identity and $h/2$ to its other point. Fix the triple at another prime $q\mid a$. CRT preserves uniformity modulo $p$, even for nonsquarefree $a$. A singular $q$ already exposes a divisor. At a nonsingular $q$ the final identity status is fixed. The opposite outcome at $p$ has conditional probability at least $1/3$ eventually. [KeyBreak pp. 129–132](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

In affine addition a proper gcd of the $x$-difference returns a divisor. A unit permits the chord. At equal $x$, zero $y$-sum gives infinity. A unit $y$-sum forces the two $y$'s equal by the curve equation, so $2y$ is invertible for the tangent. The remaining case again reveals a proper gcd. By induction every surviving point reduces to the field result at each prime. A single output cannot be finite at one component and infinity at another. Differing final statuses therefore force a split.

Every node containing a required prime has success probability at least $2^{-(2/3+o(1))k_Y}$ per fresh trial. The trial exponent $17/25$ exceeds $2/3$ by $1/75$. Its conditional exhaustion probability is at most $e^{-64L_c}$ eventually. Verify primes and powers and continue both sides of a split. Any missed required prime belongs to an exhausted node. The compressed tree bounds the probability of any miss by $2n e^{-64L_c}$ per coordinate, where $n=\operatorname{bit}(N)$. Other branches can contain arbitrary primes.

Trial division and scanning up to $z$ cost $z\operatorname{poly}(n)$. Apply the scalar one prime power at a time. Each has $O(n)$ bits and takes $O(n)$ additions on residues of at most $n$ bits. Scanning the indices with deterministic primality tests also fits. Including failed nodes, the budget is $z\,2^{\lceil17k_Y/25\rceil}L_c\operatorname{poly}(n)$. For $Y=M^{z_h+o(1)}$, $t_Y/\Lambda\to\sqrt{2z_h/(3\kappa)}=w_h$. The price is $1.43w_h$. For cutoff $\exp(\lambda t_X)$ the same proof allows every fixed trial exponent above $1/(2\lambda)$. The infimum of these two prices together is $\sqrt2$. This optimization concerns the single screen.

## Private supply, arrivals and the field

Each complete dyadic private cell contains $\asymp X/\log X$ primes. The field supplies three quarters good among its unit primes. Subtract $O(X^{5/6})$ exceptions and $O(n+\sum k_h)$ divisors of the input or previous selections. Half the primes still survive uniformly because the smallest $X$ is a fixed positive power of $M$. The H.20 ordered prime choices lose just a constant factor per slot. Replacing 128 by 1024 in the shape budget adds $O(\sum k_h)=O(d)=o(\Lambda)$ to its logarithm.

Take the same surviving product set of size $U$ on both sides. Cauchy–Schwarz gives at least $U^2/I$ same-class pairs, where $I=2^{\omega(N)}$. With coordinates bounded by $X_0=\sqrt N/4$, the pairs sharing a prime number at most $O((\sum k_h)X_0U/Z_{1,-})$. The log of $Z_{1,-}$ dominates both $\log I=O(d^2)$ on the rough input and $\log(X_0/U)=O(\Lambda)$. Coprime pairs give distinct short ratios, each with $I$ private antecedents. This proves lower supply without a character estimate for the elliptic-curve subset. [KeyBreak pp. 134–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=134) · [Staged proof §3](../../paper/paper.tex)

Every passed stage certifies distinct divisors of both coordinates in the **full** prescribed bands. Reciprocal weights cost at most $1/k_j!$ per coordinate per completed band. The first full band's character estimate applies since $k_1E_1^{\rm priv}\asymp n$. A comparison process can repair omissions on counted shapes. Repairs still give true divisors, so the same cover and stopped caps hold. Fix the field and shape before giving the current call fresh coins. At its first discrepancy the conditional error is bounded as above. A union over at most $2mR_s$ private calls costs at most $2mR_s\,2n e^{-64L_c}$. Public H.3 failures have their separate H.32 budget. H.4 charges each algebraic opportunity before the test, including failed requests. The confidence input $L_c$ is a bit length of the conservative call cap and is polynomial in $n$. [Staged proof §§4–6](../../paper/paper.tex) · [KeyBreak H.15–H.17 and H.30–H.32](https://crypto.sjtu.edu.cn/factoring.pdf#page=133)

**ROUTINE field substitution.** Set $w_h=h(103/200)/128$, $z_h=3\kappa w_h^2/2$, $v_h=(1/2+1/12800)z_h$, $x_h=3v_h/5$, $f=255/256$, $\kappa=34/25$ and $H=v_{128}$. All 128 bands satisfy $\max(z_{h-1},v_h,x_h)<fz_h<z_h<\min(1,2v_h)$. The smallest checked gap is $541059/104857600000000$. This separates the private parent and prime denominator locally and absorbs rounding. For $E=e_i-e_B>0$ the next excess is $\lfloor .24E\rfloor$ and the width log is $\lceil ge_B+.51E\rceil$. Its margin over the child is at least $(g-1)e_B+.27E$, and the area margin over the parent is at least $(2g-1)e_B+.02E$. These include the last positive excess. The common Gaussian uses the largest top width. The raw height and three-root conditioning margins are $1/2-H>0.229$ and $2H-3x_{128}>0.054$. [KeyBreak pp. 104–110, 122–128](https://crypto.sjtu.edu.cn/factoring.pdf#page=104) · [Exact margins](audit.out)

Write $R=1/(3\kappa b)$ and $x=x_{128}$. The near, far and top point losses in $\Lambda$ units are bounded by
$$
a_N=\kappa g/3+(1+2H)R,\qquad a_F=\kappa(.51)/(3\cdot .24),\qquad a_T=5\kappa/9 .
$$
Add respectively $R,(1+.51x)R,R$ for the joint losses. Divide the actual algebraic endpoint log by the degree and child log. Its main ratio is $([g+(1+2H)/(b\kappa^2)]e_B+.51E)/(e_B+.24E)$. Its maximum is at $E=0$. Above $\lfloor\sqrt d\rfloor e_B$ it is at most $.51/.24+o(1)$ uniformly. Below that boundary the rational endpoint is $M^{1+o(1)}$, and public recognition costs $\exp(o(\Lambda))$ per call. Each top uses its own $v_h/x_h=5/3$. The near bounds dominate the other losses, with G.3 point and joint floor surpluses exceeding $0.920$ and $1.502$ after slack. [KeyBreak B.26–B.29](https://crypto.sjtu.edu.cn/factoring.pdf#page=45) · [G.25–G.28](https://crypto.sjtu.edu.cn/factoring.pdf#page=111)

At fixed boxes G.12 and G.17 save at least $0.3013$ and $0.1745$ in log-$M$ units before mesh and inverse densities. The rational variance on moving levels still saves more than $1.013\Lambda$ after the rational loss. For G.38 the endpoint versus period margin is $0.25086\ldots L+(153/640)dE$, where $L=d^2\operatorname{bit}(n)$ is in bits. For G.32 it is $1.01223\ldots L+.51dE$. Radius and division padding cost $O(d\operatorname{bit}(n)+E)=o(L+dE)$. The audited log pattern-count cost is $o(d\log Y_i)=o(L+dE)$, and $1000A\Lambda_d=o(L)$. The separate periods include the angle factor. These bounds justify reusing the signed-pair estimate and the corresponding rational population second moment. [KeyBreak pp. 106–117, 123–125](https://crypto.sjtu.edu.cn/factoring.pdf#page=106) · [T3 base audit](../rb-t3-audit/RESULT.md)

Let $J=a_N+R$, $\xi=10^{-5}$. The exact check gives $(2g-1)b-J-\xi=2\xi$. Spend $\xi/\kappa=1/136000$ in $\Lambda_d$ units and retain $\xi$ in $\Lambda$ units for the lower-order losses. Summing over a complete parent cell in its own box costs at most a logarithmic factor. Both its normalized mean and the ordinary mean exceed $D^{6A}$, where $D=\log N/\log\log N$, $A=(j+10)^3$, $j=O(\log D)$. The diagonal costs at most $5/\mu$. The thin fraction costs $O(D^C/K)$ and the nonthin residual costs $O(D^{-4A+C})$ in relative second moment. The r06 high-moment and second-moment estimates give the relative tail used in G.46–G.55. Apply that induction with the local weights and bad indicator of each tagged path, then Markov and a polynomial union over cells. This gives simultaneous supply on the original field draw. [KeyBreak pp. 118–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=118) · [r06 diagonal and propagation audit](../rb-pair-audit-r06/RESULT.md)

## Independent ledger and completion

Let $u_h=3w_h^2/2$ and $S_h=\sum_{j\ge h} A_j$, with $u_0=0$. Summing by parts gives $1=\sum(u_h-u_{h-1})S_h$. Substitute $S_h=3(c-b-\xi-1.43w_h)$ to solve for $b$, then recover every $A_h$ by differences. This gives $b=261965039136407/312872140800000$ and $A_{128}=7449472697809/4171628544000>0$. The other 127 masses equal $3(1.43)T/128>0$. Summing them back verifies each screen price $b+\xi+S_h/3+1.43w_h=c$. The term $S_h/3$ comes from the attempted-shape counts after both factorial rebates for each earlier stage. [Exact grid and charges](audit.out)

| Operation | Upper charge in units of $\Lambda$, decimals rounded |
|---|---:|
| Near, far, top raw calls, including rational tests at $B$ | 2.168116205, 2.117608138, 1.885594005 |
| Near, far, top algebraic recognition | 1.875388792, 2.078425961, 2.159885891 |
| Complete-tree admissions | $b+\xi$ |
| Initial trial division and field setup | $b$ |
| Short-probe construction | 0 |
| Retained signs and sparse sorting, each | $b$ |
| Expanded sign scan and dense assembly, each | $2b$ |
| Verified binary dependence | $5b/2=2.093227591841\ldots$ |
| Product expansion and integral-root check | $(1+\log_2 3)b<2.585b<2.59b$ |

The six search rows add $b+2\xi$ to the joint loss or to the point loss plus the algebraic recognition price. For recognition the child exponent upper bounds are $0,.24x,x$ in the leading coefficient. The genus-two price is $2.01\sqrt{2x'/(3\kappa)}$. The independent script encloses each nonzero radical from above on a $2^{-100}$ grid. Base recognition in a raw draw has subleading cost. [KeyBreak H.3–H.4](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) · [Exact public rows](audit.out)

The probes have $S^*=128(T^*)^3=\operatorname{poly}(n)$ **bits**. E.2 bounds the discriminant for every relevant quadratic extension. At both $2^{S^*}$ and $2^{S^*-1}$ the Lagarias–Odlyzko estimate meets the degree/discriminant threshold. The audited Cureton–Thorner strip bounds the possible real zero by $31/32$. The proposal acceptance, class detection and union over later choices of H.22–H.26 still hold. The construction charge $\operatorname{poly}(n)(1+S^*)^4$ is polynomial even on failed probes. H.27 charges $\operatorname{poly}(n) A_{\rm occ} t^*(1+S^*)^3$ at the stored points. Here $t^*=\operatorname{poly}(n)$. On expanded coordinates a streamed modular reduction scans the input once with polynomial cost per block, giving the conservative $2b$ row. [KeyBreak pp. 87–89, 98, 136–138](https://crypto.sjtu.edu.cn/factoring.pdf#page=136) · [Short-probe proof](../rb-probe/RESULT.md)

H.22 and H.30 give coefficient $b$ each for the column count $C$, retained occurrence cap $A_{\rm occ}$ with multiplicity, and expanded coefficient **bit length** $L_{\rm exp}$. The extra tree factor has log $O(j\log(n+2))=o(\Lambda)$. Merge sorting polynomial-bit labels costs $A_{\rm occ}\operatorname{poly}(n)$, since $\log A_{\rm occ}$ is polynomial in $n$. Dense assembly waits for completed rows and writes $O(C^2)$ entries. Fixed characteristic-two block multiplication with exponent below $5/2$ gives verified elimination in $C^{5/2}\operatorname{poly}(n)$, including rank deficiency, row transforms and permutations. Tags select search parameters. Parity columns use ordinary labels. Duplicate rows keep separate private records. [KeyBreak H.21–H.22 and H.30](https://crypto.sjtu.edu.cn/factoring.pdf#page=136) · [Staged arithmetic §9](../../paper/paper.tex)

Karatsuba charges $A_{\rm occ}(1+L_{\rm exp})^{\log_2 3}\operatorname{poly}(n)$ for partial products and clearing. The conjugate-height cap applies to the partial products as well as the final one. E.17 gives an integral power-basis root. Modulo two the defining polynomial is irreducible. After removing the common two-adic valuation, two roots of a unit at precision $l\ge3$ agree up to sign modulo $2^{l-1}$. Their sum and difference are even, one has valuation one and their product vanishes modulo $2^l$. Hence there are at most $2^{d+1}$ survivors and $2^d$ extensions per survivor. Digit lifting and exact squaring cost $2^{O(d)}(1+L_{\rm exp})^{1+\log_2 3}\operatorname{poly}(n)$, including on a false target. Since $d=o(\Lambda)$, this pays for the exponential bit length within the displayed bound. [KeyBreak E.17 and H.28–H.30](https://crypto.sjtu.edu.cn/factoring.pdf#page=139) · [Staged integral-root proof](../../paper/paper.tex)

Checks on coordinates, factor lists, row choice and the public square use released data and fresh coins. They preserve E.5's independent uniform private root fibres. At a preprocessed nonterminal input the first private gcd has proper-split probability $1-2^{1-\omega(N)}\ge1/2$ on public success. The field, row and probe events give an absolute positive conditional chance of progress per fresh epoch. Failed epochs are included in the geometric expectation. The persistent trial divisor advances after each failed epoch and eventually splits any remaining composite on every tape. Exact primality, power checks, verified splits and $O(n)$ recursion nodes account for multiplicities. [KeyBreak pp. 90–93, 140–144](https://crypto.sjtu.edu.cn/factoring.pdf#page=140)

## Finite checks, prior work and reproduction

The independent script checked 26,398 internal transitions on all 128 paths at bit length $2^{640}+37$. The six paths named in the submission have depths 201, 202, 205, 207, 208 and 208, totaling 1,231. All 128 tuple spans and centers fit at bit length $2^{12288}+37$. I also counted models by quadratic-residue multiplicities and compared them with automorphism-weighted reduced quadratic forms for 278 ordinary traces over 13 primes. All counts agreed exactly. Of these, 110 discriminants admit imprimitive forms. These checks exercise rounding, weights and conductor conventions. The probability estimates require the analytic proof. [Independent calculations](audit.py) · [Output](audit.out)

Both submitted scripts also passed separately in a network-isolated sandbox. Their replay counted 20,490 affine outcomes on 834 models, 7,756 composite-modulus cases including 2,668 opposite identity outcomes, and all eight prescribed splits involving orders 110 and 130. These figures concern the submitted code. No end-to-end factorization was timed. [Researcher replay](unpublished:ledger.out) · [Sol replay](unpublished:check-sol.out)

KeyBreak credits Kasper Nielsen's factoring-connection manuscripts. The staged 2.510 paper and design-B corrections supply the reciprocal cover, common field and arithmetic improvements. T1 (2.4829185…), T2 (2.4793983…), T3 r03 (7/3) and r04 (913/400) are earlier audited witnesses. R05–r07 supply tagged paths, short probes, the diagonal bound and signed-coordinate arithmetic. Lenstra's 1987 paper supplies the weighted ordinary trace count. Younis v1 supplies the RH long-window theorem and high-frequency lemma. Lenstra–Pomerance already used recognizable smooth inputs with a sparse exceptional prime set in 1992. Their Theorems 7.3–7.4 give a different screen budget with exponential factor $\exp(2(\log y)^{6/7})$. The audit makes no priority claim. [T1](../rb-t1-audit/RESULT.md) · [T2](../rb-t2-audit/RESULT.md) · [T3](../rb-t3-audit/RESULT.md) · [Design B](unpublished:RESULT.md) · [Lenstra–Pomerance p. 502](https://www.ams.org/journals/jams/1992-05-03/S0894-0347-1992-1137100-0/S0894-0347-1992-1137100-0.pdf#page=20) · [Search log and other hits](unpublished:SEARCH.md)

The KeyBreak PDF SHA-256 is 2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9. The frozen T3 TeX SHA-256 is 7de6f1b7c37744e9191f336563d812f57b910cf1f50601c2be20fac1684f515e. Run from this job folder on CPU 64 with the 6 GiB cap.

~~~sh
export OMP_NUM_THREADS=1
set -o pipefail
taskset -c 64 ../../swarm/capped.sh 6G r08-independent python3 -IB audit.py | diff - audit.out
taskset -c 64 ../../swarm/capped.sh 6G r08-tex bash compile.sh
taskset -c 64 ../../swarm/capped.sh 6G r08-tex bash compile.sh
taskset -c 64 pdfinfo build/supplement.pdf
taskset -c 64 bash replay-submitted.sh
taskset -c 64 sha256sum snapshot/work/T3/supplement.tex ../../factoring/F3/src-manuscript/sjtu.pdf
~~~

## Library notes

The folder-only instruction takes precedence over the shared-library write in COMMON.md. These two records are kept here. No shared note IDs were issued.

| Primary source | Finding for rb-pair-audit-r08 | Quote-checked anchor |
|---|---|---|
| [KeyBreak H.3](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) | ESTABLISHED, under RH, Dirichlet GRH and the corrected base, for the r08 private-screen variant at 2169/1000. Every private screen attains the upper charge. H.3 still supplies the public recognizer. | “Its accepting outputs are always correct, without any hypothesis.” |
| [Lenstra–Pomerance 1992, §7](https://www.ams.org/journals/jams/1992-05-03/S0894-0347-1992-1137100-0/S0894-0347-1992-1137100-0.pdf#page=20) | Theorems 7.3–7.4 already use a recognizable subset of primes for elliptic-curve recognition, with a sparse exceptional set and a different time bound. | “The following result provides an upper bound for the number of primes” |
