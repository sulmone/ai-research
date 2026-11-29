# Both workspace and uniformity close

One fully specified deterministic algorithm decides subgroup membership in the multiplicative group of a prime field. For a member, it returns the least nonnegative discrete logarithm. With \(b=\lceil\log_2 p\rceil\), it takes \(2^{O(b/\sqrt{\log b})}\) bit time and polynomial workspace. This deduction uses the published crossing and grouping results and the earlier prime-field reduction. It is independent of OpenAI D.1.

**Appendix B leaves its constant unspecified.** Splitting strings into logarithmic chunks also resolves this issue. The modified algorithm can use the fixed initial value \(x_0=18\) and measure the entries it constructs. The unknown constant affects the proof of the resource bounds only. Of the two proposed fallbacks, Mazor–Pass gives the better uniform rate. Its interpolation also fits polynomial space.

## What the paper says about the constant

After Theorem A, the authors write, “If the constant c of the pieces is not known explicitly, the theorem only says that such algorithms exist.” The proof of B ends with “if c is large enough.” Equation (46) introduces an unspecified additive constant in the partition estimate. Equation (56) retains an \(O(\log(2\lambda))\) error, and the table construction retains an unspecified polynomial exponent. The paper gives an algorithm for the pieces and proves an absolute bound. It gives no numerical choice of \(c\) covering Definition 7. [Theorem A qualification, lines 1708–1710](https://hexagonmath.org/2610.00577v1) · [Theorem B and (46), lines 1723–1741](https://hexagonmath.org/2610.00577v1) · [End of B, lines 1980–2015](https://hexagonmath.org/2610.00577v1)

Theorem A's printed schedule requires \(2^{x_0}\ge c+5\). The proof identifies \(x_0\) and the bit bound \(B_1\) as its uses of \(c\). Even its existence statement concerns a single machine with a fixed constant across input lengths. The stronger question here asks for a machine one can specify without knowing that integer. The following construction supplies one. [Theorem A, (40)](https://hexagonmath.org/2610.00577v1) · [End of A(b), lines 1667–1669](https://hexagonmath.org/2610.00577v1)

## The chunked clique recursion

Use base-two logarithms. Take \(s=N=2|E|=\Theta(b)\), the number of ports in the filter network. Choose \(t=\lceil\log(s+2)\rceil\) **once at the root**. Use (40) with \(x_0=18\). The integer exponents satisfy

\[
x_i=\log K_i=60\cdot2^i-6i-42,\quad g_i=2^{3i+18}K_i,\quad K_{i+1}=g_i^2,\quad \zeta_i=2^{-i-5}.
\]

Choose the largest \(j\) with \(K_j^{100}\le s\). Use exhaustive search if no level fits. The first excluded level is computable by integer comparisons. We have \(K_{i+1}\le K_i^{10}\), hence \(K_j>s^{1/1000}\), and \(j=O(\log\log s)\). At the root the existing whole-vertex packing in \(3K_j^8\) bins gives \(Q_{\rm top}=K_j^2w=O(s)\). Indeed the maximum bin load is at most the average plus \(D=O(s^{3/4})\), so all padded loads total \(O(s)\). Root grouping and entry evaluation cost \(O(K_j^8\log K_j+s/K_j+\log s)\) on the log-time scale. Integer unary weights start with polynomial bit length. [Filter packing proof](../gir/PROOF.md) · [Lemma 8(i)](https://hexagonmath.org/2610.00577v1)

**One level.** Write \(g=g_i, K=K_i\). The parent has \(g^2\) nodes, width \(w\ge1\), volume \(Q=g^4 w\), and \(r=\binom g2^2\le g^4/4\) rectangles. For each rectangle split all four strings at identical positions into \(m=\lceil w/t\rceil\) positive widths \(v\le t\). At each width use B's explicit (53)–(55). Truncate each directional factorization at \(2v\) bits by the indicator construction of Definition 1. For a fixed tuple of chunk labels, concatenate factor indices in each direction and multiply the corresponding factors. The product of the chunk denominators, raised to \(r\), is independent of the labels. Equation (34) gives exact division *after* summing the tuples. Different labels can use different orientations. For each entire tuple use one orientation for all rectangles. [Equations (33)–(36)](https://hexagonmath.org/2610.00577v1) · [Definition 7 and width truncation](https://hexagonmath.org/2610.00577v1)

Each directional width per rectangle is at most \(2w\). Their sum is at most \(4\rho w+c m\log(2t)\), with \(\rho=1/\sqrt2\). The log of the tuple count is at most \(cr m\log(2t)\). Set \(F=(Q/t+g^4)\log(2t)\), so both the total width error and the log count are \(O(F)\). Equation (35) bounds each pair load by \(g^2w=P/g\) for \(P=g^3w\). The smaller total is at most the average of the two totals, hence at most \(Q/g+\rho Q+O(F)\). Lemma 8(ii) applies with the fixed schedule. In fact \(K\mid g\), \(1/g\le\zeta_i\), and

\[
2\zeta_i^2 g/K=2^{i+9}\ >\ 120(\ln 2)2^i\ \ge\ \ln(2gK).
\]

The last inequality follows from \(2gK\le K_{i+1}\) and the formula for \(x_{i+1}\). The child width is computed from the actual total \(U\) as \(\max(1,\lceil(U+2\zeta_i Q)/K^2\rceil)\). Thus

\[
Q'\le(\rho+3\zeta_i)Q+O(F+K^2),\qquad
\rho+3\zeta_i\le 1/\sqrt2+3/32=0.8008567812\ldots<1.
\]

**Uniform volume bound.** The full coefficient of \(Q\) includes an extra \(C\log(2t)/t\). For all sufficiently large \(s\), that term is smaller than half the displayed contraction margin. Also \(K^2\le g^4=K_{i+1}^2\le s^{1/50}\). Consequently \(Q'\le qQ+C's^{1/50}\log(2t)\) for a fixed \(q<1\) at every level. Summing the geometric series gives \(Q=O(s)\) along **every** branch. The resulting threshold is used only to prove an asymptotic bound. The algorithm runs for every input size.

**Workspace and the other use of \(c\).** Construct the chunk tables by Appendix B's finite loops until they finish. Even enumerating all arguments of each factor, including its capped index, costs \(2^{O(t)}=s^{O(1)}\) bit operations and bits of storage. The number of relevant partition pairs, the table entries' bit lengths, and the loop bounds follow from lines 1944–2015. Only widths up to \(t\) occur. Use dynamic integers. If Lemma 8's interface requests a numerical \(B_1\), let \(H\ge1\) exceed the observed bit lengths of all values of the chunk pieces and their factors, including the trivial factorizations. The program can take

\[
B_1=1+gB+g^2mH,\qquad B'=1+\lceil 2Q/K\rceil+g^2 B_1.
\]

The node weight uses at most \(g\) parent entries. A pair factor uses at most \(g^2m\) chunk values. Thus \(B'\le g^3B+s^{O(1)}\) with a fixed additive polynomial throughout. Along a branch \(\prod_i g_i^3\le K_j^3\) since the parent log sizes decrease at least geometrically. Iteration keeps every \(B\) polynomial. A clique scalar has at most \(O(Q+g^2 B+1)\) bits by absolute summation. Partial tuple sums add at most \(O(F)\) bits to the largest absolute summand bound. The denominator has at most \(O(rm\max_{v\le t}\log(2d_v))\) bits. The tuple itself has \(O(F)\) bits using indices into label sets. Settings, groupings and offsets have polynomial length. A depth-first traversal keeps one main frame and at most one nested entry-evaluation frame per level. Equation (26) computes each entry by streaming settings and parent queries. No memoization is needed. [Table construction](https://hexagonmath.org/2610.00577v1) · [Merged entries, (26)](https://hexagonmath.org/2610.00577v1)

**Time.** With parent queries counted as unit operations, a child entry costs at most \(2^{2Q/K}\operatorname{poly}(s)\), including its parent query count. A tuple incurs at most \(K^g\operatorname{poly}(s)\) work to find its grouping. Generating an individual tuple, table access and arithmetic use polynomial bit time. Multiply the child time by its simulated query cost and the tuple count. Bound the additive grouping cost by multiplying by \(K^g\operatorname{poly}(s)\) as well. Put \(e_0=1/2\) and \(e_{i+1}=(\rho+3\zeta_i)e_i+3/K_i\). Then \(e_i\le1\) by induction. The base case enumerates \(2^{w\binom{K_0}{2}}\) assignments. In the induction, \(e_iQ'+2Q/K_i\le e_{i+1}Q+O(F+K_i^2)\). The unit-query log time is bounded by \(e_jQ_{\rm top}+O((j+1)R)\), where one can take

\[
R=(s/t+s^{1/50})\log(2t)+s^{1/50}\log s.
\]

This covers \(F\), rounding, \(g\log K\), and per-operation bit costs. With \(L=\log s\), its normalized accumulation is

\[
\frac{(j+1)R}{s/\sqrt L}
=O\!\left(\frac{(\log L)^2}{\sqrt L}+s^{-49/50}L^{3/2}\log L\right)=o(1).
\]

The same bound covers \(\sum_i F_i\). Dividing the recurrence for \(e_i\) by \(\rho^{i+1}\) gives multiplicative corrections \(1+3\zeta_i/\rho\) with bounded product. The additive corrections \(3/(K_i\rho^{i+1})\) are summable. Hence \(e_j=O(\rho^j)=O((\log K_j)^{-1/2})=O(L^{-1/2})\). Multiplying by the root oracle cost once completes the bit-time proof. All algorithm choices above use published formulas, actual data or integer comparisons. In particular this proof does **not** invoke Theorem A(b) with a choice of \(x_0\) that violates its printed hypothesis.

## Independent audit of the unchunked workspace argument

The finite-difference evaluator also works. For a product of \(d\) linear homogeneous forms, specify a target multiplicity vector \(q\) of total degree \(d\) and set unused variables to zero. Apply \(\prod_j\Delta_j^{q_j}\) at zero and divide by \(\prod_j q_j!\). Any other degree-\(d\) monomial has some exponent below its target and vanishes. This proves the coefficient formula in the prior proof, including repeated parts, which index distinguished factors.

For (47) enumerate multiplicities \(d_j\) of positive modes bounded by the source partition \(S\). The required negative multiplicities are \(f_j=T_j-S_j+d_j\) for target \(T\). Reject negative multiplicities and mismatched total degree. The total signed mode sum is then \(|S|-|T|=-r\). For each part \(n\) use the linear form with coefficients \(\binom{-k-1}{n-1}\) in signed-mode variables. Multiply the extracted coefficient by \(\prod_j j^{d_j}S_j!/(S_j-d_j)!\). This is exactly the derivative-first order in (47). Each enumeration of a subpartition, including each half of the difference grid, costs at most \(\sum_{w\le4h}p(w)=2^{O(\lambda)}\), with \(h=O(\lambda^2)\). The three enumerations multiply their counts. Only a fixed number of further loops over partitions and indices are needed for Lemma 10 and (54)–(55). Each product has \(O(h)\) polynomial-bit factors. Summing adds at most the log count to the absolute bit bound. A partition generator, one grid point and the accumulator therefore suffice in polynomial space and \(2^{O(\lambda)}\) bit time.

For the unchunked recursion (42) implies \(Q'\le C Q\) with an absolute \(C\), since \(\log(2w)=O(w)\). Thus even \(C^jO(s)\) is polynomial. The preceding \(\prod_i g_i^3\) argument applies to the inherited bit lengths. An enlarged constant in Definition 7(c) absorbs the streamed evaluator's time. This verifies the earlier unchunked workspace argument for a fixed admissible schedule. The explicit sharp algorithm above uses the chunked schedule. [Prior workspace proof](../gir/SPACE.md) · [Eq. (47)](https://hexagonmath.org/2610.00577v1) · [Lemma 10 and factorizations](https://hexagonmath.org/2610.00577v1)

## Mazor–Pass interpolation and the fallback rate

Let \(N\) count real reader incidences, one per port. Only binary wire equalities are readers. Keep the multiplier and other vertex tensors as unmarked integer weights. Placing every port of a vertex at the same full address makes that weight local to one color in every coordinate. Write \(H=g^u\) for the address count and \(L_R=\binom{2k}{k}\) for the RIR length, where \(u=2k\). Greedy packing gives load \(M\le N/H+D+1\) per address. Within each unordered pair type distribute readers cyclically over their \(H\) addresses. A fixed port address occurs in at most \(H\) types, with multiplicity at most two. Each ordered reader/port address pair then has load at most \(M/H+2H+2\). Rounding to RIR blocks gives total capacity \(O(N+HD+H^3+H^2L_R)\). This is \(O(N)\) when \(H,L_R\le N^{1/32}\). Each coordinate color holds \(O(N/g)\) bits. Equality-reader degree and locality apply throughout. [MP Remark 4](https://eccc.weizmann.ac.il/report/2026/347/) · [Placement and compatible slots](https://eccc.weizmann.ac.il/report/2026/347/) · [Earlier transfer](../d1-verification/RESULT.md)

**An explicit parameter rule.** Try dyadic \(\delta=1/g=2^{-d}\), \(d\ge2\), and integers \(k\ge1\) subject to \(g^{2k}\le N^{1/32}\) (test 32nd powers). From Theorem 8 compute \(q=\lfloor\delta k/4\rfloor\), the number of hint coordinates \(\ell=\sum_{v=0}^{k-q-1}\binom{2k}v\), and accept if \((2k+1)\ell\le (\delta/4)L_R\). Use the smallest passing \(\delta\), breaking ties by least \(k\). If none passes, enumerate the input. The scan is polynomial and \(L_R\le 2^{2k}\le H\). The paper's Chernoff bound \((2k+1)^2\exp(- (\delta/4)^2 k/2)\) ensures success with \(k=O(\delta^{-2}\log(1/\delta))\). For a dyadic \(\delta\) within a factor two above \(C\log\log N/\sqrt{\log N}\), sufficiently large fixed \(C\) makes \(\log H=O(\delta^{-2}\log^2(1/\delta))\le (\log N)/32\). Hence the finite scan eventually succeeds and picks a \(\delta\) no larger. Both hints occupy \(O(\delta N)\) bits each. [MP Theorem 8, hint lengths](https://eccc.weizmann.ac.il/report/2026/347/) · [Remark 9](https://eccc.weizmann.ac.il/report/2026/347/)

**Exact streaming.** For fixed advice, let \(P\) be the marked polynomial. Its degree in each variable is at most \(N\), and its total degree is at most \(u\delta N\). Thus each monomial has an exponent at most \(\kappa=\lfloor\delta N\rfloor\) somewhere. MP's \(M_a\), obtained by summing incidence subsets \(|J|\le\kappa\) at coordinate \(a\), is precisely \(P\) truncated there. To count each monomial once, apply the functional \(T(f)=\sum_{d>\kappa}[z^d]f\) to every earlier coordinate of \(M_a\). Evaluate the other coordinates at 1. A monomial survives exactly at its first low coordinate. This works coefficient by coefficient even with cancellation or several low coordinates. [MP (9)–(11)](https://eccc.weizmann.ac.il/report/2026/347/) · [Construction of the truncated sum](https://eccc.weizmann.ac.il/report/2026/347/)

At grid node \(v\in\{0,\ldots,N\}\), put \(A_v(z)=\prod_{w\ne v}(z-w)\) over the other nodes. Since \(A_v(v)=(-1)^{N-v}v!(N-v)!\), Lagrange gives

\[
N!\,T(f)=\sum_{v=0}^N W_v f(v),\qquad W_v=(-1)^{N-v}\binom Nv T(A_v).
\]

Build \(A_v\) one linear factor at a time using \(O(N)\) coefficients. Its coefficient 1-norm is at most \((N+1)!\). Each scaled weight has \(O(N\log(N+1))\) bits. With \(d=a-1\) earlier coordinates (1-based), stream their product grid. Multiply by the \(d\) integer weights and \((N!)^{u-d}\); every term now has the same denominator \((N!)^u\), with \(O(uN\log(N+1))\) bits. Evaluation at 1 needs no interpolation. Accumulate signed numerators, and divide exactly upon completion. The streamed grid requires \(O(u\log(N+1))\) index bits.

For one sample point, factor the local assignment sums by color as in §4.5. The hints and subset indices remain fixed during this evaluation. A decoder is a signed combination of at most \(2^k\) sums, each containing at most \(L_R\) bits or a bounded hint value. The uncollected representation is polynomial size. A marked term gains at most \(u\log(N+1)\) bits. Products over \(O(N)\) incidences and all vertex weights have polynomial bit length. Summing over assignments and other loops adds at most the log of their counts to the corresponding maximum absolute bounds. This also bounds partial sums. Cluster assignments, subset iterators, hints, weights and arithmetic therefore use polynomial space. The grid multiplies time by at most \((N+1)^u\operatorname{poly}(N)\). Its log is \(O((\log N)^2)\). Together with the two hints, subsets and cluster assignments the log time is

\[
O\big(\delta N+\delta N\log(e/\delta)+N/g+u\log(N+1)+\log N\big)
=O\!\left(\frac{N(\log\log N)^2}{\sqrt{\log N}}\right).
\]

This fallback improves on the eight-square exponent \(O(b/(\log b)^{\log_2(12/11)})\). The ratio of the MP rate function to the eight-square rate function tends to zero. [MP decoder and (12)](https://eccc.weizmann.ac.il/report/2026/347/) · [Eight-square exponent](https://hexagonmath.org/2610.00577v1)

## Prime-field output, tests and source trail

The prior reduction evaluates the integer network for the restricted sum of \(h^j a^{-ij}\), with \(0\le j<p-1\). The geometric sum gives \(-1\) modulo \(p\) for each matching exponent and zero otherwise. Negating the residue recovers the count because there are at most \(p-1\) candidates. If the full count is positive, dividing \(p-1\) by that count gives the base order. Restricting to indices below the order and testing one bit at a time recovers the least logarithm. There are at most \(b+1\) sequential scalar contractions. The deterministic bounds follow with the same workspace for each. The existing construction uses Liu–Zhang–Ren's parsimonious multiplier. The geometric filter has the Wells–Meletiou antecedents recorded in the original audit. [Filter and antecedents](../filter/RESULT.md) · [Multiplier, Lemma 2.3](https://eprint.iacr.org/2026/3020) · [Weighted reduction](../gir/PROOF.md)

**Numerical evidence.** I copied the original checker and extended it. It compares 6,859 matrix entries with (O2), checks 144 row/column pieces and 256 two-chunk numerators, and verifies the exact first-excluded schedule level at, immediately below, and immediately above eight boundaries through \(j=64\). At \(s=2^{1800}\), \(K_0\) is admitted and \(K_1\) exceeds the cutoff. At \(2^{7200}\) the first recursive level is admitted. At \(2^{18600}\) there are two recursive levels. The normalized unit-constant \((j+1)R\) values at these three boundaries are 0.2783, 0.3256 and 0.3340. They reach \(1.52\cdot10^{-8}\) at the sampled \(j=64\) boundary. These figures illustrate the formula; the little-o result follows from the limit above.

For the large-width tests PARI evaluates individual partition numbers to find the first \(h\) with \(p(h)\ge2^t\). By symmetry take labels \(z\in[0,2h]\). On each of 32 covering intervals \([a,b]\), bound the two term counts by \((2h+1)p(2h+b)\) and \((2h+1)p(2h-a)\). Round their base-two logs up, cap each at \(2t\), then take the worst summed width. This bounds **all** labels. With \(Q_{\rm top}=s\), bound the total directional width for any string of length at most \(w\) by the full-chunk bound times \(\lfloor w/t\rfloor\) plus \(4\min(w,t-1)\). Applying (35)–(36) and rounding child widths gives the following volume envelopes. Each ratio is relative to the preceding **upper envelope**. [Checker](../../../../code/bilinear/audits/space-uniform/check_space.py) · [Complete output](../../../../code/bilinear/audits/space-uniform/EXPECTED-check_space.txt)

| \(\log_2 s\) | Chunk width \(t\) | Exact \(h\) | Upper bound on full-chunk summed width | Successive volume ratios, rounded |
|---:|---:|---:|---:|---|
| 7,199 | 7,200 | 3,811,331 | 20,588 | base only |
| 7,200 | 7,201 | 3,812,387 | 20,591 | 0.777366 |
| 18,600 | 18,601 | 25,339,204 | 53,093 | 0.744827, 0.776077 |

The MP checker verifies 481 exact univariate moments through degree 64 and 42 first-low coordinate sums against direct monomial enumeration, including signed coefficients and endpoint cutoffs. It also checks the varying-parameter hint, address and grid inequalities in log coordinates at \(\log_2\log_2 N=40,64,100,160\). The large-size tests evaluate bounds. They do not run a full clique or GIR contraction at those sizes. This is a paper proof with finite arithmetic checks. A machine-checked proof of the complete DLP composition remains open.

The prior committee accepted the time transfer. Fable requested an independent workspace replay and Carbon flagged the constant. The finite-difference and chunk proposals came from the two earlier jobs. The fixed-18 schedule with observed bit bounds and its independent error analysis are the uniformity deduction in this job. [Fable](../../committee/eth-dlp-rebuild-1129/r1/fable.md) · [Carbon](../../committee/eth-dlp-rebuild-1129/r1/carbon.md) · [Astra](../../committee/eth-dlp-rebuild-1129/r1/astra.md) · [Earlier chunk argument](../d1-verification/RESULT.md) · [Earlier streamed operator](../gir/SPACE.md) · [Search ledger](SEARCH.md)

## Reproduction

Run in this folder with Python 3 and PARI/GP on PATH. The source hashes cover both paper texts and the original checker.

```bash
sha256sum -c SOURCE-SHA256
(ulimit -v 6291456 && OMP_NUM_THREADS=1 taskset -c 74,75 python3 -IBu check_space.py)
```

## Library notes

The job restricts writes to this folder. The findings and quoted source locations are recorded here. No shared note IDs.
