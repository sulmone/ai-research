ESTABLISHED under RH, Dirichlet GRH, the corrected KeyBreak estimates, and the r09 short-probe premise. **Round 44 gives an expected bit-cost coefficient of \(19431417/10^7=1.9431417\)** for complete factorization of each fixed input. It improves r43 by exactly \(83/10^7\). The 38 auxiliary ideal searches and the rational entry tie at that coefficient. The second residual timer comes closest, with \(0.00000008389162\) of headroom, rounded. [Independent calculation](audit.py) · [Ranked charges and exact margins](audit.out)

**The stated two-timer cost model also excludes \(3886273/2000000=1.9431365\).** Two exact interval covers independently bound the total size the tests can certify below the required value of one. This leaves \(13/2500000=0.0000052\) between the exclusion and the witness. The exact infimum in this class and the separate split claim for original Variant B at \(382107/200000\) remain open. Page 164 has a wrong equation reference. The derivation below supplies the missing pointer. [Frozen §49](unpublished:supplement.pdf)

For \(N\ge2\), set \(\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}\) asymptotically and write \(L[t]=\exp((t+o(1))\Lambda)\). The program returns verified prime factors with multiplicities and terminates on every tape. The \(L[1.9431417]\) bound takes expectation over the program's tape for the given input. The result is an asymptotic proof. No end-to-end runtime or effective crossover was measured.

## Rulings by printed page

The frozen supplement compiles to 164 pages. The TeX diff against the audited r43 snapshot has two hunks, the date and headline on page 1 and the addition of §49 before the references. Earlier sections remain the premises for the new parameter transfer. The independent arithmetic uses the parameter definitions, with separate comparisons to both submitted r44 entry points. [R43 audit](../rb-pair-audit-r43/RESULT.md) · [Frozen source](../../frozen/supplement-r44.tex)

| Supplement page | New step and ruling | Primary evidence or antecedent |
|---|---|---|
| 1 | **PROVED.** The upper and lower headlines follow under their respective premises. | [KeyBreak H.8–H.9, pp. 140–144](https://crypto.sjtu.edu.cn/factoring.pdf#page=140) and the exact certificates below. |
| 162 | **ROUTINE.** The new degree, rounded grid, single and double area debits, density floors and separate-period margins satisfy the inequalities below. **PROVED.** The two extra levels preserve supply and confidence. The r43 rectangle, timers, public dependence and private fibre give the fixed-input conclusion. | [G.14–G.17, pp. 107–108](https://crypto.sjtu.edu.cn/factoring.pdf#page=107) · [G.25–G.55, pp. 111–122](https://crypto.sjtu.edu.cn/factoring.pdf#page=111) · [E.5, pp. 92–93](https://crypto.sjtu.edu.cn/factoring.pdf#page=92) · [H.3–H.5, pp. 129–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) |
| 162–163 | **PROVED.** Charging each test before its rebate gives (120), including interleaved ordinary groups and mixed-scale terminal groups. The first peak and the last completion give (121)–(122). | New inequalities in §49. [Pre-test prices in (116)](../../frozen/supplement-r44.tex#L11798) · [Staged integral in §7](../../paper/paper.tex#L479) |
| 164 | **ROUTINE, with citation correction.** The old field inequalities, cutoff-one case and rational cover give the uniform exclusion. **PROVED.** Increasing a smaller self-priced budget and its timer together preserves feasibility. **GAP** remains for the exact infimum and original Variant B. | [Old field elimination, §16](../../frozen/supplement-r44.tex#L3257) · [Lowest active box, §23](../../frozen/supplement-r44.tex#L4946) |

## Upper witness and field estimates

Use \(b=.85058,\ \kappa=1.00508,\ T=.73778,\ \xi=10^{-8}\) and \(v=2^{20}\). Put \(J=C_+-b-2\xi\). The auxiliary degree coefficient is \(k=4/(3bJ)=2500000000000/1742458338327\). Its rational price is \(R=1/(3kb)=J/4\). For child \(y\), use \(g=3((J-R)y-R)/k\). The point price from the actual \(M_a\sigma_a V^{d_a}\) reference is \((kg/3+R)/y=3J/4\). Here \(\log\sigma_a=o(\log M_a)\), and dividing an endpoint by a parent costs \(O(e_B)\) bits at these fixed cutoffs. The rational endpoint \(M_aV/8\), divided by the demand at entry, gives the same \(R\) to leading order. [KeyBreak B.26–B.28](https://crypto.sjtu.edu.cn/factoring.pdf#page=45) · [G.25–G.28](https://crypto.sjtu.edu.cn/factoring.pdf#page=111)

Starting at \(y=1\), the next parent is the largest \(10^{-12}\)-grid point at most both \(g-\xi\) and \(2g-(J+3\xi)/b\), clipped at \(v\). Parent 1 is \(100000160939/10^{11}\). Parent 37 is \(44746849631076997/62500000000<v\). Parent 38 first reaches \(v\). Every child-to-parent step strictly increases. The entry reuses \(y=v\). All 39 raw allowances therefore equal \(b+2\xi+R+3J/4=C_+\). This tie concerns the published upper allowances. [All 39 widths, debits and prices](audit.out)

At an ideal box with parent ceiling \(h\), the own rational-good mean supplies a lower bound proportional to \(V^2\rho c_i(\ell)/(\ell\log V)\). First replace its inverse on the good event by the deterministic upper bound. Then fix the child root and sum over a complete dyadic parent band. Each eligible point determines its parent slope when its denominator is a unit there. G.28 gives \(c_i(q\ell)/\ell\) per point. B.27–B.28 control the change of saddle within the band. The prime count cancels the parent's \(1/\ell\) to logarithmic loss. On incoming failure use the matching, admissible-root G.14 second moment. On success truncate the positive sum before integrating against the bad-child indicator, as in G.50–G.52. Thus the ideal debit is \(h\). At rational entry one numerical demand is fixed. A distinct child gives the \(pq/V^2\) term and debit \(2v\). At \(p=q\), the rational slope and \(F(r_0,Q)=N\) force a unit value modulo \(p\) on a hard input, so that incidence is empty. [Primary G.39–G.55](https://crypto.sjtu.edu.cn/factoring.pdf#page=118) · [Fixed-entry audit](../rb-pair-audit-r18/RESULT.md)

| Uniform check over 39 boxes | Independent lower bound |
|---|---:|
| \((2g-\mathrm{debit})b-J-2\xi\) | \(15625018325853291128675731171/1562500000000000000000000000000000000>\xi\), at ideal level 10 |
| Rational variance surplus \((2g-\mathrm{debit})b-R\) | \(>0.8194\) |
| G.32 endpoint surplus \(gb/k\) | \(>0.67716\) |
| G.38 separate-period surplus \([15(1+gbk^2)-33]/(32k^3)\) | \(>0.12696\) |
| Width minus largest single parent | \(>10^{-8}\) |
| Radius, point-floor and joint-floor surpluses | \(>5.1657,\ >1.2466,\ >1.8965\), respectively |

The two period coefficients multiply \(d_a^2\operatorname{bit}(n)\), with \(n=\operatorname{bit}(N)\). Both the separate period and its angle-adjusted version have log at most \(\log M_a+O(e_B)\). The lower endpoint gains \(d_a\log V\). Parent, angular, mesh and fixed-radius losses, and the G.29–G.38 pattern counts, have log \(o(d_a^2\operatorname{bit}(n))\) at these fixed boxes. The rational population and absolute-mean margins instead multiply \(\Lambda\). The mesh and polynomial factors charged there have log \(o(\Lambda)\). The positive mean exponent pays \(D^{6A}\), where \(D=\log N/\log\log N\) and \(A=(j_{\rm old}+38+O(1))^3\). This retains the diagonal bound, the signed thin-pair estimate and the corrected complete-band moments. Iterating 38 levels adds only a fixed power of \(D\) to the propagation loss. [KeyBreak pp. 112–125](https://crypto.sjtu.edu.cn/factoring.pdf#page=112) · [R06 diagonal audit](../rb-pair-audit-r06/RESULT.md) · [Signed thin-pair review](unpublished:G10-THIN-REVIEW.md)

The old near box retains exactly \(\xi\) of mean surplus after its two allowances. Its moving area and width-to-child gaps have positive slopes .02 and .19. The old top G.17 margin is \(0.00000351255\ldots\) in log-\(M\) units. The local three-root margin is \(0.14059864\ldots\). The least individual top area margin is \(z_m/(50m^3)>0\) on the fixed grid. The augmented moment cushion costs \(O(A^2d\operatorname{bit}(n))=o(\log M)\) on the old side and is absorbed by \(4\lfloor\sqrt{d_a}\rfloor e_B\) on the auxiliary side. I also checked the integer widths, period/endpoint inequalities, area, point losses and root cushion at \(n=2^{800}+37\). The maximum old depth there is 327 and the moment parameter is 53,582,633. This finite check illustrates field geometry. Eventual private tuple fit follows separately from the r43 fixed-grid count. [Exact check](audit.py) · [KeyBreak H.1–H.2](https://crypto.sjtu.edu.cn/factoring.pdf#page=126)

## Stopped work, verification and bit costs

The rectangle still has \(X_1X_2\le N/16\). Its public lattice has scaled determinant \(NX_1X_2>2(X_1X_2)^2\), so it recovers the counted positive primitive pair uniquely up to the fixed sign. On hard inputs \(I=2^{\omega(N)}=\exp(O(d))=L[o(1)]\). The H.18–H.20 central tuples use the same allocations and group counts. I find \(3P/\kappa-1/z_m=2.04251305\ldots>2\) for total factorial charge \(P\). After both elliptic deletions, the nonprincipal character means have magnitude at most \(5/11+o(1)\). Subtract the unconditional collision probability on the joint ordered tuples, including equal labels across the terminal lists. The resulting \(1/(2I)\) supply fraction has its \(I\) canceled by the private roots of each recovered square ratio. [KeyBreak §5.1](https://crypto.sjtu.edu.cn/factoring.pdf#page=16) · [H.18–H.21](https://crypto.sjtu.edu.cn/factoring.pdf#page=134) · [R42 marking correction](../rb-pair-audit-r42/RESULT.md) · [R43 transfer](../rb-pair-audit-r43/RESULT.md)

For a certified prefix with distinct divisor products \(D_1,D_2\), count at most \(\lfloor X_1/D_1\rfloor\lfloor X_2/D_2\rfloor\) pairs. Sum over divisor sets using \((\sum 1/p)^k/k!\) per verified group. Multiplying by \(I\) bounds arrivals even on rejected pairs or unfavourable fields. A size gate alone earns zero. Compare with the process extended through all \(R_s=32(C_{\rm col}+1)P'\) blocks, where \(\log P'=(P+o(1))\Lambda\). Markov at each invocation cap, with allowance \(\xi\), gives \(o(1)\) overflow over the fixed mesh. The same argument applies when missed tests are corrected, since credited divisors still divide the input. [Stopped quota (116)](../../frozen/supplement-r44.tex#L11814)

I summed the exact lower allocations over \(1,\ldots,198236\) and \(205103,\ldots,259158\). With \(\Delta=T/2^{18}\) and \(e=1.414214\Delta\), side \(j\) has \(\mu_j=s_j-(9/2)e\Delta^2\sum i^2\) and terminal rebate \(r_j=2\mu_j/(9T^2)\). The timer ceiling numerators are 435971433 and 569953169 over \(2^{30}\). Integer cubing verifies both adjacent endpoints for each share. Each residual passes exact division and the gate \(1\le x\le N^{\mu_j}\) before its call. Each call uses the fixed r42 factorizer at multiplier \(a=1.94326>1.94325\). Monotonicity above a fixed threshold and a finite maximum below it give timeout probability at most \(1/2\) for each fresh slice, uniformly over gated inputs eventually. With at most \(n\) slices per residual, the exhaustion union is at most \(2R_s2^{-n}=o(1)\).

| Largest charges | Coefficient, rounded |
|---|---:|
| 38 auxiliary ideal searches and rational entry | **1.94314170000000** |
| Second residual timer | 1.94314161610838 |
| First residual timer | 1.94314153869428 |
| Old near raw search | 1.94314110139217 |
| Old near recognition | 1.94314072954624 |
| First lower harvest, 198,236 groups | 1.94313741572050 |
| Second lower harvest, 54,056 groups | 1.94313726903520 |
| Old top recognition | 1.94313692391499 |

Each lower row pays \(ie\) before earning the current rebate. The first timer adds \(54056e+r_1+r_2+au_1\) to \(b+\xi\). After full verification on side one, the second timer adds \(r_2+au_2\) to \(b+\xi\). The exact gap from this last price to \(C_+\) is \(38559678357420640771099155619/459636810853649745130291200000000000>8/10^8\). The ledger includes all raw and recognition regimes separately and uses upward rational square-root bounds. [Every charge](audit.out)

A full auxiliary try has at most \(\sum_{i=0}^{38}(q_sM_c)^i\le39(1+q_sM_c)^{38}\) nodes, including failed prefixes. H.15 counts these children per verified candidate. Raw failures spend their current quota without generating children. The auxiliary recognizer cutoffs have \(\log y=O(\Lambda)\), so H.5 costs \(L[o(1)]\) per call even on failure. The old visit multiplier has log \(O((\log n)^2)\). Count \(KR_s\), the bank tries and the largest raw quota when setting H.30–H.32 confidence. Their bit-length contributions to the confidence factors are polynomial in \(n\). Each numerical demand fails coverage on all \(n\) independent proposals with probability at most \(2^{-n}\). Sum over \(B(v)\) before choosing demands adaptively. This proof union needs no table of \(B(v)\) primes. [KeyBreak H.4 and H.8](https://crypto.sjtu.edu.cn/factoring.pdf#page=133) · [Bank construction](../../frozen/supplement-r44.tex#L4858)

| Work | Objects actually priced | Coefficient |
|---|---|---:|
| Environment and probe construction | At most \(n+1\) fields, \(2^{O(d_{\max})}\operatorname{poly}(n)\) setup per field. The r09 premise gives \(S^*=128(T^*)^3=\operatorname{poly}(n)\) **bits** per prime candidate. H.24–H.26 cap proposals, modular powering, root finding and sorting, including failures. | 0 |
| Small divisors and old search tests | H.3 guard, including trial division, costs \(2.01T=1.4829378\). For each specified small prime, its CRT proof uses a second prime of arbitrary size. On the hard branch the old top/far/near raw draws and algebraic opportunities use their separate prices. | In [ranked ledger](audit.out) |
| Prime table, retained signs, sorting | Sieve to \(B\). Store \(L[b]\) weighted occurrences, with multiplicities. Labels, indices and short-probe residues have polynomial bit length. Sorting costs the list length times a polynomial per comparison and merge pass. Failed trees keep local sparse work. | \(b=.85058\) |
| Expanded signs, assembly and dependence | Expanded scans fit \(L[2b]\). There are \(h=L[b]\) column/row dimension and \(L[b]\) nonzero entries. Sparse matrix-vector products cost \(L[b]\) including sorting, and the projected Wiedemann solver uses \(O(h\log h)\) products and quadratic recurrence work up to polynomial factors. Verify a nonzero kernel vector. | \(2b=1.70116\) |
| Products and integral roots | For \(t_f\) occurrences in a field the expanded coefficient bit height is \(H_f\le(1+t_f)\operatorname{poly}(n)\), including partial products. Charge \(O(H_f^{18/17})\) bit work per integer multiplication and polynomially many multiplications per occurrence or lift step. At most \(O((1+H_f)\operatorname{poly}(n))\) steps and \(2^{O(d_f)}\) sign choices cover unsuccessful lifts too. Sum using \(\sum_f(1+t_f)\le L[b]\). Include exact squares, rational correction and unit checks. | \(35b/17=297703/170000\) |

KeyBreak's H.22, H.27 and H.30 identify the probe length, occurrence count and expanded height separately. Its original Table 2 uses dense elimination and a different root routine. The r09 solver, r04 multiplication and staged integral-root algorithm justify the prices used here. [KeyBreak pp. 136–143](https://crypto.sjtu.edu.cn/factoring.pdf#page=136) · [R09 arithmetic audit](../rb-pair-audit-r09/RESULT.md) · [R04 multiplier audit](../rb-t3-audit/RESULT.md) · [Short-probe premise](../rb-ct-premise/RESULT.md)

Conditional H.4 completion at each good request, the favourable old field, and the covered bank give a fixed positive chance of a full batch or a factor. Each complete shape has \(K=O(d)\) requests. The projected solver succeeds with probability at least \(7/16\) on any completed matrix. Both timers, the decoder and the kernel choice use only public data and fresh coins. Keep a separate padded private root for each row, including repeated public rows. After the verified public square, E.5 gives proper-gcd probability \(1-2^{1-\omega(N)}\ge1/2\). Fresh capped attempts bound expected repetitions. A persistent trial divisor covers exceptional finite sizes and tapes. Deterministic primality, perfect powers and recursion on verified splits preserve multiplicity. The uniform smaller-input bound and at most \(2\lfloor\log_2 N\rfloor-1\) padded visits give the claimed expectation. [KeyBreak E.4–E.5](https://crypto.sjtu.edu.cn/factoring.pdf#page=91) · [H.9](https://crypto.sjtu.edu.cn/factoring.pdf#page=143)

## Independent proof of the model exclusion

Let \(j=c-b\) and let \(x\) be \(j\) less the unpaid rebate before a test. The draw row forces \(x\ge0\). Verifying rebate \(r\) advances \(x\) to \(x+r\). An ordinary test pays at least \(\sqrt2\,w\) for every included scale \(w\), with \(w\le T\). Its certified size is at most \(r f(x)\), where \(f(t)=\min(A,Lt^2),\ A=9T^2/2,\ L=9/4\) in this section. Monotonicity bounds that size by the integral over \([x,x+r]\). The intervals telescope for every ordering of the two sides. A timer can certify at most \(\min(Ar,x^3/a^3)\), even when its residual contains several scales.

At fixed \(x\) the first timer's excess over its integral increases weakly with \(r\) until \(r=x^3/(Aa^3)\), then decreases weakly. Write \(d_0=1/(Aa^3)\), \(h=\sqrt{A/L}\). When \(x+d_0x^3\le h\), its best excess is
\[
 G(x)=x^3\{a^{-3}-L(u+u^2+u^3/3)\},\qquad u=d_0x^2 .
\]
Across \(h\) the excess equals \(\int_x^h(A-f(t))\,dt\), with derivative \(f(x)-A\). Beyond \(h\) it vanishes. The derivative agrees at the join since \(A\,3d_0x^2=3x^2/a^3\). The polynomial branch increases initially and its derivative is negative at the join. Its unique positive stationary point satisfies
\[
 L(5u+7u^2+3u^3)=3/a^3 .
\]
The left side strictly increases. Thus a **single cubic root \(u\)** serves every base interval, with \(x_*=\sqrt{Aa^3u}\). The script also checks \(La^3u(1+u)^2<1\) using an upper enclosure, placing this point on the correct branch.

If the last timer starts at \(y\), its rebate is \(j-y\). Earlier ordinary work plus the first timer certifies at most \(\int_0^y f+G(x_*)\), including unused initial room. The last contribution is at most \(\min(y^3/a^3,A(j-y))\). Their sum increases up to \(y_*+y_*^3/(Aa^3)=j\). Beyond that point the derivative is \(f(y)-A\le0\). Hence total size is at most \(G(x_*)+(L/3+a^{-3})y_*^3\). Maximizing the two starts separately enlarges the allowed set. This proves (122), including interleaved schedules and zero-length limiting tests.

**Field elimination and citation correction.** Write \(q\) for the actual old near joint price and \(v\) for its rational cutoff exponent. Its point/rational prices and parent area give \(q\ge\kappa g/3+(1+2H+1/v)/(3\kappa b)\) and \(2bg\ge b+q\). Using \(H\ge3\kappa T^2/4\) yields
\[
 (6b-\kappa)q\ge \kappa b+2(1+1/v)/\kappa+3T^2.
\]
The right side is positive. Substitute \(q\le c-b\) and minimize \(c\kappa+2(1+1/v)/\kappa\). This gives \(T^2\le2b(c-b)-(2/3)\sqrt{2c(1+1/v)}\). The pointer on p. 164 to (26) is wrong. Equation (26) is a contact equation for another model in §19. The elimination appears in §16 and the infinite-cutoff version in §23. [Equation (26)](../../frozen/supplement-r44.tex#L3928) · [Elimination](../../frozen/supplement-r44.tex#L3257) · [Infinite-cutoff bound](../../frozen/supplement-r44.tex#L4966)

At \(v=1\), use \(b(c-b)\le c^2/4,\ j\le c\). Even the full \(Aj\) is at most \(0.255945887190<1\) at \(c=c_-\). For a positive cutoff increase the lowest active box has joint price \(q_1=kg/3+2/(3kb)\le j\) and needs \(2bg>b+q_1\). Arithmetic–geometric mean then gives \(q_1>2\sqrt{b+q_1}/(3b)\). Since \(q/\sqrt{b+q}\) increases on \(q\ge0\), the necessary condition is \(9[b(c-b)]^2>4c\). With \(v=\infty\) in the relaxation, the other necessary condition is \(A\le9b(c-b)-3\sqrt{2c}\).

For a closed interval \([l,h']\subset[0,c]\), maximize \(b(c-b)\) at the projection of \(c/2\). Round the square root down to bound \(A\) above. Set the available room to \(c-l\). Raising \(A\) relaxes every group constraint. Raising \(j\) increases the room at every test with the original pending rebates. Equivalently, prepend unused room to the same schedule. Apply (122) to those relaxed parameters. The script encloses the common \(u\) on a \(2^{-72}\) grid and rounds \(x_*\) up while rounding \(u\) down in the subtracted polynomial. It rounds \(y_*\) up by integer cubing. All acceptance decisions use integers or exact fractions.

| Cover at \(a=c=c_-\) | Leaves excluded by field area | Leaves excluded by size | Largest size upper bound, rounded up |
|---|---:|---:|---:|
| Dyadic | 12 | 16 | 0.999999975174 |
| Ternary | 16 | 17 | 0.999999818287 |

Both covers start at zero, end at \(c_-\) and match every shared edge. The required size is one. A larger \(a\) only raises a timer charge. For a smaller self-priced budget \(a=c<c_-\), raise both to \(c_-\). A timer row rises by \((c_--c)\mu^{1/3}\le c_--c\), so any feasible schedule would still fit. This proves the exclusion under the stated price premise. An independent 160-tick dynamic program also returns \(8073561816903/8192000000000\) with two timers and \(3924251724709/4096000000000\) with one. That calculation checks the ordering rule. The continuous covers prove the bound. [Independent certificate and outputs](audit.out)

## Sources and reproduction

The KeyBreak Cryptanalysis Agent credits Kasper Nielsen's factoring-connection manuscripts. The staged paper §7 supplies the ordinary private-tail integral. The two-width and prior T1/T2/T3 audits supply the corrected density transfers, staged costs and arithmetic. Later r18–19 give the same-field single-parent transfer and two-prime entry. R42 supplies the fixed inner program and r43 supplies the rectangle. The signed thin-pair and weighted variance reviews specify the sign and complete-cell hypotheses for the inherited moments. The new two-timer optimization concerns this charge model. [Staged paper](../../paper/paper.tex) · [Design B](unpublished:RESULT.md) · [T1](../rb-t1-audit/RESULT.md) · [T2](../rb-t2-audit/RESULT.md) · [T3](../rb-t3-audit/RESULT.md) · [Corrected KeyBreak](../committee-keybreak/VERDICT.md) · [Weighted variance review](unpublished:FOLLOW-G10.md) · [Search log and other hits](unpublished:SEARCH.md)

**Library notes.** Shared note IDs for this job: none. The explicit job-folder write limit keeps this verdict and citation correction here. The primary library page ID is in the search log. Its quote-check passed for the E.5 anchor “Each retained row has its own independently initialized record.” The r44 upper bound transfers that property through both public timers. The incorrect equation reference belongs to the supplement.

Run from this job folder. The wrapper pins CPU 68, uses one thread and a 6 GiB cap. It compiles the supplement twice with shell escape disabled and runs the two frozen r44 entry points in separate no-network bwrap processes. The independent script imports neither submission. The wrapper compares every auxiliary child, parent, width and raw charge with the researcher output and every raw charge with Sol. Root enclosures, guards and both model exclusions are independently checked. [Wrapper](unpublished:replay.sh) · [Researcher replay](../../code/checks-t3/ledger-r44.out) · [Sol replay](../../code/checks-t3/check-sol-r44.out) · [Status](unpublished:STATUS.md)

~~~sh
taskset -c 68 ./replay.sh all
taskset -c 68 pdfinfo build/supplement.pdf
taskset -c 68 sha256sum ../../factoring/F3/src-manuscript/sjtu.pdf snapshot/work/T3/supplement.tex
~~~

The primary SHA-256 is 2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9. The frozen supplement SHA-256 is 20a4fb59da386420f8e10ffce51f60df27ec768cde5c84d4758760974b044d5b.
