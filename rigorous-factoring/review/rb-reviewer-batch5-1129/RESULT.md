# Referee verdict

**HOLDS-NO-CHANGE. None of the three bundles improves the factoring or general elliptic-curve discrete-logarithm bound.** The restart calculation is correct. With the published epoch cap, a uniform lower bound on the chance of a verified split beats the general number field sieve (GNFS) coefficient when the restart charge is **strictly** within the allowance. At equality, the calculation only matches GNFS to leading order.

| Bundle | What holds | What remains open |
|---|---|---|
| GNFS repair | Geometric restart accounting, the bottom-tier exclusion, the pivot price, the forest certificate and the scalar smoothness bound | The split probability of the actual epoch and the cost of obtaining enough useful public rows |
| Elliptic-curve characters | The pairing transfer and all three representation bounds | A coordinate filter achieving the sharper bilinear rate on general curves |
| Odd norm | The square count, exact sign image and scalar blinding identity | A sampler that pays for useful small norms and a second square root |

All 11 manifest entries passed. All four copied scripts matched their expected bytes. These are finite checks. The asymptotic rulings below use the mathematical arguments and their stated premises. [Replay log](unpublished:replay.log) · [Independent checks](unpublished:audit.log)

## 1. GNFS repair

### Restarts and the rate r40 actually proves

**PROVED, conditional restart bound.** Set \(\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}\), \(L[c]=\exp(c\Lambda)\), \(E=382107/200000=1.910535\), and \(C=(64/9)^{1/3}\). The last constant is the conventional heuristic GNFS benchmark. On each fresh epoch at a fixed input, let \(W\) be its full cost and \(u_N\) its probability of a verified proper split. Summing the mean cost of the next tape times its reach probability gives
\[
\mathbb E T_{\rm split}=\sum_{i\ge0}(1-u_N)^i\,\mathbb E W=\mathbb E W/u_N .
\]
This includes failed setup, collection, solving and verification, and allows cost and success to depend on one another within an epoch. With a cap \(L[E+o(1)]\) and \(u_N\ge L[-\tau+o(1)]\), the expected cost is at most \(L[E+\tau+o(1)]\). The allowance is \(C-E=0.012464427076544\ldots\). A fixed \(\tau<C-E\) guarantees a coefficient below \(C\). The weak inequality guarantees at most \(C\). For complete factorization one needs uniform control on every hard input reached recursively, with the separate small-factor branch for the other inputs. At most \(O(\log N)\) verified splits or leaves preserve the coefficient. [Supplement (77), (111)–(112)](../../frozen/supplement-r44.tex#L11568) · [Buhler, Lenstra and Pomerance](https://doi.org/10.1007/BFb0091539)

**PROVED under the standing premises, r40's upper bound.** R40 uses cutoff .935. The separate .940 list calculation checks its own four first-moment exponents before reusing the private estimates. Both pools use \(h=L[.757+o(1)]\) private rows. On balanced semiprimes both the favourable whole-pool rank/early-factor alternative and the actual capped descent success have probability \(o(1)\). The former is a sufficient rank condition. Its failure alone would say little about a dependence among the rows actually sampled. R40 also bounds the latter event. [R40 definitions, full-batch proof and .940 extension](../rb-h71-refute-r40/RESULT.md) · [Supplement (78)–(79)](../../frozen/supplement-r44.tex#L9160)

On a simultaneous good supplied pool, freeze the first \(j<h\) rows. Their window supports together with the public cover form an admissible set. A fresh row lying in their span modulo the entire public pool must be supported there on the window. The low-visit raw return mass is at most \(L[-1+o(1)]\) by (107). The high-visit return hitting that cover costs at most \(L[-2+o(1)]\) by (94). Write \(\rho\) for the raw row probability, \(s\ge s_0>0\) for the row-or-factor probability and \(p=\rho/s\). To pass to completed rows divide by \(\rho\), then include the probability of reaching all \(h\) rows. Since \(p^h/\rho=p^{h-1}/s\le1/s_0\), a union over all prefixes gives
\[
 \Pr(\text{reach a dependent batch on good supplied pools})
 \le s_0^{-1} L[-.243+o(1)] .
\]
A factor-only pool has zero batch weight. Thus the good-pool dependence branch alone is too rare for **any** restart allowance up to .012464427…. [Cover and (94)](../../frozen/supplement-r44.tex#L10313) · [Derivation of (107)–(108)](../../frozen/supplement-r44.tex#L11381)

**GAP, actual restart rate.** The complementary pools enter with their *absolute* probability. The irregular-demand estimates include \(O_A(D^{-A})\) for fixed \(A\), with \(D=\log N/\log\log N\). The direct-factor estimate (98) includes \(n^2 V_*^2/\sigma_o=n^{-8}\), with \(n\) the bit length. Both displayed error scales decay more slowly than \(L[-\epsilon]\) for every fixed \(\epsilon>0\). There are also genuine fixed-coefficient savings at other steps, including the .935 public-cover exceptional bound of \(L[-.0002+o(1)]\) in (78). This too is an upper bound on exceptions. The combined upper bound takes the form
\[
       u_N \le \varepsilon_N + s_0^{-1}L[-.243+o(1)],\qquad
       \varepsilon_N=o(1)
\]
on balanced inputs, with direct factors and the absolute losses in \(\varepsilon_N\). No fixed positive coefficient is established for this full upper bound. Nor does a slowly vanishing error **upper** bound establish slowly vanishing success. For example, \(e^{-\sqrt\Lambda}\) and \(e^{-.3\Lambda}\) both tend to zero and imply very different restart costs. A lower bound at the required rate is logically compatible with r40, but almost all of that success would have to come from outside the good-pool dependence contribution. There is no lower estimate for such mass on every hard input. Any proposed transfer of a rare success score must also control additive losses relative to that score. [Direct factors (97)–(98)](../../frozen/supplement-r44.tex#L10596) · [Fixed-demand exceptions](../../frozen/supplement-r44.tex#L11207) · [R40's restart conclusion](../../frozen/supplement-r44.tex#L11442)

### Bottom search and demand-driven repairs

**PROVED, r44 bottom condition.** A positive cutoff increase at the lowest active box requires \(9[b(c-b)]^2>4c\). Since \(b(c-b)\le c^2/4\), this forces \(9c^3>64\) for \(c>0\). At \(c=C\) even \(b=c/2\) gives only equality. Making private timers free does not alter the strict area requirement. The cutoff-one branch has a different bound. R44 separately excludes 1.9431365 for its specified two-timer class and proves a 1.9431417 upper coefficient under RH, Dirichlet GRH, corrected KeyBreak estimates and its short-probe premise. [R44 independent audit](../rb-pair-audit-r44/RESULT.md) · [Supplement §49](../../frozen/supplement-r44.tex#L12179)

**PROVED, necessary pivot test under the inherited charges.** Use \(s>0\) for the column-budget exponent, \(0\le\delta<s\) for the field-count exponent, \(0<a\le s-\delta\) for the per-field cutoff, and \(\kappa>0\) for the degree parameter. One expensive repair addresses one boundary parent of exponent at least \(s\). The optimistic raw charge \(X\) satisfies
\[
 X\ge \frac{1}{3\kappa s}+\frac{1/\kappa+\kappa e}{3a}-\delta,
 \qquad 2e\ge s+X,\qquad 0\le X\le j .
\]
Multiplication gives \((6a-\kappa)X\ge \kappa s+2(1+a/s)/\kappa-6a\delta\). If \(\kappa\ge6a\), the right side is positive since \(s>\delta\). Otherwise raise \(X\) to \(j\). One may first set \(a=s-\delta\) in the original raw inequality, which decreases its right side. The rearrangement and AM–GM give
\[
 6a(j+\delta)\ge \kappa(s+j)+2(1+a/s)/\kappa
 \ge 2\sqrt{2(s+j)(1+a/s)}.
\]
This yields exactly the submitted necessary inequality. Ignoring per-field tests and other rows can only help this model. [Tier model and per-field evaluation costs](../../barriers/mnfs-track/floor_mnfs.py#L9)

**PROVED, full-rate exclusion.** At \(L[s+o(1)]\) distinct calls set \(j=C-s\). The private screen costs \(P(T)=2/(9T^2)+(2\sqrt2/3)T\) per private row in exponent units. Minimization gives \(P_0^3=4/3\). Then \((P_0/C)^3=3/16>(4/7)^3\), so feasibility needs \(s\le C-P_0<3C/7\) and hence \(j>4s/3\). At fixed \(s,j\) the log derivative of \((s-\delta)(j+\delta)/\sqrt{2-\delta/s}\) is
\[
 -1/(s-\delta)+1/(j+\delta)+1/[2(2s-\delta)] .
\]
It starts nonpositive for \(j\ge4s/3\) and decreases strictly: already \(-1/(s-\delta)^2+1/[2(2s-\delta)^2]<0\). At the best choice \(\delta=0\) the test becomes \(3s(C-s)\ge2\sqrt C\). The maximum equals the right side only at \(s=C/2\), outside the private budget. [Private-screen and terminal models](../../barriers/mnfs-track/floor_mnfs.py#L157)

**ROUTINE, exact numerical thresholds.** At \(s=.757\), the positive root of \(9s^2j^2=4(s+j)\) is \(j_*=(2+2\sqrt{1+9s^3})/(9s^2)\), about 1.246563544651. It exceeds \(4s/3\). If any smaller budget worked, raising it to a value in \([4s/3,j_*)\) would also work, contrary to the preceding maximization. Equality in the relaxation is attained with \(\delta=0\), \(a=s\), \(\kappa=2/\sqrt{s+j_*}\) and \(e=(s+j_*)/2\). The distinct-call exponent can be at most \(C-j_*\approx.676435882426\), a saving of about .080564117574 against .757. At \(s=.9\), the witness \((\delta,\kappa,e)=(.071,1.41,.961)\) gives an isolated row price about 1.921682006323 and a private-screen bill at least 2.000642416298. **GAP:** no demand-frequency law, bulk collector or cheaper private screen realizes that saving. [Replayed rational enclosures](unpublished:thresholds.txt) · [Independent boundary checks](unpublished:audit.py)

### Forest certificate and smoothness

**PROVED, deterministic certificate on observed rows.** Write the full binary coordinate space as \(F\oplus V\) with \(\dim F=f\), and let \(W\) be the actual public span. On \(V\), pair rows are edges and singleton rows connect to a dummy. Include isolated labels, also those seen only on private rows. In each unanchored component a spanning tree generates exactly the even vectors. In the dummy component paths to the dummy generate each singleton. Thus \(V/\pi W\) records one parity per unanchored component. The map \((F\oplus V)/W\to V/\pi W\) has kernel isomorphic to \(F/(F\cap W)\), of dimension at most \(f\). If the \(h\) private rows have projected rank \(R\), their full quotient rank lies between \(R\) and \(R+f\). Rank-nullity gives the claimed interval \([\max(0,h-R-f),h-R]\) for private coefficient directions. In particular \(R+f<h\) suffices. Anchoring one of two components can leave the rank of the projected row \((1,1)\) equal to one. Keep the original rows for reconstruction and use public invariant data for adaptive choices. A private direction still needs a verified public root for the mixed split lemma. **GAP:** no charged supply or useful component law on actual demands. The prime graph and dummy vertex already occur in Lenstra–Manasse, p. 787. [Lenstra–Manasse](https://doi.org/10.1090/S0025-5718-1994-1250773-9) · [Mixed split lemma](../../frozen/leverB-lemma.tex#L33)

**PROVED, Rankin upper bound in the uniform-integer model.** Take a uniformly sampled positive integer through \(X=L_N[2/3,\xi]\). Let \(B=B_s=L_N[1/3,s]\), \(B_t=L_N[1/3,t]\) with fixed \(0<s<t\), and allow at most fixed \(m\) primes outside the base of odd valuation, all at most \(B_t\). Factor each integer into a smooth part, an outside square and the distinct odd-valuation exceptions. Put \(\eta=(\log\log N)/(3\log B)\), \(\alpha=1-\eta\). A Rankin upper bound for the fraction is, up to rounding of \(X\),
\[
 X^{-\eta}\prod_{q\le B}(1-q^{-\alpha})^{-1}\,
 \zeta(2\alpha)\,\bigl(1+\sum_{q\le B_t}q^{-\alpha}\bigr)^m
 \qquad(q\text{ prime}).
\]
Here \(\alpha\to1\), so the square factor is bounded. The small-prime log product is \(\sum_{q\le B} q^{-\alpha}+O(1)\). Partial summation with \(\pi(y)\ll y/\log y\) bounds the sum by \(O(\log\log B+e^{\eta\log B})=o(\Lambda)\): split the integral after the substitution \(u=\eta\log y\) at \(u=1\). For the exceptions, \(q^{-\alpha}\le B_t^\eta/q\) and \(\eta\log B_t=O(\log\log N)\). Their factor also has log \(o(\Lambda)\). Finally \(\eta\log X=(\xi/(3s)+o(1))\Lambda\). This proves the same leading **upper** probability \(L[-\xi/(3s)+o(1)]\) even with arbitrary square factors. A finite number of large labels may still change lower-order costs. Polynomial values, ideals and selected field points need their own distribution theorem.

## 2. Elliptic-curve character audit

**PROVED, pairing transfer assuming printed D.1.** Let \(P\) have known prime order \(r\ne p\), and let \(Q=[x]P\). Supply the explicit field and an efficiently evaluable homomorphism with \(a=\chi(P)\) of order \(r\). Then \(h=\chi(Q)=a^x\), and
\[
 r^{-1}\sum_{j=0}^{r-1}(h a^{-i})^j=\mathbf1_{i=x}
 \quad(0\le i<r).
\]
The formula follows by the geometric sum and \(r\) is invertible. Pinning output bits recovers the unique canonical exponent. For nonpromised input, the map needs a domain check or an evaluation on that input, followed by verification on the curve. One integer multiplication supplies \(ij\). At \(r\asymp p\), the block expansion uses \(O(b^{1/4})\) field weights for \(b=\lceil\log_2 p\rceil\). With polynomial extension degree \(k\), selecting a coordinate and bit for each weight costs \(2^{O(b^{1/4}\log(kb))}\), absorbed in \(2^{O(b/\sqrt{\log b})}\). Stream the selections for polynomial space. This agrees with the earlier referee. Its interpolation proof gives a multiplicative \(\operatorname{poly}(kb)\) even for growing \(k=\operatorname{ord}_r(p)\) under the stated parameters. Determinism assumes supplied deterministic field/partner data. Frey–Rück, Corollary 1, uses probabilistic setup. A nontrivial Tate partner suffices even when the usual Weil self-pairing is trivial. [Earlier EC proof](unpublished:RESULT.md) · [Frey–Rück, pp. 866–867](https://doi.org/10.1090/S0025-5718-1994-1218343-6)

**PROVED, shift dimension.** On the span of all translates of a nonconstant \(\mathbf F_p\)-valued function on \(C_r\), translation is semisimple after scalar extension since \(X^r-1\) is separable. Only eigenvalue 1 would force translation to fix the function. Each nonidentity eigenvalue is primitive and its Frobenius orbit has size \(k=\operatorname{ord}_r(p)\), giving at least \(k\) dimensions over the base. A nonzero mean adds the trivial summand, giving at least \(k+1\). Left multiplication by an order-\(r\) unit is faithful on that cyclic group (evaluate at 1), even in a unital algebra with zero divisors. The same bound applies to its underlying linear dimension. This prices exact linear state representations over the base field and linear recurrences.

**PROVED, characteristic-\(r\) obstruction.** The polynomial identity \(1+X+\cdots+X^{r-1}=(X-1)^{r-1}\) gives zero at equality \(X=1\). In a matrix representation with \(U^r=I\), \((U-I)^r=0\). A nilpotent on dimension \(d<r\) already vanishes at power \(d\), hence at power \(r-1\). In dual numbers and odd characteristic \(r\), the entire sum is zero. The normalized filter fails even though a nontrivial unipotent representation can exist.

**PROVED, rational-function degree.** Work over the algebraic closure. Let \(D\) be the geometric pole degree of the single function, finite and nonzero on the whole orbit, and let its successive values have ratio \(\zeta\) of exact order \(r\). If \(2D<r\), then \(g(R)=f(R+P)-\zeta f(R)\) has more distinct zeros than its pole degree permits. Thus \(g\equiv0\). The nonzero values and \(\zeta\ne1\) force \(f\) to be nonconstant. Its nonempty pole divisor must be invariant under translation by \(P\). Every geometric orbit has length \(r\), so \(D\ge r\), a contradiction. Therefore \(D\ge\lceil r/2\rceil\). Pole degree does not measure circuit size: iterated squaring can grow degree exponentially in the number of operations. **GAP:** a nonlinear or succinct coordinate test meeting the bilinear wire budget for general curves. None of the three obstructions, including the degree argument, rules it out. Shoup's generic-group lower bound assumes generic encodings. [Earlier discussion of scope](unpublished:RESULT.md)

**ROUTINE, comparing the cited counting theorems.** Printed D.1 takes a succinct bipartite bit network with \(O(s)\) edges and precision, degree at most \(\lceil s^{9/10}\rceil\), and bounded entry evaluation costs. Anthropic's Theorem 1 counts \(k\)-CNF assignments and gives the clause exponent \(O(km/\sqrt{\log m})\). An arbitrary high-arity predicate may require many clauses. The earlier GIR/clique proof recovers the prime-field rate through a separate wire construction with the LZR multiplier and a streamed evaluator. Mazor–Pass Theorem 1 states the fixed-\(\epsilon\) bounded-occurrence result. Remark 9 explicitly gives \(2^{O(N(\log\log N)^2/\sqrt{\log N})}\), and Lemma 10 preserves the count using at most \(3m\) variables for the occurring-variable convention. This supports the reviewer's correction about an explicit rate. The prior GIR proof accounts for ports to obtain that rate in \(b\); the variable count of a naive CNF conversion need not be linear in \(b\). I checked the primary theorem statements and the earlier comparison. Cook's blog is not evidence used here. The every-curve draft already states conditional algorithms by other methods. Its Las Vegas exponent is \(O(b/(\log b)^{1/4})\); the deterministic exponent is \(O(b/\sqrt{\log\log b})\). This bundle adds no all-curve speedup. [Printed D.1](unpublished:source-appendixD.txt) · [Anthropic, Theorem 1](unpublished:anthropic-eth.txt) · [Mazor–Pass, Remark 9 and Lemma 10](unpublished:mazor-pass-tr26-347.txt) · [GIR transfer](unpublished:PROOF.md) · [Every-curve draft](../../../ecdlp-every-curve/README.md)

**Prior work and publication scope.** The group-to-field reduction is classical (MOV and Frey–Rück). Hess and Shparlinski, Lemma 1 and Theorem 4, bound zeros of translated elliptic functions and derive linear-complexity bounds under their pole hypotheses. Lange–Winterhof study polynomial interpolants of the elliptic discrete logarithm. Satoh also studies embeddings in the reverse direction, from a multiplicative subgroup into a curve. These are relevant precedents for the method and show why the representation being bounded matters. The latter two comparisons use the authors' abstracts. The elementary character and pole bounds fit a scope note alongside the earlier transfer. The search establishes no standalone novelty. [MOV](https://doi.org/10.1109/18.259647) · [Hess–Shparlinski](https://uol.de/f/5/inst/mathe/personen/florian.hess/pdf/lincomplex.pdf) · [Lange–Winterhof](https://doi.org/10.1007/3-540-45655-4_16) · [Satoh](https://doi.org/10.1007/11779360_13)

## 3. Odd norm

**ROUTINE, norm equation.** Fix distinct odd primes \(N=pq\) and a monic positive-degree polynomial \(F\) squarefree modulo both. In \(R=(\mathbb Z/N)[t]/F\), multiplication by a product is the product of the multiplication matrices. If \(A=z^2 B\) in the entire algebra and \(z,B\) are units, taking determinants gives \(\operatorname{Nm}(A)/\operatorname{Nm}(B)=\operatorname{Nm}(z)^2\). Evaluation at one root controls only that factor of the algebra.

**PROVED, uniform-target count.** CRT and squarefreeness decompose \(R\) over each \(\ell\mid N\) into fields of sizes \(\ell^{f_{\ell j}}\), with \(\sum_j f_{\ell j}=d\) and \(g_\ell\) factors. Each has exactly two square roots of 1. The square of a uniform unit is uniform on a set of size
\[
 M=2^{-(g_p+g_q)}N^d\prod_{\ell\mid N,j}(1-\ell^{-f_{\ell j}}).
\]
For any fixed eligible pair family, success after seeing the square is at most \(\#\{A/B\}/M\). For four linear-atom coefficients in \([-W,W]\), the numerator is at most \((2\lfloor W\rfloor+1)^4\). In all degrees, \(M\ge [N(1-1/p)(1-1/q)/4]^d\). On balanced semiprimes with \(W=N^{o(1)}\), the probability is at most \(N^{-d+o(d)}\). Even for fixed \(d\ge1\), reciprocal coverage exceeds \(L[K]\) for every fixed \(K\). This counts all eligible outputs, allowing adaptive choice of the pair for the given target. Requiring only equality of scalar norms changes the sampling problem.

**PROVED, signs.** In a square fibre one may multiply by any sign at each field factor, uniformly. At each prime the determinant sign is \(\prod_j\epsilon_j^{f_{\ell j}}\). Its image has size two exactly when some local degree is odd. The two prime choices are independent. The scalar sign action has norm \(\delta^d\), so odd total degree always supplies all four CRT choices. In even degree noncentral signs still give all four if the local criterion holds at *both* primes. Conditional uniformity survives further choices made using only invariant data and independent coins. A verified public second root then splits a two-prime input with probability one half under the full sign action.

**PROVED, scalar blinding.** For odd \(d\), \(z=cF_0(c^2)\) has
\[
 \operatorname{Nm}(z)=c\,\underbrace{(c^2)^{(d-1)/2}\operatorname{Nm}(F_0(c^2))}_{\text{public unit given }c^2}.
\]
The target now has a single scalar parameter. The displayed unit can be removed, recovering the same private root information as before. **GAP:** smooth norm supply, useful cancellations and construction of a verified second root at a competitive price. The sign argument gives no speedup by itself. [Mixed split antecedent](../../frozen/leverB-lemma.tex#L33)

## Evidence and reproduction

From this job folder run the following. The first command verifies the three copied manifests and replays the four submitted scripts from read-only mounts in fresh network-isolated bwrap sandboxes. The second uses independent code for the restart and pivot boundaries and for mixed/split/nonsplit quadratic algebras. The job ran with a 6 GiB cgroup cap. The submitted bundle copies retain their original names for files inside each payload.

~~~sh
bash replay.sh
OMP_NUM_THREADS=1 taskset -c 71 python3 -IB audit.py | diff -u audit.log -
sha256sum ../../pair-factoring/work/T3/supplement.tex
~~~

The supplement hash was `20a4fb59da386420f8e10ffce51f60df27ec768cde5c84d4758760974b044d5b`. The exact finite results included the five pairing values over \(\mathbf F_{31}\), shift ranks 11 and 10 over \(\mathbf F_7\), 1,344 forest cases, and the submitted split-algebra enumerations. The independent enumeration in \((\mathbb Z/N)[t]/(t^2+1)\) found respectively two, one and four possible norm values per square for \(N=15,21,65\). The decimal prices in this report are rounded. The scripts use exact rational comparisons for the threshold decisions. No epoch probabilities were estimated by simulation. [Finite outputs](unpublished:replay.log) · [Independent output](unpublished:audit.log) · [Searches and additional leads](unpublished:SEARCH.md)

### Library notes

No shared note IDs. The job's write boundary confines the findings and prior-work record to this folder.
