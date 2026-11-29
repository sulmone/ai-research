# SAFE — the old-field guard in (29) suffices

The largest possible charge in an internal pair query is one child prime and two parent primes. The child is at most the second ideal ceiling. Each parent is at most the first. At the top, the private primes are already determined by the rational points. This proves the replacement for every query used in the supply argument. The right-hand r19 witness keeps its binding coefficient **1.946427657089793**. Its rational entry and all 112 ideal cleanup searches tie.

## Where the cube enters KeyBreak

Page numbers below are printed PDF pages and also PDF page indices starting at one. A whole-document search in layout and raw extraction found explicit uses on three pages. The table gives the use of each expression, including the numerical constant that pays for it. [KeyBreak manuscript, 26 November 2026](https://crypto.sjtu.edu.cn/factoring.pdf)

| Page | Source use | Ruling on (29) |
|---|---|---|
| 109, Lemma G.4, paragraph surrounding (G.20) | Bounds the product of distinct primes used in Poisson summation. Bounds a compatible event's probability below by \(1/(2Y_1^3)\). Charges \(O(Y_1^3 e^{-n^{10}})\) for conditioning the finite sampler. Derives the single-root law. | **PROVED.** The two products that matter are the residue modulus and the inverse uniform probability. Each is at most \(Y_1^2Y_2\) for the queries listed below. |
| 123, proof of Proposition G.13 | Identifies the cube, compares it with the top private ceiling, and computes the surplus \(2(51/100)-3(51/430)=714/1075\) on the source scales. Pays \(20A^2t\) bits, conditional TV error, and setup rejection \(O(Y_1^3/\sigma)\). | **PROVED.** The source surplus is specific to its recurrence. The r19 recurrence has its own positive surplus, computed below. The setup ratio becomes \(O(Y_1^2Y_2/\sigma)\). |
| 126, second line of (H.1) | Tests \(\sigma\ge 2^{20A^2t}Y_1^3\) before drawing the field. Failure discards the fast epoch. | **PROVED** for the modified program. Test (29) in that slot for the old field. Keep the other size checks and the finite-input fallback. Lemma H.1 on p. 127 constructs the sampler separately. |

## What can be in one query

Fix the rational environment \(g=(Q,r)\), the tagged path, its level, and the rational points of the query. Let \(L=Y_1^2Y_2\), with the maxima over paths as in (29) and terminal ceiling \(B\). The ceilings decrease along each path. The point tests below use the raw coefficient law, before any acceptance. [KeyBreak, pp. 104–106](https://crypto.sjtu.edu.cn/factoring.pdf#page=104)

| Query | Coefficient equations and ruling |
|---|---|
| Individual top, (G.5), (G.18), (G.36), pp. 105, 108, 116 | **PROVED.** Eligibility \(p\mid G(P)\) fixes a rational point condition. The algebraic smoothness test uses \(F(P)\) under the unconditioned law. Modulus 1. |
| Incoming top, (G.54)–(G.55), pp. 121–122 | **PROVED.** Each eligible point already has its unique rational parent. The first moment and the square on p. 122 use ordinary tests on \(F(P)/q\) under the same child root, \(q\le Y_1\). This includes a pair whose rational parents differ. |
| Own internal count, (G.5)–(G.6), pp. 105–106 | **PROVED.** One admissible root at \(\ell\le Y_i\le Y_1\) for \(i\ge1\). The test of the quotient is ordinary smoothness. |
| Incoming internal, (G.39), (G.46)–(G.50), pp. 118–120 | **PROVED.** Fix \(q\le Y_{i+1}\). In one parent band each point contributes a sum of terms \(1_{\{0<\lvert F(P)\rvert/(q\ell)\in S_{Y_{i+1}}\}}\) with \(Y_{i+1}<\ell\le Y_i\). These terms have disjoint supports at a given value. The square has two point factors. Even explicitly imposing both parent divisibilities uses at most \(q\ell_1\ell_2\le Y_{i+1}Y_i^2\le L\). This bound holds across two bands as well. Removing the denominator mask in (G.48) costs no equation. For a masked-out point with \(\ell\mid b\), evaluation at its primitive projective point is still at most one linear equation. |
| Pass-through, top exceptional-prime screen | **PROVED.** An identity edge copies the same bad indicator, pp. 105, 119–120. The r19 public elliptic screen sums one divisibility probability per marked prime \(q\le Y_{h,1}\) per rational point on the original draw. It then applies Markov and a union bound. [Frozen r19, paragraph following (8)](../../frozen/supplement-r19.tex#L2045) |

**CRT and smoothing.** For a compatible affine system let \(m_0=\prod_{p}p\) over its distinct primes, and let \(d_p\) be its rank over \(\mathbb F_p\). For the uniform coefficient vector modulo \(m_0\), the mass is exactly \(1/D_E\), where \(D_E=\prod_p p^{d_p}\). One admissible finite slope has a unit coefficient \(2G(s,1)\) in the constant coordinate of \(R_c(s,1)\). The excluded slope gives no root since \(F_0(r,Q)=N\) and admitted primes are units for \(N\). A repeated parent at equal slopes has rank one. At distinct slopes the constant and linear columns give independent rows when both slopes are admissible. Thus a repeated parent prime can cost \(\ell^2\) in \(D_E\) while contributing only \(\ell\) to \(m_0\). The child prime is strictly smaller than either active parent. Both \(m_0\) and \(D_E\) are bounded by the query product above. Incompatible events have zero probability and are omitted.

For the ideal one-coordinate Gaussian, Poisson summation in a residue class modulo \(m_0\) gives mass \(m_0^{-1}(1+O(e^{-\pi(\sigma/m_0)^2}))\), uniformly in the class when \(\sigma/m_0\) is large. Multiplying over the \(d\) coordinates gives relative error \(o(1)\), since (29) gives \(\sigma/m_0\ge2^{20A^2t_d}\). Hence the ideal mass of each compatible queried event is \((1+o(1))/D_E\). The finite law is within \(\epsilon=e^{-n^{10}}\) in TV. As \(L\epsilon=o(1)\), its event probability is eventually at least \(1/(2D_E)\). Restriction and division by the event probability cost \(O(D_E\epsilon)\) in conditional TV. This recovers (G.20) uniformly, including its upper bound \(C/q\). The scope of the improved lower bound is the queried systems. An assertion about any three arbitrary first-level roots would require another argument. [KeyBreak, pp. 109 and 127](https://crypto.sjtu.edu.cn/factoring.pdf#page=109)

## Indirect uses and constants

| Pages and object | Ruling and reason |
|---|---|
| 20–21, 104–108, §7.2 and (G.1)–(G.18) | **PROVED.** (G.2) fixes the Gaussian width. (G.5) specifies the root. (G.7)–(G.18) count integer progressions and rational points before coefficients are drawn. In particular the modulus \(Q\ell\) belongs to the rational count. The top (G.17) margin is checked separately below. |
| 109–110, (G.19), (G.21)–(G.24) | **PROVED.** The one- and two-point image comparison smooths the integer kernel, whose basis lengths are at most \(3V^2\). The retained width \(\sigma/V^2\ge n^{10}\) pays for it. At an eligible point with invertible denominator, the common root is measurable from its evaluation modulo \(q\). Restrict the relative image estimate to that event and normalize. After division by \(q\), each coordinate has its actual progression, with separate period \(m_r=2\lvert G(P_r)\rvert k\), \(k=\lvert\det(P_1,P_2)\rvert/q\). The root-compatible lift describes the support. The center remains \(F_0(P_r)/q\). A private prime can divide a value period without entering the coefficient residue modulus. |
| 111–113, Lemmas G.6–G.7, (G.25)–(G.32) | **PROVED.** (G.28) uses the one-root finite law. The parent factor is counted by dividing the value progression. The transfer on p. 112 explicitly invokes (G.20). The lower point scale includes \(\ell^{-1}c_i(q\ell)\). Inverting it costs at most \(Y_1e^{O(\Lambda_d)}\) here. The avoidance primes of \(G(P)\), the pattern modulus in (G.29) and the endpoint factor \((2\lvert G(P)\rvert)(2k)^2\) in (G.32) occur in counts of integers on the support. |
| 112–114, Proposition G.8, (G.30), (G.33)–(G.34) | **PROVED.** The proxy is a fixed function of one divided value. Its \(m=1000A\) norm under one root integrates a power of that function. For a band, division by \(\ell>y>z\) preserves the small-prime pattern, and (G.34) sums positive densities with weights \(w_\ell/\ell\). The bound on the score is uniform over these endpoints. Minkowski for the subsequent sum over points needs no joint \(m\)-point law. The conditional TV cost after the \(m\)-th root is still negligible. |
| 114–117, Lemma G.9 and Proposition G.10, (G.35)–(G.38) | **PROVED** for the guard dependence. Per phase, a smooth gcd content leaves the weighted sum over admissible parents. A nonsmooth content can contribute only through one band prime to exponent one. The reciprocal parent factor is then already accounted for by dividing the interval by its content. On p. 114 the fourth norm concerns conditional means over gcd content. Minkowski sums ordinary contributions, and a parent dividing \(k_\perp\) has content-event mass at most \(1/\ell\). In (G.37) the two residuals use the **same** gcd. The phase averages and the imported valuation and stability estimates (C.4–C.6, C.8–C.9, pp. 63–69) act on value distributions. The products \(ff,fD,Df,DD\) involve at most two points. The diagonal uses \(f^2\le f\). (G.38) charges each value period separately, including the semismooth factor \(Y^{1/2-\epsilon}\). The corrected grid and signed thin-pair argument have the same root count. [Design B, two-point and residual proof](unpublished:supplement-v2.tex) |
| 118–122, Propositions G.11–G.12, (G.39)–(G.55) | **PROVED.** The total mass in (G.42) and rational-error bound (G.43) use (G.20) once per label. Replace the inverse parent mean on rational success before removing the parent restriction in (G.46)–(G.48). (G.50) truncates the incoming sum under the child root. (G.51)–(G.52) average rational failure using \(C/q\) and (G.14). A correlated child-bad indicator is integrated on that law. On the bounded part of (G.50) its integral is bounded by the next bad mass, and the tail uses Cauchy–Schwarz. The proof never divides by the probability of the recursive bad event. The top repeats the single-child argument and takes a union over bands after the moment bounds. |
| 122–125, Proposition G.13 and proof of Theorem G.1 | **ROUTINE.** Substitute the local surplus only in the finite-conditioning paragraph on p. 123. (G.56)–(G.58) also control coefficient height and raw input size. The rational averages on p. 124 price \(Y_1/M\) and \(Y_1/V_0^2\). Page 125 prices endpoints and separate periods. These are distinct inequalities in the actual widths and cutoffs. The final good-set assertion inherits the bounds above. |
| 126–128, (H.1), Lemmas H.1–H.2 and initial gcds | **PROVED.** The Gaussian sampler uses truncation, proposal caps and dyadic precision to give a global \(e^{-n^{10}}\) error. Its proof uses \(H_{\rm trunc}=\sigma n^{10}\). The content divides \(N\) and the nonzero leading coefficient is smaller than \(N\) in magnitude. A nonunit of either gives a proper factor. With the other coefficients fixed, the derivative varies by the unit \(2Q\bmod N\). Since \(2H_{\rm trunc}+1<N\), at most one supported coordinate value rejects without a factor. Its unconditioned mass is \(O(1/\sigma)+O(e^{-n^{10}})\), including the finite coupling. Even if charged conditionally this is \(O(L/\sigma+Le^{-n^{10}})=o(1)\). H.2 uses the numerical root lattice and its own box guards. |
| 132–136, 141–144, H.4–H.5 and H.8–H.9 | **PROVED** for inheritance. On p. 133 the proof fixes a good state in the sampled field. Its means refer to the original root law. On p. 136 supply and setup are combined on the original draw. Search and fresh epoch repetition use these conclusions. The reference to G.13 in §H.9 adds no root condition. The uniform-box analysis in the unconditional branch (§7.1, p. 20) has a different coefficient law. |

For the error comparison in this table, \(\log L=O(n)\), \(m=1000A=(\log n)^{O(1)}\) on each fixed schedule, and the inverse reference densities are \(e^{O(\Lambda_d)}\). Thus \((L e^{-n^{10}})^{1/m}\) absorbs the inverse densities and the required powers of \(D\). At one point the bounded test and its retained proxy are in \([0,1]\). For a two-point product the transfer is applied to the bounded integrand before summing and normalizing. The kernel comparison is relative on its exact support. These facts prevent a factor for every prime in a proxy pattern or for every point in a cell. [KeyBreak, pp. 109–117](https://crypto.sjtu.edu.cn/factoring.pdf#page=109)

## Witnesses and the later rounds

In this paragraph \(H\) denotes the largest r19 top width exponent. Along a path the first log ceiling has maximum \((x+o(1))\log M\), with \(x=q_0H\). The map \(e\mapsto e_B+\lfloor r(e-e_B)\rfloor\) is increasing, and \(e_B=o(\log M)\). The maximum second ceiling therefore has log \((rx+o(1))\log M\). The cushion \(20A^2t_d\) is \(o(\log M)\). As \(\log_M\sigma=2H+o(1)\), (29) has surplus \(2H-(2+r)x\). At \(q_0=.70,r=.32\) this is \(.376H\), whereas the cubic surplus would be \(-.10H\).

The independent top rational comparison uses (G.17) on p. 108. The cofactor scale is at least \(M^{1-H+o(1)}\). At fixed \(\epsilon=1/512\) the saving is \([255(1-H)-513x]/512\). The mesh and inverse rational density cost \(o(\log M)\). The separate-period comparison retains \(\epsilon=1/32\). The following values are rounded from exact rational arithmetic. [Arithmetic check](check.py)

| Frozen old-field parameters | Local root surplus | Cubic surplus | (G.17) saving |
|---|---:|---:|---:|
| r19 right witness and r20 | 0.1557442995 | −0.0414213562 | 0.0012333034 |
| r21 | 0.1555289162 | −0.0413640735 | 0.0019203610 |
| r22 and standing r23 witness | 0.1557352523 | −0.0414189501 | 0.0012621631 |

**Computed.** The local replay of the frozen r19 ledger tested its rounded guard at \(n=2^{800}+37\), the five finite CRT examples, and the rational costs. The rational entry and 112 cleanup rows attain exactly \(1946427657089793/10^{15}\). The private screen is next. The left-hand original-guard witness gives 1.94643271. The r20–r23 replay reports the standing r23 coefficient \(194571/100000\). The (29) paragraphs of the frozen r19 and r23 supplements match byte for byte. In r23 the additional public scan before (40) uses an unconditioned one-point image given the rational environment. The auxiliary fields retain their own width guards. [r19 replay](ledger-r19.out) · [r20–r23 replay](ledger-r23.out) · [r23 one-point scan](../../frozen/supplement-r23.tex#L5969)

**Scope.** This discharges Carbon's objection to the change of guard under the standing corrected KeyBreak inputs. No repair is necessary. The analytic estimates for relation counts, including the magnitude of the signed residual itself, remain premises of the transfer. The ledger replays check arithmetic. They supply neither an analytic threshold nor a factoring benchmark. The lower conditional r23 coefficient has the extra hypothesis (38).

## Prior work and library notes

The earlier r19 audit and the round verdict already gave the child/parent count and the repeated-prime distinction. Carbon identified the missing primary-source check. The committee's r19 text records the resulting dispute. The Design B correction uses the older cubic budget for its own parameters and gives the corrected cell and residual arguments. The reviewer's top-transfer note treats the private parent's possible presence in a value period. Their thin-pair and variance notes concern the residual estimate. The search log identifies the remaining contextual hits and copies. [Earlier audit](../rb-pair-audit-r19/RESULT.md) · [Round verdict](../rounds/r19/sol.md) · [Carbon review](../committee-paper-2.0/carbon-review.md) · [Committee summary](unpublished:round-r19.tex) · [Reviewer top-transfer note](unpublished:READ-FIRST.md) · [Search log](unpublished:SEARCH.md)

**Library notes.** The job-folder write restriction keeps the finding here. No shared note ID was created. Primary page ID `eb0cfba39f09d5218bbdaa59c0b114cd27d39cb59cad6d053be7ee00e41f91db`. The library verified the p. 119 excerpt “Reorder the formal incidences in this band under the one child root.” Finding for rb-guard29: the single-child reordering bounds both the distinct-prime modulus and the reciprocal uniform probability by \(Y_1^2Y_2\) in the old-field queries.

## Reproduction

Run from this folder. The pinned PDF SHA-256 is `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`. The script checks both ledger copies against the frozen files. Page-range extraction below streams the source without saving manuscript text.

```sh
export OMP_NUM_THREADS=2
pdf=../../factoring/F3/src-manuscript/sjtu.pdf
for span in 104:108 109:110 111:114 115:117 118:122 123:125 126:128 132:136 141:144
do
  taskset -c 72,73 pdftotext -layout -f "${span%:*}" -l "${span#*:}" "$pdf" -
done
taskset -c 72,73 python3 -IB check.py
taskset -c 72,73 ../../swarm/capped.sh 6G guard-r19 python3 -IB -c \
  'import runpy; runpy.run_path("ledger-r19.py")["round_nineteen"]()'
taskset -c 72,73 ../../swarm/capped.sh 6G guard-later python3 -IB - <<'PY'
import runpy
ledger = runpy.run_path("ledger-r23.py")
for name in ("round_twenty", "round_twenty_one", "round_twenty_two", "round_twenty_three"):
    ledger[name]()
PY
```
