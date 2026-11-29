# The chunked recursion uses polynomial workspace

**SPACE-CONFIRMED**, conditional on the crossing pieces and grouping lemma in the supplied Anthropic paper and the stated prime-field network construction. The modified algorithm can start at \(x_0=18\). Every recursive branch has volume linear in the input size beyond an explicit threshold. Signed table entries can grow, but their bit lengths stay polynomial. The Mazor–Pass fallback also uses polynomial space.

The contraction holds for every \(s\ge 2^{1048576}\). For each positive \(\epsilon\), the proof below gives a threshold beyond which the total chunk error is less than \(\epsilon s/\sqrt{\log_2 s}\). Lean checked these two inequalities symbolically from the one-level recurrence. The derivation of that recurrence from the paper, the space accounting, and the interpolation argument are mathematical proofs. This job did not run a full discrete-log contraction or independently verify the underlying ETH result. [Lean proof](../../../../code/bilinear/space-replay/Replay.lean) · [Replay output](../../../../code/bilinear/space-replay/lean.log)

## Setup and stopping rule

All logs are base two except \(\ln\). Let \(s=N=2|E|\) count the ports at the root. Fix \(t=\lceil\log(s+2)\rceil\) once for the whole contraction. Set \(K_0=2^{18}\), \(g_i=2^{3i+18}K_i\), \(K_{i+1}=g_i^2\), and \(\zeta_i=2^{-i-5}\). For \(x_i=\log K_i\), the recurrence \(x_{i+1}=2x_i+6i+36\) gives
\[
x_i=60\,2^i-6i-42,\qquad 18\,2^i\le x_i,\qquad 2x_i\le x_{i+1}\le10x_i .
\]
The lower bound follows by induction. For the last upper bound use \(i\le x_i\) and \(18\le x_i\). Writing \(j\) for the **last admitted** index makes the endpoint unambiguous. Test \(K_j^{100}\le s<K_{j+1}^{100}\) with integers. Use exhaustive search if \(s<2^{1800}\). There are \(j\) transitions, at \(i=j-1,\ldots,0\). The first excluded index is \(j+1\). The growth bounds give \(K_j>s^{1/1000}\) and \(j\le\log\log s\).

At the root use \(G=3K_j^8\) bins. Let \(D_0\) bound the maximum vertex degree by \(D_0s^{3/4}\) on the input family, enlarging the constant for small sizes if necessary. A least-loaded bin has load at most the current average. Thus the common setting length satisfies \(P_0\le s/G+D_0s^{3/4}+1\). The total inter-bin communication is at most \(s\), counting both ends. Lemma 8(i) and rounding give
\[
Q_{\rm top}\le s+GP_0/K_j+K_j^2\le A s,\qquad A=6+3D_0 .
\]
Indeed \(G\le3s^{8/100}\), \(8/100+3/4<1\), and \(K_j^2\le s\). All results below also hold for any fixed \(A\ge1\) bounding \(Q_{\rm top}/s\). The transfer uses the network size, degree, and local evaluation guarantees from the stated construction. [Root construction](../gir/PROOF.md) · [Anthropic, Lemma 8 and (40)](https://hexagonmath.org/2610.00577v1)

## Width error with numerical constants

Here is a width bound for the actual Appendix B pieces. It makes the input threshold numerical without having to bound the running time constant in Definition 7. For chunk width \(v\ge1\), let \(h\ge2\) be the first index with \(p(h)\ge2^v\). The subsets of \(\{2,\ldots,v+1\}\), filled out with ones to total \(v(v+3)/2\), give \(2^v\) distinct partitions. Hence \(h\le2v^2\) and \(\log h\le2\log(2v)\).

Write \(a=\pi\sqrt{2/3}/\ln 2<4\). Use the explicit classical partition estimates
\[
 a\sqrt n-\log n-4\ \le\ \log p(n)\ \le\ a\sqrt n\quad(n\ge1).
\]
The upper bound includes \(n=0\). Majdoddin gives the lower bound with \(3.84\) from Lehmer's remainder. We use only the partition bounds in (9) and Lemma 3.5. Since \(p(h-1)<2^v\) and \(\sqrt h-\sqrt{h-1}\le1\), they imply \(a\sqrt h\le v+\log h+8\le v+10\log(2v)\). [Majdoddin, §3, (9) and Lemma 3.5, pp. 22–23](https://arxiv.org/pdf/2610.41622)

For a label \(z\in[-2h,2h]\), (54)–(55) have at most \((2h+1)p(2h+z)\) and \((2h+1)p(2h-z)\) terms. The sum of the two square roots is at most \(2\sqrt{2h}\). Ceiling the two logs costs at most two bits. Since \(2h+1\le5v^2\) and \(\log(5v^2)\le3\log(2v)\), the two widths sum to at most
\[
 2\sqrt2\,a\sqrt h+2\log(2h+1)+2
 \ \le\ 4\rho v+40\log(2v),\qquad \rho=1/\sqrt2 .
\]
Cap either direction at \(2v\) with an indicator for its entire input on one side. This preserves the piece and only decreases its width. There are \(4h+1\le9v^2\le(2v)^4\) labels. These constants concern widths and label counts only. [Anthropic, Definition 7 and cap](https://hexagonmath.org/2610.00577v1) · [Appendix B, (53)–(56)](https://hexagonmath.org/2610.00577v1)

## One transition

Write \(g=g_i,\ K=K_i\). The parent clique on \(g^2\) vertices has width \(w\ge1\) and volume \(Q=g^4w\). Split each of the four strings on each rectangle at the same positions into \(m=\lceil w/t\rceil\) chunks of positive widths \(v_\ell\le t\). A tuple specifies one label per chunk per rectangle. The product of chunk identities expands the original clique value into the sum of tuple values divided by \((\prod_{\ell=1}^m d_{v_\ell})^r\), where \(r=\binom g2^2\le g^4/4\). This denominator is independent of the tuple. Concatenating factor indices implements either orientation on a rectangle. The width in one direction is at most \(2w\). The sum over both directions is at most \(4\rho w+40m\log(2t)\).

Choose the cheaper orientation once for each whole tuple. For a fixed pair of rows, the \(g\) straight edges use \(gw\) bits. Its \(\binom g2\) rectangles use at most \(2w\) each. The pair load is at most \(g^2w=P/g\), for setting length \(P=g^3w\). The same holds for columns. Each orientation counts ordered pairs. Its straight contribution is \(g^2(g-1)w\). Each rectangle contributes twice its chosen directional width. Averaging the two orientations gives
\[
 U\le Q/g+r(4\rho w+40m\log(2t))\le (1/g+\rho)Q+10F,\qquad
 F=(Q/t+g^4)\log(2t).
\]
Here \(g^4m\le Q/t+g^4\). The log of the tuple count is at most \(4rm\log(2t)\le F\). [Anthropic, (33)–(36)](https://hexagonmath.org/2610.00577v1)

For Lemma 8(ii), partition the \(g\) nodes uniformly into \(K\) groups of size \(g/K\), an integer. Set \(c_{aa}=0,\ c_a=\sum_b c_{ab}\le P\), so \(\sum_a c_a=U\). A fixed group samples without replacement. The group sum of \(c_a\) has mean \(U/K\), with population range \([0,P]\). For fixed \(a\), the group sum of \(c_{ab}\) has mean \(c_a/K\), with range \([0,P/g]\). Use excesses \(\zeta_i gP/K\) and \(\zeta_i P/K\), respectively. Each failure probability is at most \(\exp(-2\zeta_i^2g/K)\). The \((g+1)K<2gK\) events have union probability below one because
\[
 2\zeta_i^2g/K=2^{i+9},\qquad
 \ln(2gK)\le\ln(g^2)=x_{i+1}\ln2\le120\,2^i\ln2<2^{i+9}.
\]
Summing the second good bound over a first group, then inserting the first good bound, caps each between-group load by \((U+2\zeta_i gP)/K^2\). Enumerate groupings until one passes. Since \(gP=Q,\ 1/g\le\zeta_i\), padding to the positive integer child width gives
\[
 \boxed{Q'\le(\rho+3\zeta_i)Q+10F+K_i^2.}
\]
The ceiling costs at most \(K_i^2\). The bare coefficient is at most \(1/\sqrt2+3/32<13/16<1\) for **every** \(i\ge0\), including either cutoff convention. All choices use the actual tables or widths. The proof of the modified recursion does not require checking \(2^{18}\ge c+5\), the hypothesis of the printed Theorem A(b). [Anthropic, (39)–(42)](https://hexagonmath.org/2610.00577v1)

## Two explicit thresholds

Set \(L=\log s\). For \(L\ge2\), \(L\le t\le 2L\) by \(s+2\le2s\) and the ceiling bound. For \(x>0\), \(\log x\le2x\) follows from \(\ln x\le x-1\) and \(\ln 2>1/2\). In particular, for \(t\ge1\),
\[
 \log(2t)=1+2\log\sqrt t\le5\sqrt t .
\]
Thus if \(s\ge s_0=2^{2^{20}}\), the extra coefficient is at most \(50/\sqrt t\le50/1024<1/16\). This is strictly below half the smallest allowed margin, which is at least \(3/32\) after halving. The full coefficient is at most \(7/8\). There is also a proof using only Anthropic's unspecified width constant \(c\). The same rectangle count gives \(C=c/4\) in place of 10. Then \(s\ge2^{\lceil\max(16,(80C)^2)\rceil}\) ensures \(C\log(2t)/t\le1/16\). Neither threshold is an input to the algorithm.

On a used level put \(D=g_i^4=K_{i+1}^2\le s^{1/50}\), so \(D^2\le s\) and \(K_i^2\le D\). In fact \(Dt\le s\). To see this, put \(z=s^{1/4}\ge16\). Then \(t\le2L=8\log z\le16z\le z^2=\sqrt s\). The additive term satisfies
\[
 (10\log(2t)+1)D\le (t/16+1)D\le s/8 .
\]
Consequently \(Q\le As\) implies \(Q'\le(7/8)As+s/8\le As\). Induct downwards from the root. This controls every label tuple, every resulting orientation, and every descendant width.

Write \(Q_i\) for the parent volume in transition \(i\). With \(y=L^{1/8}\ge1\), the number of transitions satisfies \(j\le\log L=8\log y\le16y\). Also \(\log(2t)\le\log(4L)=2+8\log y\le18y\). The preceding volume and padding bounds therefore give
\[
 \sum_{i<j} F_i
 \le j(A+1)\frac{s}{t}\log(2t)
 \le \frac{288(A+1)}{L^{1/4}}\,\frac{s}{\sqrt L}.
\]
For **every** \(\epsilon>0\), one sufficient threshold for strict inequality \(\sum F_i<\epsilon s/\sqrt L\) is
\[
 \boxed{\quad s\ge 2^{\left\lceil\max\{2^{20},[576(A+1)/\epsilon]^4\}\right\rceil}.\quad}
\]
The multiplier is then at most \(\epsilon/2\). Lean's theorem \(\mathtt{replayBranch}\) combines the ceiling, schedule depth, padding, downward induction and this strict inequality. Its structural inputs are the one-step bound above (with \(K_i^2\le D\)), root volume, and \(D^2\le s\) on used levels. [Symbolic replay](../../../../code/bilinear/space-replay/Replay.lean)

## Integer sizes, live memory, and time

For \(v\le t\) the Appendix B algorithm lists partitions through \(4h\), builds operator tables, and constructs the two factors. By the Appendix B size proof there are \(2^{O(v)}\) entries and operations with polynomial-in-\(v\) bit lengths. Even traversing all arguments of every capped function costs \(2^{O(v)}\), since each index and input has \(O(v)\) bits. Summing over \(v\le t\) gives \(s^{O(1)}\) work and space. Let \(H\ge1\) be a strict bit bound measured on the tables, including the uncoupled piece values and the indicator replacements. Dynamic integers and those finite loops require no a priori numerical time exponent. [Anthropic, Appendix B, sizes and operations](https://hexagonmath.org/2610.00577v1)

Suppose the magnitudes of parent entries are below \(2^B\). A row weight multiplies \(g\) parent entries and indicators. A pair function or a directional factor multiplies at most \(g^2m\) chunk values and indicators. Take \(B_1=1+gB+g^2mH\). Each merged entry is a sum of at most \(2^{2Q/K}\) products of at most \(g^2\) such integers. Absolute summation bounds intermediate partial sums as well. We can use
\[
 B'=1+\lceil 2Q/K\rceil+g^2 B_1\le g^3 B+P_*(s)
\]
for one fixed polynomial \(P_*\) across all levels. Indeed \(Q\le As,\ w\le Q,\ m\le w,\ g^4\le s^{1/50}\), and \(H\) is polynomial in \(t\). The finitely many input sizes below the analysis threshold can be absorbed in the space constant. The construction still runs on those inputs. [Anthropic, merged table (26)](https://hexagonmath.org/2610.00577v1)

Because \(x_{i+1}\ge2x_i\),
\[
 \log\prod_{i<j}g_i^3=\tfrac32\sum_{h=1}^j x_h\le3x_j .
\]
The empty product is 1. Thus every partial product is at most \(K_j^3\), and every descendant bit bound is at most \(K_j^3(B_{\rm top}+jP_*(s))\). The root entries from Lemma 8(i) already have polynomial bit length, by the same merged-entry count with \(G,P_0\) and polynomial-bit bin weights. The inherited bounds are polynomial even when each level increases its entry size.

On an \(n\)-vertex clique a scalar has absolute bit bound \(1+\binom n2 w+nB\), by enumerating agreeing edge strings. Each child therefore returns a polynomial-bit integer. Summing tuples adds at most \(F+1\) bits beyond the largest child bound, regardless of signs. The common denominator has at most \(1+rm\max_{v\le t}\log(2d_v)\) bits. Perform the exact division after finishing the tuple sum. Store a tuple as a vector of label indices, in \(O(F+1)\) bits including per-index rounding. Generate one grouping and one setting at a time. Evaluate (26) on demand, requesting each needed parent entry in turn. Main recursion descends by level and entry queries move back toward the root. At most one live main frame and one live entry-evaluation frame per level are needed, plus the shared chunk tables. The base clique can enumerate edge assignments with one counter. All live arrays, offsets, arguments, partial products, and accumulators thus fit polynomial workspace. Sequential prime-field scalar calls reuse the workspace.

For the time interface, a child query costs at most \(2^{2Q/K}\operatorname{poly}(s)\) with unit parent queries. The outer loop charges at most \(F\) log bits for tuples and \(g\log K\) for grouping. With \(e_0=1/2\) take \(e_{i+1}=(\rho+3\zeta_i)e_i+3/K_i\). Then \(e_i\le1\) by the bare bound. Substituting \(Q'\) charges at most \(e_{i+1}Q+O(F+K_i^2+g\log K+\log s)\) including the simulated query cost. Both \(K_i^2\) and \(g\log K\) are at most \(g^4\). Also \(j\log s=O(L\log L)=o(s/\sqrt L)\). Dividing the recurrence by \(\rho^{i+1}\) gives a bounded product from \(\sum_i 3\zeta_i/\rho<\infty\), and a summable additive series \(\sum_i3/(K_i\rho^{i+1})\) by \(x_i\ge18\,2^i\). Hence \(e_j=O(2^{-j/2})=O(L^{-1/2})\) since \(L/1000<x_j\le60\,2^j\). The root grouping and query overhead \(O(G\log K_j+s/K_j+\log s)\) is lower order. The workspace implementation therefore preserves the claimed \(2^{O(s/\sqrt{\log s})}\) conditional time bound.

## Mazor–Pass streaming

Count the \(N\) real reader incidences, one per port. For an equality reader the polynomial \(1-x-y+2xy\) is multilinear. The unmarked integer weight on a whole vertex is local in each coordinate. For fixed advice, the marked polynomial \(P\) therefore has degree at most \(N\) in any coordinate and total degree at most \(u\delta N\). This uses at most one mark per incidence per coordinate and at most \(u\delta\) marks in each decoder term. Every monomial has some exponent at most \(\kappa=\lfloor\delta N\rfloor\). At coordinate \(a\), (11) splits each decoder into a term independent of \(t_a\) plus \(t_a\) times another such term. Choosing the second term exactly on subset \(J\) gives exponent \(|J|\). Summing \(|J|\le\kappa\) gives the actual truncation \(M_a\), including signed coefficients. [Mazor–Pass, §§4.2–4.5](https://eccc.weizmann.ac.il/report/2026/347/)

Define \(T(f)=\sum_{h>\kappa}[z^h]f\). On \(M_a\) apply \(T\) in all \(d=a-1\) earlier coordinates and evaluate every remaining coordinate at 1. On a monomial these operations contribute its coefficient exactly when \(a\) is its first low coordinate. Summing over \(a\) gives \(P(1,\ldots,1)\), even if a monomial has several low coordinates or different expansions cancel.

At the integer nodes \(v=0,\ldots,N\) use \(A_v(z)=\prod_{0\le w\le N,\,w\ne v}(z-w)\). The signed denominator is \(A_v(v)=(-1)^{N-v}v!(N-v)!\). Applying \(T\) to the univariate Lagrange identity gives integer weights
\[
 W_v=(-1)^{N-v}\binom Nv T(A_v),\qquad N!\,T(f)=\sum_{v=0}^{N}W_v f(v)
 \quad(\deg f\le N).
\]
Build each \(A_v\) one factor at a time. Every intermediate coefficient 1-norm is at most \(\prod_{w=0}^{N}(1+w)=(N+1)!\). So \(O(N)\) coefficients and \(O(N\log(N+1))\) bits per coefficient or weight suffice. Stream the \(d\)-dimensional product grid with \(d\) counters. At each point multiply the sample by \(\prod_{i=1}^d W_{v_i}\) and \((N!)^{u-d}\). The resulting numerator has common denominator \((N!)^u\) across **all** \(a\), including \(d=0\). Accumulate signed integers and divide once. Exactness follows from the monomial identity and integrality of the answer.

For the audit's parameter rule \(u=2k,\ g^u\le N^{1/32}\), so \(u=O(\log N)\), \(2^k\) and \(\binom{2k}{k}\) are polynomial. Compatible-slot packing has \(O(N)\) capacity. With \(H_0=g^u\), putting a whole vertex at a least-loaded address gives load \(M\le N/H_0+D_0 N^{3/4}+1\). For each unordered endpoint-address type distribute equality readers cyclically among reader addresses. A fixed port address belongs to at most \(H_0\) types, with multiplicity at most two. Thus each ordered reader/port-address pair has load at most \(M/H_0+2H_0\). Rounding up in blocks of \(\binom{2k}{k}\) compatible slots costs total capacity \(O(N+H_0D_0 N^{3/4}+H_0^3+H_0^2\binom{2k}{k})=O(N)\). Hints and split hints each occupy \(O(\delta N)\) bits by the parameter acceptance test. Each coordinate color has \(O(N/g)\) assigned bits. [Mazor–Pass, compatible positions](https://eccc.weizmann.ac.il/report/2026/347/) · [Parameter rule and transfer](../space-uniform/RESULT.md)

At each grid point (12) factors the assignment sum by color. Enumerate one advice, split advice, incidence subset, and assignment for a single color at a time. The explicit Theorem 8 decoder uses at most \(2^k\) signed sums of at most \(\binom{2k}{k}\) bits, or integer hint entries of that size in magnitude. Marking multiplies a term by at most \(\max(1,N)^u\) at a grid point. Products from \(O(N)\) incidences and local polynomial-bit vertex weights still have polynomial bit length. Each intermediate sum is bounded in magnitude by its largest absolute term times its number of terms. This costs only \(O(N+u\log(N+1)+\log u)\) further bits across assignment, subset, hint and grid enumeration with \(O(N)\) capacity. The denominator and products of weights cost \(O(uN\log(N+1))\) bits. This proves polynomial workspace for exact interpolation. The grid time multiplier is at most \((N+1)^u\operatorname{poly}(N)\). Its log is \(O((\log N)^2)\), preserving the fallback exponent \(O(N(\log\log N)^2/\sqrt{\log N})\) for the stated parameter rule. Exhaustive search when no pair is admissible also uses polynomial space. [Mazor–Pass, (12) and Theorem 8](https://eccc.weizmann.ac.il/report/2026/347/)

For the fallback rate, the dyadic scan tests \(g=1/\delta\) and integral \(k\) by exact inequalities. Theorem 8 bounds the fraction of bits spent on hints for locality parameter \(\delta/4\) by \((2k+1)^2\exp(-\delta^2 k/32)\). Thus \(k=O(\delta^{-2}\log(1/\delta))\) suffices to bring the fraction below \(\delta/4\). Then \(\log H_0=2k\log(1/\delta)=O(\delta^{-2}\log^2(1/\delta))\). A dyadic \(\delta\) between \(C\log\log N/\sqrt{\log N}\) and twice that quantity is admissible for all sufficiently large \(N\) when \(C\) is a large fixed constant. Taking the smallest passing \(\delta\) gives the asserted rate. The two hint loops cost \(O(\delta N)\) log time, subsets of size at most \(\kappa\) cost \(O(\delta N\log(e/\delta)+\log N)\), and the color assignment loop costs \(O(N/g)\). The proved workspace bounds hold for **every** passing pair. [Mazor–Pass, Theorem 8 and Remark 9](https://eccc.weizmann.ac.il/report/2026/347/)

## Evidence and reproduction

The supplied audit defines the construction. Fable identifies the two inequalities under review. Majdoddin supplies an explicit partition estimate for the numerical threshold. The derivation and Lean file were written afresh. No earlier checker was imported, run, or copied. The formal result uses the standard Lean axioms listed in the output. The full network, Appendix B identities, Hoeffding bound, and Mazor–Pass proof are outside this Lean file. [Construction](../space-uniform/RESULT.md) · [Committee question](../../committee/committee-release-1129/r1/fable.md) · [Search ledger](SEARCH.md)

Run the following in this directory. The script uses the read-only Mathlib store at pin 56a00585, Lean 4.35.0, one Lean thread, CPUs 72–73, and the 4 GiB job scope. It checks only the new source against the prebuilt imports.

~~~sh
sha256sum -c SOURCES.sha256
bash replay.sh
~~~

**Library notes.** No shared note IDs. The job's folder-only write restriction keeps the finding and its source trail here.
