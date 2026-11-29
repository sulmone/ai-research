# Independent audit of least discrete logarithms in explicit finite fields

**AUDIT-PASS.** The proof finds the least exponent or correctly reports nonmembership under its stated counting premises. The first doubled prefix that contains a solution contains exactly one. This makes recovery possible even when several matches would cancel in the field. Both submitted test suites reproduced their reported results. Fresh checks reached 65,536 elements. [Short verdict](CODEX-FINAL.md)

The input supplies a prime $p$, an irreducible polynomial $f$ of degree $n\ge1$, and units $a,h$ in the resulting field. Put $q=p^n$, $M=q-1$, and $b=\lceil\log_2 q\rceil$. One deterministic machine returns the least $x\ge0$ satisfying $a^x=h$, or reports its absence, in $2^{O(b/\sqrt{\log b})}$ bit time and polynomial space. The premises are Anthropic's Lemma 8, Theorems A/B, (26), (34)–(35), and the explicit pieces (53)–(55) satisfying Definition 7. The construction uses Liu–Zhang–Ren (LZR) Lemma 2.3. The ratings below concern the deduction from these premises. [Submitted proof](../extension-proof/PROOF.md) · [Primary engine text](https://hexagonmath.org/2610.00577v1)

## Ratings

| Requested check | Rating | Deciding evidence |
|---|---|---|
| 1. Filter and first prefix | PROVED | The geometric sum gives the negative hit count in the prime subfield. The first occupied prefix ends before the second hit. |
| 2. Integer packing | PROVED | The coefficient mass bounds every output digit. A separate port bound covers free-boundary subgraphs. Signed intermediate values have their own bit bound. |
| 3. Network and Anthropic rate | PROVED | One variable product, linear port count and polynomial-time integer entries meet the engine interface uniformly. |
| 4. Space and uniformity | PROVED | Logarithmic chunks and depth-first evaluation keep signed entries, denominators and counters polynomial. The fixed schedule uses integer comparisons. |
| 5. Nonmembership | PROVED | A member has exactly $M/\operatorname{ord}(a)$ hits in the full interval. This integer is a unit modulo $p$. |
| 6. Wire tests and independent brute force | PROVED for the recorded finite runs | Both submitted result tables matched. Fresh cases tested the physical wires, unreduced integer digits, and every prefix against an orbit. |

### Filter, recovery and nonmembership

For fixed $i$, set $u=ha^{-i}$. If $u\ne1$, multiplying the inner sum by $u-1$ gives $u^M-1=0$. If $u=1$, the sum is $M=-1$ in the field. Negating the constant coordinate thus gives the count modulo $p$. For example, the two hits of $a=h=1$ in $[0,2)$ cancel in characteristic two.

Let $d=\operatorname{ord}(a)$. A member's hits are $x,x+d,\ldots$, with $0\le x<d$. For $x=0$ the first query has length one. For $x>0$ let $P$ precede the first length $L>x$. Then $P\le x<L\le2P\le2x<x+d$. This also covers $L=M$ after truncation. At lengths up to $L$, a nonzero residue means exactly one hit. Bisection finds the least true length $x+1$. For $d=1$ the only member is 1, with least log zero. For $q=2$ this is the entire input domain. For any $q$, the full count of a member divides $M$, which is coprime to $p$. Full-interval zero therefore certifies absence.

### Carry and precision

Put $k=3b$, $C=n(p-1)$, $D_*=k(n-1)$. The off factor has mass one. Each on factor has nonnegative integer coefficients with sum at most $C$. Before reduction, each monomial coefficient across all accepted assignments is bounded by the entire mass.

$$
\|P_I\|_1\le |I|M C^k\le M^2C^k
<2^{2b+k\lceil\log_2 C\rceil}=R/2,\qquad R=2^{1+2b+k\lceil\log_2 C\rceil}.
$$

The strict inequality uses $M<2^b$ and covers $C=1$. Recover the $D_*+1$ digits, then reduce their polynomial modulo $p,f$. The digit bound holds even if every coefficient of every factor equals $p-1$ and all terms coincide. In degree one the mass bound is attained by that stress input. At $p=65521,n=1$ the sole coefficient used 800 of 801 bits. At $p=2,n=16$ the largest used 218 of 225 bits. These deliberately maximal factors include assignments beyond those realized by actual powers. [Stress transcript](unpublished:rb-fpn-dlp-audit/independent.log)

At a bin, even inconsistent port settings select at most $k$ local weights. For an original subgraph with open ports, replacing $2b$ in the radix exponent by $\max(2b,2E)$ covers all $2^{2E}$ port settings on $E$ edges. The accelerated evaluator uses signed integer arithmetic. Only its exact final scalar requires digit extraction. Its workspace bound below covers internal cancellation. Uniformly, the packed bit length is $O(b^2n(1+\log n+\log p))=O(b^3\log(2b))$, using $n\le b$ and $n\log_2 p\le b$.

### Network, time and space

LZR's transform layers fix canonical ring words. The inverse transform and carry propagation fix all product bits. One accepted input pair therefore has one extension to $z=ij$. Constant-bound borrow chains fix their own carries. Copy trees, caps and equality subdivisions preserve the multiplicity. The $b+2b$ weight sinks read existing bits. This gives $E=\Theta(b)$ binary edges and maximum degree $O(b^{3/4})$. The long integer weights are computed by field squaring, canonical lifting and integer arithmetic in polynomial bit time. [LZR Lemma 2.3](https://eprint.iacr.org/2026/3020)

With $N=2E$, packing whole vertices into $g=3K^8$ bins bounds their load by $P=\lceil N/g+D\rceil$, where $D$ is maximum degree. For $K\le N^{1/40}$, $gD=O(N^{19/20})$. The shared equality string per bin pair uses one bit per crossing wire. Thus $U\le N$, $gP=O(N)$, and all entries meet Definition 2 with polynomial precision $B$. Lemma 8(i) gives $K^2\lambda\le U+gP/K+K^2=O(N)$. On the admissible schedule $K>N^{1/400}$. A/B give $e_j=O(1/\sqrt{\log N})$. The other log-time charges are $O(N^{1/5}\log N+N^{1/20}\log N+N/K+\log N)$. These estimates still hold for $p=2,n=b$. [Theorem statements](https://hexagonmath.org/2610.00577v1)

For a specified machine, §6 fixes $x_0=18$, chooses the largest $K_j^{100}\le N$, and uses direct enumeration below the first level. Width $t=\lceil\log_2(N+2)\rceil$ makes the explicit Appendix B tables $2^{O(t)}=\mathrm{poly}(N)$. Chunk identities multiply, with the same denominator for every label choice. Equation (34) permits exact division after summation. One row or column orientation must serve the entire label tuple. Equation (35) gives pair load at most $g^2 w=P/g$. The smaller total yields

$$
Q'\le(1/\sqrt2+3\zeta_i)Q+O((Q/t+g^4)\log(2t)+K_i^2).
$$

Here $2\zeta_i^2g_i/K_i=2^{i+9}\ge\ln(2g_iK_i)$, as Lemma 8(ii) requires. The leading coefficient is at most 0.801. Uniformly $g_i^4=K_{i+1}^2\le N^{1/50}$, so the chunk error leaves a strict contraction for large $N$, and $Q=O(N)$ along each branch.

For entry precision, (26) uses at most $2^{2Q/K_i}$ terms, each a product of at most $g_i^2$ bounded values. Measuring the largest chunk bit length gives $B'\le g_i^3 B+\mathrm{poly}(N)$. Since $g_i^2=K_{i+1}$ and successive log sizes at least double, $\prod_{i<j}g_i^3\le K_j^3$. Partial signed sums cost at most the largest summand bit length plus the log of the number of labels and a constant. Chunk denominators have polynomial bit length even after raising their product to the rectangle count. Streaming the labels, settings and parent-entry terms needs $O(j+1)$ nested frames.

The time recurrence charges the entry cost per child query. Normalizing $e_{i+1}=(1/\sqrt2+3\zeta_i)e_i+3/K_i$ by $2^{-(i+1)/2}$ gives summable corrections and $e_j=O(1/\sqrt{\log N})$. The accumulated log overhead is $O((\log\log N)[(N/t+N^{1/50})\log(2t)+N^{1/50}\log N])=o(N/\sqrt{\log N})$. The machine uses actual bit lengths and finite loops. It needs no value of the unknown Appendix B constant. Sequential prefix calls and field operations preserve both bounds. [Base paper, §§5–6](../../../../paper/bilinear.tex)

The separate Mazor–Pass corollary inherits the base paper’s §7 construction. Its equality readers still see two ports each. Assigning one address per whole vertex keeps each local weight within one color in every coordinate, as Remark 4 requires. The polynomial bit bound for even inconsistent settings covers the weighted color product. This transfer keeps the base rate $2^{O(b(\log\log b)^2/\sqrt{\log b})}$. The six verdicts above assess the requested Anthropic route. [Mazor–Pass, Remark 4 and Theorems 6 and 8](https://eccc.weizmann.ac.il/report/2026/347/)

## What factoring already gives

Given the factors of $M$, repeatedly strip a prime $r\mid d$ while $a^{d/r}=1$, starting from $d=M$. The final $d$ is the order, and cyclicity gives membership by $h^d=1$. Pohlig–Hellman then reduces the logarithm to prime-order subgroup logarithms. On a base of prime order $r$, the residual problem is the original order-$r$ logarithm. The generic square-root method costs $O(\sqrt r)$ group operations up to polynomial factors. Factoring alone and this reduction give no uniform target bound for unrestricted $r$. This is a statement about that reduction, with no hardness claim for explicit fields. Davis's pinned factoring result states a time bound. [Pohlig–Hellman, equations 34–41](https://ee.stanford.edu/~hellman/publications/28.pdf) · [Davis, pinned theorem](https://github.com/1337isnot1337/integer-factoring/blob/1b331929bb774ae8dcb8f50cdd10a3243b7c649f/formal-appendix/HalfTheorem.lean)

With the same counting engine, a second derivation already works. LZR's divisor graph counts the exact factorizations $uv=m$ with $2\le u<m$. Prefix queries find the smallest divisor, and iteration factors $M$ in the same time and space. Restrict to $[0,d)$ and use the earlier coordinate-and-bit selectors. There are at most $2b$ choices per block and $O(b^{1/4})$ blocks. The $2^{O(b^{1/4}\log b)}$ overhead fits the target. The Boolean graphs have the same root loads and can use the §6 evaluator. Thus the least log goes beyond factoring plus classical order reductions. The new doubling and single packed sum simplify a theorem also obtainable by factoring **plus the earlier field-counting construction**. The reviewed previous version used D.1. Meletiou (1993) already gave the extension-field indicator for a generator. Absolute priority remains open. [Previous extension construction](../../../../code/bilinear/reviewer/follow-up/EXTENSION-NOTE.md) · [Earlier audit](../followup/RESULT.md) · [Meletiou, equations 7–10](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf)

## Computed evidence and reproduction

| Run | Result |
|---|---|
| Submitted batched suite | All 6,292,076 unit pairs and 37,752,456 fixed intervals matched. Of these intervals, 9,158 had positive integer count and zero residue. The test reused 23,426 diagonal equivalence classes. [Log](unpublished:rb-fpn-dlp-audit/exhaustive-rerun.log) |
| Submitted literal suite | 385 circuits, 80,907 input traces, four additional digit-by-digit comparisons and the undersized-radix control passed. Both submitted tables matched their reference logs. [Log](unpublished:rb-fpn-dlp-audit/literal-rerun.log) |
| Fresh literal sample | 12 circuits and 528 complete physical traces at $q=3^8,251^2,2^{16}$. There were 322 accepted and 206 rejected traces. Of the accepted products, 310 used more than $b$ bits. [Code](unpublished:rb-fpn-dlp-audit/larger_wires.py) · [Log](unpublished:rb-fpn-dlp-audit/larger-wires.log) |
| Independent brute force | All 122 unit pairs at $q=4,8,9$ passed direct unary-integer contraction and prefix recovery. For 24 sampled or boundary pairs at $q=63{,}001,65{,}536$, all 1,542,444 prefixes agreed with direct multiplication orbits. Nine pairs were nonmembers. Six first hits required the capped final prefix. [Code](unpublished:rb-fpn-dlp-audit/independent.py) · [Log](unpublished:rb-fpn-dlp-audit/independent.log) |

The independent program imports none of the submitted code. For the two largest fields it computes the geometric series by binary summation for every possible ratio. It also sums both packed integer factors over **every** $j<M$ in 72 short intervals before decoding. It uses a full generator orbit for test tables only. The binary-field arithmetic uses shift and XOR. The quadratic-field arithmetic uses $T^2=-1$. Finite enumeration checks neither the asymptotic evaluator nor its crossover. The general time and workspace results above are paper deductions.

Run in this folder with the 8 GiB limit. The supplied suites and the larger literal sampler execute under read-only bubblewrap with socket creation denied. The independent check needs only Python's standard library. [Runner](unpublished:rb-fpn-dlp-audit/replay.sh)

~~~sh
bash replay.sh literal
bash replay.sh exhaustive
bash replay.sh larger
bash replay.sh independent
~~~

Audited proof SHA-256 is `b2794ece9474459de5376dc600539056b2a082ebc8bef82c2103cb0e84759c3e`. Published graph SHA-256 is `033335eb43e563f856490d06b6d353c13df66730e2977cd9d0d3313193bd3cc3`. [Search ledger](SEARCH.md)

## Library notes

The job's folder-only instruction keeps the source findings and audit record here. No shared-library note IDs were created.
