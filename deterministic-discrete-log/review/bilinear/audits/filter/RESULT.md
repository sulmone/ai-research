# Referee report on the bilinear filter for prime-field discrete logarithms

**HOLDS-CONDITIONAL.** For one prime \(p\) and any units \(a,h\), the reduction decides membership in \(\langle a\rangle\) and returns the least logarithm when it exists. With \(b=\lceil\log_2 p\rceil\), it takes \(2^{O(b/\sqrt{\log b})}\) deterministic bit operations and polynomial workspace, assuming Appendix D, Theorem D.1 as stated. Liu, Zhang and Ren (LZR) supply the other ingredient in Lemma 2.3, an explicit integer multiplier with a unique internal assignment per input pair. The paper theorem D.1 and the unproved Lean proposition `AppendixD4.Closed` have different statements.

The time gain comes from putting only one variable-by-variable product in each graph. The roots-of-unity sum makes that product sufficient. **The sum itself has a direct precedent.** Meletiou used the same bilinear kernel to recover a generator-base logarithm in 1993 and credited Wells (1984). I found no earlier source for evaluating the restricted counts with these network and bit-time bounds. Priority for that combination remains open. [Reviewer’s proof](../../reviewer/first-paper.tex) · [Meletiou, pp. 25–27](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf)

## 1–2. Sign, membership and least logarithm

Let \(n=p-1\), \(I\subseteq[0,n)\) and \(q_i=h/a^i\in\mathbb F_p^\times\). If \(q_i=1\), summing \(q_i^j\) for \(0\le j<n\) gives \(n\). Otherwise \(q_i^n=1\) and \(q_i-1\ne0\), so the geometric sum vanishes. Consequently
\[
[n^{-1} S(I)]_p=\#\{i\in I:a^i=h\},\qquad
S(I)=\sum_{i\in I}\sum_{j=0}^{n-1}h^j(a^{-1})^{ij}.
\]
Brackets take the least nonnegative residue. The equality holds in the integers because the right side is at most \(n<p\). In the field \(n=n^{-1}=-1\), including characteristic two. There is no division by the unknown order of \(a\) in the field.

On \(I=[0,n)\) call the count \(c\). Zero certifies nonmembership. For \(c>0\), the solutions are one coset of the kernel of \(i\mapsto a^i\) on \(\mathbb Z/n\). Thus \(c=n/d\), where \(d=\operatorname{ord}(a)\). Integer division recovers \(d\). Restriction to \(i<d\) leaves exactly the least logarithm. For each \(k<b\), a count on this interval with bit \(k\) set returns the corresponding zero or one. Verify the assembled answer by modular exponentiation. For \(a=h=1\) one gets \(c=n,d=1,x=0\). For \(a=1,h\ne1\) one gets zero. For \(p=2\) the only input gives \(x=0\).

For a sign check, take \(p=7,a=2,h=4\). The passing indices are 2 and 5. The field sum is 5, normalization gives 2, and the least log is 2. Using \(a^{ij}\) instead gives indices 1 and 4. Checking only the total count would miss this sign error.

## 3. Strict comparisons, shared bits and unique extensions

Use \(b\)-bit \(i,j\) and all \(2b\) bits of \(z=ij\). Both comparisons have public constants \(m\le n\) and \(n\), which fit even when \(p=2\). In a test \(x<C\), take \(u_0=0\) and require
\[
u_{k+1}=[\,x_k<C_k+u_k\,],\qquad u_b=1.
\]
The invariant is \(u_k=[\,x\bmod 2^k<C\bmod 2^k\,]\). Every input has one borrow sequence before the final constraint. That constraint rejects equality and all greater inputs. No difference word or free carry increases a count.

| Interface bit | Gadget ports using one bit | Connecting edges before subdivision |
|---|---|---:|
| \(i_k\) | Multiplier, comparison, and a unary pin only for the selected position | 1, or 3 at the pin |
| \(j_k\) | Multiplier, comparison, and one power-block predicate | 3 |
| \(z_k\) | Multiplier and one power-block predicate | 1 |

Use the primitive multiplier boundary from the proof of Lemma 2.3. Each three-way connection in this table uses a trivalent equality tensor. There are \(6b\) connecting edges plus at most two for the optional pin. Hardwiring initial and final borrows adds \(2(b-1)\) internal links for the two comparisons. The public block offset and selected bit number occupy description space. They add no bit ports. Subdivide every edge once by a binary equality tensor. Old and new vertices give the bipartition. All copy and subdivision bits are forced. The multiplier already determines every internal wire and all \(2b\) output bits from \(i,j\). Hence each accepting pair contributes exactly one. [LZR, Eq. (2.1) and Lemma 2.3](https://eprint.iacr.org/2026/3020)

## 4 and 6. The imported statements and the cost of a wide vertex

D.1 is for a closed bipartite multigraph with a bit per edge and ordered ports, including distinct ports on parallel edges. It fixes positive constants \(C,A,c_0\) (the last is called \(b\) in Appendix D). The scale \(s\ge2\) is an integer and \(L\) is the **total graph and tensor description length**. The following choices meet its quantitative hypotheses. [Appendix D, Theorem D.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf#page=53) · [LZR, Theorem 2.2](https://eprint.iacr.org/2026/3020)

| D.1 requirement | Check on each instance |
|---|---|
| At most \(Cs\) bit edges | The multiplier has fewer than \(1100(b+1)\) edges including its interface. Even bounding its internal edges by that whole number, the compiled graph has at most \(2(1100(b+1)+8b)\) edges. Take \(s=4096(b+1)\), \(C=1\). |
| Maximum degree \(\le\lceil s^{9/10}\rceil\) | The multiplier degree is below \(136(b+1)^{3/4}\). The new degrees are at most \(\max(3,w)\) for \(w=\lceil b^{3/4}\rceil\). Both bounds fit the displayed scale. |
| Polynomially many vertices | Lemma 2.3 supplies polynomially many. Comparisons, equality trees, blocks and subdivisions add \(O(b)\). The explicit construction has no large family of isolated scalars. |
| Entries in \((\mathbb Z/2^{P_0})[V]/(V^\ell)\), \(1\le P_0,\ell\le Cs\) | Use Boolean entries at \(P_0=2b+1,\ \ell=1\). |
| Uniform entry time \((s+L)^{c_0}2^{As^{9/10}}\), space \((s+L)^{c_0}\) | All original and added predicates need only polynomial bit time and space. Choose fixed \(A=1\) and a sufficiently large fixed \(c_0\), also covering the vertex bound in LZR. |
| Description factor \((s+L)^{O(1)}\) in time and space | List incidences, ordered ports, public words and small integer indices. Even copying \(O(b)\)-bit constants into every block descriptor gives polynomial \(L\). Construction takes polynomial bit time per tuple. |

Specifically, partition \(j\) and \(z\) separately at width \(w\). For a block of actual width \(u\le w\) starting at offset \(s_B\), read its input \(v<2^u\). Return bit \(t_B\) of the canonical residue \(W_B(v)=[g^{\,v2^{s_B}}]_p\), with \(g=h\) on \(j\), \(g=a^{-1}\) on \(z\). The descriptor can store \(g_B=g^{2^{s_B}}\bmod p\), computed from the given input by repeated squaring. Square and multiply on \(g_B,v\) uses \(O(b)\) operations on \(O(b)\)-bit residues. This gives one uniform evaluator on every port assignment, including zero and a short final block. Its single Boolean result is the entry of the tensor. There is no table of \(2^w\) rows and no transmitted \(b\)-bit residue. The width can be computed as the least \(w\) with \(w^4\ge b^3\).

Lemma 2.3 is an arithmetic construction for every unsigned input width. Its proof specifies power-of-two transform sizes, fixed shifts, forward and inverse transform blocks, canonical residue words and carries. In its notation \(J=\Theta(\sqrt b)\), limb width \(J/4\), transform length \(L_{\rm FFT}=O(\sqrt b)\). The transform length divides \(2J\). Its root has half-power \(-1\) modulo \(2^J+1\). Pairwise cancellation of nontrivial Fourier modes and invertibility of \(L_{\rm FFT}\) there give the inverse even for a composite Fermat modulus. Zero padding and the coefficient bound below \(2^J\) recover ordinary coefficients. Carry propagation gives the full product. The generator lists polynomially many indexed words and ports, with polynomial-time local evaluations. Neither a field-specific root search nor advice for the input prime is required. [LZR, construction and coefficient bounds](https://eprint.iacr.org/2026/3020)

**Formal status.** Paper D.1 promises a contraction machine for the graph class and ring above. In the Lean export, \(\texttt{Closed}\) quantifies over caller-supplied admissible schedules, start depths, input precisions and extension moduli, with a schedule-dependent exponent. The full premise also asks for \(\texttt{OneStep}\), which exposes individual branches. M2 identifies the stronger schedule promise. A separate replay derives the low-degree scalar bound from \(\texttt{Closed}\) alone. This reduction can use paper D.1 directly. It needs neither the schedule-general conclusion nor a terminal-preserving step. The new DLP deduction here is a paper argument. The borrowed proof of D.1 and its Lean status were not independently certified in this job. [Lean definition](unpublished:defs/Def_DetDLP_OpenAIAppendixD.lean) · [M2 verdict](unpublished:m2/VERDICT-M2.md) · [Closed-only replay](unpublished:closed-lean/RESULT.md)

## 5. Two residue recoveries and the bit budget

For an allowed pair \((i,j)\), multiplying its block values gives \(h^j(a^{-1})^{ij}\) modulo \(p\). Expand each canonical **integer** \(W_B=\sum_{t=0}^{b-1}2^t[W_B]_t\), where \([W_B]_t\) is one bit. Finite distributivity and the unique-extension count give
\[
S(I)\equiv\sum_{t\in\{0,\ldots,b-1\}^{r}} 2^{\sum_B t_B} C_t\pmod p.
\]
Here \(C_t\) counts permitted input pairs on which every selected bit equals one. Each \(C_t\le |I|n\le (p-1)^2<2^{2b}\). Thus the least representative of D.1's answer modulo \(2^{2b+1}\) equals the integer \(C_t\). Only after this lift do we weight it and reduce modulo \(p\). Then \(n^{-1}\) and the second bound \(\#\text{solutions}\le n<p\) recover the requested count. These two bounds justify different lifts. Directly reinterpreting a two-adic residue modulo \(p\) would not justify either one.

For each tuple, \(\sum_B t_B\le r(b-1)\). Compute the coefficient by modular powering and keep one \(b\)-bit accumulator modulo \(p\). Even if the expanded integer sum would exceed the input precision, no contraction or accumulator stores it. D.1's internal working precision is covered by the theorem. Only the external requested precision is \(2b+1\).

## 7. Direct predecessors and the remaining priority question

Meletiou's 1993 paper, §II, Eqs. (7)–(10), weights equality indicators by the index and expands them into powers with the product of two indices in the exponent. For an odd prime and a generator \(a\), the identity in today's notation is
\[
\sum_{i=1}^n i\,\mathbf1_{a^i=h}
  =n^{-1}\sum_{j=0}^{n-1} h^j\sum_{i=1}^n i(a^{-j})^i
  =\sum_{j=1}^{n-1}\frac{h^j}{1-a^j}\quad\text{in }\mathbb F_p .
\]
The first equality displays precisely the shared bilinear kernel. To see the second, the constant coefficient is \((n+1)/2=0\) in the field. For \(y=a^{-j}\ne1\), multiply \(\sum_{i=1}^{n}i y^i\) by \(1-y\) to obtain \(-ny\). The convention \(1\le i\le n\) assigns \(n\) to the identity. The reviewer's \(0\le i<n\) assigns zero. Its interval and bit restrictions replace the weight \(i\) by an indicator, and its complete sum over \(j\) remains valid for a nongenerator. In contrast, the displayed dense polynomial would have zero denominators for some \(0<j<n\) at a nongenerator. [Meletiou, pp. 25–27, especially Eq. (10)](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf)

Meletiou credits the prime-field polynomial and its Fourier-matrix interpretation to Wells, *IEEE Transactions on Information Theory* 30 (1984), 845–846. I checked Wells's bibliographic record and Meletiou's full derivation. Lahtonen later gave an independent exposition of the primitive-root Fourier coefficients. Winterhof's work studies polynomial interpolation. Lange and Winterhof's related paper concerns Boolean functions and multivariate interpolation. Kopparty, Kothary and Shankar bound agreement with low-degree polynomials. These sources distinguish prior algebraic representations from the cost of computing restricted sums. [Wells](https://doi.org/10.1109/TIT.1984.1056986) · [Lahtonen's derivation](https://math.stackexchange.com/a/442796) · [Winterhof](https://doi.org/10.1023/A:1012556500517) · [Lange–Winterhof](https://doi.org/10.1016/S0166-218X(02)00445-6) · [Kopparty–Kothary–Shankar](https://arxiv.org/abs/2610.33452)

The public Long note retains the order of LZR's preprocessing time exponent and studies space and reusable coordinates. The earlier local reviewer batches use other representations. I found no source among the primary texts inspected that combines the bilinear filter, an ordinary linear-edge multiplier, external bit selections, and D.1 to obtain the claimed bound for arbitrary bases. A priority claim covering the Fourier reduction itself would be too broad. The search ledger includes weaker matches and records which sources I read. [Long's working note](https://github.com/long-mathematics/deterministic-discrete-logarithms) · [Search ledger](SEARCH.md)

## 8. Why the square root contains \(\log b\)

There are \(r=\lceil b/w\rceil+\lceil2b/w\rceil=O(b^{1/4}+1)\) blocks. For one input, use at most \((b+1)b^r\) closed contractions, including the total count and all output-bit counts. Their common cost bound is \(\operatorname{poly}(b)\,2^{O(s/\sqrt{\log s})}\). With the linear \(s\) above, \(\log s=\Theta(\log b)\). The log of the tuple overhead is \(O(b^{1/4}\log b)=o(b/\sqrt{\log b})\). Uniform graph construction, integer division and final verification fit. Stream tuples, interval restrictions, a single current graph and the modular accumulator. D.1's polynomial workspace is reusable between calls. Fixed small lengths can be solved directly.

LZR's Stage II builds different graphs. Its \(m=\Theta((\log b)^{1/4})\) factor-base slots lead to candidate-label lookups of arity \(k=\Theta(b/m)\) on a network of size \(S=\Theta(mb)\). The ratio \(k/S^{9/10}=\Theta(b^{1/10}/m^{19/10})\) grows without bound. Their terminal-preserving expansion leaves \(\beta=\Theta(b)\) boundary wires and degree \(O(\beta/m)\). The resulting degree-sensitive estimate charges \(O(\beta/\sqrt{\log m})=O(b/\sqrt{\log\log b})\) in the exponent. In the reviewer's graph, local power predicates have width \(b^{3/4}+O(1)\), no inter-block field words cross edges, and all factors fit ordinary D.1 on the first call. The proof is specific to explicitly represented prime-field elements. It yields no analogous elliptic-curve bound. [LZR, §1.3 and §5](https://eprint.iacr.org/2026/3020)

The earlier \(2^{O(b/(\log b)^{1/6})}\) conditional comparison, the unresolved deterministic start selection, and the candidate-label tests belong to other algorithms. This reduction uses no relations, smooth representations, prime-distribution bound, factorization of \(p-1\), primitive root or preprocessing advice. [First batch](unpublished:rb-dlp-batch-1129/RESULT.md) · [Second batch](unpublished:rb-dlp-batch2-1129/RESULT.md) · [Third batch](unpublished:rb-dlp-batch3-1129/RESULT.md)

## 9. Replays, independent checks and scope

All nine source manifest entries passed in place. The three script copies and three expected files also passed their hashes. Each script ran under Python 3.12.3 with `-IB` and one OpenMP thread, pinned to CPU 78, inside a read-only bubblewrap input mount in a fresh network namespace. Each stdout matched its supplied file byte for byte. [Commands](unpublished:rb-bilinear-filter/replay.sh) · [Isolation, hashes and comparisons](unpublished:rb-bilinear-filter/replay.log)

| Check | Result | What it exercises |
|---|---:|---|
| Orthogonality | 7,709 unit pairs across 14 primes through 43, including 3,455 nonmembers and 4,990 nonprimitive-base instances | Row sums, normalization, extracted order and least logarithm versus independent group orbits |
| External bit choices | 840 queries matched | Literal tuple expansion and strict bounds. At \(p=7\), truncating \(ij\) changed the count from 2 to 6. Using just two precision bits changed 6 to 0. |
| Multiplier | 5,565 products matched, sizing checks at 184 widths | Two-stage transforms, ordinary coefficients, carries and model incidence bounds |
| Independent comparator check | 1,364 word/bound pairs | Enumerating every possible internal borrow string gives exactly \(\mathbf1_{x<C}\) accepting extensions. |
| Independent historical comparison | 1,142 generator/target pairs | The normalized bilinear first moment, the polynomial with coefficients \(1/(1-a^j)\), and the positive-index orbit log agree. |

The toy digit script materializes small tables and uses a schoolbook product. The multiplier script checks the transform layout separately. Neither script runs D.1. The runtime and workspace conclusions follow from the resource argument above. The asymptotic engine, concrete constants for useful sizes, a Lean proof of the new composition, and priority for the full evaluation method remain uncertified by this review. [Independent check](../../../../code/bilinear/audits/filter/audit.py) · [Independent output](../../../../code/bilinear/audits/filter/EXPECTED-audit.txt)

Reproduce from this folder. The script copies only the executable fixtures and expected outputs, and checks the manuscript against its manifest in place.

```bash
taskset -c 78 bash replay.sh > replay.log 2>&1
OMP_NUM_THREADS=1 taskset -c 79 python3 -IB audit.py > audit.log
```

The supplied LZR text has SHA-256 `14fe71585b0533710f9565c66bfd2cdc82fe9e8549e3cdccf04865b57c7ae221`. The Appendix D extract has SHA-256 `7b88a65d01c46bcdd911e0afcb832a0f3a07f6817dcc747a2558fd76f4a244b0`. The [review bundle manifest](unpublished:payload/SHA256SUMS) pins the reviewed draft and fixtures.

## Library notes

The folder-only instruction keeps the two findings here. No shared-library note IDs were created. Both source anchors passed the library's exact-quote check.

- **Prior work, Meletiou.** The paper introduces its prime-field Eq. (2) with “The following polynomial formula has been found ([6]).” Reference [6] is Wells. Eqs. (7)–(10) then expose the bilinear kernel. This establishes a direct predecessor for the logarithm identity. [Primary source](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf)
- **Conditional deduction, LZR.** Lemma 2.3 says the product relation “admits a parsimonious BTN encoding with fewer than 1100(d + 1) edges”. Combined with the stated scalar specialization of D.1, it suffices for the reviewer's arbitrary-base prime-field bound. The stronger Lean schedule premise and the source's Stage II are unnecessary for this deduction. [Primary source](https://eprint.iacr.org/2026/3020)
