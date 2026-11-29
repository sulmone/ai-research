# Change review of the bilinear discrete-log reduction

**CHANGES-SOUND.** The revised draft credits the earlier formula correctly and accurately reports the committee’s conditional prime-field verdict. The packed first moment and the separate extension-field argument both work. Each uses the ordinary printed contraction theorem D.1. All eight Python files ran successfully.

## Manuscript changes and attribution

The full TeX diff changes the title, adds the historical paragraph, adds the optional recovery method and verification paragraph, and expands the sources. The theorem statement and the original bit-query proof are unchanged. The SHA-256 digests of the original and revised TeX start with `f05b6beb7adc` and `e98244b828c0`. [Original TeX](../../reviewer/first-paper.tex) · [Revised TeX](../../reviewer/reviewed-paper.tex)

Meletiou’s (7) weights equality indicators by the exponent. Equations (8)–(10) expand those indicators with the bilinear exponent. For a generator the unique matching exponent returns the logarithm. Meletiou indexes exponents from 1 through the group order. The draft indexes from zero, so the identity has logarithm zero. Meletiou credits Wells for the earlier prime-field polynomial in (2) and identifies the related derivation on p. 27. I checked that credit and Wells’s publication record. Priority for the contraction-based running time remains open. [Meletiou, pp. 25–28](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf) · [Wells](https://doi.org/10.1109/TIT.1984.1056986)

The README paraphrases receipt 175 faithfully. Astra, Carbon and Fable all returned HOLDS-CONDITIONAL for the original result with arbitrary prime-field units, least log or nonmembership, deterministic bit time including setup, and polynomial workspace. The receipt uses printed D.1 as the premise and LZR Lemma 2.3 as the explicit multiplier. Astra suggested weighting by the exponent on the order-restricted interval. The draft supplies its own full-interval packing and correction. Carbon suggested the extension field. Both suggestions postdate the proof reviewed by the committee. The two earlier independent reports agree. The bundled Lean file is byte-identical to the committee copy. Its theorem declarations cover the arithmetic checks the draft describes. [Receipt 175](unpublished:replies/175-bilinear-committee-verdict.md) · [Astra](../../committee/bilinear-dlp-1129/r1/astra.md) · [Carbon](../../committee/bilinear-dlp-1129/r1/carbon.md) · [Fable](../../committee/bilinear-dlp-1129/r1/fable.md) · [Previous Codex audit](../filter/RESULT.md) · [Opus audit](unpublished:bilinear-break-opus/REPORT.md)

## Packed first moment

Fix a digit tuple. Let \(A\) count its accepted pairs and \(H\) sum their first indices \(i\) as integers. A zero selector forces both auxiliary words to zero, giving one extension. A set selector gives exactly \(i\) choices for \(u<i\) and \(2^{2b}\) for the free word. Thus the scalar contraction is \(K=A+2^{2b}H\). With \(n=p-1\), we have \(A\le n^2<2^{2b}\) and \(H\le(n-1)A<2^{3b}\). Hence \(K<2^{5b}\). The proposed \(P_0=5b+1\) allows an exact integer lift. Divide by \(2^{2b}\) with remainder before applying any field weights.

Weight the low and high parts separately and normalize each by \(n^{-1}\) in the field. Orthogonality gives the exact count \(c<p\) and the first moment \(m_1\bmod p\). Zero count means nonmembership. Otherwise \(d=n/c\), and summing the progression \(x_0+jd\) gives \(m_1=cx_0+d\binom c2\pmod p\). The inverse of \(c\) exists and \(0\le x_0<d<p\), so the residue determines the least log. Taking the triangular number in the integers also covers \(p=2\).

For a concrete wiring, compute the borrow in \(u-i\) unconditionally, then gate its final bit with the selector. This keeps the borrow wires unique in both branches. Guard each zero check locally. Use equality trees for shared bits and subdivide edges for bipartiteness. This adds \(O(b)\) edges and constant-degree gates. With sufficiently large fixed \(s/(b+1)\), the maximum degree \(O(b^{3/4})\) meets \(\lceil s^{9/10}\rceil\). Edge count, \(P_0\), and \(\ell=1\) meet the linear bounds. Vertex count, description length and entry evaluation cost stay polynomial. One pass over the original digit tuples suffices, with one scalar call per tuple. The time and space bounds are unchanged. [Printed D.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf#page=53)

## Extension field

Take \(Q=p^k\), \(B=\lceil\log_2 Q\rceil\), and units given in a polynomial basis with its defining irreducible polynomial. A full-interval count only gives the multiplicity modulo \(p\). For example, in \(\mathbb F_9\) with \(a=h=1\), the true count is 8 and its residue is 2. Dividing 8 by 2 would give order 4, although the order is 1.

LZR Proposition 2.6 gives the complete factorization of \(N=Q-1\) under Theorem 2.2, the same printed D.1. Its input length is exactly \(\lceil\log_2(N+1)\rceil=B\). Handle \(Q=2\) directly. Starting at \(d=N\), repeatedly divide by a prime factor \(q\) when \(a^{d/q}=1\). Each successful division preserves the true order as a divisor of \(d\). At termination a larger multiple would still admit a division. Cyclicity now gives membership exactly when \(h^d=1\). On \([0,d)\) each bit query has zero or one match. The geometric filter sums over all \(j<N\) and \(N=-1\) in the field, so normalization recovers that bit in every characteristic. [LZR, Proposition 2.6 and its proof](https://eprint.iacr.org/2026/3020)

Write each block weight as a sum of terms \(2^t\alpha^j\) selected by its coordinate bits. A tuple selects one coordinate and bit per block. Its Boolean count gets the external weight \(2^{\sum t}\alpha^{\sum j}\) in the given field. For each block there are \(k\lceil\log_2 p\rceil\le 2k\log_2 p\le 2B\) choices. The selected labels are external constants. The predicate reads at most \(\lceil B^{3/4}\rceil\) ports, and polynomial-basis arithmetic evaluates it in polynomial bit time and space. Every count is at most \(dN\le N^2<2^{2B}\). Thus \(P_0=2B+1\), \(\ell=1\), and \(s=\Theta(B)\) suffice for the closed bipartite graph. LZR’s multiplier handles the full \(2B\)-bit integer product.

There are \(O(B^{1/4}+1)\) blocks. Streaming the choices costs at most \(B(2B)^{O(B^{1/4}+1)}\) contractions over all bit queries. Its logarithm is \(o(B/\sqrt{\log B})\). Including factorization, the deterministic bound is **\(2^{O(B/\sqrt{\log B})}\) bit operations and polynomial workspace**. This proof uses the explicit field presentation and the ordinary D.1 call. It requires no extra factoring hypothesis, GRH, generator, or stronger Lean schedule premise. [Extension note](../../../../code/bilinear/reviewer/follow-up/EXTENSION-NOTE.md)

## Computed checks and reproduction

The sandbox exposed a read-only copy and a private network namespace with only loopback. Python 3.12.3 ran with `-IB`, CPU 78, one OpenMP thread, and a 6 GiB address-space ceiling. All 23 source manifest entries and the 15 copied fixtures matched. The seven expected transcripts matched byte for byte. The eighth Python file, the graph module, also exited cleanly by itself with empty output. [Replay commands](unpublished:rb-bilinear-followup/replay.sh) · [Replay log](unpublished:rb-bilinear-followup/replay.log)

| Check | Observed result |
|---|---|
| Packed first moment | All 301 unit pairs at six primes matched, including 35 with integer moment at least the characteristic. Selector extensions matched exhaustively at widths 1–3. |
| Extension | All 698 unit pairs at field sizes 4, 8, 9, 25 passed. Of these, 22 had full multiplicity at least the characteristic. The first three fields also passed exhaustive triple-product expansion. |
| Literal graph and driver | 55 graphs, 3,460 traces, 19 rejected corruptions. All six driver answers matched, including nonmembership. |
| Original fixtures | 7,709 prime-field unit pairs, 840 digit queries and 5,565 multiplier products matched. Both digit negative controls detected the intended errors. |
| Independent combined check | Coordinate/bit tuples, integer counts, field weighting and least-log assembly agreed with a direct orbit for all 64 unit pairs in \(\mathbb F_9\). This test used the known factorization of 8. [Check](../../../../code/bilinear/audits/followup/check_f9.py) · [Output](../../../../code/bilinear/audits/followup/EXPECTED-check_f9.txt) |

From this job folder:

```bash
taskset -c 78 bash replay.sh > replay.log 2>&1
(ulimit -v 6291456 && OMP_NUM_THREADS=1 taskset -c 79 python3 -IB check_f9.py) > check_f9.log 2>&1
```

The general deductions above are paper arguments conditional on printed D.1. The finite runs check their stated examples. The literal driver implements the original bit-query algorithm with a tiny enumerating backend. Lean replay was excluded by the brief.

## Library notes

The review concerns the private revision and receipt. Under the folder-only instruction, the findings and [source ledger](SEARCH.md) remain here. No shared-library note IDs were created.
