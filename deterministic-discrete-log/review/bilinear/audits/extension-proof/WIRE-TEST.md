# Wire tests

All 6,292,076 ordered pairs of nonzero elements agreed with a brute-force orbit oracle. The tests use one irreducible polynomial for each of the 16 fields with characteristic 2, 3, 5 or 7 and degree 1 through 4. The largest field has 2,401 elements. Both runners completed with exit code zero.

| Measurement | Result |
|---|---:|
| Unit pairs checked for least log or nonmembership | 6,292,076 |
| Members / nonmembers | 2,757,676 / 3,534,400 |
| Fixed interval queries compared with an independent integer count | 37,752,456 |
| Queries whose integer count reached or exceeded the characteristic | 171,455 |
| Positive counts that gave zero in the field | 9,158 |
| Integral contraction classes in the batched test | 23,426 |
| Literal unary-weight circuit queries / input traces in their sums | 385 / 80,907 |
| Additional literal circuits compared coefficient by coefficient before either reduction | 4 |

The six fixed intervals per pair are empty, the first singleton, the first half, a middle interval, the last two positions, and the full range. Some coincide in the smallest fields. Search also uses its own adaptive prefixes. Each fixed query checks the negative scalar modulo the characteristic. The recovered order and least log give the exact integer count, checked separately for every fixed query. Within a prefix containing at most one solution the signed contraction recovers the exact integer directly. Testing raw residues as exact counts on *every* interval would fail.

## Literal wires

The literal test reuses the published graph constructor for the two-layer transform multiplier, equality trees, edge subdivisions and borrow comparator. It adds the lower-bound test and a packed integer sink for each bit of the target exponent and product exponent. Each graph is closed. The test checks incidence at every port, bipartiteness and bit labels at both ends of each edge. It also evaluates every local tensor on boundary traces and checks that rejected inputs have zero weight. [Test](../../../../code/extension/literal_test.py) · [Reused graph](../../../../code/bilinear/reviewer/literal/graph.py)

The core is functional. For fixed input words, the test propagates the unique internal trace, checks the integer output against the ordinary product, and sums its weight. It ranges over the whole binary input box for fields of size at most nine. In the other fields it sums all allowed input pairs on three intervals and probes rejected boundary inputs separately. Cases include late exponents, high product bits, nonmembers and cancellation in small characteristic. The per-graph physical edge counts range from 532 to 2,310. Four more circuits check every unreduced radix digit against independent schoolbook polynomial convolution. A deliberately narrow radix corrupts the constant polynomial 3 in the field of four elements. [Literal transcript](../../../../code/extension/EXPECTED-literal.txt)

## How the exhaustive contraction fits

For the fields in the test, both the entire word j and the entire product word z fit the permitted block width in §3 of the proof. The test uses one canonical packed field power per word. It sums and multiplies arbitrary-precision integers and reduces after the requested interval sum. It evaluates this graph after eliminating its uniquely forced product and comparator wires. The separate literal test exercises those wires and the original bit-by-bit weighting. [Batched code](../../../../code/extension/wire_test.py) · [Per-field moduli and results](../../../../code/extension/EXPECTED-exhaustive.txt)

The following equalities justify sharing integer work across unit pairs. Only the finite test chooses a generator g by exhaustive orbit enumeration. Write M=q−1, a=g^A, h=g^H and P(e)=pack(g^e). For fixed i the integer row sum is

    D(H,−Ai) = sum over 0 ≤ j < M of P(Hj) P(−Aij).

For any unit t modulo M, D(tH,tU)=D(H,U) exactly, since j maps bijectively to tj modulo M. This reindexing preserves both packed factors separately. No field automorphism or geometric-sum evaluation is assumed. The test assigns an index to every pair (H,U) and evaluates the dot product once per diagonal orbit. For each representative (H,A), it builds integer prefix sums of D(H,−Ai). Subtract two prefixes before unpacking. A simultaneous unit multiple of (H,A) gives the same integer prefix vector, so every adaptive query and answer can also be shared within that orbit. The unreduced integers need not agree with the unary-bit circuit's unreduced integers. Both represent the same value after reduction.

Independently, the oracle multiplies by each actual base in the polynomial basis until the first return to one. It lists matching positions for every actual target and checks the least log, nonmembership and interval counts. The order used by the exact-count routine comes from one plus the computed log of the inverse, then is checked against the independent period. No brute-force reference value is fed to prefix search.

## Reproduce

From this folder run the two commands below. Python 3, Linux bubblewrap, libseccomp, the published graph at the path in the runner, and the job's shared memory wrapper are required. The runner pins to sets an 8 GiB address-space ceiling, and uses the enclosing job cap. It runs the reviewed code under a read-only bubblewrap root, denies new sockets and io_uring, and checks that socket creation fails before importing the reviewed graph.

    ./run-tests.sh literal
    ./run-tests.sh exhaustive

The graph source SHA-256 was 033335eb43e563f856490d06b6d353c13df66730e2977cd9d0d3313193bd3cc3. The transcripts record integer checks. The batched test uses tables sized for these finite fields and exercises no asymptotic clique recursion. The paper proof supplies the general time and space guarantees. [Runner](unpublished:fpn-dlp-1129/run-tests.sh) · [Proof](PROOF.md)
