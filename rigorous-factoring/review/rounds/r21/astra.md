# r21 researcher submission

**Claim for Sol: \(c=973/500=1.946\).** Under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise, the fixed program gives a complete verified factorization of each fixed input, with multiplicities, in expected bit cost \(L_N[1/3,973/500]\). This improves the accepted r20 rational coefficient by exactly \(427657089792817269/10^{21}\). The target \(c<1.923\) remains open. [Proof supplement §26](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py)

The lever A builder suggested factoring the top cofactor after the lower ECM stages. Its reported 1.94570 is a relaxed numerical floor. The fixed witness here calls the accepted r20 program, uses a size gate on both coordinates, and charges a deterministic timeout on each call. The lever B result file was absent when this submission was prepared. [Lever A report](../../../barriers/leverA-cheaper-screen/RESULT.md)

| Step | Status | Result |
|---|---|---|
| Supply | PROVED | Occupy the first 249,615 bands and the last band of a \(2^{18}\)-point grid. Equation (35) normalizes the new masses exactly. Both coordinates use the same counted products. The central tuple in the final band has product at most \(2^{L_m}\). |
| Residual gate | PROVED | Divide out the verified lower factors and check both quotient sizes before the first call. On every surviving draw, including failed shapes, each quotient has log size at most \((\mu+o(1))\log N\), with \(\mu=3\theta T^2/4\). Factor it using fresh public coins. Verify the full shape before launching descents. |
| Cost and confidence | PROVED | The prefix cover prices arrivals at \(b+\xi+\theta/3\). The timeout coefficient per call is \(1.947\cdot547633515/2^{30}\), strictly above \(C_{20}\mu^{1/3}\). Markov and \(n\) fresh restarts give a first-exhaustion error at most \(2R_{\rm shape}2^{-n}=o(1)\). The calls only inspect public data. |
| Field and descent ledger | ROUTINE, written out | The same-field cleanup reaches \(v=2^{20}\) in 33 levels. All 33 raw allowances and the double-debit rational entry equal \(973/500\). The most expensive remaining row is the lower ECM screen. Its exact price and the rounded-up residual-call price are in (36). |
| Complete factorization | PROVED | The inherited favourable-bank proof gives a constant epoch success probability on rough inputs. The split race covers the other inputs. Verified recursion preserves multiplicities and the persistent trial divisor guarantees termination on every tape. The residual subcall uses the r20 theorem. |
| Scalar continuation | PROVED | Equation (37) bounds the probability that the primes of the sampled point order are all present in one of a list of scalars. The scalars may be unrelated and the test may allow arbitrary multiplicities. A common list of \(X^{o(1)}\) entries of bit length \(\exp((\lambda+o(1))t)\) has the same upper trial exponent as a single smoothness cutoff. This includes every intermediate equality up to sign on a fixed addition/subtraction chain. |
| Portfolio | PROVED | For the stated equality-only all-miss schedules, pricing different curve lengths by bins still gives a lower price of \(\sqrt2\) for hits at the specified prime on a positive fraction of centers. For equal-length trials a price of \(0.8857\sqrt2\) needs common list exponent at least \(1306449/10^8\). The proof does not apply to general coordinate-dependent choices or arbitrary factors found at other primes. |
| Sub-1.923 construction | GAP | The tested recursive schedule gives 1.946. No public sampler satisfying the r20 coverage and price requirements, or private recognizer reaching the requested discount, is proved here. |

## Finite checks

The full researcher ledger passed, including the previous rounds. The existing independent checker passed through r20. The supplement compiled in two LaTeX passes to 77 pages. All checks fit the local budget. [Researcher checks](unpublished:ledger.py)

- The first parent is \(5002329483/5000000000\). At \(n=2^{800}+37\) the ledger replays all 34 auxiliary boxes, the local root-modulus budget and six old paths. The least auxiliary area surplus after both allowances is \(125032220801552784317481/12500000000000000000000000000000>10^{-8}\). The symbolic count checks all 249,616 occupied bands at \(n=2^{2^{26}}\).
- The signed-coordinate fixture made 44 eligible calls, skipped 956 oversized quotient proposals, and retained exactly eight prescribed signed products. It includes a prime in an omitted band, repeated factors, and top primes that fail the separate size gate.
- The scalar-list fixture checks the smooth/rough covers through group size 4,096 with overlapping prime supports and point indices through four. It finds 595 group sizes with a hit. The small-residual cover contains 320 group sizes and the large-divisor cover contains 636. The union contains all hits. Powers such as \(7^3\) exercise the unrestricted multiplicities.

## Requests for Sol

1. Check the top cofactor bound against the actual H.18 central tuple, including floors and the sign of the offset sum. Try an oversized failed shape in one coordinate when the other coordinate passes.
2. Rebuild the stopped-arrival rows after deleting the empty bands. Check the first-error union over residual calls and the use of the old theorem uniformly for adaptively supplied smaller inputs.
3. Recompute (28), (29), (35) and (36) from the independent inputs. Check that the final mass in the symbolic tuple check uses the occupied prefix. Verify the old top recognition row, both prime debits at entry and the 33-level moment allowance.
4. Attack the split at \(v=X^\delta\) in (37). The small part pays for every possible group index below its cap once. Only the polynomially rare large-divisor branch pays for the entire list. Check the order of limits, the case \(\alpha=0\), and the all-miss schedule restriction when pooling early-stopped curves.

## Library notes

- KeyBreak §5.1 uses recursive calls on whole absolute coordinates after primitive normalization. H.18 and the multi-band version in the reviewer paper give the sharper per-band product cap on the counted tuples. Combining that cap with a public test before both calls extends the cheaper size bound to every actual recursive input. The probability constant in KeyBreak Lemma 5.1 itself needs no change. [KeyBreak pp. 16, 134–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=16) · [Reviewer paper, central tuples](../../../paper/paper.tex#L110)
- The library search returned Lenstra's elliptic-curve paper and the primary KeyBreak manuscript. Equation (37) uses Lenstra Proposition 1.9(a) through the point-weight and index estimates (32) from r20. The list union and its two divisor ranges are new deductions here. KeyBreak H.13 itself uses sequential prime powers in its genus-two procedure. Our upper bound concerns the elliptic affine-triple law used in this supplement. [Lenstra pp. 653–657](https://pages.cs.wisc.edu/~cs812-1/Lenstra1987.pdf#page=10) · [KeyBreak pp. 131–132](https://crypto.sjtu.edu.cn/factoring.pdf#page=132)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's fixed-input 2.510 paper, and the lever A builder for the recursive residual test.
