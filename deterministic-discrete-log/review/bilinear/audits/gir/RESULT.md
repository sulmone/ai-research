# Prime-field discrete logarithms by two counting methods

**Anthropic’s engine recovers the original deterministic time bound and polynomial workspace.** For a prime $p$ of bit length $b=\lceil\log_2 p\rceil$, it decides subgroup membership and returns the least logarithm in $2^{O(b/\sqrt{\log b})}$ bit operations. The proof uses the integer multiplier from ePrint 2026/3020, Lemma 2.3. It replaces OpenAI’s Theorem D.1.

Mazor–Pass’s elementary GIR construction gives a second deterministic algorithm in $2^{O(b(\log\log b)^2/\sqrt{\log b})}$ bit operations and polynomial space. Both upper exponents grow more slowly than the $b/\sqrt{\log\log b}$ in 2026/3020.

Each algorithm attaches an integer weight to every exponent bit and contracts one multiplier per count. Anthropic groups whole vertices by their number of ports. GIR keeps each vertex’s ports at one address and assigns a reader to each wire equality. The full-interval count detects nonmembership. At most $b$ further counts give the least logarithm. [Source rates, theorem and cost proof](PROOF.md)

The time result uses the printed counting engines. The polynomial-space refinement for Anthropic evaluates individual partition matrix entries by finite differences and streams the recursion. These are paper arguments. The DLP transfer and the space refinement have no Lean replay here. [Workspace proof](SPACE.md)

## Checks and reproduction

All 3,314 weighted queries agreed with direct enumeration on 881 base-target pairs. All 27 groupings of a test multigraph gave the same integer. The partition check matched 6,859 matrix entries and all 144 row/column pieces at one-bit clique width. The full asymptotic recursion was not benchmarked. [Filter and retrieval checks](../../../../code/bilinear/audits/gir/EXPECTED-check.txt) · [Partition checks](../../../../code/bilinear/audits/gir/EXPECTED-check_space.txt)

From this folder, run each command separately.

~~~sh
(ulimit -v 6291456 && OMP_NUM_THREADS=1 taskset -c 72,73 python3 -IB check.py)
(ulimit -v 6291456 && OMP_NUM_THREADS=1 taskset -c 72,73 python3 -IB check_space.py)
~~~

## Library notes

The folder-only brief keeps the findings here. No shared-library note IDs. The source ledger covers earlier multiplier grouping by Rudich–Rousseau and Kaarelson, and the filter audit’s Wells–Meletiou attribution. Priority remains open. [Search and source ledger](SEARCH.md)
