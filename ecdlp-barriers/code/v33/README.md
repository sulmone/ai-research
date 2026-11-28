# Reproduce the v3.3 parity results

Run these commands at the package root. Each exits nonzero on a mismatch. Use 64-bit Linux, Bash, Python 3.11 or later, NumPy and python-flint. The tested versions were Python 3.14.0, NumPy 2.5.5 and python-flint 0.9.0. The scan also needs GCC with OpenMP and little-endian x86-64 with AVX-512F and AVX-512CD. The exhaustive scan has no portable scalar implementation. Membership uses the Zstandard 1.5.5 command and about 2.3 GB of temporary disk for the compressed basis. The recorded digest uses that compression version.

```sh
bash code/v33/run.sh witnesses
bash code/v33/run.sh endpoints
bash code/v33/run.sh membership
```

Set `PYTHON` to the Python executable with those libraries. The runner uses four OpenMP threads for the scan by default. `OMP_NUM_THREADS` controls the scan, `VERIFY_PROCS` the certificate workers (default four), and `TMPDIR` the scratch directory. Dependencies can also be supplied with `uv run --no-project --python 3.14 --with numpy==2.5.5 --with python-flint==0.9.0 bash code/v33/run.sh membership`.

## Two states that refute the conjecture

For the two counterexamples at $L=4096,8192$, number the sites from zero. Select the odd sites $2j+1$ with $256\le j<L/2$. Apply the following exchanges to the index $j$.

| $L$ | Add | Remove | $\ell_X(L-1)$ | $\ell_X(1-L)$ | Pair sum | Proposed maximum |
|---:|---|---|---:|---:|---:|---:|
| 4,096 | 4, 119, 127, 236 | 578, 582, 785, 1101 | 54,881 | 54,882 | 109,763 | 106,495 |
| 8,192 | 125, 136, 149, 176 | 1302, 1307, 3279, 3658 | 118,077 | 118,080 | 236,157 | 229,375 |

The single-endpoint limits were 53,248 and 114,688. Both endpoint contents also exceed the respective mixture ceilings of 53,247.5 and 114,687.5. Give the displayed state weight one, or repeat it in every packet.

The discovery checker sums reciprocal powers over each occupied row. The independent checker forms the row polynomials directly using prefix and suffix products. A coefficient of degree $k$ has valuation at least $k$. Thus a row minimum below 64 is exact from the first 64 coefficients modulo $2^{64}$. The direct checker retries each unresolved row at 128 bits and doubles precision until that row resolves. At the two lengths the largest row minima were 39 and 41, respectively. The row minima add because primitive polynomials over the residue field have nonzero product. The driver checks both methods against each of the four reported contents. [Reciprocal sums](witnesses/verify.py) · [Row products](witnesses/content.py)

## The exhaustive scan at length 32

Each mask pins both the row and column ports to the same state. The generator computes every coefficient of each local entry modulo $2^{256}$. The scanner enumerates both halves of the mask in disjoint tiles. It checks all coefficients until a differing bit determines the row valuation. An unresolved row at 256 bits fails the run. The driver checks all 230 pair-sum bins against the recorded histogram and checks the unique maximizer at each endpoint. The all-zero mask is included. [Generator](endpoints/coefficients.py) · [Scanner](endpoints/scan.c) · [Reference histogram](endpoints/pair-histogram.tsv)

| Mask | Occupied sites | $\ell_X(31)$ | $\ell_X(-31)$ | Sum |
|---|---|---:|---:|---:|
| `0xaaaaaaaa` | odd | 192 | 191 | 383 |
| `0x55555555` | even | 191 | 192 | 383 |

The runner-up sum is 255, attained by 32 states. Any mixture has smaller endpoint average at most half its average sum. Equal counts of the two masks attain 191.5 when the number of packets is even. This calculation uses the complete polynomials at the two endpoints.

## The membership certificate at length 32

Fix the row state to zero. For each column mask $X$ form $F_X(T)=\prod_x(1-(W(T)X)_x)$. Use the jet coordinates $F_X(0)$ and $[z^j]F_X(t+64z)$ at each nonzero node $-32\le t<32$, $0\le j<32$. There are 2,017 coordinates. Vanishing at those nodes with those multiplicities forces any polynomial of degree at most 2,016 to vanish identically.

| Targets in the localized span | Number | Slopes at $M=32$ |
|---|---:|---|
| Monomials of degree 0 through 2,016 | 2,017 | |
| Tapers of Lemma 3.3 at $u'=1,2,3,4,5$ | 5 | 32, 16, 10, 8, 6 |

The 2,017 selected columns form a basis over $\mathbb Z_{(2)}$ for the sampled jet lattice. Its index is $2^{63580}$ and its largest Smith exponent is 201. The other 2,079 sampled columns lie in the same lattice. The basis proves all the memberships in the full family of $2^{32}$ columns. The index of the full family remains open. [Sample](membership/certificate/states32.txt) · [Basis masks and column hashes](membership/certificate/basis.tsv)

The discovery run computed the same Hermite form at 512 and 576 bits. The smaller precision already resolves the sampled localized lattice because 512 exceeds the largest Smith exponent, 201. The 576-bit form cross-checks discovery. Replay uses the saved form directly. It regenerates every selected integer polynomial after clearing its common denominator, checks each hash and checks the regenerated archive against the original manifest. The distribution thus omits a redundant 2,264,938,701-byte file. The verifier independently rebuilds each selected polynomial, compares its bytes, and regenerates the target polynomials. It multiplies the jet columns by the scaled inverse of the Hermite form. Integrality for every target and full rank modulo two for the basis certify membership. The verifier also tests all remaining sample columns for integrality.

The two largest certificate files, `hnf.rows.gz` and `vector_residues.npy`, are stored in parts of at most 4,500,000 bytes (`hnf.rows.gz.part-00` and `-01`; `vector_residues.npy.part-00` to `-03`). `bash code/v33/run.sh membership` first runs [`certificate/assemble.sh`](membership/certificate/assemble.sh) on its scratch copy. The script concatenates the parts in order and checks each rebuilt file against its SHA-256 in `manifest.json`; it stops on a mismatch. To rebuild the two files in place, run `sh code/v33/membership/certificate/assemble.sh`. Running it again leaves matching files unchanged.

The file `vectors.slp` represents the integer weights after a common odd multiplier. The checker validates the circuit by Newton's identities and Cayley–Hamilton, proves that its divisions are exact, and cross-checks the weights modulo 65,537. It does not expand the millions of full-size integer weights. The earlier host replay passed all 2,022 target vectors with an odd integer multiplier whose residue modulo 65,537 is 2102. [Manifest](membership/certificate/manifest.json) · [Circuit](membership/certificate/vectors.slp) · [Verifier](membership/verify_vectors.py) · [Original host PASS](membership/host_verify_20261127-2239.log)

## Provenance

| Project source | Contribution to version 3.3 |
|---|---|
| Pathway pilot and our successor review | The pilot computed the positive-endpoint first-coefficient bound at 32. The successor derived the negative-endpoint bound and established the sharp pair maximum. |
| `s33-proof`, `s33-verify` | Discovery of the two exchanged states and a separate evaluation from the defining row polynomials. Their `verify.py` and `content.py` are copied here. |
| `s33-pairsum` | Independent enumeration recovered the maximum at 32 and supplied the exact runner-up and full histogram. The coefficients generator, C scanner and reference histogram are copied here. |
| `l32-membership` | Genuine column basis, jet lattice, combination circuit and host replay. The certificate inputs and Python routines come from that job. The runner regenerates the compressed column file in scratch, checks its frozen hash, sets worker limits and checks all sampled states. |
| `c-v33` | Package driver, comparisons with fixed results, documentation and staged replays. |

The alternating construction is prior work [INT-A]. The fixed-row method comes from [INT-8], the tapered witnesses from [INT-H], and the two-modulus implementation from the package's length-16 computation. The earlier scope audit is credited to an unnamed independent AI reviewer, run under a person's direction; not a human referee report. The explicit counterexamples and the length-32 checks come from the project jobs listed above.
