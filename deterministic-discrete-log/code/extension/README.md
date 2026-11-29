# Extension-field wire tests

These two scripts check the finite networks and the recovery rule of the version 2 paper (Sections 2 and 3) in explicitly presented fields $\mathbb F_{p^n}$. They do not run the asymptotic counting engine. The time and space bounds are paper proofs. [Paper](../../paper/bilinear.pdf)

The audit system developed the scripts with the extension-field proof. A separate audit reran both and matched their recorded outputs. Its own fresh and independent checks are described in the paper, Section 10, and are not bundled here.

## Run

```sh
code/extension/verify.sh            # both tests
code/extension/verify.sh exhaustive # wire_test.py only, Python 3.10+
code/extension/verify.sh literal    # literal_test.py only
```

The driver copies the scripts to a temporary directory, runs each with `python3 -IB` and one thread, and compares the output with its expected file byte for byte. The exhaustive mode also adds up the table columns and checks the summary counts below. On one core the exhaustive mode takes about 25 seconds and the literal mode about 10 seconds.

The literal mode needs Bubblewrap and `libseccomp.so.2`. It reuses the published graph module `code/bilinear/reviewer/literal/graph.py` and checks its SHA-256, `033335eb43e563f856490d06b6d353c13df66730e2977cd9d0d3313193bd3cc3`. Set `GRAPH=/path/to/graph.py` if the module is elsewhere. The script expects the graph and `wire_test.py` at the root of a read-only sandbox, and it denies new sockets itself. The driver supplies that sandbox with no network. The script's first comment names the original runner, which this driver replaces.

## Files

| File | What it checks |
|---|---|
| `wire_test.py` | One irreducible polynomial for each field with $p\in\{2,3,5,7\}$ and $n\in\{1,2,3,4\}$, 16 fields up to 2,401 elements. For every ordered pair of units it compares the least logarithm or nonmembership found by doubling and bisection with a brute-force orbit. It also checks six fixed intervals per pair against the integer count. All arithmetic on packed integers is exact, and decoding uses the radix of the paper's packing lemma. |
| `EXPECTED-exhaustive.txt` | Recorded output of `wire_test.py`: per field, the modulus, unit pairs, orbit classes, members, interval queries whose count reached $p$, and positive counts that vanished modulo $p$. |
| `literal_test.py` | Builds 385 literal closed circuits from the published multiplier, comparator, equality trees and subdivisions, adds the packed unary weights, and sums 80,907 input traces. It checks four more circuits digit by digit against schoolbook polynomial products, and one undersized radix as a negative control. |
| `EXPECTED-literal.txt` | Recorded output of `literal_test.py`. |
| `verify.sh` | The driver above. |

## Summary counts

| Quantity | Value |
|---|---:|
| Fields | 16 |
| Unit pairs, least log or nonmembership | 6,292,076 |
| Members / nonmembers | 2,757,676 / 3,534,400 |
| Fixed interval queries | 37,752,456 |
| Queries whose count reached $p$ | 171,455 |
| Positive counts that vanished modulo $p$ | 9,158 |
| Literal circuit queries / input traces | 385 / 80,907 |

The test chooses a generator by exhaustive orbit search only to share work between unit pairs. The algorithm under test receives no generator, order or factorization. [Wire-test method](../../paper/bilinear.pdf)
