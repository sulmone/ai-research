**PARTIAL.** Assuming printed Theorem D.1, the bilinear filter transfers through a pairing of embedding degree \(k\) in \(2^{O(b/\sqrt{\log b})}\operatorname{poly}(kb)\) bit time, where \(b=\lceil\log_2 p\rceil\). For every polynomial \(k\), this matches the prime-field time exponent and uses polynomial space in \(b\).

The bound is deterministic given the field and a nontrivial pairing partner. Standard randomized setup gives an expected-time result from bare curve inputs. For arbitrary curves, the missing step is a coordinate-based equality test that fits D.1’s linear wire budget.

The refinement is a paper proof. Its interpolation step passed 216 exact polynomial-product checks.

[Short verdict](CODEX-FINAL.md) · [Proof and limitations](RESULT.md) · [Source checks](SEARCH.md)