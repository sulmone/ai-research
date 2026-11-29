**BOTH-CLOSED.** For \(b=\lceil\log_2 p\rceil\), a uniform deterministic algorithm decides subgroup membership in \(\mathbb F_p^\times\) and returns the least nonnegative discrete logarithm of each member in \(2^{O(b/\sqrt{\log b})}\) bit time and polynomial space.

Appendix B leaves its piece constant unspecified. The chunked construction avoids needing its value by fixing \(x_0=18\) and computing the widths from the chunk tables. The accumulated recursion overhead stays below the target exponent. The Mazor–Pass interpolation also fits polynomial space at its weaker rate.

The numerical checks passed across the first recursive threshold and through two recursion levels. The full result is a paper proof with finite arithmetic checks.

[Job verdict](CODEX-FINAL.md) · [Proof and reproduction](RESULT.md) · [Numerical results](../../../../code/bilinear/audits/space-uniform/EXPECTED-check_space.txt)