**UNCONDITIONAL-VIA-ANTHROPIC.** Under the stated meaning of “unconditional,” least discrete log and subgroup membership in \(\mathbb F_p^\times\) retain deterministic \(2^{O(b/\sqrt{\log b})}\) bit time and polynomial space.

1. **Anthropic.** The exact integer scalar \(Z(I)\) weights each accepted pair once. The least residue of \(-Z(I)\bmod p\) counts matching exponents. The full count gives membership and, when positive, the base order. At most \(b\) restricted counts recover the least log. [Rebuild, lines 23–32](../../../audits/gir/PROOF.md)

   With \(N=\Theta(b)\) multiplier-network ports, whole-vertex packing gives \(gP=O(N)\) and \(K^2L=O(N)\). The log costs are \(g\log K\) for grouping, \(O(N/\sqrt{\log N})\) for recursion, \(O(K^2\log N)\) for arithmetic, and \(O(N/K+\log b)\) per queried-entry cost on the log scale. The query cost multiplies runtime. **MINOR:** uniformity uses one fixed admissible piece constant. Streaming logarithmic-width chunks preserves the exponent and polynomial space. [Theorem A, lines 28–38, 149–151, 162–166](https://hexagonmath.org/2610.00577v1) · [Packing, lines 36–47](../../../audits/gir/PROOF.md) · [Chunk recurrence, lines 45–61](../../../audits/d1-verification/RESULT.md)

2. **Mazor–Pass.** Yes. Remark 9 explicitly varies \(\delta\) with \(N\). Whole-vertex addresses keep weights local and equality readers keep rounded capacity linear. Hints, incidence subsets and cluster assignments cost \(O(\delta N+\delta N\log(e/\delta)+N/g)\) in the exponent. Streamed interpolation adds \(O(u\log N)\), yielding the claimed \(O(b(\log\log b)^2/\sqrt{\log b})\) exponent in polynomial space. [MP, lines 312–325, 622–636, 830–836](https://eccc.weizmann.ac.il/report/2026/347/) · [Rebuild, lines 51–60](../../../audits/gir/PROOF.md)

3. **Multiplier.** Lemma 2.3 is unconditional. Explicit invertible transforms, coefficient bounds and forced carries prove parsimony, linear edge count and polynomial local evaluation. [Lemma 2.3, lines 9–77](https://eprint.iacr.org/2026/3020)

4. **Elliptic curves.** No improvement follows here. The field filter evaluates \(h^j a^{-ij}\). The curve proof uses factor bases and terminal-preserving contraction across candidate-label lookups. [LZR abstract, lines 17–30](https://eprint.iacr.org/2026/3020)

### Next steps

Formalize the chunk recurrence to independently check workspace. First milestone: verify one recursive level’s volume, query cost and stored-bit bounds.