# Round r39 researcher report

**GAP.** The established fixed-input expected complete-factorization coefficient is **194571/100000** under the standing premises. Variant B gives **382107/200000** conditional on a uniformly positive lower bound for $D_N+B_N$. This round narrows where direct factors can supply that bound. It gives a two-sided test of the retained dependence probability using a fresh completed row. The arithmetic lower bound remains open, including on balanced semiprimes.

## Direct factors on rough inputs

1. **PROVED, (101).** Write $n=\operatorname{bit}(N)$, $t=3+\lceil\log_2 n\rceil$ and $U=\exp(102(t+2)\Lambda)$. If $P^-(N)\ge U^3$, the direct-factor term is $o(1)$ uniformly. This covers every fixed positive power threshold in $M_o$ and allows least prime factors of size $M_o^{o(1)}$. On this larger input class a uniformly positive dependence probability remains necessary. [Supplement (101)](../../../frozen/supplement-r44.tex#L10849)
2. **PROVED, (102).** Except at $O((\ell/V)^2)$ slopes modulo each parent prime, the raw box has at least a constant times $V^2/\ell$ ranks. On paths preceding the first exception, an upper bound of $C_i/\ell$ expected parent visits cancels the $\ell$ in the raw point mass. Each proposed point has only polynomially many possible parents on the realized field. For the next prescribed root, primitive verified fractions have spacing at least its prime divided by $V^2$. This propagates the visit bound through all old boxes, including pass-throughs and failed searches. Summing the excluded top slopes uses the offset law. Summing the internal slopes uses (G.20) on original proposals. The $2/51$ area margin pays for the growth of $C_i$ when $V>U$. [Supplement (102)](../../../frozen/supplement-r44.tex#L10894) · [KeyBreak H.2, pp. 127–129](https://crypto.sjtu.edu.cn/factoring.pdf#page=127)
3. **PROVED, (102a).** On other rough inputs, apart from $o(1)$, an old direct factor must have a source prime $q<U^3$ at depth at least $250000$ and width $V>q^{1/3}$. The fixed depth is an asymptotic statement. Lower and upper sets of ranks bound the probability of such an exit. Their exact hazards use the padded binary rank denominator and stop at the first mark of the corresponding set. They include every reached failure at an adaptive parent and the actual stage and attempt caps. **GAP.** These bounds do not establish uniformly positive $D_N+B_N$ on the remaining inputs. [Stopped sums in (102a)](../../../frozen/supplement-r44.tex#L11003)

## Dependence on the actual draws

4. **PROVED, (103)–(104).** Draw $h-1$ independent completed pilot tapes on a supplied pool. Each prefix spans a subspace together with $W_*$ in the full registry. Let $m'_j$ be the probability that a fresh completed row belongs to that subspace and has fewer than $4H_0$ visits outside the exceptional parents for the pilot cover. Sum these probabilities over prefixes, cap the sum at one, and average with the original $p^h$ weight to get $C_N$. The retained dependence probability satisfies $(1-e^{-1})C_N/2-o(1)\le B_N\le 2C_N+o(1)$. Compare each pilot row and an independent test row against the same prefix. Until the first hit, their probabilities of a sole first hit agree. The pilot fixes every test population before any test draw. Equation (94) bounds the cost of deleting high-visit test rows. The full span includes both old and shared rational coordinates. [Pilot comparison](../../../frozen/supplement-r44.tex#L11042)
5. **GAP.** The needed lower bound is equivalently on $C_N$ on (101), and on $D_N+C_N$ elsewhere. No arithmetic estimate shows that the cumulative fresh-row mass reaches a fixed positive threshold with uniformly positive weighted probability. The pilot argument uses no rare-rank assumption and supplies no population meeting the two thresholds in the checker's third request.

## Costs and finite checks

**ROUTINE, written out.** The extra-family public scan still binds. The pilot and stopped hazard sums are proof quantities. [Exact ledger](../../../frozen/ledger-r44.py#L6240)

| Operation | Exact coefficient |
|---|---:|
| Public scans and resampling | 382107/200000 |
| Private collection including failures | 11131623231223334761/5827741286400000000 |
| Augmented solve | 47/25 |
| Reconstruction and verification | 6063/3200 |

The full researcher ledger passed. Direct enumeration matched 640 finite strip counts, covering 330 nonprimitive point occurrences and 339 empty strips. At $\ell=2^{31}-1>V=2^{29}$ the floor sums verified three regular slopes and one empty slope. Across 256 capped rank tapes the lower-mark, actual-factor and upper-mark probabilities were $63/128,39/64,105/128$. Across 4096 pairs of batches, the pilot dependence probability was $98/125$, the independent hit probability was $3551/5000$, and the mean capped prefix mass was $439/500$. The supplement compiled twice with resolved references. [Finite checks](../../../frozen/ledger-r44.py#L6078)

## What the checker should attack

- Check the bound on raw point visits in (102) when one nonprimitive proposal has several possible parent primes. Check the switch to primitive fractions at child generation, including identities and repeated launches.
- Check the original-law root average at the first exceptional internal slope. Check the prime-by-prime small-square bound when a smaller divisor of the same input lies below $U^3$.
- In (102a), check which ranks force a proper gcd before recognition and which enter only the upper set. In (104), check ties in the first-hit race and the use of (94) after conditioning on the entire independent pilot.

## Library notes

The research library and local index were searched for special-prime box counts, NFS rank estimates and independent tests of predictable hits. KeyBreak H.2 gives equal binary-block mass per rank. Its printed (H.3) bounds the **upper** cardinality at a rational-good request. The lower cardinality in (102) follows here from a shortest-vector criterion for the raw lattice and the dimensions of (G.5). It applies even for $\ell>V$. The existing $O(1/\ell)$ coefficient-root estimate of (G.20) suffices to average the exceptional internal slopes. This round changes no KeyBreak constant. [KeyBreak (G.5), pp. 104–105](https://crypto.sjtu.edu.cn/factoring.pdf#page=105) · [KeyBreak (G.20), p. 109](https://crypto.sjtu.edu.cn/factoring.pdf#page=109) · [KeyBreak (H.3), pp. 127–128](https://crypto.sjtu.edu.cn/factoring.pdf#page=127)

Credit to KeyBreak, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 paper, and the Design B, Variant B and relative-rank auditors.
