# The least logarithm in an explicit finite field

**Proved under the stated counting premises.** One deterministic machine finds the least exponent or reports that none exists. It works in every explicitly presented finite field, including characteristic two. Doubling the search interval isolates the first solution before the count can wrap modulo the characteristic. Packing field coefficients into integer digits lets the counting engine use its existing integer interface. [Full proof and transfer audit](PROOF.md)

## Statement and scope

Given a prime $p$, an irreducible polynomial $f$ of degree $n\ge1$, and units $a,h$ in $\mathbb F_p[T]/(f)$, put $b=\lceil\log_2(p^n)\rceil$. The machine returns $\min\{x\ge0:a^x=h\}$ or nonmembership in $2^{O(b/\sqrt{\log b})}$ worst-case bit operations and $\mathrm{poly}(b)$ space. This includes constructing every weight. No order, generator, factorization, or advice is supplied.

The counting premises are Anthropic's Lemma 8, Theorems A and B, equations (26), (34)–(35), and the explicitly constructed Appendix B pieces (53)–(55). The network uses LZR's proved, parsimonious integer multiplier, Lemma 2.3. The fixed schedule and polynomial-space analysis come from §6 of the prime-field note. A separate route assumes Mazor–Pass Theorems 6 and 8, Remark 4 and §§4–5. Its time is $2^{O(b(\log\log b)^2/\sqrt{\log b})}$, again deterministic and in polynomial space. [Anthropic](https://hexagonmath.org/2610.00577v1) · [LZR](https://eprint.iacr.org/2026/3020) · [Prime-field note](../../../../paper/bilinear.tex) · [Mazor–Pass](https://eccc.weizmann.ac.il/report/2026/347/)

The order is optional. If it is wanted, one plus the computed least log of $a^{-1}$ is the order of $a$. This also permits exact counts on arbitrary intervals. The proof checks a second route which factors $q-1$ by exact divisor counting on the same integer engine.

## Prior work and contribution

| Source | What it gives and how it bears on this result |
|---|---|
| Wells (1984) and Meletiou (1993) | Meletiou already derives extension-field logarithm digit formulas for a generator, using the bilinear equality indicator, and credits Wells for the earlier prime-field formula. The identity and its field of definition predate this work. [Meletiou, pp. 25–28](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf) · [Wells](https://doi.org/10.1109/TIT.1984.1056986) |
| Shanks | Baby-step giant-step covers a range of $q-1$ exponents with $O(\sqrt q)$ group operations up to lookup overhead and $O(\sqrt q)$ stored elements. Scanning giant blocks in order and keeping the least baby exponent returns the least hit for any base. The target gives a smaller asymptotic worst-case bound under different premises. [Generic bounds and references](https://arxiv.org/abs/2101.11500) |
| Adleman–DeMarrais (1993) | Already treats all finite fields, with a heuristic expected-time analysis of order $\exp(O(\sqrt{\log q\log\log q}))$. [Author abstract](https://doi.org/10.2307/2152932) |
| Barbulescu–Gaudry–Joux–Thomé | Randomized index calculus with heuristic quasipolynomial complexity in small characteristic. [Author abstract](https://eprint.iacr.org/2013/400) |
| Granger–Kleinjung–Zumbrägel | Proved expected quasipolynomial time on infinitely many explicit extensions for each fixed characteristic. Their all-extension statement assumes a conjecture about irreducibles. [Author abstract](https://arxiv.org/abs/1507.01495) |
| Kleinjung–Wesolowski, and Lido | KW prove expected time $(pn)^{2\log_2 n+O(1)}$, quasipolynomial for fixed $p$. Lido also gives a proved probabilistic expected quasipolynomial bound in small characteristic. These rates are faster there. Calling KW heuristic would misstate its theorem. [KW](https://arxiv.org/abs/1906.10668) · [Lido, Thm. 1.1](https://arxiv.org/pdf/2206.10327) |
| Liu–Zhang–Ren, ePrint 2026/3020 | Their DLP theorem treats prime fields and prime-order elliptic curves over prime fields. It assumes OpenAI's Cauchy–Hermite construction, takes $2^{O(b/\sqrt{\log\log b})}$ time and $2^{O(b/(\log b)^{1/4})}$ space. We use only their unconditional multiplier and wiring for the main route. [Preprint](https://eprint.iacr.org/2026/3020) |
| Prime-field note and reviewed extension follow-up | The prime-field Anthropic result already gives this time and space when $n=1$. Its separate follow-up already gives least logs in explicit extension fields at this rate under OpenAI D.1, via factoring and coordinate/bit selectors. This job extends the Anthropic and Mazor–Pass evaluations to those fields. [Base note](../../../../paper/bilinear.tex) · [Prior extension audit](../followup/RESULT.md) |
| Tulsyan, hexagon:2611.00115v1 | §1, Theorem 1.2 and §§1.4–1.5 give the same time scale for reduced forms, least square roots, least quadratic nonresidues, two divisor sums and the Gauss circle count. The general contribution includes shared-bit arithmetic graphs and counted prefix search. The paper reports exponential space. Its list of functions contains no finite-field DLP. [§1 of v1](https://hexagonmath.org/pdf/2611.00115v1) |

The contribution relative to those sources is a carry bound for the entire integer contraction, factorization-free recovery in every characteristic, and verification of the two integer-evaluator transfers. Subgroup membership also follows by factoring and powering. The search found no earlier source combining this input class, deterministic least-log output, polynomial space and the Anthropic premise. Absolute priority remains open. [Search ledger](SEARCH.md)

## Finite evidence, limitations and reproduction

All 6,292,076 unit pairs across the 16 requested field sizes agreed with direct polynomial-basis multiplication. The batched tests checked 37,752,456 interval queries, including 9,158 positive counts that vanished modulo $p$. Separately, 385 literal circuits passed on 80,907 input traces. Four additional circuits matched every unreduced polynomial coefficient. Run the following in the job folder. [Wire checks, field presentations and methods](WIRE-TEST.md)

    ./run-tests.sh literal
    ./run-tests.sh exhaustive

These are paper theorems conditional on the cited counting results. The finite tests exercised the network and recovery. They did not run the asymptotic clique engine or formalize the extension proof in Lean. The first clique schedule level requires at least $2^{1800}$ ports. No practical crossover follows.

## Library notes

The job's folder-only write instruction keeps the findings here. No shared-library note IDs were created. The source-specific findings are recorded in the table above, including the earlier D.1 extension, the distinction between heuristic and proved expected time, and the scope of Tulsyan's theorem. The new deduction and its premises are recorded in the proof.
