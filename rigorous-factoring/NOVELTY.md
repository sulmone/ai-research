# Prior work and contribution

The paper proposes a 128-band schedule for KeyBreak’s two private coordinates. Under the assumptions of Theorem 1, it derives an expected bit bound for complete factorization of each fixed input. Its main obligation is to keep enough usable pairs in one sampled number field while bounding the work spent on all partially successful screens. The paper gives both estimates and charges failed descents. Historical priority for this combination remains open. [Theorem 1 and Appendix A](paper/paper.pdf) · [Audit](review/AUDIT.md)

| Prior work | What it already gives |
|---|---|
| Pomerance (1982), §4 | Rigorous multistage early abort in Dixon's factoring algorithm. Theorem 4.7 counts survivors, Theorem 4.8 charges the stages, and Theorems 4.9–4.10 optimize the cutoffs. The analysis treats one modular-square residue at the $L[1/2]$ scale. [Pomerance](https://math.dartmouth.edu/~carlp/PDF/analysiscomparison.pdf) |
| Kleinjung (2006), §3 | Orders tests on two cofactors and accounts for the cost saved on the second when the first fails. The choice of order uses estimates of test costs and success probabilities. [Cofactorisation strategies](https://www.hyperelliptic.org/tanja/SHARCS/talks06/thorsten.pdf) |
| Bernstein and Lange (2014), §3 | Analyze progressive ECM tests and admission costs in batch NFS under early-abort heuristics. [Batch NFS](https://cr.yp.to/factorization/batchnfs-20141109.pdf) |
| Dvijotham and coauthors, §1.1 | Optimize finite multistage schedules and their limiting cost for modular roots, with oracle preprocessing and heuristic cost assumptions. [Modular roots from a restricted oracle](https://storage.googleapis.com/deepmind-media/papers/Faster_Affine_Root_and_a_1024bit%20Computation.pdf) |
| Lee and Venkatesan | Analyze the expected cost of finding a square congruence for each fixed input. Its gcd can be trivial. [Rigorous analysis of a randomised number field sieve](https://arxiv.org/abs/1805.08873) |
| Le Gluher, Spaenlehauer and Thomé | Optimize asymptotic parameters within the classical heuristic NFS model. [Refined analysis](https://arxiv.org/abs/2007.02730) |
| KeyBreak (26 November 2026), building on Kasper Nielsen’s factoring-connection manuscripts | Provides multilevel descent, the analytic estimates used with the corrections in Theorem 1, and the steps from a relation to complete factorization. Its Dirichlet-GRH bound has coefficient about 2.966446 before rounding. [KeyBreak](https://crypto.sjtu.edu.cn/factoring.pdf) |

For the new schedule, the proof uses a common set of good primes to lower-bound the supply for both coordinates. A larger set bounds the number of attempts that reach each stage, even for inputs with many prime factors. The paper also optimizes private screening within the specified boxes. Its limiting coefficient of about 2.507600 applies to that operation alone. Algebraic smoothness recognition has the largest upper coefficient in the fixed-slack cost table. [Paper](paper/paper.pdf) · [Arithmetic checks](CHECKS.md)

The supplement uses 512 bands and two public top widths. Its proof shows that both widths share the same internal good states in one sampled field. Raw trials at the second internal level give the largest row, exactly $1972088177/790447500$ at three slacks of $10^{-4}$. The proof uses the same Dirichlet GRH and corrected KeyBreak inputs as the main paper. [Two-width supplement](paper/supplement-two-widths.pdf) · [Review scope](review/AUDIT.md#two-width-supplement)

The unconditional comparisons include Brox’s 14.1 bound, Cogentic's claimed 105 and KeyBreak's separate theorem at $10^{13}$. A separate AI audit found Brox’s argument complete, including the estimates for usable parents in one field and the cost of failed trees. The work has not been peer reviewed. [Comparison table](README.md#how-the-bounds-compare) · [Brox's dated argument](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8)

## The T3 paper (release 2.0)

The T3 paper keeps KeyBreak's multilevel descent and its estimates. It changes the descent step by step. Each change lowered the largest charge in an exact cost ledger. We call these changes new to this descent. We make no wider priority claim. [Paper, Section 1.4](paper-t3/paper.pdf)

| Rounds | Change |
|---|---|
| r03 | The next cutoff exponent is $e_B+\lfloor r(e_i-e_B)\rfloor$, so the excess above the factor base shrinks geometrically. Binary Jacobi symbols replace Euler's criterion for the character columns. |
| r04 | Fast arithmetic inside probe proposals. |
| r05 | The Cureton–Thorner zero-free strip makes character probes polynomial in length. Each private band gets its own first cutoff. |
| r06–r07 | A quantified diagonal in the concentration estimate, and the optimal finite private grid. |
| r08 | Lenstra's elliptic-curve method screens the private coordinates. The proof needs only a dense set of recognizable primes in each dyadic cell. A new estimate (6) on smooth group orders in half-Hasse intervals supplies them under RH. |
| r09 | Elliptic screening at the public top and a sparse kernel computation. |
| r11–r23 | Auxiliary fields, tiers of rational corrections, a same-field ideal step, bridges, one auxiliary bank, and a size-gated recursive call. These rounds are audited. r22–r23 also have a 3/3 committee round. See the [review index](review/REVIEW-INDEX.md). |
| r41–r44 | Timed calls of fixed earlier programs on both residual coordinates; a priced recovery branch after one capped Variant B epoch (r41); finishing one private coordinate before screening the other (r42); a rectangular private lattice search (r43); two residual timers on a shared base, with an exact exclusion for that cost model (r44). These rounds are audited and have a 3/3 committee round. The Fable seat's internal panels split 2–1; the dissenting panel's condition, an independent recompute of the r44 margins in a fresh arithmetic stack, was then met ([rb-r44-recompute](review/rb-r44-recompute/RESULT.md): R44-CONFIRMED). |

For r41–r44 the claim is narrow. Timers, restarts with a gated branch and recursive calls on smaller inputs are standard algorithmic devices. Recovering a ratio with unequal numerator and denominator bounds by reducing a scaled two-dimensional lattice is standard rational reconstruction. What we call new is their use and their exact costing inside this descent. The r44 exclusion of 1.9431365 holds only for its stated cost model. It is not a lower bound for factoring.

The (71′) result is negative. The audit [rb-h71-refute-r40](review/rb-h71-refute-r40/RESULT.md) shows that our own Variant B hypothesis fails on balanced semiprimes. We claim no contribution from it beyond this route.

| Prior work | Relation |
|---|---|
| KeyBreak (26 November 2026), building on Kasper Nielsen's factoring-connection manuscripts | The skeleton: multilevel descent, private roots, square certification and recursion, and the analytic estimates G.2–G.55 and H.1–H.32. [KeyBreak](https://crypto.sjtu.edu.cn/factoring.pdf) · [factoring-connection](https://github.com/kasper0406/factoring-connection) |
| Lenstra (1987); Lenstra and Pomerance (1992) | The elliptic-curve method and rigorous $L[1/2]$ factoring. |
| Younis (2024) | Smooth numbers in short intervals under RH. Estimate (6) transfers it to group orders. [arXiv:2409.05761](https://arxiv.org/abs/2409.05761) |
| Cureton and Thorner | The zero-free strip for Dedekind zeta functions used by the short probes. [Lean replay](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4) |
| Buhler, Lenstra and Pomerance; Coppersmith | Heuristic NFS constants $(64/9)^{1/3}=1.92299942707\ldots$ and about 1.902. Both are heuristic, not proved. Our values are conditional upper bounds proved on paper. We make no claim that this algorithm beats, matches or approaches the number field sieve. |
