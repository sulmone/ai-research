# Staged private shapes in fixed-input randomized integer factorization

**Preprint, 28 November 2026.** For each fixed integer $N\ge 2$, this project gives randomized algorithms for complete prime factorization, including multiplicities, that terminate on every random tape. Under the assumptions of Theorem 1, the two-width, 512-band variant in the supplement has expected bit cost at most $L_N[1/3,2.495]$ as $N$ grows (exact fixed-slack upper-bound coefficient $1972088177/790447500\approx2.49490$; conditional, AI-audited, not peer reviewed; see below). The main paper's Theorem 1, with one top search width, gives $L_N[1/3,2.510]$; it has had more review rounds than the supplement. The expectation is over the algorithm’s own random choices. The count includes failed attempts, factor extraction and recursive splitting. [Paper (PDF)](paper/paper.pdf) · [TeX source](paper/paper.tex)

The starting point is KeyBreak's multilevel descent, which builds on Kasper Nielsen's factoring-connection manuscripts. The algorithm screens two coordinates through 128 bands of prime sizes before it pays for a descent. The proof must show both that enough usable pairs survive in one sampled number field and that few attempts reach the expensive stages. Algebraic smoothness recognition has the largest upper coefficient in the fixed-slack cost table. [Paper, Theorem 1 and Appendix A](paper/paper.pdf)

A supplement proves a fixed-slack coefficient below **2.495**, exactly $1972088177/790447500$ at the stated slacks. It uses the same assumptions as Theorem 1. An independent AI audit (of the first version) and all three seats of an AI committee (after one revision) accepted the conditional result. The supplement has not been peer reviewed. [Supplement (PDF)](paper/supplement-two-widths.pdf) · [TeX source](paper/supplement-two-widths.tex) · [Review scope](review/AUDIT.md#two-width-supplement)

## What machine-checked GRH buys

The pinned Lean proof establishes ordinary RH and Dirichlet GRH for all positive conductors. Theorem 1 also uses the corrected KeyBreak estimates listed in §1 and the wider-band argument in §2 and Appendix A. These steps and both resulting expected bit bounds ($2.510$ and $2.495$) are paper arguments. The Lean theorem in this project covers a finite counting step for adaptive screening. The analytic estimates and the deduction of the full running time received a separate AI audit. [Pinned GRH proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) · [Audit](review/AUDIT.md) · [Counting theorem](code/checks/Admission.lean)

## How the bounds compare

Here $L_N[1/3,c]=\exp((c+o(1))(\log N)^{1/3}(\log\log N)^{2/3})$. These are asymptotic coefficients. The practical crossover for the staged algorithm is unknown.

| Method | Coefficient $c$ | What the number measures |
|---|---:|---|
| General number field sieve | 1.923 | Heuristic running-time estimate for general factoring. [Buhler, Lenstra and Pomerance](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1993e/art.pdf) |
| This preprint | **2.510** | Fixed-input expected bit bound at fixed positive slacks, using the proof inputs above. [Theorem 1](paper/paper.pdf) |
| Two-width supplement | **< 2.495** | Fixed-input expected bit bound with all three slacks equal to $10^{-4}$. Raw trials at the second internal level have the largest cost row. [Supplement](paper/supplement-two-widths.pdf) |
| KeyBreak, Theorem 1.2 | 2.97 | Fixed-input expected bound under Dirichlet GRH including zeta. The largest row before rounding is about 2.966446. [KeyBreak, Theorem H.9](https://crypto.sjtu.edu.cn/factoring.pdf) |
| José Brox | 14.1 | Unconditional fixed-input expected bit bound. A separate AI audit found the argument complete. It has not been peer reviewed. [Dated argument](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8) · [Audit scope](review/AUDIT.md#broxs-unconditional-bound) |
| Cogentic | 105 | Claimed unconditional expected bound for complete factorization. [Randomized factoring manuscript](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/integer_factorization/paper.pdf) |
| KeyBreak, Theorem 1.1 | $10^{13}$ | Separate unconditional bound for complete factorization. [KeyBreak manuscript](https://crypto.sjtu.edu.cn/factoring.pdf) |

## Checks and review

Run `./code/verify.sh` from this project folder. It checks file digests, compares nine Python logs and one Lean log with fresh runs, and rebuilds both PDFs for text comparison. Exact arithmetic puts the algebraic row between 2.50914981260740 and 2.50914981260743. [Requirements and results](CHECKS.md) · [Recorded checks](code/checks/)

Diana Sulmone directed two separately configured AI agent systems. The second system audited the argument. Two reviewers requested more support for the wider prime bands. The subsequent source audit supplied the derivations in Appendix A. No human referee has reviewed the paper. [Authors](AUTHORS.md) · [Review history](review/AUDIT.md) · [Prior work](NOVELTY.md)

The project uses the Apache License, Version 2.0. [License](LICENSE) · [Notice](NOTICE)
