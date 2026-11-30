# Rigorous randomized factoring

**Release 2.0, 29 November 2026. Preprints. AI systems produced the mathematics, code and text, audited the work and cast the votes. No human referee has checked it.**

This is a conditional asymptotic upper bound. Its constant exceeds the heuristic GNFS constant $(64/9)^{1/3}\approx1.92300$. It is not a cryptographic break, and no implementation or timing comparison at cryptographic sizes is reported.

This project gives randomized algorithms that completely factor every integer $N\ge 2$, with multiplicities. They halt on every random tape. We bound the expected bit cost for each fixed input. The expectation is over the algorithm's own coins only. The cost counts failed attempts, factor extraction and recursive splitting. Here $L_N[1/3,c]=\exp((c+o(1))(\log N)^{1/3}(\log\log N)^{2/3})$.

## The headline: 1.9431417, under RH, Dirichlet GRH and the corrected KeyBreak estimates

The T3 paper, "Factoring every integer $N\ge2$ in expected randomized bit time $L_N[1/3,1.9431417]$, assuming RH, GRH for Dirichlet $L$-functions and the corrected KeyBreak estimates", proves an expected bit cost of at most $L_N[1/3,1.9431417]$ on a multitape Turing machine. The exact coefficient is $19431417/10000000$. This is round r44. The result is conditional. It uses three number-theoretic premises:

1. The Riemann hypothesis.
2. GRH for Dirichlet L-functions. We assume RH and this GRH and cite the pinned Lean project separately.
3. The analytic estimates of the KeyBreak manuscript, with three corrections and, from r19 on, the guard-(29) change. The manuscript is not refereed.

Two supporting theorems enter the proof. They are not premises:

- the Cureton–Thorner zero-free strip $\Re s>31/32$ for Dedekind zeta functions, used by the short probes. It is unconditional. It is an unrefereed preprint, a Lean replay exists, and our audit [rb-ct-premise](review/rb-ct-premise/RESULT.md) found its use sound;
- Younis's theorem on smooth numbers in short intervals, which holds under RH.

The audits and the committee voted under the three number-theoretic premises and "the r09 short-probe premise", which is the use of the Cureton–Thorner strip.

Appendix B of the paper (release 3.1.0) proves that the r44 program runs on a fixed multitape Turing machine within its ledger. So the bound no longer assumes the multitape refinement. An adversarial AI audit passed this proof ([multitape-audit](review/multitape-audit/RESULT.md): AUDIT-PASS; [proof job](review/multitape-implementation/RESULT.md)). No human has checked it. The Lean interfaces for r09 and r44 still take `MultitapeRefinement` as a hypothesis.

Each of rounds r41–r44 passed an independent AI audit. All three seats of an AI committee voted for 1.9431417 on 29 November 2026. The Fable seat's internal panels split 2–1; the dissenting panel's condition, an independent recompute of the r44 margins in a fresh arithmetic stack, was then met ([rb-r44-recompute](review/rb-r44-recompute/RESULT.md): R44-CONFIRMED). Earlier the same day, the committee accepted 1.94571 (r22) 3/3, after one seat withdrew a dispute about the rounds below 1.998. The sections below give the record. [Paper (PDF)](paper-t3/paper.pdf) · [Hexagon: hexagon:2611.01427](https://hexagonmath.org/2611.01427) · [TeX source](paper-t3/paper.tex) · [Review index](review/REVIEW-INDEX.md)

## The ladder

Each round gives a smaller coefficient. The paper labels every value with its status.

| Rounds | Coefficient | Status |
|---|---|---|
| r03 | 7/3 ≈ 2.333 | audited; committee 3/3 |
| r04 | 2.2825 | audited; committee 2/3; exposition gap in the multiplication argument |
| r05–r07 | 2.2532 down to 2.24836 | audited |
| r08 | 2.169 | audited; committee 3/3 (one seat conditions on estimate (6)); the headline of earlier drafts |
| r09 | 2.1546302153 | audited; ledger arithmetic checked in Lean |
| r10 | none | the round records its own gap |
| r11–r13 | 2.144179 down to 2.0178957 | audited |
| r14 | 1.998 | audited; three of four red-team seats found no fatal error, and one headed a finding on (6) FATAL, though its own derivation reaches the bound of (6), −13/50 |
| r15–r18 | 1.99639 down to 1.946435 | audited; dispute resolved 29 Nov 2026 |
| r19–r21 | 1.9464277 down to 1.946 | audited; dispute resolved 29 Nov 2026; guard (29) checked (audit rb-guard29, SAFE) |
| r22–r23 | 1.94571 | audited; committee 3/3 (dispute resolved 29 Nov 2026); guard (29) checked (audit rb-guard29, SAFE) |
| r24–r40 | none | these rounds study the conditional route below; they give no new coefficient |
| r41 | 19457/10000 = 1.94570 | audited; committee 3/3 (the vote covers r41–r44) |
| r42 | 7773/4000 = 1.94325 | audited, with one correction (character bound 5/11 < 1/2); committee 3/3 |
| r43 | 38863/20000 = 1.94315 | audited; committee 3/3 |
| **r44** | **19431417/10000000 = 1.9431417** | **audited; committee 3/3 (Fable panels 2–1; the dissenting condition met by rb-r44-recompute); erratum to p. 164 of the frozen text** |

"Audited" means an independent AI audit found the round established. It does not mean a committee round.

Lean's kernel checks the finite ledger arithmetic of r09–r23 and r41–r44: every coefficient, runner-up, margin and exclusion cover. It does not check the analytic premises behind the charges. Estimate (6) is proved in Lean, by the route of the paper's Appendix A, from three named premises: RH, the Weil explicit formula and a count of zeros in unit windows. From the three premises, Lean proves r09 H01 directly and proves a restatement of r44 H01 in `lean-six`. A text comparison checks agreement with `lean-step3`. The r09 and r44 reductions are Lean interfaces; their expected-cost statements are not yet proved.

## The dispute and how it was resolved

- **28 November 2026.** In the r20 committee round, two seats found r20 established. The third seat, Claude Fable 5.2, stopped at 1.998. For r15–r17 it asked for a uniformity argument across stacked banks. For r18–r20 it asked for an audit of how bad ideal mass propagates through up to 119 correlated levels of one field draw. r21–r23 inherited the dispute. A Carbon referee run also found that guard (29) had not been checked against KeyBreak's text.
- **29 November 2026, two audits.** [rb-recurrence-dispute](review/rb-recurrence-dispute/RESULT.md) rates the recurrence and the stacked banks SOUND. Over 119 levels the polynomial error is at most $D^{358-3A/2}\le D^{-A}$. [rb-guard29](review/rb-guard29/RESULT.md) rates guard (29) SAFE against KeyBreak pp. 109, 123 and 126.
- **29 November 2026, committee round 1.** All three seats accepted both audits. Fable withdrew its dissent for r15–r20. It kept a dissent on r22–r23, which it read as dependent on hypothesis (38).
- **29 November 2026, committee round 2.** All three seats found that 1.94571 does not use (38), the public-row sampler or the point-order bound as an unproved input. All three found the r22 size gate sound. All three voted 1.94571. Fable withdrew its remaining dissent. [Committee rounds](review/committee-dispute-1129/)

The seats voted under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise (the use of the Cureton–Thorner strip, a supporting theorem in the paper).

## Rounds r41–r44

The four rounds use the same premises as r22. None uses hypothesis (38), (71), (71′) or $C_\sigma$. None uses the open split probability of Variant B. Each round factors the residual private coordinates by timed calls of a fixed earlier program, after exact size gates. r41 and r42 call r22. r43 and r44 call r42.

- **r41, 1.94570.** Each attempt first runs one capped epoch of a revised Variant B. After a failure, a recovery branch opens with probability $L[-7033/200000]$. Recovery calls r22 on both residuals. The restart charge is at most 7033/200000. The bound holds even if the Variant B epoch never splits.
- **r42, 1.94325.** The program finishes and verifies one private coordinate before it screens the other. The audit corrected one step: the public elliptic filter deletes another 1/16 of each prime cell, so the character bound is 5/11 + o(1). That is still below 1/2.
- **r43, 1.94315.** A rectangular private lattice search. A scaled lattice recovers every counted pair.
- **r44, 1.9431417.** A shared base and two residual timers. The same cost model also excludes 1.9431365. That is a bound for that model only. It is not a complexity lower bound.
- **Erratum.** Page 164 of the frozen r44 text cites equation (26) for a field constraint. The right sources are §16 and §23. The audit derives the inequality directly. The frozen file is unchanged. The paper records the correction.

[Audits r41–r44](review/REVIEW-INDEX.md#rounds-r41r44) · [Committee round](review/committee-r41-r44/) · [Paper, Section 24](paper-t3/paper.pdf)

## The open risks

- **Estimate (6).** Every value below r07's 2.248355 uses it. One red-team seat (Gemini 4 Carbon) headed a finding on it FATAL. It said an exponent in the mean-square bound has the wrong sign, but the same paragraph of its report computes that exponent as written (+1/2) and sums the exponents to −13/50, the paper's bound. Four other reviews recompute that bound as written: the r08 audit, the dedicated audit rb-younis-6, the r17 audit and the Opus red team. In the r20 round the Carbon seat stated the same bound. The committee accepted (6) in the r08 round, with one seat accepting it conditionally. The red-team report stays on record unchanged; it has no closing verdict. A numerical check confirms the kernel scaling and the Plancherel normalisation, not bound (7) ([num-kernel-scaling](review/num-kernel-scaling/RESULT.md)). It is still the main risk. A later outside read by Gemini 4 Carbon, given only the paper, recomputed (6) and found it sound; it is the same model, so it is not independent ([outside read](review/carbon-outside-read-1129/README.md)). [Details](review/REVIEW-INDEX.md#estimate-6-and-the-carbon-red-team-seat)
- **AI-only review.** The dispute was resolved by AI audits and an AI committee. No human has checked the 119-level recurrence or guard (29).
- **Thin margins in r41–r44.** In r44 the second residual timer is about $8.4\cdot10^{-8}$ below the coefficient. The Fable seat's internal panels split 2–1; the dissenting panel's condition, an independent recompute of the r44 margins in a fresh arithmetic stack, was then met ([rb-r44-recompute](review/rb-r44-recompute/RESULT.md): R44-CONFIRMED). The recompute checks the arithmetic only, not the inherited estimates. If r41–r44 failed, the best remaining value would be 1.94571 (r22).
- **The cost model.** Appendix B gives a paper proof of the multitape implementation of r44, and one AI audit passed it. It is AI-written and AI-checked. The Lean interfaces for r09 and r44 still take `MultitapeRefinement` as a hypothesis. Lean asks for one coin coupling for all inputs and a time bound against each run's own bill. Instantiating the stage implementations and proving that statement remain open.
- **KeyBreak.** The descent rests on about thirty estimates of an unrefereed manuscript. From r19 (right witness) on, guard (29) and $\epsilon=1/512$ in (G.17) change KeyBreak's H.1 inside its proofs (pp. 109, 123, 126). Only the AI audit [rb-guard29](review/rb-guard29/RESULT.md) re-checks that change.
- **Our earlier papers.** Every round uses results of the staged-screening paper and its two-width supplement ([paper/](paper/)). They are AI-audited, not refereed.
- **Asymptotics.** The first input size where the bounds apply is unknown. So is the practical crossover. This is a conditional asymptotic upper bound. Its constant exceeds the heuristic GNFS constant $(64/9)^{1/3}\approx1.92300$. It is not a cryptographic break, and no implementation or timing comparison at cryptographic sizes is reported.

The full list is in Section 28 of the paper.

## Limits, and the conditional route

In this design every matrix row pays a private screen. Before r21, the floor of the charges in that model was about 1.946. Rounds r21–r44 change the private charges with timed residual calls, so they go below that floor. For the shared-base two-timer model of r44, the audit excludes 1.9431365. An analytic exclusion by an independent reviewer system rules out every coefficient at or below 1.923 in the private-row model that its certificate specifies. Our audit found its certificate valid. We have not re-checked that model against the r41–r44 devices. [Barrier notes](barriers/)

**We claim nothing below 1.923.** The conditional route was studied in rounds r24–r40.

- Round r30 redesigns the public-row sampler. An independent audit found every cost charged. Variant B has ledger coefficient 382107/200000 = 1.910535.
- Its bound needed the rank condition (71′), $c_{\rm rank}=\dim(\bar V/\bar W_*)<h/2$ (or the weaker $c_{\rm rank}<h-\dim O$), and a supply condition.
- **Supply is proved** (round r37). **(71′) is refuted for Variant B's pools** (audit [rb-h71-refute-r40](review/rb-h71-refute-r40/RESULT.md), REFUTES-71P). On balanced semiprimes the chance of an early factor or a dependent batch is o(1). The theorem "(71′) and supply imply 1.910535" is still valid, but its hypothesis fails. A fix with $L^*(.845)$ private rows forces the rank inequality, but private collection alone costs about 1.998109.
- **Restart rate.** A restart route stays logically open but is not supported. Variant B would beat the GNFS constant $C=(64/9)^{1/3}$ if its per-epoch split probability were at least $L[-\tau]$ with $\tau$ strictly below $C-1.910535=0.012464\ldots$ (equality only matches GNFS to leading order). The r40 argument bounds the good-pool dependence contribution by $L[-0.243+o(1)]$, far too small for any such allowance. Early factors are negligible on balanced inputs ([rb-reviewer-batch9-1129](review/rb-reviewer-batch9-1129/RESULT.md)), so any sufficient success would have to come from exceptional dependence events, for which no lower bound is known. No value below 1.923 is claimed. [Referee report](review/rb-reviewer-batch5-1129/RESULT.md) · [Reviewer bundle](review/reviewer-gnfs-repair/RESULT.md)

The r30 audits are in [review/rb-r30-charges/](review/rb-r30-charges/RESULT.md) and [review/rb-h71prime/](review/rb-h71prime/RESULT.md). We make no claim of beating the heuristic number field sieve.

## Earlier results in this project

The staged-screening paper proves $L_N[1/3,2.510]$ under Dirichlet GRH and the corrected KeyBreak estimates. Its two-width supplement proves a fixed-slack coefficient below 2.495, exactly $1972088177/790447500$. An AI audit and all three committee seats accepted the supplement. [Paper (PDF)](paper/paper.pdf) · [Supplement (PDF)](paper/supplement-two-widths.pdf) · [Audit](review/AUDIT.md)

| Method | Coefficient $c$ | What the number measures |
|---|---:|---|
| General number field sieve | 1.923 | $C=(64/9)^{1/3}=1.92299942707\ldots$. Heuristic running-time estimate, not proved. [Buhler, Lenstra and Pomerance](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1993e/art.pdf) |
| T3 paper, r44 | **1.9431417** | Fixed-input expected bit bound under the premises listed above. [Paper](paper-t3/paper.pdf) |
| Two-width supplement | < 2.495 | Fixed-input expected bit bound at slacks $10^{-4}$. [Supplement](paper/supplement-two-widths.pdf) |
| Staged-screening paper | 2.510 | Fixed-input expected bit bound, Theorem 1. [Paper](paper/paper.pdf) |
| KeyBreak, Theorem 1.2 | 2.97 | Fixed-input expected bound under Dirichlet GRH including zeta. [KeyBreak](https://crypto.sjtu.edu.cn/factoring.pdf) |
| José Brox | 14.1 | Unconditional fixed-input expected bit bound. An AI audit found it complete. Not peer reviewed. [Argument](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8) · [Audit scope](review/AUDIT.md#broxs-unconditional-bound) |
| Cogentic | 105 | Claimed unconditional expected bound. [Manuscript](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/integer_factorization/paper.pdf) |
| KeyBreak, Theorem 1.1 | $10^{13}$ | Unconditional bound. [KeyBreak](https://crypto.sjtu.edu.cn/factoring.pdf) |

## What is in this folder

| Folder | Contents |
|---|---|
| [paper-t3/](paper-t3/) | The T3 paper: TeX sources and PDF. |
| [frozen/](frozen/) | The audited supplements, ledgers and checker, unchanged. Their digests are in [frozen/SHA256SUMS](frozen/SHA256SUMS). |
| [review/](review/) | Every audit, the red team, the committee rounds (including the two rounds that resolved the dispute and the r41–r44 round), the (71′) refutation, the restart-rate referee report and the researcher and checker notes. Start at [REVIEW-INDEX.md](review/REVIEW-INDEX.md). |
| [barriers/](barriers/) | Floor scripts and proofs for the limits of this design. |
| [lean-ledger/](lean-ledger/) | Lean proof of the r09 ledger arithmetic, with build instructions and result. |
| [lean-ledgers-r10-r23/](lean-ledgers-r10-r23/) | Lean proof of the r10–r23 ledger arithmetic and exclusion covers. |
| [lean-margins-r41-r44/](lean-margins-r41-r44/) | Lean proof of the r41–r44 ledger arithmetic and exclusion covers. |
| [lean-step2/](lean-step2/) | Lean interface for the r09 reduction, with H01–H11 as hypotheses. Phase B: two lemmas are still open. |
| [lean-step3/](lean-step3/) | Lean interface for the r44 reduction, with H01–H09 and H11–H14 as hypotheses. Phase A: the folder has eight open lemmas; six feed `main_r44`. |
| [lean-six/](lean-six/) | Lean proof of estimate (6) by the route of Appendix A, from RH, the Weil explicit formula and a zero count, and of H01 of the r09 and r44 interfaces. No open lemmas. |
| [paper/](paper/), [code/](code/) | The 2.510 paper, its supplement and their checks. |

## Checks

Run `./code/verify-t3.sh` from this folder. It checks the frozen digests. It runs each frozen ledger and checker with `python3 -I` and compares the output byte for byte with the output its independent audit recorded. That includes six r41–r44 entry points of the frozen r44 files. It rebuilds the T3 paper and compares the text. `./code/verify.sh` checks the earlier papers and the project digests. [Requirements and results](CHECKS.md)

## Credits

Diana Sulmone directed two separately configured AI agent systems. They produced the mathematics, code and text. Authors: Diana Sulmone; Astra (GPT-6.2 Astra), first among AI authors. The source algorithm is KeyBreak's multilevel descent, which builds on Kasper Nielsen's factoring-connection manuscripts. [Authors](AUTHORS.md) · [Prior work](NOVELTY.md)

The project uses the Apache License, Version 2.0. [License](LICENSE) · [Notice](NOTICE)
