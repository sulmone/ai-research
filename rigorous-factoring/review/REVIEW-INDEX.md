# Review index for the T3 paper

All review here is by AI systems. No human referee has reviewed any of it.

Each audit folder holds the auditor's full report (`RESULT.md`), its summary (`CODEX-FINAL.md`) and its exact-arithmetic scripts and outputs where it wrote them. Briefs, search logs, raw transcripts and build directories are not included. A link written `unpublished:NAME` points to a file that is not in this release.

## Round, coefficient, audit and committee

"Committee" means the three-seat AI committee: GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2. The status words are those of the paper (`paper-t3/constants.tex`). The researcher (Astra) and checker (Sol) notes for each round are in [rounds/](rounds/). They cover r01–r23 and r37–r44.

| Round | Coefficient | Audit verdict | Committee status | Paper status |
|---|---|---|---|---|
| r01 (T1) | 79700976721/32099715000 ≈ 2.4829 | ESTABLISHED. [rb-t1-audit](rb-t1-audit/RESULT.md) | 3/3 after a rerun with full files. [committee-t1](committee-t1/) | committee 3/3 |
| r02 (T2) | 276637657422611/111574509075000 ≈ 2.4794 | ESTABLISHED. [rb-t2-audit](rb-t2-audit/RESULT.md) | no round | audited |
| r03 | 7/3 ≈ 2.3333 | ESTABLISHED. [rb-t3-audit](rb-t3-audit/RESULT.md) | 3/3. [committee-r03-r04](committee-r03-r04/) | committee 3/3 |
| r04 | 913/400 = 2.2825 | ESTABLISHED. [rb-t3-audit](rb-t3-audit/RESULT.md) | 2/3. One seat found a gap on operand reduction. r07 repairs it; not re-reviewed. [committee-r03-r04](committee-r03-r04/) | audited; committee 2/3; exposition gap in the multiplication argument |
| r05 | 2.25318319 | ESTABLISHED. [rb-pair-audit-r05](rb-pair-audit-r05/RESULT.md) | no round | audited |
| r06 | 2.2483550201 | ESTABLISHED. [rb-pair-audit-r06](rb-pair-audit-r06/RESULT.md) | no round | audited |
| r07 | 2.248355020065373 | ESTABLISHED. [rb-pair-audit-r07](rb-pair-audit-r07/RESULT.md) | no round | audited |
| r08 | 2169/1000 = 2.169 | ESTABLISHED. [rb-pair-audit-r08](rb-pair-audit-r08/RESULT.md) | 3/3; Fable accepts conditionally on estimate (6). [committee-r08](committee-r08/) | committee 3/3 (one seat conditions on estimate (6)); the headline of earlier drafts |
| r09 | 2.1546302153 | ESTABLISHED. [rb-pair-audit-r09](rb-pair-audit-r09/RESULT.md) | no round | audited; ledger arithmetic checked in Lean ([lean-ledger](../lean-ledger/RESULT.md)) |
| r10 | none | no audit | no round | GAP recorded by the round itself (ideal transport) |
| r11 | 40878769/19065000 ≈ 2.144179 | ESTABLISHED. [rb-pair-audit-r11](rb-pair-audit-r11/RESULT.md) | no round | audited |
| r12 | 20179/10000 = 2.0179 | ESTABLISHED. [rb-pair-audit-r12](rb-pair-audit-r12/RESULT.md) | no round | audited |
| r13 | 2.017895735481804 | ESTABLISHED. [rb-pair-audit-r13](rb-pair-audit-r13/RESULT.md) | no round | audited |
| r14 | 999/500 = 1.998 | ESTABLISHED. [rb-pair-audit-r14](rb-pair-audit-r14/RESULT.md) | no round | audited; three of four red-team seats found no fatal error; the Carbon seat headed a finding on (6) FATAL, though its own derivation reaches the bound of (6), \(-13/50\) (see below) |
| r15 | 1.996390458118006 | ESTABLISHED. [rb-pair-audit-r15](rb-pair-audit-r15/RESULT.md) | Fable disputed; withdrew 29 Nov 2026 | audited; dispute resolved 29 Nov 2026 |
| r16 | 49/25 = 1.96 | ESTABLISHED. [rb-pair-audit-r16](rb-pair-audit-r16/RESULT.md) | Fable disputed; withdrew 29 Nov 2026 | audited; dispute resolved 29 Nov 2026 |
| r17 | 1.955393695276216 | ESTABLISHED. [rb-pair-audit-r17](rb-pair-audit-r17/RESULT.md) | Fable disputed; withdrew 29 Nov 2026 | audited; dispute resolved 29 Nov 2026 |
| r18 | 389287/200000 = 1.946435 | ESTABLISHED. [rb-pair-audit-r18](rb-pair-audit-r18/RESULT.md) | Fable disputed; withdrew 29 Nov 2026 | audited; dispute resolved 29 Nov 2026 |
| r19 | 1.946427657089793 | ESTABLISHED. [rb-pair-audit-r19](rb-pair-audit-r19/RESULT.md) | Fable disputed; withdrew 29 Nov 2026 | audited; dispute resolved 29 Nov 2026; guard (29) checked (audit rb-guard29, SAFE) |
| r20 | 1.946427657089792817269 | ESTABLISHED. [rb-pair-audit-r20](rb-pair-audit-r20/RESULT.md) | 2/3 on 28 Nov 2026: Astra and Carbon ESTABLISHED; Fable GAP. [committee-r20](committee-r20/). Fable withdrew 29 Nov 2026. | audited; dispute resolved 29 Nov 2026; guard (29) checked (audit rb-guard29, SAFE) |
| r21 | 973/500 = 1.946 | ESTABLISHED. [rb-pair-audit-r21](rb-pair-audit-r21/RESULT.md) | inherited the r20 dispute; resolved 29 Nov 2026 | audited; dispute resolved 29 Nov 2026; guard (29) checked (audit rb-guard29, SAFE) |
| r22 | 194571/100000 = 1.94571 | ESTABLISHED. [rb-pair-audit-r22](rb-pair-audit-r22/RESULT.md) | 3/3 on 29 Nov 2026. [committee-dispute-1129](committee-dispute-1129/) | committee 3/3 (dispute resolved 29 Nov 2026); the headline before r41–r44; guard (29) checked (audit rb-guard29, SAFE). The round also writes a separate conditional program, 95527/50000, which the audit rates GAP because it needs the open hypothesis (38). |
| r23 | 1.94571 (no new value) | ESTABLISHED for the standing value. [rb-pair-audit-r23](rb-pair-audit-r23/RESULT.md) | 3/3 on 29 Nov 2026 (the vote covers r22–r23). [committee-dispute-1129](committee-dispute-1129/) | committee 3/3 (dispute resolved 29 Nov 2026), no new coefficient; guard (29) checked. It studies the conditional program that r22 first wrote (95527/50000), which needs the open hypothesis (38): under study, not claimed. |
| r24–r40 | none | r40: see the (71′) refutation below | no round | conditional route only; no new coefficient |
| r41 | 19457/10000 = 1.94570 | ESTABLISHED. [rb-pair-audit-r41](rb-pair-audit-r41/RESULT.md) | 3/3 on 29 Nov 2026 (the vote covers r41–r44). [committee-r41-r44](committee-r41-r44/) | committee 3/3 |
| r42 | 7773/4000 = 1.94325 | ESTABLISHED, with a correction on p. 157 (character bound 5/11 + o(1) < 1/2). [rb-pair-audit-r42](rb-pair-audit-r42/RESULT.md) | 3/3 on 29 Nov 2026. [committee-r41-r44](committee-r41-r44/) | committee 3/3 |
| r43 | 38863/20000 = 1.94315 | ESTABLISHED. [rb-pair-audit-r43](rb-pair-audit-r43/RESULT.md) | 3/3 on 29 Nov 2026. [committee-r41-r44](committee-r41-r44/) | committee 3/3 |
| **r44** | **19431417/10000000 = 1.9431417** | ESTABLISHED; also excludes 1.9431365 for its two-timer model; p. 164 miscites (26). [rb-pair-audit-r44](rb-pair-audit-r44/RESULT.md) | **3/3 on 29 Nov 2026.** Fable panels 2–1; the dissenting condition was met by [rb-r44-recompute](rb-r44-recompute/RESULT.md). [committee-r41-r44](committee-r41-r44/) | **committee 3/3: the headline**; erratum to p. 164 in the paper |

## The dispute below 1.998 and its resolution

- **28 November 2026.** In the r20 committee round Fable stopped at 1.998. It asked for a uniformity argument across stacked banks (r15–r17) and for an audit of the same-field bad-mass recurrence over up to 119 correlated levels (r18–r20). [committee-r20/r1/fable.md](committee-r20/r1/fable.md)
- **29 November 2026, two audits.**
  - [rb-recurrence-dispute](rb-recurrence-dispute/RESULT.md): SOUND. Truncation per parent band keeps the recurrence linear on a common field draw. Over 119 levels the polynomial error is at most \(D^{358-3A/2}\le D^{-A}\). Stacks of up to 252 banks are covered. Exact box checks: [check.py](rb-recurrence-dispute/check.py), [checks.out](rb-recurrence-dispute/checks.out). Ledger replay: [replay-ledgers.sh](rb-recurrence-dispute/replay-ledgers.sh). [Summary](rb-recurrence-dispute/CODEX-FINAL.md)
  - [rb-guard29](rb-guard29/RESULT.md): SAFE. Guard (29) covers every coefficient-root condition of KeyBreak pp. 109, 123 and 126. Margin 0.1557442995 in units of \(\log M\). Script and replays: [check.py](rb-guard29/check.py), [ledger-r19.out](rb-guard29/ledger-r19.out), [ledger-r23.out](rb-guard29/ledger-r23.out). The two ledger copies are byte-identical to `frozen/`. [Summary](rb-guard29/CODEX-FINAL.md)
- **29 November 2026, committee.** [committee-dispute-1129](committee-dispute-1129/). Round 1 ([brief](committee-dispute-1129/BRIEF.md); [astra](committee-dispute-1129/r1/astra.md), [carbon](committee-dispute-1129/r1/carbon.md), [fable](committee-dispute-1129/r1/fable.md)): all three seats accepted both audits; Fable withdrew its dissent for r15–r20. Round 2 ([brief](committee-dispute-1129/BRIEF2.md); [astra](committee-dispute-1129/r2/astra.md), [carbon](committee-dispute-1129/r2/carbon.md), [fable](committee-dispute-1129/r2/fable.md)): all three seats found that 1.94571 does not use (38) as an unproved input, and voted 1.94571. Fable withdrew its remaining dissent. The objection that round 1 answers is the r20 Fable answer above.

## Rounds r41–r44

All four rounds use the standing premises: RH, Dirichlet GRH and the corrected KeyBreak estimates, with the r09 short-probe premise (the use of the Cureton–Thorner strip, a supporting theorem in the paper). None uses (38), (71), (71′), $C_\sigma$ or the open Variant B split probability.

- **Audits, all ESTABLISHED.** Each folder holds the report, the summary, the independent exact-arithmetic script and its output.
  - [rb-pair-audit-r41](rb-pair-audit-r41/RESULT.md): 1.94570. A priced recovery branch; restart charge at most 7033/200000. All 54 boxes are in [boxes.tsv](rb-pair-audit-r41/boxes.tsv). [Summary](rb-pair-audit-r41/CODEX-FINAL.md)
  - [rb-pair-audit-r42](rb-pair-audit-r42/RESULT.md): 1.94325. Finish one private coordinate first. Correction on p. 157: an extra 1/16 public elliptic deletion gives the character bound 5/11 + o(1) < 1/2. [Summary](rb-pair-audit-r42/CODEX-FINAL.md)
  - [rb-pair-audit-r43](rb-pair-audit-r43/RESULT.md): 1.94315. A rectangular private lattice search. [Summary](rb-pair-audit-r43/CODEX-FINAL.md)
  - [rb-pair-audit-r44](rb-pair-audit-r44/RESULT.md): 1.9431417. A shared base and two residual timers. Two exact interval covers exclude 1.9431365 for that model. That is a model bound, not a complexity lower bound. [Summary](rb-pair-audit-r44/CODEX-FINAL.md)
- **Committee, 29 November 2026.** [committee-r41-r44](committee-r41-r44/): [brief](committee-r41-r44/BRIEF.md); [astra](committee-r41-r44/r1/astra.md), [carbon](committee-r41-r44/r1/carbon.md), [fable](committee-r41-r44/r1/fable.md). All three seats voted 1.9431417 (r44). All three rated the p. 164 citation MINOR. The Fable report ran three internal panels (its "Seat 1/2/3"; a note at the top of the file says so). Two accepted r44. The third accepted r43 (1.94315) and held r44 until an independent recompute of its binding margins and both exclusion covers, in an arithmetic stack that does not import the audit's script. The Fable seat's internal panels split 2–1; the dissenting panel's condition, an independent recompute of the r44 margins in a fresh arithmetic stack, was then met ([rb-r44-recompute](rb-r44-recompute/RESULT.md): R44-CONFIRMED).
- **Independent recompute.** [rb-r44-recompute](rb-r44-recompute/RESULT.md): R44-CONFIRMED. A fresh exact-rational stack, written from the supplement text alone and importing no audit or pair code, reproduces all 38 ideal rows and the rational entry tying at 1.9431417, the second-timer headroom 8.3891623662e-8, both exclusion covers (0.999999975174 and 0.999999818287, rounded upward, both below 1) and 999999975187/10^12. No witness coefficient differs by more than 1e-15. It checks the arithmetic only, not the inherited estimates. [Summary](rb-r44-recompute/CODEX-FINAL.md) · [Script](rb-r44-recompute/recompute.py) · [Row ledger](rb-r44-recompute/independent.out) · [Comparison](rb-r44-recompute/comparison.out)
- **Erratum.** Page 164 of `frozen/supplement-r44.tex` cites (26) for the field-area elimination. (26) is a contact equation for another model in §19. The elimination is in §16, and its infinite-cutoff version is in §23. The r44 audit derives the inequality directly. The frozen file is unchanged. The paper (Section 24.4) records the correction.
- **Frozen inputs.** `frozen/supplement-r44.tex`, `frozen/ledger-r44.py` and `frozen/check-sol-r44.py` are byte-identical to the snapshot that the r44 audit read. The verifier replays six of their entry points against the r41–r44 audits' recorded outputs ([CHECKS.md](../CHECKS.md)).
- **Round notes.** [rounds/r41](rounds/r41/) to [rounds/r44](rounds/r44/).

## Multitape implementation of r44 (release 3.1.0)

Theorem 1 of the paper no longer assumes the multitape refinement. Appendix B proves that the r44 program, with its timed calls of the fixed r42, r22 and r20 programs, runs on a fixed multitape Turing machine within its ledger. The number-theoretic premises and the coefficient 1.9431417 are unchanged.

- [multitape-implementation](multitape-implementation/RESULT.md): REFINEMENT-PROVED-WITH-GAPS. The paper-level proof covers all 98 ledger rows; the gaps are in the Lean refinement only. The text of Appendix B is the job's appendix. [Row inventory](multitape-implementation/INVENTORY.md) · [Summary](multitape-implementation/CODEX-FINAL.md)
- [multitape-audit](multitape-audit/RESULT.md): AUDIT-PASS. An adversarial audit checked the tape implementations against the sources and recomputed all 98 row headrooms with exact rationals ([check_ledger.py](multitape-audit/check_ledger.py)). The closest row after the ties is the second timer at 1.943141616108376. [Summary](multitape-audit/CODEX-FINAL.md)
- **Lean is unchanged.** The r09 and r44 interfaces still take `MultitapeRefinement` as a hypothesis. Both reports state what remains open there: concrete stage implementations, one charge in `ecmTree` that comes after a size-dependent scan, and one coin coupling for all inputs.

## The (71′) refutation and the restart rate

- [rb-h71-refute-r40](rb-h71-refute-r40/RESULT.md): REFUTES-71P. Supply is proved (round r37). On balanced semiprimes the chance of an early factor or a dependent batch is o(1) (rounds r38 and r40). The theorem "(71′) and supply imply 1.910535" is still valid, but its hypothesis fails for Variant B's pools. With $L^*(.845)$ private rows, private collection alone costs about 1.998109. [Summary](rb-h71-refute-r40/CODEX-FINAL.md) · [Exact checks](rb-h71-refute-r40/audit.out) · Round notes: [r37](rounds/r37/), [r38](rounds/r38/), [r39](rounds/r39/), [r40](rounds/r40/)
- [rb-reviewer-batch5-1129](rb-reviewer-batch5-1129/RESULT.md): HOLDS-NO-CHANGE. This is our independent referee report on three bundles from the independent reviewer system, including the restart-rate question. A restart route stays logically open but is not supported. Variant B would beat the GNFS constant $C=(64/9)^{1/3}$ if its per-epoch split probability were at least $L[-\tau]$ with $\tau$ strictly below $C-1.910535=0.012464\ldots$ (equality only matches GNFS to leading order). The r40 argument bounds the good-pool dependence contribution by $L[-0.243+o(1)]$, far too small for any such allowance. Early factors are negligible on balanced inputs ([rb-reviewer-batch9-1129](rb-reviewer-batch9-1129/RESULT.md)), so any sufficient success would have to come from exceptional dependence events, for which no lower bound is known. No value below 1.923 is claimed. [Summary](rb-reviewer-batch5-1129/CODEX-FINAL.md). The GNFS-repair bundle of the independent reviewer system is in [reviewer-gnfs-repair](reviewer-gnfs-repair/RESULT.md). The other two bundles of batch 5 are not cited by the paper and are not in this release.

## Estimate (6) and the Carbon red-team seat

Every value below 2.248355 (r07) uses estimate (6).

- **The FATAL heading.** The Carbon red-team seat headed its first finding, on (6), FATAL. It argued that the exponent \(+1/2\) in the vertical mean-square bound has the wrong sign. The same paragraph (lines 5–14) then computes the kernel integral at \(a=\delta\) as \(\Theta(\delta^{-1})=\Theta(X^{+1/2})\), says this “matches \(+1/2\) in the display”, and sums the exponents to \(-0.26=-13/50\). The report has no closing verdict. [redteam-t3/committee/carbon.md](redteam-t3/committee/carbon.md)
- **Reviews that recompute the bound as written,** with total \(O(X^{-13/50})\):
  - the r08 audit, [rb-pair-audit-r08/RESULT.md](rb-pair-audit-r08/RESULT.md);
  - the dedicated audit of (6), [rb-younis-6/RESULT.md](rb-younis-6/RESULT.md), which finds (6) proved under RH;
  - the r17 audit, [rb-pair-audit-r17/RESULT.md](rb-pair-audit-r17/RESULT.md);
  - the Opus red-team seat, [redteam-t3/opus/REPORT.md](redteam-t3/opus/REPORT.md).
- **The Carbon seat in the r20 round.** It cited rb-younis-6 and stated the same bound. [committee-r20/r1/carbon.md](committee-r20/r1/carbon.md) The red-team report itself stays on record unchanged.
- **Density floor and Lean** (release 2.1.0). [six-density-floor/RESULT.md](six-density-floor/RESULT.md): FLOOR-PROVED for the floor step of Appendix A. [../lean-six/](../lean-six/) proves (6) in Lean by the route of Appendix A, from RH, the Weil explicit formula and a zero count in unit windows. §8.1's own route has no Lean replay.
- **Numerical check of the kernel scaling** (release 2.0.3), [num-kernel-scaling/RESULT.md](num-kernel-scaling/RESULT.md): SCALING-CONFIRMED. It checks the kernel scaling and the Plancherel normalisation, not bound (7).
- **The Carbon outside read, 29 November 2026.** [carbon-outside-read-1129](carbon-outside-read-1129/README.md): Gemini 4 Carbon, high effort, read only the anonymised paper (no supplements, no code). Carbon is the same model as one committee seat, so this read is not independent of the committee. It found no FATAL error, and it recomputed (6) and bound (7) as sound. It rated its confidence 80% for r09, 60% for r18/r43 and 45% for r44 given only the paper. Its findings F1, F2 and F5–F9 are answered in the paper (revision 2d).
- **The committee.** It accepted (6) in the r08 round, 3/3. Fable accepted it conditionally. [committee-r08](committee-r08/)

## Audits of single steps

| Folder | Subject | Verdict |
|---|---|---|
| [rb-reviewer-batch19-1129](rb-reviewer-batch19-1129/RESULT.md) | Both proofs of estimate (6): Section 8.1 and the reviewer system's alternative (paper, Appendix A) | SIX-CONFIRMED. The note is in [reviewer-order-window](reviewer-order-window/RESULT.md); its paper is [paper.tex](reviewer-order-window/paper.tex), its finite check [check.py](reviewer-order-window/check.py). One phrase naming a local tool is redacted in its RESULT.md ([REDACTION.md](reviewer-order-window/REDACTION.md)). |
| [rb-younis-6](rb-younis-6/RESULT.md) | Estimate (6), the Younis transfer | Proved under ordinary RH. |
| [six-density-floor](six-density-floor/RESULT.md) | The density floor of Appendix A within radius 3 (release 2.1.0) | FLOOR-PROVED: at least \(1/(8w\sqrt{k})\) once \(w\ge24\|\phi\|_\infty\), with no extra hypothesis on \(\phi\). [Proof](six-density-floor/PROOF.md) · [Numerics](six-density-floor/NUMERICS.txt) |
| [num-kernel-scaling](num-kernel-scaling/RESULT.md) | The kernel scaling and the Plancherel normalisation in the mean-square step of estimate (6) (release 2.0.3) | SCALING-CONFIRMED. \(\int\lvert K_a\rvert^2\approx2.318\,a^{-0.99996}\) over the three smallest widths; \(X^{0.4999}\) at \(\delta=X^{-1/2}/64\); a toy weight gives mean square \(X^{-0.3006}\) against the predicted \(X^{-3/10}\). Bound (7) is an input, not checked. [Summary](num-kernel-scaling/CODEX-FINAL.md) · [Script](num-kernel-scaling/check_scaling.py) · [Output](num-kernel-scaling/measurements.txt) |
| [rb-f4-moments](rb-f4-moments/RESULT.md) | Fixed-prime moments (23)–(25) of r14 (red-team item F4) | Proved under the stated KeyBreak and GRH assumptions. |
| [rb-probe](rb-probe/RESULT.md) | The short character probes (r05 on) | CORRECT WITH CHANGES. The Cureton–Thorner theorem makes probe setup polynomial in the input bit length. The addendum and the wording note record the changes. |
| [rb-ct-premise](rb-ct-premise/RESULT.md) | The Cureton–Thorner premise | USE IS SOUND for rounds r05–r07. |
| [rb-design](rb-design/RESULT.md) | The T1 and T2 design parameters, cited by the frozen supplements | Lowest fixed-slack cost found: 2.479398383341. It is conditional on extending the concentration estimates to the changed geometry. |
| [replay-dzzf](replay-dzzf/RESULT.md) | Lean replay of the Cureton–Thorner formal proof (supporting result S1) | PARTIAL for the stock `leanchecker`: all 5,510 modules compiled offline; the checker accepted 5,507, including both endpoints; Lean's kernel accepted the other three, which hit the checker's memory guard; both endpoints use only `propext`, `Classical.choice` and `Quot.sound`; a planted false variant was rejected. [Summary](replay-dzzf/CODEX-FINAL.md) · [Timings](replay-dzzf/timings.tsv) · [Reproduction script](replay-dzzf/reproduce.sh) |
| [rb-r30-charges](rb-r30-charges/RESULT.md) | The r30 sampler and its variants A and B | CHARGES-CLEAN. |
| [rb-h71prime](rb-h71prime/RESULT.md) | The conditional bound for Variant B under (71′) and supply | Valid as a conditional theorem; its hypothesis is refuted (rb-h71-refute-r40). |
| [rb-mnfs-exclusion](rb-mnfs-exclusion/RESULT.md) | The reviewer system's exclusion of costs at or below 1.923 in the private-row model | Certificate valid. The certificate is in [reviewer-mnfs-exclusion](reviewer-mnfs-exclusion/RESULT.md). |
| [rb-recurrence-dispute](rb-recurrence-dispute/RESULT.md) | The same-field recurrence over 119 levels and stacked banks (r15–r20) | SOUND. |
| [rb-guard29](rb-guard29/RESULT.md) | Guard (29) of r19 against KeyBreak pp. 109, 123 and 126 | SAFE. |
| [rb-guard29-recheck](rb-guard29-recheck/RESULT.md) | Guard (29) again, against KeyBreak pp. 104–130, with a table of every conditioning case (release 2.0.1) | GUARD-SAFE. At the top level the child may exceed Y2 but supplies the only coefficient equation; an internal pair shares one child q ≤ Y2 and exposes at most one parent ℓ ≤ Y1 each. It also fixes the Younis citation for bound (7): Lemma 2.3 under RH with equation (2.5) in the proof of Lemma 2.4. [Summary](rb-guard29-recheck/CODEX-FINAL.md) |
| [rb-h71-refute-r40](rb-h71-refute-r40/RESULT.md) | Hypothesis (71′) for Variant B's pools (r37–r40) | REFUTES-71P. |
| [rb-reviewer-batch5-1129](rb-reviewer-batch5-1129/RESULT.md) | Three reviewer bundles, including the restart rate of Variant B | HOLDS-NO-CHANGE. |
| [rb-reviewer-batch9-1129](rb-reviewer-batch9-1129/RESULT.md) | Early factors on balanced inputs, and the pilot | HOLDS-NO-CHANGE. PROVED: $D_N=O(L[-A])$ for every fixed $A$ when the smallest prime factor is at least $N^{H+\epsilon}$. |
| [rb-r44-recompute](rb-r44-recompute/RESULT.md) | The r44 witness, margins and both exclusion covers, in a fresh arithmetic stack | R44-CONFIRMED. |
| [multitape-implementation](multitape-implementation/RESULT.md) | Multitape implementation of r44, the paper's Appendix B (release 3.1.0) | REFINEMENT-PROVED-WITH-GAPS: proved at paper level; the Lean refinement stays open. |
| [multitape-audit](multitape-audit/RESULT.md) | Adversarial audit of Appendix B and the paper edits (release 3.1.0) | AUDIT-PASS. |

## Outside read

| Folder | Reader | Result |
|---|---|---|
| [fable-outside-read-1129](fable-outside-read-1129/README.md) | Claude Fable 5.2, high effort, paper only | No definite error; certifies the descent down to 7/3 (2.248 with the strip) on its own reading; rates estimate (6) a critical gap (plausible, unverified by a human) and finds the earlier FATAL sign objection answerable; flags the uniform strip as implausibly strong. The Lean replay report [replay-dzzf](replay-dzzf/RESULT.md) records the formal statement checked. Follow-up after revision: OK-TO-PUBLISH as a clearly labelled, unrefereed AI preprint; S1 and (6) still need human verification. Later reads: [fable-six.md](fable-outside-read-1129/fable-six.md) (alternative proof of (6): no FATAL error, no demonstrable GAP) and [fable-factoring-final-max.md](fable-outside-read-1129/fable-factoring-final-max.md) (no error it can confirm as FATAL; the sign objection to (6) a misdiagnosis). Not independent of the committee. |
| [carbon-outside-read-1129](carbon-outside-read-1129/README.md) | Gemini 4 Carbon, high effort, paper only | No FATAL error; (6) and (7) sound; GAPs F1 (guard (29) outside premise A2), F2 (earlier papers not listed as inputs), F3 (proofs in the supplements), F5 (r44 margin not checkable from the paper); MINOR F6–F9. Not independent of the committee. |

## Red team (rounds r03 to r14)

| File | Seat | Result |
|---|---|---|
| [opus/REPORT.md](redteam-t3/opus/REPORT.md) | Claude Opus 5.5 | No fatal error and no new gap. Lowest value still established: 1.998. |
| [committee/astra.md](redteam-t3/committee/astra.md) | GPT-6.2 Astra | Lowest value it would call established: 1.998. |
| [committee/fable.md](redteam-t3/committee/fable.md) | Claude Fable 5.2 | Gap on estimate (6) and bound (7), and a caveat on (25). Written before the two single-step audits above. Fable later considered both resolved (r20 round). |
| [committee/carbon.md](redteam-t3/committee/carbon.md) | Gemini 4 Carbon | Headed a finding on (6) FATAL, though its own derivation reaches the bound of (6), \(-13/50\); the report has no closing verdict. See the section above. |

The brief is [redteam-t3/BRIEF.md](redteam-t3/BRIEF.md).

## Committee rounds

| Folder | Round |
|---|---|
| [committee-keybreak](committee-keybreak/) | KeyBreak's conditional bound: established with errata G.3, G.6 and H.2, 3/3 ([VERDICT.md](committee-keybreak/VERDICT.md)). |
| [committee-t1](committee-t1/) | T1 (r01). |
| [committee-r03-r04](committee-r03-r04/) | 7/3 and 913/400. |
| [committee-r08](committee-r08/) | 2.169. |
| [committee-r20](committee-r20/) | r20 (2/3). |
| [committee-dispute-1129](committee-dispute-1129/) | The dispute below 1.998, two rounds: 3/3 at 1.94571 (r22–r23). |
| [committee-six-alternative-1129](committee-six-alternative-1129/) | The alternative proof of estimate (6): all three seats find no GAP or FATAL step ([brief](committee-six-alternative-1129/BRIEF.md); [astra](committee-six-alternative-1129/r1/astra.md), [carbon](committee-six-alternative-1129/r1/carbon.md), [fable](committee-six-alternative-1129/r1/fable.md)). |
| [committee-r41-r44](committee-r41-r44/) | r41–r44: 3/3 at 1.9431417 (r44). Fable panels 2–1; the dissenting condition was met by rb-r44-recompute. |
| [committee-coverage](committee-coverage/) | The coverage round cited by the frozen `coverage-proof.tex`. |
| [committee-paper-2.0](committee-paper-2.0/) | This paper. All three seats asked for wording edits. [EDITS-APPLIED.md](committee-paper-2.0/EDITS-APPLIED.md) lists them. The folder also holds Carbon's referee report. The reviewer system's note on the old-field column count, also in that committee package, is in [reviewer-coverage-projection](reviewer-coverage-projection/RESULT.md). Carbon is a committee seat, so its referee run is not independent of the committee. |

## The conditional route

Section 27 of the paper cites these files.

- [rb-r30-charges](rb-r30-charges/RESULT.md): independent audit of the r30 sampler, CHARGES-CLEAN: every cost is charged. [Summary](rb-r30-charges/CODEX-FINAL.md) · [Exact checks](rb-r30-charges/audit.out)
- [rb-h71prime](rb-h71prime/RESULT.md): independent audit of the conditional bound for Variant B under (71′) and the supply condition. The bound is valid, but the refutation above shows that (71′) fails for Variant B's pools. [Summary](rb-h71prime/CODEX-FINAL.md) · [Check](rb-h71prime/check.out)
- [h71-status](h71-status/): earlier internal attempts to refute (71), with toy models ([toy.py](h71-status/toy.py), [toy_excess.out](h71-status/toy_excess.out), [toy_run2.out](h71-status/toy_run2.out)).
- [reviewer-coverage-projection](reviewer-coverage-projection/RESULT.md): the independent reviewer system's note on the old-field column count, 29 November 2026.
- [reviewer-projected-repeats](reviewer-projected-repeats/REVIEW.md): the independent reviewer system's alternative coverage test for round 30 (projected repeats), 29 November 2026. rb-r30-charges finds that it and (71) are incomparable. Its finite check is [check.py](reviewer-projected-repeats/check.py), with expected output [EXPECTED.txt](reviewer-projected-repeats/EXPECTED.txt).

Variant B has ledger coefficient 382107/200000 = 1.910535. Its hypothesis (71′) is refuted for Variant B's pools, and supply is proved. See the section on the (71′) refutation above. No value below 1.923 is claimed.

## Lean

Each Lean folder has BUILD.md (pins and steps), AXIOMS.txt and SORRIES.md (every open lemma and premise).

- [../lean-ledger/](../lean-ledger/): the r09 ledger arithmetic.
- [../lean-ledgers-r10-r23/](../lean-ledgers-r10-r23/): the r10–r23 ledgers, exclusion covers and rounded examples (release 2.1.0). LEDGERS-KERNEL-CHECKED; no open lemmas.
- [../lean-margins-r41-r44/](../lean-margins-r41-r44/): the r41–r44 ledgers and exclusion covers (release 2.1.0). MARGINS-KERNEL-CHECKED; no open lemmas.
- [../lean-step2/](../lean-step2/): the r09 reduction interface, phase B (release 2.1.0). It holds two open lemmas, `epoch_split` and `epoch_cost`. H11 has a new size contract.
- [../lean-step3/](../lean-step3/): the r44 reduction interface, phase A (release 2.1.0). The folder has eight open lemmas; six feed `main_r44`. Lean proves that every epoch result of `some u` carries a proper divisor.
- [../lean-six/](../lean-six/): estimate (6) by the route of Appendix A (release 2.1.0), from RH, the Weil explicit formula and a zero count in unit windows. No open lemmas. From the three premises, Lean proves r09 H01 directly and proves a restatement of r44 H01 in `lean-six`. A text comparison checks agreement with `lean-step3`.

## Earlier review

The audit of the 2.510 paper and the two-width supplement is in [AUDIT.md](AUDIT.md).
