# Audit of the 2.510 bound

**Paper verdict.** The authors report that the second AI system accepted the fixed-input expected bit argument under the assumptions of Theorem 1, including the wider-band deduction. With both slacks fixed at 0.0001, the largest coefficient lies between 2.50914981260740 and 2.50914981260743. It comes from algebraic smoothness recognition. Diana Sulmone directed both AI systems. The authors attribute the audit to the second AI system and list the committee in [AUTHORS.md](../AUTHORS.md).

| Review | Finding and most delicate step |
|---|---|
| Original procedure and rare shapes | Section 1 specifies three corrections. G.3 restricts the count to admissible roots. G.6 includes progression spacing and uses (G.27) as an upper bound. The half-acceptance statement in H.2 needs a nonempty box. Section 9 establishes an integral-order root bound and charges reconstruction even for a false target. |
| Staged and unified proofs | The published 128-stage analysis charges failed trials. Its screening decisions depend on public data, preserving the private-root law. Section 2 requires enough usable parents across all occupied cells of one sampled field. |
| Weighted supply and second round | Section 2 normalizes the incoming count within each dyadic cell. Section 11 reports that one second-round reviewer accepted the transfer and two requested more evidence for uniform covariance. |
| Follow-up source audit | Section 2 follows G.3, G.6, G.9, G.10 and (G.45). Appendix A also treats H.3. A private prime fixes a residue of the polynomial value at the selected point. Only the incoming child imposes a new equation on its coefficients. The joint second moment retains the shared phase. Appendix A extends G.3 to each new cell and H.3 to partial output by following both branches of each split. |
| Stage limit and cost caps | Section 7 derives the private-screening infimum in the specified boxes. The full accounting also needs a density floor for each broadened parent. Algebraic smoothness recognition has the largest upper coefficient in the fixed-slack cost table. Lean checked the finite adaptive tail inequality used for public caps. |
| Hypotheses and priority | The pinned Lean results cover zeta and Dirichlet characters at every required conductor. KeyBreak's original number-field probe uses unconditional estimates. [NOVELTY.md](../NOVELTY.md) cites Pomerance’s multistage analysis and Dvijotham and coauthors’ schedule optimization for modular roots. Priority for this combination remains open. |

The reproduction script checks the eight arithmetic logs for the main paper and one for the supplement, replays the finite Lean theorem, and rebuilds both PDFs. The source audit and the deduction of the full factoring bound are mathematical arguments on paper. The first input size where the asymptotic estimates apply and the practical running time remain unknown. [Paper and audit appendix](../paper/paper.pdf) · [Pinned Lean results](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)

## Two-width supplement

Two AI audits and a three-seat AI committee accepted the conditional result. The supplement assumes Dirichlet GRH, including RH, and the corrected KeyBreak inputs specified on its first page. With all three slacks equal to $10^{-4}$, raw trials at the second internal level give an exact coefficient of $1972088177/790447500<2.495$. [Supplement](../paper/supplement-two-widths.pdf) · [Exact arithmetic](../CHECKS.md)

In the first review of the proof, Astra and Carbon accepted it. Fable requested fuller derivations. The revision supplies three lemmas. Lemma 1 derives the root-average count and second moment at the narrower first internal width. Lemma 2 bounds the grid cover uniformly even for a thin ellipse. Lemma 3 proves that both top widths use the same internal bad-state indicator in the same field.

On the revision, GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2 each accepted all three lemmas. Fable explicitly took the cited KeyBreak equations and the certificate’s rational table as inputs to this review. The positive first-level margin is asymptotic. An effective input threshold and practical crossover remain open. No human referee has reviewed the supplement. [Proof and sources](../paper/supplement-two-widths.pdf) · [Contributions](../AUTHORS.md)

## Brox’s unconditional bound

A separate AI paper audit found Brox’s argument complete for each fixed input, with unconditional expected bit cost at most $L_N[1/3,14.1]$. The audit traced losses from unusable children to their parents in the same field, checked that enough parents survive in each starting band, and followed the cost of retries and recursive splits. The two binding recurrence inequalities have positive rational margins at 14.1. The work has not been peer reviewed. [Brox’s argument of 27 November 2026](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8) · [Recurrence margins](../CHECKS.md#brox-comparison)
