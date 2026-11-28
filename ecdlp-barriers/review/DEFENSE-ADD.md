# Defense: committee round on the version 3.2 additions (27 November 2026)

Seats: GPT-6.2 Astra (OpenAI, through Codex, read-only file access; it recomputed the pinned-state extrema and re-ran the Hermite-form merge from the 16 saved chunks), Gemini 4 Carbon (Google, text only), Claude Fable 5.2 (Anthropic, text only). The round reviewed only the version 3.2 additions: the L = 16 results (§3.3, §3.6, `code/L16/`) and the attribution corrections. All three seats ruled **READY AFTER MINOR FIXES**.

No fix changes a mathematical result of the paper. Three fixes correct the wording of a stated fact and narrow it to what was computed. (a) "These polynomials lie in Λ_net" becomes "the witnesses lie in Λ_net ⊗ Z_(2)", the exact hypothesis of Corollary 3.5. (b) The ceiling "at L ≤ 16" becomes "at L ∈ {4, 8, 16}"; at L = 2 the formula does not hold, and L = 2 was not computed, so "L ≤ 16" overstated the computed range. (c) The L = 32 lattice dimension is 2017, not 1985. Where seats differed on a stale passage (edit in place, or leave it flagged), we followed the stricter ruling and edited it.

| # | Seat | Item | Ruling | Change |
|---|---|---|---|---|
| 1 | Astra, Carbon, Fable | Pinned pair (i) correct; level minima (35,18,17,6,9) and (79,1,2,4,8), K values and single-state optimality confirmed | noted | None. |
| 2 | Carbon | (i): say "at some node that it reads (with q_t ≥ 1)" | accepted | §3.3 (i) and the scope-table row now say "at some node that it reads (with q_t ≥ 1)"; abstract and README likewise. |
| 3 | Astra | (ii): "These polynomials lie in Λ_net" → "The witnesses lie in Λ_net ⊗ Z_(2)" | accepted | §3.3 (ii): "So the witnesses lie in Λ_net ⊗ Z_(2), which is the hypothesis of Corollary 3.5". |
| 4 | Astra | Carry the restrictions (M = 16P; node of level < u'; the stated schedule) into (ii) and the scope table | accepted | §3.3 (ii) and the scope row: "at some node of level < u' on that schedule, for all M = 16P". |
| 5 | Astra, Carbon | Two-modulus HNF argument sound; 3000 extra generators play no role in the conclusion | noted | None. |
| 6 | Astra | Ceiling: write L ∈ {4, 8, 16}; give the certificates; mixtures attain half for even P | accepted | §3.3 "Still open": "At L ∈ {4, 8, 16} ... (exact integer certificates 23, 63, 159; equal mixtures of the two alternating states attain half of these, for even P)". |
| 7 | Astra | Limit the conjectural L/log₂L loss to u' = 1 and complete local polynomials; truncated jets can see more | accepted | Same item: "then, at u' = 1 and for complete local polynomials, ... (a map that reads truncated jets can see more agreement)". The conjecture is stated for L ≥ 4. |
| 8 | Astra | Say the full membership computation was unattempted for L ≥ 32 (selected pinned states were tested at 32, 64); dimension at 32 is 1 + 32·63 = 2017 | accepted | §3.3, and `code/L16/README.md`: "dimension at least 1 + 32·63 = 2017 ... we did not attempt that computation (the originating job tested only selected pinned states at L = 32 and 64)". |
| 9 | Fable | "Settled" vs the "Computed" status label | accepted | §3.3: "settled ... by exact finite computation (code/L16/), plus the short arguments below". |
| 10 | Astra, Fable | Prop 3.6: the exponent P(a+1−i) is [INT-E]'s, so "the explicit level-dependent exponent" cannot be ours | accepted | §3.3 prior-work sentence, §7 "What we add", NOVELTY.md and README.md: what is ours is the Boolean pin realization on the prescribed graph (aggregate recovery on real networks). |
| 11 | Astra | Cor 3.5: credit it with propagating module membership | accepted | Prior-work sentence after Cor 3.5 and §3 box and §7: "propagation of module membership". |
| 12 | Astra | [INT-E] proves exterior precision only when the least odd integer ≥ u is ≤ a; its witness is a principal minor; delete the implication that it settles membership | accepted | §3 box item, "Prior context" paragraph and §7: condition and "principal minor" added; "Prior context" now says [INT-E] settles only the precision part for the exterior lift and says nothing about membership (question (ii)). |
| 13 | Astra | Cite [INT-A] beside 79 (16·5 − 1 by its all-size construction, hence K = 256/79); distinct contributions: exhaustive optimality, all-level 35, mixture certificate | accepted | §3.3 (i), scope row, NOVELTY.md, README.md. |
| 14 | Astra | [INT-8] supplies the fixed-row jet-module method (by minimum-valuation elimination); the two-modulus HNF is our implementation | accepted (checked: [INT-8] line 70, "Run minimum-valuation elimination") | §3.3 (ii), NOVELTY.md, README.md. |
| 15 | Astra | Keep the odd-contraction qualifier on [INT-U]'s 11 and "endpoint visibility for nonnegative canonical p-bit columns" | accepted | "Prior context" and §7; NOVELTY.md, README.md. |
| 16 | Astra | [INT-V]: complete odd-centre data for a point row and a normalized signed affine-code column | accepted | "Prior context" and §7; README.md. |
| 17 | Astra | [INT-CP], [INT-CF] concern entrywise positive powers | accepted | §7, NOVELTY.md, README.md: "entrywise positive powers ... including its entrywise square". |
| 18 | Astra | Cite multichannel-rectangular-cofactors.md line 35 directly in §7 | accepted | New reference [INT-MC] (path, first commit 7e1c1d8e…, read at 1b331929…); §7 cites it at line 35. |
| 19 | Astra | Describe the 1230 notes as screened | accepted | §9 additions paragraph, NOVELTY.md, README.md: "screened" (many first reads used excerpts). |
| 20 | Astra, Carbon (Fable: may stay, add a clause) | Abstract: "We add five things" | edit | Now "six things": Prop 3.6 restated as a pin realization of the fixed-length bound with its [INT-T] and [INT-E] credit, and a new item for L = 16; one sentence cites [INT-E] among the prior results. The asymptotic open sentence stays. |
| 21 | Astra, Carbon | §3 prior-work box, closing sentence | edit | Module-membership propagation (Cor 3.5); pin realization (Prop 3.6, conclusion also from [INT-T]); the L = 16 computations. |
| 22 | Astra | Lemma 3.1 heading | edit | "[we prove; the exact content is prior work [INT-E], cited from version 3.2]". |
| 23 | Astra, Carbon | Remark after Prop 3.4 ("at fixed L ∈ {4, 8}, Proposition 3.6 gives one") | edit | Adds "at L = 16, the pinned pair of §3.3 gives one". |
| 24 | Astra | Cor 3.5 "two cases" and schedule list | edit | A third case L = 16 (u' = 1..4, c₁ = 16, 8, 5, 4) and the schedules (16,1,16), (16,2,8), (16,3,5), (16,4,4). |
| 25 | Astra, Carbon (Fable: may stay) | §5 exits table, parity row | edit | Adds "and, by computation, L = 16 (§3.3, version 3.2); additive recovery at L ∈ {4, 8, 16} (Corollary 3.5)". README.md summary table likewise. |
| 26 | Astra, Carbon | §7 "What we add" (out of sync with README and NOVELTY) | edit | Adds the L = 16 results; corrected credit for Cor 3.5 and Prop 3.6. |
| 27 | Astra | §3.6: keep separate rows for the earlier proofs and the new computed certificates, with corrected credit; Prop 3.6 keeps its L = 4, 8 statement | edit | Prop 3.6 row: credit to [INT-T] and [INT-E] added; the two L = 16 rows corrected (items 2–4, 13). Prop 3.6 itself unchanged. |
| 28 | Astra | Figure 1 | edit | `figures/barriers.d2` (re-rendered `.svg`, `.pdf`): parity box "computed at 16 (v3.2)"; open box "(Boolean lift; any recovery map)". |
| 29 | Carbon, Fable | §3.3 "Open" paragraph and the asymptotic open sentences of the abstract, §5, §6 | stay | Unchanged; they concern growing L, which stays open. |
| 30 | Astra | §8 and the code README: give both run commands | accepted | §8 adds `bash code/L16/run.sh`; `code/README.md` already gave both. |
| 31 | coordinator; Carbon | §8 `\path{bash code/run_all.sh}` printed "bashcode/run_all.sh" | fixed | `\texttt{bash }\path{code/run_all.sh}`. |
| 32 | Astra | The review copy truncates the chunk hashes to 12 digits | noted | Artefact of the review copy only; the release tree has full SHA-256 hashes, which Astra verified against the saved chunks. No change. |
| 33 | Astra | Appendix A "three internal jobs" should be dated to version 3.1 | edit | "The results of version 3.1 come from three internal jobs ...". |
| 34 | Astra, Carbon, Fable | Replace §9's "(to be run)" once the round concludes | accepted | §9 additions paragraph records the round, its outcome and the in-place edits; README.md updated in two places. |
| 35 | Fable | FIDELITY.md must record the new hunks | accepted | `paper/FIDELITY.md` §7: 52 hunks, each mapped. |

Checks after the fixes: PDF rebuilt (27 pages, no undefined references or citations); `fidelity_check.py` (52 hunks; 48 labels, 0 mismatches). No script, runner or recorded output under `code/` changed (only `code/L16/README.md`), so `code/run_all.sh` and `code/L16/run.sh` were not re-run for this round; their results are those recorded in `CHECKS.md`.
