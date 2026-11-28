# Correction round after an independent review (27 November 2026)

**Credit.** An independent reviewer audited this release and sent a correction patch. The reviewer works separately from the authoring team. We thank the reviewer. Their findings are the source of every change in this round. (Added in the release review.) The reviewer is unnamed: the audit was an independent AI technical audit, run under a person's direction and separately from the authoring team. Their audit corrected wording and citations; it is not a human referee report on the proofs, so the statement that no human has refereed this work stands.

**Process.**
1. The coordinating agent ruled each hunk against the current text and verified every new external citation against primary sources.
2. The AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) reviewed the amended patch. All three seats ruled "apply with these changes".
3. Every committee change is applied. Where seats differ, the stricter wording is used.

**The main theorems are unchanged.**

## Reviewer's patch: one row per hunk

| Hunk | Place | Ruling | Change made |
|---|---|---|---|
| H01 (B part) | root README | accepted | p > 3; logarithms for targets in ⟨P⟩; membership decision; B's own `code/lean/` for §7 |
| H08 | NOVELTY.md | accepted, amended | Davis's formal appendix and Cogentic's preprint (25 November 2026, "claims", not checked here); classical relation methods (Enge–Gaudry; Amadori–Pintore–Sala, described from the primary abstract as needing a single Gröbner-basis computation) |
| H09 | README items 1 and 3 | accepted | "per attempted target"; Theorem 7.5's dense factor bases; termination caveat |
| H10 | paper/FIDELITY.md | declined as written | it recorded the reviewer's own render counts. The section for this round comes from our own run (see FIDELITY.md). |
| H11 | paper, after Lemma 4.2 | accepted | n ≥ 99 follows from L* = (n/2)^{1/m} ≥ 10m+1 with m ≥ 2 (n ≥ 882). The example shows only that the conclusion can fail for small inputs. Astra re-enumerated the 12,100 seed pairs: 2,280 and 2,632, as printed. |
| H12 | paper §7.1 step 1 | accepted | the stale Rudich–Rousseau p^{o(1)} remark is replaced by a pointer to Remark 8.2 |
| H13 | paper, Remark 8.2 [P] | accepted, amended (committee) | the factoring comparison: Davis 2^{O(b/√log b)} without D.1; Cogentic's claimed 2^{O(b^{3/4})}; the ECDLP bound is unchanged |
| H14 | refs.bib | accepted | RRRATE, COGFACT |

## Committee items (round r1)

| Seat | Item | Ruling | Change made |
|---|---|---|---|
| Fable | Confirm Davis's rate (√log or √log log) from the primary source | verified, no change needed | Davis pins `Factoring.SqrtLogLogConjecture` from Rudich–Rousseau's repository at c91cc3f (his `upstream.lock.json`). Its definition is `∃ C, FactoringInTime (fun n => C * 2 ^ (C * n / (Nat.sqrt (Nat.log 2 n) + 1)))` in the bit length n, that is 2^{O(b/√log b)} = exp(O(log N/√(log log N))). The name refers to √(log log N), and every mention in this package is correct. |
| Fable, Carbon | Hedge the Davis mention ("not rebuilt here") | accepted | NOVELTY: "a hypothesis-free Lean statement; read, not rebuilt here". Paper: "(by its README; not rebuilt here) … to prove the hypothesis-free Lean statement". |
| Carbon | State any unproved evaluator premise | checked | the pinned Lean theorem `sqrtLogLog_factoring : Factoring.SqrtLogLogConjecture` has no hypothesis. Its axioms were not checked here, and the text says so. |
| Astra | Attribute "single factor-base relation" to Bochum throughout, or omit it | accepted (omitted) | NOVELTY now uses only the primary abstract (one Gröbner-basis computation). The comparison sentence now reads "Our one-count route instead counts engine calls: one exact D.1 count per attempted target." |
| Astra | Carry Theorem 7.5's density condition into the root summary, the later README bullet and NOVELTY; restrict "a change is needed exactly when" to the congruences | accepted | all three places updated; NOVELTY adds that the termination test can need a change even when ⟨P⟩ splits |
| Astra | Narrow "All prior work cited is … unrefereed and recent" | accepted | "All engine-based prior work cited …; the classical works cited … are older and published." |
| Astra, Carbon, Fable | Shunia (Hexagon 2610.00711), optional | accepted | NOVELTY: a paper proof of the same rate from OpenAI's D.1, like LZR's Proposition 2.6 |
| Fable | Keep "no deployed system is affected" (optional) | not applied | B already uses "demonstrate no concrete speed-up at any specified key size"; Astra judged the removal justified |

## Checks for this round (run by the coordinating agent)

- `paper/paper.pdf` rebuilt: 30 pages, no overfull boxes, no undefined references or citations.
- `python3 paper/fidelity_check.py`: see the round section in `paper/FIDELITY.md`.
- `bash code/run_all.sh`: see the round section in `paper/FIDELITY.md` and the release record.
