# Fidelity of `paper.tex` to the reviewed texts

The review committee reviewed the project README (in the release package, now `../README.md`
with paths adapted to this folder), `../NOVELTY.md` and `../CHECKS.md`; the rounds are in
`../review/`. `paper.tex` is a short technical report condensed from those texts. It adds no
claim that is not in them. It condenses and reorders; it does not strengthen any statement.
After the original review, the README and report also received a targeted update about
prior Lean bounds and the separate local replay. The correction does not change the
release package's Lean definitions or proof assumptions.

**Review of the report:** one round by the same AI committee (Astra, Carbon, Fable), all "ready
after minor fixes"; every fix is applied (answers in `../review/DEFENSE-REPORT.md`). No human has
refereed the report.

## Section-by-section sources

| Report section | Source (reviewed text) | Notes |
|---|---|---|
| Title, author footnote | README title and provenance line; review status from README "Provenance and AI disclosure" and the report's own review round | |
| Abstract | README "Status" and "What is new here" | "We claim no new theorem of mathematics" and "the Miller part is not new" verbatim in substance |
| 1. Status and what is new | README "Status" (all bullets) and "What is new here" items 1–3 | Prove2Me sentence from README "Prior and parallel work" |
| Figure 1 | new figure; content from README "What each final theorem assumes" and "The remaining analytic hypothesis" | the GPL bridge box and the constant 1100 come from the README paragraph "Separate local checks on 27 November 2026" (bridge in preparation, not yet published, outside this package). Green boxes are exactly the items the README states as proved here or upstream (GRH in grh-lean, RR Theorem 1, the group theorem and factorization, the nonresidue bound); checked against README §1 and §4 |
| 2. Setting | README "Contents" (core vs bridge), "What is proved" §1 (RRTheorem1 sentence), README trust table (GRH copy) | Lean definition copied from `code/GrhConsequences/CharSum.lean` |
| 3.1 Primitive roots | README "What is proved" §1 | Lean statements copied from the README; `primRoot_final_subgroup` copied in full from `code/bridge/GrhBridge/PrimRoot.lean` |
| 3.2 Miller witnesses | README "What is proved" §2; `code/bridge/GrhBridge/Miller.lean` | `miller_witness_grhLean` from the README; `miller_witness_grhLean_smoothed` copied from the Lean file (its bound is under `∃ C`); "lls-grh reports" and the fifteen `native_decide` axioms from README "Prior and parallel work" |
| 3.3 ePrint 2026/3020 | README "What is proved" §3 (table and paragraphs); README "How this relates to ePrint 2026/3020" (Appendix D sentence) | table condensed: Lean names dropped, columns "Formalized" and "Assumed" kept with all qualifiers |
| 4. What each theorem assumes; next step | README "What each final theorem assumes", "The remaining analytic hypothesis, and the next step", "Prior and parallel work" (unit vs Theorem 2 form, mod-6 example) | |
| 5. Trust chain and checks | README "Trust story", "Build and replay"; CHECKS.md §1–§3 | counts 9070, 93, 22, 10003, 11, 3 from CHECKS.md |
| 6. Prior and parallel work | README "Prior and parallel work"; NOVELTY.md "Closest prior and parallel work", "What is not new" | |
| 7. Limitations | README "Status", "Provenance and AI disclosure" ("What is not established"), section 3 table | collected, not new |
| 8. Provenance and AI disclosure | README "Provenance and AI disclosure" | records the review of the original report |
| References | README "Sources"; NOVELTY.md commits | |

## Lean statements

Every Lean block in the report is copied from the README or from the Lean source
(`code/GrhConsequences/CharSum.lean` for the GRH definition, diffed against the source;
`code/bridge/GrhBridge/PrimRoot.lean` and `Miller.lean` for the two bridge statements added in
the report round). Declarations carry their namespace prefix, and section variables are shown in
the headers; the report says so. For typesetting with pdflatex, the Unicode symbols of the Lean code are mapped
to LaTeX math symbols (`\DeclareUnicodeCharacter` in the preamble); the text of each statement
is unchanged.

## Correction round after an independent review (27 November 2026)

An independent reviewer audited the release and proposed corrections. The coordinating agent ruled them and the committee (Astra, Carbon, Fable) amended them; every hunk and committee item, with its ruling, is in `../review/DEFENSE-HANDOFF.md`. This package has no mechanical fidelity script; the report and its sources were changed together, by the same edits, so the mapping above stays valid. The changed report passages and their sources:

| Report passage | Source (README/NOVELTY) |
|---|---|
| §1 "Status", second and third items | README "Status", first and second bullets |
| Figure 1 caption and `figures/chain.d2` | README figure caption |
| §4 table, third column | README "What each final theorem assumes" |
| §4 paragraphs on the subgroup route and the separate local replay | README "Separate local checks on 27 November 2026" and the paragraph after it |
| §6 survey sentence | NOVELTY search-method sentence |
| references, CONJ | README "Sources" |

Rebuilt with `sh paper/build.sh`: 8 pages, no overfull boxes, no undefined references or citations. `figures/chain.svg` and `chain.pdf` re-rendered with d2 v0.9.0. No Lean file changed (SHA-256 of all 30 `.lean` files under `code/` unchanged).

## Final release review (27 November 2026)

The release review of the whole repository (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) asked for wording fixes; every item and its ruling is in `../review/DEFENSE-RELEASE.md`. The changed report passages and their sources:

| Report passage | Source (README) |
|---|---|
| Abstract and §1 "Status", first item: "These are conditional reductions with explicit analytic hypotheses; no theorem here is yet a consequence of GRH alone" | README "Status", first bullet (same wording) |
| §4 paragraph on the subgroup route: the bridge discharges the hypothesis of `primRoot_final_subgroup` at C = 1100 only, not `miller_witness_grhLean` (`BachFromGRH 2`) | README "Separate local checks on 27 November 2026" (same statement) |
| §7 Limitations, first item | README "Status", first bullet, and the same paragraph |
| Author footnote and §8: the first committee had two seats only (Astra, Carbon); the later correction round changed substantive text and was checked by the committee; the release round | README header block and "Provenance and AI disclosure"; `../review/DEFENSE-HANDOFF.md`; `../review/DEFENSE-RELEASE.md` |

Rebuilt with `sh paper/build.sh`: 8 pages, no overfull boxes, no undefined references or citations. No figure of this report changed. No Lean file changed (SHA-256 of all `.lean` files under `code/` unchanged; `code/checks/SHA256SUMS-sources.txt` passes).

## Confirming release round (host, 2026-11-27 18:55)

- §8: "this applies to every round" replaced by "it sat in the publication rounds, not in the first committee" (Astra r2, item 6).
- Reviewer credit made exact (Diana: 'both'; reviewer's report: 'This is an independent AI review'): unnamed independent AI reviewer, run under a person's direction; not a human referee report.
