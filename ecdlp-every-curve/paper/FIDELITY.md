# Fidelity of `paper.tex` to the reviewed note

The review committee read the Markdown note word for word. That text is kept unchanged as [`../review/note.md`](../review/note.md) (version 1.2, 27 November 2026). `paper.tex` is its LaTeX conversion. Up to version 1.2 the conversion changed markup only, plus the path changes listed below; it did not reword, add, drop or reorder any claim. **Version 1.3 adds new text in exactly five places (listed in "Version 1.3 additions" below). Those additions are the only intended differences from the reviewed note besides the markup and path changes.** `review/note.md` itself is unchanged: it is the version 1.2 text the committee reviewed.

## What the conversion changed (markup only)

- Markdown headings became `\section`, `\subsection` and `\part*`. Section numbering starts at 0, as in the note (`\setcounter{section}{-1}`).
- Numbered statements became `theorem`, `lemma`, `proposition`, `corollary` and `remark` environments. They share one counter per section, so every number is the note's number. The note's status label (for example `[P from C: ...]`) is the optional note of the environment and prints after the number.
- `*Proof.* ... ∎` became the `proof` environment.
- Unicode math became LaTeX math. Markdown tables became `longtable` with `booktabs` rules. Code spans became `\texttt`.
- Citations `[KEY, loc]` became `\cite[loc]{KEY}`. Cross-references became `\ref`.
- The title, the author line and the blockquote became `\title`, `\author` and `\thanks`. The version line became `\date`. The paragraph "Status in one paragraph" became the abstract. It is the note's only abstract-like paragraph, and it keeps its bold lead-in.
- The sentence that opens the note's reference list ("Repository links are pinned ...") is printed directly under the heading "References".
- The note has no figure.

## Section-by-section checklist

| Note section | In paper.tex | Statements, tables and key numbers checked |
|---|---|---|
| Title, author, provenance line, version line | yes | provenance line verbatim in `\thanks` |
| Status in one paragraph | yes (abstract) | Theorems 3.1, 7.1; Lemmas 4.4–4.7; Props 7.2–7.3; Thm 7.5; Cor 7.6 cited |
| 0. Results and what is new | yes | Parts I and II, cases (a)–(c), "what is new" list, labels [P] [C] [A] [L] [X] [O] |
| 1. Setting and notation | yes | 7 bullets |
| 2. The engine hypotheses | yes | (H-par), (H-D.1), (H-E); **Lemma 2.1** and proof; rate parameter |
| Part I; 3. The main theorem; 3.1 | yes | **Theorem 3.1** (a)–(c); trivial inputs; steps 0–4 of the algorithm |
| 4. Proofs for Part I (4.1–4.8) | yes | **Lemmas 4.1–4.8** with proofs; 1/5, 1/4, 0.2239, 0.2214, 0.2217, 0.2187, 12,100 / 2,280 / 2,632, 3/40, 0.4523, 0.45224…, E[t₀] < 3, T = 40(N + 1) |
| 5. Anthropic's engine alone (5.1–5.4) | yes | **Lemma 5.1**, **Proposition 5.2**, proof of Thm 3.1(b), three repairs |
| 6. Exact counts | yes | **Lemma 6.1**; decoding; 45,448 of 361,552; trade-off; query lower bound; cost; proof of Thm 3.1(c) |
| Part II; 7. The anchored extension (7.1–7.2) | yes | **Theorem 7.1**, **Propositions 7.2, 7.3**, **Lemma 7.4** (a)–(c), **Theorem 7.5**, **Corollary 7.6**, Ed25519 example, **Remarks 7.7, 7.8**; 780 cases; 1,100 and 9,805; x = 2^505 + 1, u₈₄ = 2^404 |
| 8. Two GRH remarks (8.1–8.2) | yes | **Remarks 8.1, 8.2**; grh-lean commit 72fead10…; 3,190 curves, 78,770 tests |
| 9. What is proved, computed, and assumed | yes | table, 31 rows (same count as the note) |
| 10. Finite checks | yes | table, 9 rows; 1,774,224; 313,896; 331,576; 5,988,904; 9,546,000; 33–37% |
| 11. Lean proofs | yes | Mathlib commit 56a00585…; table, 8 rows |
| 12. Open points and named gaps | yes | items 1–7 |
| 13. Provenance and AI disclosure | yes | all bullets and sub-bullets, verbatim |
| References | yes (`refs.bib`) | 16 entries, same order, same keys, every URL, commit pin, version and DOI |
| Appendix: provenance of the parts | yes | unnumbered, after the references, as in the note |

## Mechanical check: `fidelity_check.py`

Run from the project root:

```sh
python3 paper/fidelity_check.py            # review/note.md against paper/paper.tex and paper/refs.bib
```

The script strips Markdown and LaTeX markup and maps every math symbol to one common word, so that the Unicode sign and its LaTeX command compare equal (for example `≤` and `\le` both give `le`). The signs `+ = < >` and the minus sign count as words. Other punctuation does not. The script then diffs the two word sequences. It also compares each reference line of the note with the fields of its `refs.bib` entry. If `paper.aux` exists, it checks that every label named like `lem:4.3` printed as 4.3. A test with three deliberate edits (one changed digit, one dropped sentence, one `≤` changed to `<`) was reported as three extra differences.

Result on the version 1.2 `paper.tex` (run after its last build), kept for the record:

- Body: 18,267 words in the note, 18,270 in the paper. **8 difference hunks**, none of them a change of a claim:

| # | Difference | Justification |
|---|---|---|
| 1 | the label word "Author" of the line `**Author:** Diana Sulmone` is gone | markup: `\author{Diana Sulmone}` prints the name without the label; the name itself and the full provenance line (which begins "Author: Diana Sulmone.") are present |
| 2, 3 | `DEFENSE-R1.md`, `DEFENSE-R2.md` → `review/DEFENSE-R1.md`, `review/DEFENSE-R2.md` (version line) | path changed by the repository restructure |
| 4 | "a finite check under `scripts/`" → "`code/`" (label [X]) | path changed by the repository restructure |
| 5, 6 | `scripts/`, `scripts/run_all.sh`, `scripts/recorded/` → `code/`, `code/run_all.sh`, `code/recorded/` (Section 10) | path changed by the repository restructure |
| 7, 8 | `DEFENSE-R1.md`, `DEFENSE-R2.md` → `review/DEFENSE-R1.md`, `review/DEFENSE-R2.md` (Section 13) | path changed by the repository restructure |

- References: same 16 keys in the same order; **0 difference hunks**.
- Numbering: 54 labels (23 numbered statements and 31 sections and subsections) checked against `paper.aux`; **0 mismatches**.

## Version 1.3 additions (the only intended differences)

`python3 paper/fidelity_check.py` on the version 1.3 `paper.tex`, after its build (27 November 2026):

- Body: 18,267 words in the note, 19,110 in the paper. **37 difference hunks.** Eight are the hunks of version 1.2 above (the author label and seven path changes; in the new report they are numbered 1, 4, 5, 7, 24, 25, 35, 36). The other 29 all fall inside the four additions below. No other hunk occurs.
- References: **0 difference hunks**. Numbering: 54 labels checked against `paper.aux`, **0 mismatches** (the additions add no numbered statement or section).

| # | Where | What was added or replaced | Hunks |
|---|---|---|---|
| A1 | `\date` (version line) | "Version 1.2" became "Version 1.3"; "revised after" became "version 1.2 revised after"; one added sentence: "Version 1.3 adds a wire-level test and Lean proofs of Section 7; see "Version 1.3 additions" in Section 13." | 2, 3, 6 |
| A2 | §4.3, the paragraph after Lemma 4.3 | "Named gap: no wire-level test [O]" became "Wire-level test (added in version 1.3; a named gap in version 1.2) [X]". Its first two sentences are kept. The rest, from "But nobody has enumerated ...", is replaced by the result of the wire-level test (132 of 132 configurations, its coverage, the block-tensor check) and its scope (schoolbook multiplier in place of Bochum's Theorem 3; Theorem 3 and the size and degree bounds not tested; Lemma 4.3 stays a paper proof). | 8–22 |
| A3 | §7.2, new paragraph after Corollary 7.6 | "Machine-checked (added in version 1.3) [L, in code/lean/]": what has Lean proofs in `code/lean/` (Props 7.2–7.3, Thm 7.5 both directions, the implication of Cor 7.6, its listed examples), the Lean and Mathlib pins, the axioms, the pointer to the name table in `code/lean/README.md`, and the differences (Cor 7.6: different proof; Prop 7.2 label identity: stronger; Thm 7.5: anchor tuples need not respect blocks; Cor 7.6 examples: instances only; the Lean (4.1) is a reading of [LZR]). | 23 |
| A4 | §12, item 1 | "No wire-level test of Lemma 4.3 [O]" and its two sentences are replaced by "Wire-level test of Lemma 4.3: done at small sizes, with a substituted multiplier [X] (added in version 1.3; open in version 1.2)", the result in one sentence, the multiplier substitution, and what stays open (the test with Bochum's Theorem 3 multiplier; the size and degree bounds). | 26–34 |
| A5 | §13, new paragraph after the last bullet | "Version 1.3 additions": the list of A1–A4, who wrote and who reviewed the additions, the statements of version 1.2 that the additions supersede, and the note that one further committee round is to be run. | 37 |

The reviewed text of every other paragraph, table row and list item is unchanged, including the passages that A5 names as superseded (the abstract, the §9 table rows, §10's introduction, §12 item 4, and the reviewer-proposed-arguments list of §13).

Two things the word check cannot see, checked by reading the PDF: emphasis (bold and italics follow the note) and the relative link in Section 11. Its printed text is `../grh-lean-consequences/`, as in the note. Its target is `../../grh-lean-consequences/`, so that it resolves from `paper/`.

## Bibliography

`refs.bib` holds the note's 16 references. The note's labels ([BOC], [OAI], …) are the BibTeX keys. `keylabel.bst` is a renamed copy of BibTeX's standard `unsrt.bst`, changed in two places so that it prints each key as its label. So [BOC] in the note is [BOC] in the PDF. Entries print in citation order, and a `\nocite` at the start of the document fixes that order to the note's order. Every entry is of type `misc` with a literal author string, so BibTeX does not reorder names, add "and", or change the case of titles. DOIs and arXiv numbers are printed as in the note and link to `doi.org` and `arxiv.org`.

## Build

`sh paper/build.sh` runs `latexmk -pdf` (pdflatex and BibTeX).

- Result (version 1.3): `paper.pdf`, **29 pages** (28 in version 1.2), US letter paper, 11 pt.
- LaTeX errors: none. Undefined references or citations: none. Overfull boxes: none. BibTeX warnings: none.
- Remaining warnings (version 1.3, same as 1.2): 10 underfull `\hbox` messages. One is in the paragraph after Lemma 4.2. The other nine are in reference entries with long, unbreakable GitHub URLs. They only affect line spacing.
- Only non-ASCII characters in `paper.tex`: 5 × `é` (Bézout), which `inputenc` handles. `refs.bib` and `keylabel.bst` are pure ASCII.
- path fix (host, 16:35): §11 now says code/GrhConsequences/Eprint3020/ (A's monorepo layout); path only.

## After the committee round on the version 1.3 additions (27 November 2026)

The round (Astra, Carbon, Fable) ruled READY AFTER MINOR FIXES and asked that stale status passages be **edited in place** (`review/DEFENSE-ADD.md`). `python3 paper/fidelity_check.py` after the fixes and a rebuild: note 18,267 words, paper 19,537; **63 body hunks**; references 0 hunks; 54 labels, 0 mismatches. PDF: 29 pages, no undefined references or citations, the same 10 underfull boxes.

| Hunks | Kind | Where |
|---|---|---|
| 1, 4, 5, 9, 36, 37, 60, 61 | old (author label and seven path changes, as in version 1.2) | title block, version line, label key, §10, §13 |
| 39 | coordinator's path change, kept as instructed | §11: `GrhConsequences/Eprint3020/` → `code/GrhConsequences/Eprint3020/` (the companion repository's layout) |
| 2, 3, 6 | A1 (version line; now "selected group-theoretic statements of Section 7") | `\date` |
| 10–24 | A2 (§4.3 wire-test paragraph; now names the schoolbook multiplier first and qualifies "contracted exactly": 64-bit counts with an overflow guard after each merge, exact replay on 3 configurations) | §4.3 |
| 30 | A3 (Machine-checked paragraph; now: Prop 7.3 over an abstract tuple type with a surjective value map; Thm 7.5 "the abstract necessity argument and both directions for the blocked system"; the instances named, including Z/4×Z/2 with P=(0,1)) | §7.2 |
| 41–52 | A4 (§12 item 1; names the schoolbook multiplier first; "Still open" → "proved on paper and untested here") | §12 |
| 62 | A5 (additions paragraph; the "superseded" sentence replaced by a list of the in-place edits and the round's outcome) | §13 |
| 7, 8 | committee fix: abstract names both Lean projects; [L] label key covers `code/lean/` | abstract, §0 |
| 25, 26, 28, 29 | committee fix: scoped [L, code/lean/] labels on Props 7.2–7.3, Thm 7.5, Cor 7.6 | §7 |
| 27 | committee fix: "The anchored form above ... is paper-only" → proved in Lean in `code/lean/` | §7.1 |
| 31–35 | committee fix: four rows of the status table (wire test [X]; anchored existence and soundness [L]; Thm 7.5 [L]; Cor 7.6 partly [L]) | §9 |
| 38 | committee fix: §10 introduction points to the separate wire test | §10 |
| 40 | committee fix: §11's "What is not in Lean" scoped to the companion repository, with a pointer to `code/lean/` | §11 |
| 53 | committee fix: §12 item 4, "paper-only" claim for Props 7.2–7.3 removed | §12 |
| 54–59 | committee fix: §13 density item ("Since version 1.3 it is also proved in Lean"), Lean-files item, Machine-checks item | §13 |
| 63 | committee fix: provenance appendix names the two further internal jobs | Appendix |

No other hunk occurs.


## Correction round after an independent review (27 November 2026)

An independent reviewer audited version 1.3 and proposed corrections. The coordinating agent ruled them and the committee (Astra, Carbon, Fable) amended them; every hunk and committee item, with its ruling, is in `../review/DEFENSE-HANDOFF.md`. The reviewer's own FIDELITY text was not used; this section comes from our run.

Run of `python3 paper/fidelity_check.py` after `sh paper/build.sh` (30 pages; no overfull boxes; no undefined references or citations; 17 underfull boxes, chiefly in the bibliography): **76 body hunks** (63 before this round), **2 reference hunks** (the new entries RRRATE and COGFACT), 54 labels checked against `paper.aux`, no numbering mismatch. The new and changed hunks are exactly these:

| Place | Change |
|---|---|
| after Lemma 4.2 | small-input sentence: the example shows failure; n ≥ 99 follows from L* = (n/2)^{1/m} ≥ 10m+1 |
| §7.1 step 1 | the Rudich–Rousseau parenthesis replaced by a pointer to Remark 8.2 |
| Remark 8.2 [P] | factoring comparison: supplied factorization; RR's qualitative bound; Davis's pinned Lean statement (by its README; not rebuilt here); Cogentic's claimed bound; the ECDLP bound unchanged |
| §13 version additions | one item for this correction round |
| references | RRRATE, COGFACT |

Two hunks of the version 1.3 list are re-segmented by the new item; their text is unchanged. No other hunk occurs.


## Final release review (27 November 2026)

The release review of the whole repository (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) asked for wording fixes in this paper. Every item and its ruling is in `../review/DEFENSE-RELEASE.md`. This section comes from our own run.

Run of `python3 paper/fidelity_check.py` after `sh paper/build.sh` (30 pages; no overfull boxes; no undefined references or citations; 17 underfull boxes, as before): **99 body hunks** (76 before this round), **2 reference hunks** (unchanged: RRRATE and COGFACT), 54 labels checked against `paper.aux`, no numbering mismatch. The new hunks are exactly these:

| Place | Change |
|---|---|
| abstract, status paragraph | the engines assigned explicitly: Part I (Theorem 3.1) assumes one of D.1, its parity form or (E); Part II (Theorem 7.1) assumes Appendix D and ePrint 2026/3020 |
| §0 Part II paragraph | the density condition \|F_1+⋯+F_m\| ≥ 7\|G\|/8 added to the direct-summand statement; "system" → "congruences"; the termination test can need a change even when ⟨P⟩ splits off |
| §0 "New in Part I", item (iii) | "One exact call per target" → "One exact count per attempted target" |
| §0 "New in Part II" | the characterization stated for dense factor bases (\|F_1+⋯+F_m\| ≥ 7\|G\|/8); "system is" → "congruences are" |
| §3 Theorem 3.1(c) | "one exact call" → "one exact count" per attempted target |
| §6 title and "The trade-off" | "one call per target" → "one exact count per attempted target"; "calls per target" → "calls per attempted target" (twice) |
| Corollary 7.6, first item | the density condition of Theorem 7.5 stated; the trailing "(Theorem 7.5)" moved into it |
| §9 table, Theorem 7.5 and Corollary 7.6 rows | the density condition stated |

No other hunk occurs. The README figure `figures/reductions.d2` (not in the paper) was relabelled to match and re-rendered with d2 v0.9.0.

## Confirming release round (host, 2026-11-27 18:55)

- §11: the companion link now targets https://github.com/sulmone/ai-research/tree/main/grh-lean-consequences, because a relative directory link in a PDF resolves to a missing .pdf file (Astra r2, item 9).
- Reviewer credit made exact (Diana: 'both'; reviewer's report: 'This is an independent AI review'): unnamed independent AI reviewer, run under a person's direction; not a human referee report.
- Kimi outside check: title now says (p > 3).
