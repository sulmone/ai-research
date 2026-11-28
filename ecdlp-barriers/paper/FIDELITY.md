# Fidelity of paper.tex to the reviewed note

Version 3.3 is built from the revised TeX source. The final section records its comparison with the original reviewed note. The earlier sections record the comparisons at their respective versions.

The committee reviewed `review/note.md` (version 3.1) word for word. `paper.tex` is a LaTeX conversion of that note. Up to version 3.1 it changed markup only, plus the file paths that the repository restructure moved. **Version 3.2 adds new text in exactly five places, listed in section 6 below; those additions are the only intended differences besides markup and paths.** `review/note.md` is unchanged (version 3.1). This file records the checks.

## 1. Section-by-section checklist

| Note | Paper | Status |
|---|---|---|
| Title | `\title` | present, same words |
| "Author: Diana Sulmone." | `\author{Diana Sulmone}` | present (title block; see 3) |
| Provenance block quote | `\thanks` on the author | present, verbatim |
| Version line | first paragraph after the title | present; paths to `review/` (see 3) |
| "Abstract" section, with its bullet lists and the closing paragraph "None of these is a lower bound ..." | `abstract` environment | present; the whole section is the abstract |
| Figure 1 and its caption | `figure` with `figures/barriers.pdf`, caption, link to `figures/barriers.svg` | present; Figure 1 |
| §1 Introduction: 1.1, 1.2, 1.3 | Section 1, Subsections 1.1–1.3 | present |
| §2 Barrier 1: 2.1–2.6 | Section 2, Subsections 2.1–2.6 | present: Lemmas 2.1, 2.2, 2.3; Theorems 2.4, 2.5; Corollary 2.6 |
| §3 Parity: prior-work block quote, 3.1–3.6 | Section 3, `quote`, Subsections 3.1–3.6 | present: Lemma 3.1, Corollary 3.2, Lemma 3.3, Proposition 3.4, Corollary 3.5, Proposition 3.6; table of §3.4 (5 rows); table of §3.6 (7 rows) |
| §4 Barrier 3: 4.1–4.4 | Section 4, Subsections 4.1–4.4 | present: Lemma 4.1; Theorems 4.2, 4.3, 4.4; Propositions 4.5, 4.6 |
| §5 The exits (table) | Section 5, table (3 rows) | present |
| §6, §7, §8, §9 | Sections 6–9 | present |
| References: intro line, 25 labelled entries, the integer-factoring repository line, closing paragraph | `refs.bib` (28 entries, in the note's order), printed by `keylabel.bst` | present; every identifier, version, commit hash and DOI kept |
| Appendix A. Provenance map (table, closing line) | `\appendix`, Section A, table | present |

Key numbers: the word diff below matches every word and every formula of the note, so all numbers are present. Spot list: $2^{1.8M/\sqrt u}$, $\sqrt{24/7}\approx1.85$, 765 networks, 40/127, 47/127, 177/511, $\kappa$ = 5.625, 12.125, 24.375, 18.625, thresholds 17, 35, 51, indices $2^{74}$, $2^{285}$, $2^{759}$, 18 cases with $v^*=0$, losses 936, 408, 162, 54, 12, 145 of 300, ranks 24/20, 4/0, 40/35, seed cuts 130, 127, 172, gap 0.66 bits at $p=1048573$, false accepts 11, 16, 9, $\lambda_2\le5.275$, $h\ge1.36$, $3.1n$ and $(3+1/86)n$.

Numbering: theorems, lemmas, propositions and corollaries share one counter within each section, which reproduces the note's numbers. After the build, `fidelity_check.py` read `paper.aux`: all 48 labels (`thm:`, `sec:`, `fig:`) print exactly the number in their name (for example `thm:4.6` prints 4.6). Cross-references are `\ref`s to these labels. References to other papers' numbering (Lemma D.3, Kaarelson §3.1, Bochum's Lemma 11) stay plain text.

## 2. Mechanical check

`python3 paper/fidelity_check.py` (run from the project root, on the final `paper.tex`). It strips the Markdown and the LaTeX markup, turns each formula into one whitespace-free token, maps LaTeX spellings of characters back to the note's Unicode, and diffs the two word sequences (see the script's docstring for every normalisation).

Result on the version 3.1 `paper.tex` (kept for the record): 9,889 words in each; 9,875 matching; **13 differing hunks**:

| # | Note | Paper | Justification |
|---|---|---|---|
| 1 | `Author:` | (none) | Title block: the author line becomes `\author{Diana Sulmone}`. |
| 2 | `Sulmone.` | `Sulmone` | Same author line; `\maketitle` prints the name without the period. |
| 3 | (none) | `2026-11-27` | `\date`, required for the title block; the same date is in the version line. |
| 4, 5 | `DEFENSE-R1.md`, `DEFENSE-R2.md`, `DEFENSE-R3.md` (version line) | `review/DEFENSE-R1.md`, ... | Path changed by the repository restructure. |
| 6 | `scripts/modes/` | `code/modes/` | Path changed by the repository restructure. |
| 7 | `scripts/partial_sums/` | `code/partial_sums/` | Path changed by the repository restructure. |
| 8 | `scripts/`, `scripts/README.md` | `code/`, `code/README.md` | Path changed by the repository restructure. |
| 9 | `bash scripts/run_all.sh` | `bash code/run_all.sh` | Path changed by the repository restructure. |
| 10 | `scripts/compare.py` | `code/compare.py` | Path changed by the repository restructure. |
| 11–13 | `DEFENSE-R1.md`, `DEFENSE-R2.md`, `DEFENSE-R3.md` (§9) | `review/DEFENSE-R1.md`, ... | Path changed by the repository restructure. |

There is no other difference in words, numbers or formulas. A test with two planted changes (one number in a formula, one verb) raised the count to 15, so the check sees such edits.

Paths in the paper are relative to the project folder, as in the note (`code/...`, `review/...`, `NOVELTY.md`, `CHECKS.md`, `LICENSE`, `../ecdlp-every-curve/`). The figure paths are relative to `paper/`, where the figure files now are.

## 3. Markup choices the word check normalises

- Headings: the note's "2. Title" and "2.1 Title"; LaTeX prints "2 Title" and "2.1 Title". "Appendix A. Provenance map" prints as "A Provenance map".
- Theorem heads: the note's bold "**Lemma 2.1 (Cauchy–Binet majorization).**" is `\begin{lemma}[Cauchy--Binet majorization]`; LaTeX prints the same head. Statements are set in italics (amsthm `plain` style). Where the note does not mark the end of a statement, the environment ends at the last paragraph before the proof or before the commentary that follows. Those are Lemma 2.3 and Theorem 2.4 (through the paragraph before *Proof*); Corollary 3.2 (through "... and in particular modulo 2."); Lemma 3.3 (through "Consequently ..."); Corollary 3.5 (through "The certified schedules ..."); Theorems 4.2–4.4; Proposition 4.5 (both paragraphs); and Proposition 4.6 (through "... use the trie.)"). This changes typography only, no words.
- Proofs: `*Proof.*` ... `$\square$` becomes the `proof` environment, which prints "Proof." and the end square (inside the list of Theorem 2.5's proof, `\qedhere`).
- Figure: the caption prints "Figure 1:" for the note's "Figure 1."; the Markdown image alt text "Routes, barriers and exits" is not shown on either side and is dropped. The figure is `figures/barriers.pdf`, rendered from `figures/barriers.d2` with `d2` (v0.9.0; `build.sh` runs `d2 barriers.d2 barriers.pdf` if the PDF is missing). It is included with its 60 bp white margin trimmed.
- Citations: `[BOC]` is `\cite{BOC}`, `[OAI, App. D]` is `\cite[App. D]{OAI}`, and `[INT-A, INT-T]` is `\cite{INT-A,INT-T}`. Labels stay the note's keys (see 5).
- Characters: `–` is `--`, `§` is `\S`, quotes are ` `` '' `, `ö` and `á` are accents, `−` and `′` are math, `#` and `^` are escaped. The source is ASCII only.
- Links: Markdown links are `\href`, code spans are `\texttt` or `\path`. In the bibliography the `github.com/...` texts link to `https://github.com/...`, and DOIs link to `https://doi.org/...`; the printed text is unchanged.
- Lists and tables: nested `itemize`/`enumerate`; tables use `booktabs` with ragged-right paragraph columns.

## 4. Build

`paper/build.sh` (latexmk, pdflatex, BibTeX) on 2026-11-27, TeX Live 2023:

- `paper.pdf`: **26 pages** in version 3.2 (23 in version 3.1), US letter, 1 in margins, 11 pt; all fonts Type 1 (Latin Modern), no Type 3 bitmap fonts.
- No errors. No undefined references or citations. No overfull boxes.
- Remaining warning: one underfull line (badness 1173) in the statement of Lemma 2.2. Harmless.
- Build files were removed afterwards (`latexmk -c` and the `.bbl`); `paper.pdf` and `figures/barriers.pdf` are kept.

Preamble: article, inputenc (utf8), fontenc (T1), amsmath, amssymb, amsthm, mathtools, booktabs, graphicx, enumitem, xcolor, url, hyperref. Three packages beyond that list: `lmodern` (vector fonts for T1; without it pdflatex used bitmap fonts), `geometry` (1 in margins) and `array` (ragged-right table cells). No TikZ.

## 5. Bibliography labels

The note cites by key (`[BOC]`, `[INT-8]`), so the paper keeps those labels. `keylabel.bst` is a minimal BibTeX style. It prints each entry's `display` field verbatim, labelled with its cite key, in the order of `refs.bib` (the document issues `\nocite{*}` first). The `display` fields hold the note's reference text. The other fields of each entry repeat the same data in structured form (author, title, year, DOI, arXiv id, commit) for reuse with standard styles. Three `@heading` entries carry the note's unlabelled lines: the intro sentence, the integer-factoring repository line and the closing paragraph.

## 6. Version 3.2 additions (the only intended differences)

`python3 paper/fidelity_check.py` on the version 3.2 `paper.tex`, after its build (27 November 2026): 9,889 words in the note, 11,557 in the paper, 9,869 matching; **31 differing hunks**. Thirteen are the hunks of version 3.1 in section 2 (author line, date, and the path changes; in the new report they are numbered 1–3, 6, 7, 10, 18, 23–28). The other 18 all fall inside the additions below. No other hunk occurs. Label check: 48 labels, 0 printed with a different number (the additions add no numbered statement or section).

**L = 16 additions.**

| # | Where | What was added or replaced | Hunks |
|---|---|---|---|
| B1 | version line (first paragraph after the title) | "Version 3.1" became "Version 3.2"; "This version was revised" became "Version 3.1 was revised"; one added sentence: "Version 3.2 adds the packet length L=16 to the parity section and corrects the attribution of prior work (see "Version 3.2 additions" in Section 9)." | 4, 5, 8 |
| B2 | §3.3, new paragraph after the paragraph "Open" and the new paragraph of A3 below (the paragraph "Open" itself is kept unchanged) | "The next length, L=16 (added in version 3.2; we compute, and prove the step from the computation)", with three items: (i) the product pinned pair at L=16 and the computed bounds $p_t>35MD_t/256$ (any nodes) and $p_t>79MD_t/256$ ($u'=1$, level-restricted maps), constants $256/79$ and $256/(35u')$; (ii) the membership certificate for the span of all $2^{16}$ column polynomials, the tapered witnesses for $u'=1..4$, and the consequence $p_t\ge MD_t/(4u')$ for additive recovery through Corollary 3.5; (iii) what stays open (general growing $L$; the exact ceiling of these pairs at $L\le16$; $L\ge32$ not attempted), ending with the two attribution sentences of A4. | 15 (with A3) |
| B3 | §3.6, scope table | two new rows for L=16 (the two results of B2, status "Computed"), inserted before the row on growing packet length | 16 |
| B4 | §3.6, scope table, row on growing packet length | the words "(settled here only up to L=16)" added; the status stays **Open** | 17 |
| B5 | §9, new paragraph after the last bullet; Appendix A, one new table row | "Version 3.2 additions": the list of all additions (including the attribution corrections), who wrote and reviewed the $L=16$ job, the clean re-run, the note that earlier "open" statements on growing $L$ stay correct, and that one further committee round is to be run. In Appendix A, the row "§3.3, 'The next length, L=16' (version 3.2) / internal job S3 / Proposition S3.1, computation S3.4". | 29, 31 |

**Attribution corrections** (from a read of all 1230 notes of the cited repository at commit `1b331929`; every new citation is pinned to its file path and first commit).

| # | Where | What was added | Hunks |
|---|---|---|---|
| A1 | abstract, item on Proposition 3.6 | the parenthesis "attribution added in version 3.2: its conclusion also follows from [INT-T], and its polynomial and exponent are in [INT-E]" | 9 |
| A2 | §3, prior-work box | a fifth item: [INT-E] has the exact content of $W_{xx}$ (Lemma 3.1) and its packet power, and a precision witness for every $L$ for the exterior lift (not D.1's Boolean lift) | 11 |
| A3 | §3.2 after Lemma 3.1; §3.3 after Corollary 3.5, after Proposition 3.6 (after its remark on growing $L$), and after "Open" | "Prior work" sentences: Lemma 3.1 is formula (8) of [INT-E] at $I=\{x\}$; the product step of Corollary 3.5 is in [INT-E] §1; Proposition 3.6's fixed-$L$ conclusion also follows from [INT-T] ($4u(a-u+1)\ge L$ for $L\in\{4,8\}$), and its polynomial and exponent are in [INT-E]. New paragraph "Prior context for the open questions": [INT-E] settles the exterior lift for every $L$, so (i) and (ii) are open for D.1's Boolean lift; [INT-U] (the $L=4$ bound 11, the $p+O(L)$ visibility bound, the $O(L\log L)$ question); [INT-V] (sharp 32-bit visibility at $L=8$ for signed affine-code columns) | 12, 13, 14, 15 |
| A4 | §3.3, end of the $L=16$ item "Still open" | two sentences: the ceiling is a sharp form of [INT-U]'s $O(L\log L)$ question; [INT-E]'s uniform witness is for the exterior lift only | in 15 |
| A5 | §7, Barrier 1 | [INT-CP] and [INT-CF] extend the one-class Smith profile (all sizes, all primes, Cauchy powers); the search statement is narrowed: Cauchy–Binet prefix bounds appear in the repository's factoring notes for other objects, and what we did not find is the majorization over every integral linear mode scheme of D.1 | 19, 20 |
| A6 | §7, parity | sentences on [INT-E], [INT-U], [INT-V]; the parenthesis on Proposition 3.6 in "What we add" | 21, 22 |
| A7 | references | five new entries after [INT-P]: [INT-E] `research/exterior-majority-precision-witness.md` (`070fe00a…`), [INT-U] `research/canonical-packet-upper-frontier.md` (`b53aba63…`), [INT-V] `research/canonical-affine-code-visibility.md` (`be863ce9…`), [INT-CP] `research/arithmetic-cauchy-powers.md` (`d282ead5…`), [INT-CF] `research/arithmetic-cauchy-factorial-law.md` (`15bfd395…`); all read at `1b331929bb774ae8dcb8f50cdd10a3243b7c649f` | 30 |

The reviewed text of every other paragraph, table row and list item is unchanged.

## 7. After the committee round on the version 3.2 additions (27 November 2026)

The round (Astra, Carbon, Fable) ruled READY AFTER MINOR FIXES and asked for in-place edits of the passages that still described version 3.1 as current (`review/DEFENSE-ADD.md`). `python3 paper/fidelity_check.py` after the fixes and a rebuild: note 9,889 words, paper 12,167, 9,857 matching; **52 differing hunks**; 48 labels, 0 printed with a different number. PDF: 27 pages, no undefined references or citations, one underfull box as before. Figure 1 (`figures/barriers.d2`, re-rendered to `.svg` and `.pdf` with d2 v0.9.0) now says "computed at 16 (v3.2)" in the parity box and "Boolean lift" in its open-exits box; the word check does not see figure text.

| Hunks | Kind | Where |
|---|---|---|
| 1, 2, 3, 6, 7, 15, 32, 42, 43, 44, 46, 47, 48 | old (author line, date, path changes, as in version 3.1) | title block, §2.5, §4.3, §8, §9 |
| 4, 5, 8 | B1, version line | front |
| 9–14 | committee fix: abstract (one cited-prior sentence; "five" → "six" additions; Prop 3.6 restated as a pin realization with its credit; a new item for L = 16) | abstract |
| 16 | A2, prior-work box item on [INT-E] (now with its condition on u and "principal minor") | §3 box |
| 17–19 | committee fix: closing sentence of the §3 box (module-membership propagation; pin realization; the L = 16 computations) | §3 box |
| 20 | committee fix: Lemma 3.1 heading credits [INT-E] | §3.2 |
| 21 | A3, prior-work sentence after Lemma 3.1 | §3.2 |
| 22 | committee fix: remark after Prop 3.4 adds the L = 16 pair | §3.3 |
| 23–26 | committee fix: Cor 3.5's cases and schedules add L = 16; prior-work sentence after Cor 3.5 (module membership is what it adds) | §3.3 |
| 27 | A3, prior-work sentence after Prop 3.6 (now: "what Proposition 3.6 adds is the Boolean pin realization"; the exponent is [INT-E]'s) | §3.3 |
| 28 | A3 "Prior context" (now: [INT-E]'s condition and principal minor, settles only the precision part for the exterior lift and says nothing about membership; [INT-U] and [INT-V] qualifiers) and B2 "The next length, L = 16" (now: "at some node that it reads (with q_t ≥ 1)"; [INT-A] credit for 79; witnesses in Λ_net ⊗ Z_(2); node of level < u' on that schedule; [INT-8]'s method and our implementation; ceiling stated for L ∈ {4, 8, 16} with certificates 23, 63, 159; the L/log L loss limited to u' = 1 and complete local polynomials; dimension 2017 at L = 32) | §3.3 |
| 29, 30, 31 | scope table: Prop 3.6 row credit; the two L = 16 rows (with "that it reads", [INT-A], Λ_net ⊗ Z_(2), level < u'); growing-L row | §3.6 |
| 33 | committee fix: §5 parity row adds L = 16 and additive recovery at L ∈ {4, 8, 16} | §5 |
| 34–41 | A5, A6 and committee fixes in §7 (entrywise powers; [INT-MC] line 35; [INT-E], [INT-U], [INT-V] qualifiers; "What we add": module membership, the Boolean pin realization, the L = 16 results) | §7 |
| 43 (part), 45 | committee fix: §8 `\texttt{bash }\path{code/run_all.sh}` (the space no longer drops), and the L16 run command | §8 |
| 49 | B5, additions paragraph (now six cited notes, "screened", and the round's outcome with the list of in-place edits) | §9 |
| 50 | A7 references: six new entries ([INT-MC] added in the round) | references |
| 51 | committee fix: Appendix A "The results of version 3.1 come from three internal jobs" | Appendix A |
| 52 | B5, provenance row "internal job S3" | Appendix A |

No other hunk occurs.


## Correction round after an independent review (27 November 2026)

An independent reviewer audited version 3.2 and proposed corrections. The coordinating agent ruled them and the committee (Astra, Carbon, Fable) amended them; every hunk and committee item, with its ruling, is in `../review/DEFENSE-HANDOFF.md`. The reviewer's own FIDELITY text was not used; this section comes from our run.

Run of `python3 paper/fidelity_check.py` after `sh paper/build.sh` (27 pages; no overfull boxes; no undefined references or citations; one underfull box, as before): **66 differing hunks** (52 before this round), 48 labels checked against `paper.aux`, none printed with a different number. The new and changed hunks are exactly these:

| Place | Change |
|---|---|
| abstract, parity item | "The section presents six points" (two neighbouring version 3.2 hunks re-segmented, text unchanged) |
| abstract, L = 16 item | M = 16P, q_t ≥ 1; additive D.1-shaped recovery at level < u′ on the stated schedule |
| abstract, Barrier 3 item | seed-uniform, seed-local, support-exact networks under (H-loc); the bound (m/2) log₂(r−1) under common-index covering; the (a) estimate heuristic; the sentence "Outside these models, cut ranks cannot do better." removed (the expander sentence that follows states its content) |
| §1.2 key-size sentence | "The engine algorithms analyzed here have asymptotic running-time bounds and demonstrate no concrete speed-up at any specified key size."; "No deployed system is affected." removed |
| §3.6 scope table, L = 16 aggregate row | "(q_t ≥ 1)", "M = 16P" |
| after Theorem 4.2 | "Size under (b)" (new mathematics, committee-checked) and "Size under (a) (heuristic)" |
| §9 version additions | one paragraph for this correction round |

No other hunk occurs.


## Final release review (27 November 2026)

The release review of the whole repository (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) asked for wording fixes in this paper. Every item and its ruling is in `../review/DEFENSE-RELEASE.md`. This section comes from our own run.

Run of `python3 paper/fidelity_check.py` after `sh paper/build.sh` (27 pages; no overfull boxes; no undefined references or citations; one underfull box, as before): **76 differing hunks** (66 before this round), 48 labels checked against `paper.aux`, none printed with a different number. The new hunks are exactly these:

| Place | Change |
|---|---|
| §1.1, lever 2 | the companion-note link now resolves from `paper/` (`../../ecdlp-every-curve/`), with the text "in the sibling folder ecdlp-every-curve/ of this repository" |
| §2.5 | "All arithmetic is exact" → the counts and Smith exponents are exact (Python integers and `fractions`); the sampled means of `subset_bound_check.py` and the ratios of `tuple_counts.py` are floating-point summaries |
| §8 Reproducibility | the exact results (counts, ranks, lattices, witnesses) and the floating-point summaries (eigenvalue estimate, rounded parameters and log₂ sizes in `code/partial_sums/`, sampled means, ratios) named separately |
| §9 Machine checks | the same distinction, pointing to §8 |

No other hunk occurs. The abstract is unchanged in this round: the deletion of "Outside these models, cut ranks cannot do better." from the correction round stays.

## Confirming release round (host, 2026-11-27 18:55)

- The oracle item: the companion link now targets https://github.com/sulmone/ai-research/tree/main/ecdlp-every-curve (Astra r2, item 9).
- Reviewer credit made exact (Diana: 'both'; reviewer's report: 'This is an independent AI review'): unnamed independent AI reviewer, run under a person's direction; not a human referee report.
- Kimi outside check: the Review committee item now says reviewer-originated content had reduced independent review.

## Version 3.3, 28 November 2026

The v3.3 edit changes the date, the parity summary in the abstract, §3.3 and its scope summaries, the parity label in Figure 1, and the reproduction and provenance notes. Section 3.3 gives the two exact counterexamples, the finite endpoint maximum and the localized membership certificate. The earlier committee record in `review/note.md` remains the v3.1 baseline.

The review of the v3.3 additions clarified the diagonal pins in §3.3 and the zero-row localized span in the abstract. Section 3.3 now identifies both formulations of the conjecture, the row precision guard, the runner-up and the certificate's exact checks. Corollary 3.5 lists the four certified lengths. Section 9 and Appendix A identify the pilot, the successor review, the independent computations and the separate v3.3 review round.

After rebuilding the PDF, `python3 paper/fidelity_check.py` compared 9,889 baseline words with 13,303 revised words. It found 9,753 matching words, 88 differing hunks, and 48 labels with the expected numbers. The PDF has 29 pages. The figure uses D2 v0.9.0 and a PDF 1.5 rendering of its SVG through librsvg and Cairo.
