# Fidelity of `paper.tex` to the reviewed text

The review committee reviewed this project's README (in the release package; here `../README.md`
with paths adapted to this folder) in three rounds; the answers are in `../review/`. `paper.tex`
is a short technical report condensed from that README. It adds no claim that is not in it; it
condenses and reorders, and it does not strengthen any statement. **The report itself has not been
reviewed.** No human has refereed the work. Every number in the report is checked mechanically
against the run records by `../code/scripts/verify-numbers.py`, like the README's.

## Section-by-section sources

| Report section | Source (README section) | Notes |
|---|---|---|
| Title, author footnote | README title; header block; "How this was made" | review status as stated in the header block |
| Abstract | "Summary" (main result, bisection, what remains open); "The change" (fidelity bullets) | |
| 1. Summary | "Summary" (all bullets); "Units and how peaks were measured" | units paragraph condensed |
| 2. The change | "The change" (diff, fidelity bullets, docstring bullet); "Whole tree" (axioms) | diff excerpt is the hunk shown in the PR draft; the full diff is `code/patches/main-8c828eda.patch` |
| 3. Results on `main` | "Results on `main`" (pins, checker and exporter, targeted exports table and bullets) | table keeps three of the five rows (`m-before`, `m-after`, `m-before-aux2`) |
| 4. Bisection and controls | "Results on grh-lean 72fead10" (targeted table, whole-export table); "Bisection (Lean v4.35.0)" | table merges the two README tables; ranges 0.37–0.87 and 0.37–0.84 GB from the bisection bullets |
| 5. The `quotientPair` stop | "Whole tree" (whole-export table); "The `quotientPair` stop" | settings table condensed to one sentence per setting |
| 6. Prior work | "Prior work, and what this package adds" | quotation copied from the README, which quotes Sutherland's page |
| 7. Limitations | "Summary" ("What remains open"); "Bisection" (hypothesis); "Host and reliability"; recipe note on v4.35.0 digests | collected, not new |
| 8. AI disclosure and review status | "How this was made"; header block | adds that the report itself is not reviewed |
| References | README links and pins | lean4lean author: the repository's owner (digama0, Mario Carneiro) |

## Final release review (27 November 2026)

The release review of the whole repository (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) asked for two changes to this report; every item and its ruling is in `../review/DEFENSE-RELEASE.md`.

| Report passage | Change | Source (README) |
|---|---|---|
| Abstract | "accept the same export" → "accept the patched export of the same declaration with its dependencies" (the two targeted exports differ in size: README, targeted exports table) | "Results on `main`", targeted exports table |
| 8. AI disclosure | the authoring model never reviewed the work; one reviewer seat (Claude Fable 5.2) is an Anthropic model, as is the authoring agent | "How this was made" (same sentences, added in this round) |

Rebuilt with `sh paper/build.sh`: 4 pages, no overfull boxes, no undefined references or citations. `code/scripts/verify-numbers.py` after the change: 365 numbers OK, 7 exempt, 0 mismatches, 0 without a source; the self-test passes.

## Addendum (28 November 2026)

Two minimal reproducers and corrected credit to earlier upstream work. The report grows from 4 to 5
pages. Each changed passage and its source in the README:

| Report passage | Change | Source (README) |
|---|---|---|
| Author footnote, date | addendum noted | header block |
| Abstract | #5996 proposed the change earlier; `ReproA`; `leanchecker` also stops at `quotientPair._proof_8`; known upstream as #7560 | "Summary" ("Prior work", "What remains open") |
| 1. Summary | "Prior work" bullet credits #5996; new "Reproducers" bullet | "Summary"; "Prior work, and what this package adds" |
| 5. The `quotientPair` stop | "Lean's own kernel accepts the proof" corrected: the build accepts it, `leanchecker` rejects it; #7560 and #8358 cited | "The `quotientPair` stop" (last paragraph) |
| 6. Minimal reproducers (new) | `ReproA` and `ReproB`, condensed from the README tables; not-unsoundness and re-checking paragraphs | "Minimal reproducers" |
| 7. Prior work | #5996 (idea not ours), #5666's Zulip report, the contribution restated, #7560/#8358 | "Prior work, and what this package adds" |
| 8. Limitations | the `ReproA`–`tiltTheory` link is an inference; the standalone recipe was not run end to end | "Minimal reproducers"; `code/repro/README.md` |
| 9. AI disclosure | addendum review noted; counts of the number check updated | "How this was made"; "Mechanical check of the numbers" |

`code/scripts/verify-numbers.py` now also reads LaTeX ties (`3~min~39~s`) as spaces, so the
report's numbers written with ties are checked too; before the addendum they were skipped.

To keep five pages, the margins went from 0.95 in to 0.9 in and the references are set in a
smaller font. After the addendum's committee round (`../review/ADDENDUM-2026-11-28.md`), Section 6,
the abstract and the limitations were revised with the README: the OOM kills are memory-cgroup
kills in the kernel log, the `ReproA`–`tiltTheory` link is hedged in the abstract and its gap is a
limitation, the search scope is stated literally, the re-run after packaging is reported, and the
not-unsoundness paragraph separates well-typedness from checkability.
