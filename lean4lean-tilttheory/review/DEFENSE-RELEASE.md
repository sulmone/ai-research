# Final release review of the repository (27 November 2026)

**Reviewers.** GPT-6.2 Astra (OpenAI, through Codex), Gemini 4 Carbon (Google) and Claude Fable 5.2 (Anthropic) reviewed the assembled four-project release. Fable is an Anthropic model, as are the authoring models. Verdicts: Astra "do not release" (two blocking items, both artifacts of the review copy); Carbon and Fable "release after minor fixes". Every item that concerns this project is below. The short report in `../paper/` has still not had its own committee round; this release review read it as part of the repository.

| Seat and item | Objection | Ruling | Change made |
|---|---|---|---|
| Astra 1 (blocking) | The repository landing page is this project's README | refuted (review-copy artifact) | The review copy overwrote the root README with this one by file name. The released root README is the four-project page; its links were checked. No change here. |
| Astra 2 (blocking) | The PDFs print the author's name but `paper.tex` says "the author" | refuted (review-copy artifact) | The review copy of `paper.tex` was anonymized on purpose. The released `paper.tex`, `paper.pdf`, `AUTHORS.md` and `NOTICE` all name Diana Sulmone. No change. |
| Astra 8 (minor) | The report's abstract says the checker accepts "the same export", but the two targeted exports differ in size | accepted | Abstract: "lets lean4lean accept the patched export of the same declaration with its dependencies". |
| Carbon 5 (minor) | "How this was made" does not name the reviewers or disclose that one seat is an Anthropic model | accepted | README "How this was made" and report §8: the three reviewers named; "The authoring model never reviewed the work. One reviewer seat (Claude Fable 5.2) is an Anthropic model, as is the authoring agent." |
| Carbon 2 (minor, root) | The root layout says every project has `NOVELTY.md` | accepted | Root README layout and `docs/REVIEW-PROCESS.md`: this project's prior-art search is in its README, "Prior work, and what this package adds". |
| Fable 6 (minor, optional) | "13:45 to 14:30 CST" is a faint location signal; optionally normalize to UTC | declined | The run records in `results/logs/` (`.meta` start and end lines) use the host's local clock without a zone. The README times must match them so that a reader can find the runs; "CST" is the only statement of that zone. Fable rated this "not a privacy blocker". No change. |

## Checks for this round

- `paper/paper.pdf` rebuilt with `sh paper/build.sh`: 4 pages, no overfull boxes, no undefined references or citations. `paper/FIDELITY.md` has a new section for this round.
- `python3 -I code/scripts/verify-numbers.py`: SUMMARY: 365 OK, 7 EXEMPT, 0 MISMATCH, 0 NO-SOURCE (exit 0); `results/verify-numbers.out` refreshed (only README line numbers moved). `--self-test`: SELF-TEST PASSED (both changes detected); output identical to `results/verify-selftest.out`.
