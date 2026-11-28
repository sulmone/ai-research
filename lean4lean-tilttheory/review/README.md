# Review

The project README and its evidence were reviewed by an AI committee (GPT-6.2 Astra, Gemini 4
Carbon, Claude Fable 5.2) in three rounds. Each `DEFENSE-R*.md` answers every item of one round,
one row per item.

| Round | Verdicts | Answers |
|---|---|---|
| 1 | all three: ready after revisions | [DEFENSE-R1.md](DEFENSE-R1.md) |
| 2 | Astra: not ready (three major items); Fable, Carbon: ready after minor fixes | [DEFENSE-R2.md](DEFENSE-R2.md) |
| 3 | all three: ready after minor fixes; no continuing dissent | [DEFENSE-R3.md](DEFENSE-R3.md) |

The final release review of the whole repository changed a few words in this project; see
[DEFENSE-RELEASE.md](DEFENSE-RELEASE.md).

The addendum of 28 November 2026 (minimal reproducers, credit to earlier upstream work, a
correction about `quotientPair._proof_8`) had its own committee round and an outside check; see
[ADDENDUM-2026-11-28.md](ADDENDUM-2026-11-28.md).

All fixes of round 3 are applied. The short report in `../paper/` has not been reviewed as a whole (its addendum section was). No human
has refereed the work. After round 3, the planned manual check of the numbers against the logs was
replaced by a mechanical one, `../code/scripts/verify-numbers.py` (see the README); the defense
files say so where they mention that check.

The defense files refer to the release package's layout, in which `patches/`, `scripts/`,
`wrapper/`, `wrapper-4.35/`, `bisection/` and `checks/` sat at the top level; in this folder they
are under `../code/`. The bisection files and their declarations were renamed for publication
(prefix `Tlt`/`tlt_`, from an internal label); the defense files use the new names.
