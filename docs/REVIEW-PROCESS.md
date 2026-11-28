# Review process

This is the common release process. Most projects in this repository went through all of its steps. Some did not: `rigorous-factoring` had a separate agent-system audit instead of committee review for its main paper, and `independent-replays` has no separate committee verdict. The review matrix in the [root README](../README.md#author-and-ai-disclosure) and each project's own records give the details.

## 1. Research

The work starts as a research run: readers on the sources, a related-work search, and the mathematical or formal work itself. Each claim is labelled as one of:

- **proved** (a proof is written out, on paper or in Lean);
- **computed** (an exact computation, with its script);
- **cited** (taken from a source, with an identifier);
- **assumed** (a hypothesis, stated explicitly);
- **conjectured**.

## 2. Double check

- Scripts are re-run from inside the project folder, from a clean state, and their output is compared with the recorded output.
- Lean libraries are rebuilt from a clean `.lake` against pinned toolchain and Mathlib revisions. `#print axioms` is run on every main theorem.
- Third-party Lean code is built only inside a sandbox with no network and read-only sources.
- The commands and results are recorded in the project's `CHECKS.md`.

Not everything is re-run in every project. Each `CHECKS.md` says what was re-run and what was not:

- [`grh-lean-consequences/CHECKS.md`](../grh-lean-consequences/CHECKS.md): `scripts/check-all.sh` rebuilds the core library and the bridge and replays the axiom and `leanchecker` checks. The external-kernel records of third-party proofs (its §3) are not re-run here, and the prior-work repositories are not built by it (its §5).
- [`ecdlp-every-curve/CHECKS.md`](../ecdlp-every-curve/CHECKS.md): `code/run_all.sh` (nine finite checks and the wire-level test) and `code/lean/build.sh` (Section 7 in Lean). The extended wire-level checks of `run.sh --extended` were not re-run for this release; their recorded outputs are from the original job.
- [`ecdlp-barriers/CHECKS.md`](../ecdlp-barriers/CHECKS.md): `code/run_all.sh`, and the L = 16 computations through `code/L16/run.sh`. One small example (§4.3) was checked outside the package scripts. There is no proof assistant in this project.
- [`lean4lean-tilttheory/CHECKS.md`](../lean4lean-tilttheory/CHECKS.md): this project reports measurements. Its checks are listed there with their records; the timed checker runs are recorded runs (`results/logs/`), and `code/scripts/verify-numbers.py` checks every reported number against those records.

## 3. Prior art

A literature search for each main result records the closest prior work, what is new, and what is not. It is in `NOVELTY.md` for [`grh-lean-consequences`](../grh-lean-consequences/NOVELTY.md), [`ecdlp-every-curve`](../ecdlp-every-curve/NOVELTY.md) and [`ecdlp-barriers`](../ecdlp-barriers/NOVELTY.md). For `lean4lean-tilttheory` it is in its README, section ["Prior work, and what this package adds"](../lean4lean-tilttheory/README.md#prior-work-and-what-this-package-adds).

## 4. Committee

AI reviewers examine the work like a thesis defense:

- reviewers raise objections (blocking, major, minor) and additions;
- the author answers each in a defense table (accepted, accepted in part, or refuted with evidence) and revises;
- at most four rounds; any disagreement left at the end is published as a named dissent.

Reviewers used: GPT-6.2 Astra (OpenAI, through Codex), Gemini 4 Carbon (Google), and Claude Fable (Anthropic) when it accepts the subject. The reviewers are AI models, not human referees; no human has refereed any project here. The model that wrote the work is never used as a reviewer of it. Reviewers did originate some arguments (for example a counterexample or a proof step); those had reduced independent review, and each project lists them and who else checked them. Claude Fable comes from the same vendor as the authoring models (Claude, by Anthropic), so that seat is not independent of the authors' model family.

Reviewers sometimes originate arguments. Such an argument has less independent review, and the project says so. For example, `ecdlp-every-curve` lists the reviewer-originated arguments and who else checked each (its README, "Provenance and AI disclosure", and Section 13 of its paper).

After convergence, projects `grh-lean-consequences`, `ecdlp-every-curve` and `ecdlp-barriers` had one more correction round from an independent AI reviewer (an AI technical audit run under a person's direction; not a human referee report), checked by the same committee (`review/DEFENSE-HANDOFF.md` in each). A final release review of the whole repository followed (`review/DEFENSE-RELEASE.md` in each affected project).

## 5. Release

A project is released only after the committee converges. Its README states the remaining gaps.
