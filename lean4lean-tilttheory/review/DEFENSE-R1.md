# Round 1: answers to the reviewers

Three reviewers (Astra, Fable, Carbon); all three: READY AFTER REVISIONS. One row per item.
"Accepted" means the README or files were changed as described. "New run" means we measured
something new in round 1 (2026-11-27, 17:02 to 17:26 CST).

## Astra

| # | Item | Answer |
|---|---|---|
| A1 | BLOCKING: literal `<path>` in `scripts/sandbox.sh` lines 38 and 40 | Refuted for the package itself: the review copy was scrubbed, and the scrubber replaced the in-sandbox path. The real lines were `--bind "$SBX_HOME" /home/sbx \` and `--clearenv --setenv HOME /home/sbx …`. So that review copies stay runnable, the path is now `/sbx-home`, outside `/home`. Retested: the packaged `sandbox.sh` runs `PrintAxioms.lean` and the definitional-equality check (`HOME=/sbx-home`; both ran on the patched build). |
| A2 | Lead with the strongest result; observed caps, not "without bound"; lost sharing as a hypothesis; label `vU`; narrow "each auxiliary theorem passes"; note `tiltTheoryC._proof_2` | Accepted. The Summary now opens with the targeted `main` pair and the controlled bisection. "Grows in memory without bound" is gone; each row gives its cap and outcome. "Stops sharing work" is labelled a hypothesis. `vU` is "the #5666 form, measured as the renamed copy `tiltTheoryU`". "Each auxiliary theorem" now names the tested ones. `tiltTheoryC._proof_2` (killed at 10 GiB on its own) is reported as a second, separate slow part of the compact port. |
| A3 | Max RSS is in KiB | Accepted. Every peak from GNU `time` is now KiB × 1,024: for example 1,811,272 KiB = 1.85 GB, 6,448,656 KiB = 6.60 GB. Caps are in GiB. For killed or stopped runs we give the cap or the last cgroup sample and say which. Sutherland's figures are left as reported. A "Units" section says this. TSVs recomputed. |
| A4 | `quotientPair` conclusion exceeds the runs | Accepted, and a new run. We ran the **unchanged** whole solution export on `main` (stops at the same declaration, `quotientPair._proof_8`, after 137,296 declarations, 9 min 5 s, 6.46 GB; `tiltTheory` not reached). The README now says "None of the tested settings completed"; that the runs show neither non-termination nor how much fuel would suffice; and it gives the checker's last line for every setting. The `.meta` files now keep that line. |
| A5 | Complete v4.35.0 recipe; row-to-command map; patch roots; THP and flags per row; lean4lean source revision; full digests; patched `main` targeted export | Accepted. New section "grh-lean 72fead10 (Lean v4.35.0)" with the clone, checkout, `wrapper-4.35/` (Mathlib 56a00585 with manifest), and a table: row, module, declaration, cap, timeout, stopped by us. All v4.35.0 patches now use the root `src/…` (apply with `git -C <grh-lean>/grh apply`); tested that each applies, and that `pr5666-only` + `plus-pr5666-followup` = `full` = the measured file. THP and flags are stated per table and in each `.meta`. The lean4lean source we read is pinned (23fd0341e823a332ce5df21a1897c8afcbf34471) and qualified: it need not be the source of the bundled binary. `results/export-hashes.sha256` has full sha256 values (the review copy truncated them) and now includes the unpatched and patched targeted `main` exports, the `m-before-aux` export and the unpatched whole export. |
| A6 | Sutherland attribution in the Summary; separate the two whole-export measurements | Accepted. The Summary credits his page, says it is another machine and pre-#5666. The whole-export table has "source" and "machine" columns; the 6.60 GB row is "#5666 + this change". The causal claim rests on the targeted pair and the bisection. |
| A7 | What establishes statement fidelity | Accepted. Statement preservation: the diff (signature lines unchanged, no theorem statement touched) plus a new definitional-equality check, `checks/Fidelity.lean` (accepted; `#check` shows the same type for both; and the patched build's `tiltTheory` has no `h_supp`). Axioms: `#print axioms`, now with an unpatched baseline. The README says no independent checker has accepted the whole of `main`. |
| A8 | Clean the bundle | Accepted. `BRIEF.md` was in the review copy only, not in the package. Host notes in the `.meta` files were trimmed to the facts needed to read each run. Scrubbed for paths, host names and user names (`grep`, no hits). |

## Fable

| # | Item | Answer |
|---|---|---|
| F-B1 | "With or without the change" not measured | New run: the unchanged whole solution export of `main`, cap 32 GiB, THP off: stops at the same declaration, `quotientPair._proof_8`, after 137,296 declarations, 9 min 5 s, 6.46 GB; `tiltTheory` not reached. The Summary and the whole-export table now say exactly what was measured. |
| F-B2 | Headline mixes scopes and hosts | Accepted. "332 GB" is never paired with "under 2 GB". Cross-machine figures are labelled. The v4.35.0 whole-export row is "#5666 + this change". The Summary says end-to-end lean4lean verification of `main` remains open. |
| F-M1 | Causal wording; `tlt_th3` keeps the `have` and passes; "without bound"; v4.37 by analogy; controls (`let`, β-redex) | Accepted, except the controls. The README now says the cost comes from the `have` together with the flat structure instance; removing the `have` is a sufficient fix, naming the `TorsionCoeff` part another. "Without bound" replaced by caps and outcomes. The mechanism on v4.37 is stated as by analogy, with one new direct check on `main` (`m-before-aux`: everything but the definition passes, 1.85 GB). The `let` and β-redex controls are not run here: a separate job is building minimal lean4lean reproducers for exactly this mechanism; the README points to it. |
| F-M2 | Which declaration the `main` "before" run was on; its own declaration count | `--verbose` output is buffered, so the log cannot say. New run `m-before-aux` instead: unchanged `main`, `tiltTheory_supp` and all 15 `tiltTheory._proof_N` without the definition: accepted, "checked 77923 declarations", 2 min 46 s, 1.85 GB. The unpatched export's own record counts are now given (`scripts/count-decls.py`). |
| F-M3 | Pins | Accepted. 40-character commits for the repository, Lean (both), Mathlib (both), TauCeti and grh-lean. Full sha256 for lean4lean and both leanexports, lean4export 3.1.0 (from the export header). `lean4lean --version` prints no version; the binary contains "4.35.0-nightly-2026-09-06". Source read: 23fd0341…, qualified. `wrapper/lake-manifest.json` shipped; step 2 no longer runs `lake update`. PR #5666 is linked with its repository and author. 8c828eda contains #5666 (GitHub compare: 4,885 ahead, 0 behind). |
| F-M4 | Statement fidelity beyond `#print axioms` | Accepted. `checks/Fidelity.lean` proves `tiltTheory Ω M ac = tiltTheoryOrig Ω M ac := rfl` on the patched build, with `tiltTheoryOrig` the verbatim original (accepted; `#check` shows the same type for both; and the patched build's `tiltTheory` has no `h_supp`). The five theorems' statements are in `Challenge.lean`/`Statements.lean`/`Main.lean`, which the change does not touch. Unpatched axiom output added as a baseline. Step 6 now writes the axiom output to a file. No independent checker has accepted patched `main`: said next to the axiom line. |
| F-M5 | `ulimit -s` inference invalid; scope; "does not terminate" | Accepted. The `ulimit -s unlimited` row is kept as a record but labelled "has no effect on the worker thread"; only the `LEAN_STACK_SIZE_KB` rows bear on the stack. The text says "none of the tested settings completed", with the caps, and makes no termination claim. A lean4lean issue draft with the targeted export is being prepared by the separate reproducer job (not sent). |
| F-M6 | Host reliability | Accepted. New section "Host and reliability": hardware described generically, times indicative, which runs used `nothp.py`. The retry build "Built" the three crashed modules from source (log lines), not "Replayed". |
| F-m1 | v4.35.0 commands; patch roots | Accepted (see A5). |
| F-m2 | `private lemma` vs `lemma` | Accepted: stated under "The change". |
| F-m3 | `tiltTheoryC._proof_2`; why the compact form passes | Accepted for the first (see A2). For the second we say we did not establish why. |
| F-m4 | Units | Accepted (see A3). |
| F-m5 | 216,561 vs 216,568 | One line added; labelled an inference (auxiliary declarations of the old body replaced). |
| F-m6 | Prior work: timestamp, one name, #5666 author, compact row label | Accepted: fetch time and page-text sha256; "page" throughout; "by dga471"; the compact row says "Sutherland's page, his machine". |
| F-m7 | `-0600` timestamps in `compact-port.patch` | Accepted: stripped. |
| F-m8 | AI disclosure too vague | Accepted: "How this was made" says what the LLM agent did, that the numbers were checked against the logs. (A manual check of the numbers was planned at this round and later replaced by a mechanical one; see DEFENSE-R3 A-R3-5.) |
| F-m9 | Measurement in the docstring | Accepted: the docstring now says "with the `have`, lean4lean's check of `tiltTheory` is very expensive", no numbers. Rebuilt and re-checked (whole solution export byte-identical to the measured one, sha256 `b21727b0…`; targeted export same size, passes again in 2 min 50 s at 1.84 GB). |
| F-m10 | `CPUS` | Accepted: the README says it sets the `taskset` core list for the checker runs. |

## Carbon

| # | Item | Answer |
|---|---|---|
| C1 | Definitional equality of `def tiltTheory` | Accepted: `checks/Fidelity.lean`, see F-M4. |
| C2 | Missing files; patch prefixes | The files exist in the package (the review copy carried only part of it): `patches/`, `scripts/`, `wrapper/`, `wrapper-4.35/`, `bisection/`, `checks/`, `results/`. Patch roots normalised to `src/…` and tested (see A5). |
| C3 | GB vs GiB | Accepted (see A3). |
| C4 | "Grows without bound" | Accepted (see A2). |
| C5 | Internal phrasing in TSVs | Accepted: "this job", "we computed" and "source says" replaced by "measured here" and "Sutherland's page (URL)". |
| C6 | Bisection reproduction: URL, commit, files | Accepted: full URL and commit; `cp bisection/*.lean …/grh/src/Lib/` and the build line are given. |
| C7 | Patch timestamps | Accepted (see F-m7). |
