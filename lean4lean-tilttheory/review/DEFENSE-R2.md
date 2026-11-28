# Round 2: answers to the reviewers

Astra: NOT READY (three MAJOR items). Fable: READY AFTER MINOR FIXES (1, 2 and 11 must-fix).
Carbon: READY AFTER MINOR FIXES. One row per item. New runs in round 2 (2026-11-27, 17:30 to
18:02 CST) are marked "new run".

## Astra

| # | Item | Answer |
|---|---|---|
| A-R2-1 | MAJOR: the v4.35 recipe can export stale compiled code (no rebuild before `export.sh`; `Main` not built; compact edition shares the readable build directory) | Accepted, and new runs. The recipe now has one checkout and one `LAKE_DIR` per source state (v4.35.0: a = unpatched + bisection files, b = `full.patch`, c = compact; `main`: unpatched, patched), each with an explicit `build.sh` before its exports. The README says that `export.sh` does not rebuild. We followed the new v4.35.0 recipe with the packaged scripts in fresh directories: state a built (9,122 jobs) and all 21 row exports have exactly the sizes recorded at measurement time; state b built (9,852 jobs), the axiom output is identical, `patched-full` has exactly the recorded sha256 `ba525bc1…` and `patched-tilt` the recorded size; state c built (9,105 jobs) and `compact-tilt` has the recorded size. Digests of all 24 re-exports: `results/exports-4.35.sha256`. For `main`, step 3 now runs `m-before-aux` with `nothp.py`, as recorded, and adds `m-before-aux2` with THP on. |
| A-R2-2 | MAJOR: 15 of 23 targeted v4.35 rows lack `.meta`/`.mem` | Accepted. All 23 rows, plus `patched-full`, now have both files in `results/logs/` (24 pairs). The README says where each row's record is and what it holds. |
| A-R2-3 | MAJOR: the `main` aux check supports only "these pass together"; THP differs; no declaration-set comparison | Accepted, and new runs. `scripts/decl-set-diff.py` shows that `m-before` minus `m-before-aux` was four items: `tiltTheory`, `TorsionCoeff.functor`, and the structures `Theory` and `TorsionCoeff`. New export `m-before-aux2` adds back the three non-`tiltTheory` items; the diff to `m-before` is then exactly `def New.Variety.tiltTheory`. lean4lean on it, THP on like `m-before`: accepted, "checked 77926 declarations", 2 min 35 s, 1.85 GB. The README now says what passed, and calls localization to the definition an inference. |
| A-R2-4 | "reached 8.7 GB", not "grew past" | Accepted, in README and TSV; the same for `vC` (23.7 GB). |
| A-R2-5 | 137,296 count absent from shipped metadata | Accepted: the three whole-export `.meta` files now carry "declaration lines in the log: 137296", counted from the logs. |
| A-R2-6 | 12-hex digests in `export-hashes.sha256`; `sha256sum --check` | The review copy truncated them (the host's scrubber; fixed for later copies). The real file has 64-hex lines in standard `sha256sum` format. The recipe writes exports under those names and checks them with `sha256sum --check --ignore-missing`; we ran that check on the v4.35.0 re-exports (`sha256sum --check --ignore-missing --warn` printed "OK" for the re-exports present). Full 40-character commit pins are in the README. |

## Fable

| # | Item | Answer |
|---|---|---|
| F-R2-1 | Declaration counts unreconciled; three declarations not covered by `m-before-aux` | Accepted, and new runs. Counts: lean4lean counts the four `quot` records as one. Unchanged export: 77,930 records = 77,927 lean4lean declarations; patched: 77,927 records = 77,924 checked. The aux run missed four declarations, not three: `tiltTheory`, `TorsionCoeff.functor`, `Theory`, `TorsionCoeff` (77,927 − 4 = 77,923). `m-before-aux2` covers all but `tiltTheory` (77,926) and passes; see A-R2-3. The unpatched-minus-patched diff is `tiltTheory._proof_13`, `_14`, `_15` (corrected in round 3). |
| F-R2-2 | "4,885 commits ahead" implausible; use merge-base; cite the patch context | Accepted. The GitHub compare API gives merge base = a02c9cde6a9b847eccd879a60905ba167786da24, the #5666 merge commit itself, so it is an ancestor of 8c828eda (the API's own count, 4,885, is no longer quoted). The README also cites the patch context: `main`'s file has #5666's lemma, its docstring sentence "It is a separate lemma so that `tiltTheory` stays small for the kernel" and `have h_supp := tiltTheory_supp Ω M ac`. |
| F-R2-3 | Ship the `Fidelity.lean` output; re-elaboration | Accepted: `results/fidelity-main-8c828eda-patched.txt` (both `#check` lines and `#print axioms`), and a sentence that `tiltTheoryOrig` is the original source re-elaborated in the patched environment. |
| F-R2-4 | v4.35 patches still carry a measurement | Scoped: the README now says only the `main` patch's docstring was reworded; the v4.35.0 patches keep the docstring they were measured with ("more than 32 GB" for the 32 GiB cap); they are historical and not proposed upstream. |
| F-R2-5 | `private lemma` vs `lemma` | Answered: #5666 itself added `private lemma` (the PR diff), the v4.35.0 patches follow #5666, and `main` changed it to `lemma` later. |
| F-R2-6 | Recipe gaps: unpatched whole export; v4.35 theorem names; 64 GiB | Accepted: step 3 of the `main` recipe builds the unpatched tree and gives the axiom, export and lean4lean commands for the unpatched whole export; state b of the v4.35.0 recipe spells out the same five theorem names; the cap note mentions 64 GiB for `orig`. |
| F-R2-7 | Targeted-export hash, round 0 | Stated: the round-0 targeted hash was never recorded; the round-1 one is `8c7f0662…3d5558` (same size). |
| F-R2-8 | `thm-to-axiom.py` shipped but unused | Dropped from the package. The experiment (turn `quotientPair._proof_8` into an axiom and check the rest) was attempted once and stopped during parsing because of host load (`results/logs/main-l4l-m-full-ax.log.meta`); it is listed as not done (wording corrected in round 3). |
| F-R2-9 | Wording: 8.7 GB; why `dTH4` was stopped; generic deep-recursion message; "trigger" | Accepted: "reached 8.7 GB (last sample)"; `dTH4` was stopped because its peers had passed and it followed `vU`'s curve; the `quotientPair` section says the message can also come from a stack guard and that at 5,000,000 fuel and 4 GiB we cannot tell which limit was hit; "adds the trigger", with the mechanism a hypothesis. |
| F-R2-10 | TSV tidying | Accepted: one "his machine" label (the header says his readable figures are from his "machine B"); `m-before-aux` row says "THP off"; the targeted v4.35 TSV gives raw KiB. |
| F-R2-11 | Number check before publication | Superseded after round 3: every reported number is checked mechanically against the run records by `code/scripts/verify-numbers.py` (README, "Mechanical check of the numbers"); no manual check is planned. |

## Carbon

| # | Item | Answer |
|---|---|---|
| C-R2-1 | v4.35 patch docstrings | As F-R2-4. |
| C-R2-2 | "his machine B" | As F-R2-10. |
| C-R2-3 | Pre-flight: files present, full hashes, number check | Files: all paths in "Files" exist in the package (the review copy carries part of it). Full hashes: see A-R2-6. Number check: see F-R2-11. |
