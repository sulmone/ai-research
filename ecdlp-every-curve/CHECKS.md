# CHECKS: fresh re-run of every script (27 November 2026, version 1.2; extended for version 1.3, see the last two sections)

All commands were run from inside this package folder, in a fresh state: `code/run_all.sh` deletes `code/out/` and `__pycache__/` first. Every Python script runs with `-I` (isolated mode) in a throwaway `uv` environment, so no site packages or project files are used.

## Environment (pinned)

- `uv` 0.9.5.
- `uv run --no-project --python 3.14.0 --with numpy==2.5.5 --with cypari2==2.2.9 python3 -I <script>`. The versions were read from the environment itself (`sys.version`, `importlib.metadata.version`): Python 3.14.0, numpy 2.5.5, cypari2 2.2.9.
- Worker processes: `NPROC` (environment variable), default min(14, CPU count), in `d_parity.py` and `e_cofactor_bezout.py`. Each task has its own fixed seed (`numpy.random.default_rng(1000·task + m)` and `default_rng(777 + task)`), so results do not depend on `NPROC`. The other scripts use `random.Random(1)` or no randomness.

## Command

```sh
bash code/run_all.sh; echo "exit status $?"
```

`run_all.sh` exits with status 0 only if (1) every script exits 0 and (2) every comparison below matches. A failing check makes its script exit 1 (each script now ends with `sys.exit(0 if ok else 1)`). The wrapper records the failure and goes on with the remaining checks, then exits 1 and names the failures. We tested the failure path in a scratch copy of the package. We corrupted one archived table and forced one check to fail. The wrapper printed `FAILED` for `constants_check` and `MISMATCH d_parity_table.tsv`, ran every other check, and exited 1 with `FAILURES: constants_check cmp:d_parity_table.tsv`.

Final run: all nine checks exit 0, and the wrapper ends with `ALL CHECKS PASS; ALL COMPARISONS MATCH` and exit status 0. Wall times: d 11 s, e 25 s, f 19 s, g < 1 s, toy 34 s, filter, Ed25519, k and l under 2 s each.

| Check | Script | Verdict line (final run) |
|---|---|---|
| d (Lemma 4.2, Lemma 4.4) | `d_parity.py` | `CHECK d: PASS` (50 of 50 rows; descent PASS on 9,546,000 targets; the exit condition also requires PARI's `ellcard` to agree with the enumerated order on all 15 selected curves) |
| e (Lemmas 4.5–4.7) | `e_cofactor_bezout.py` | `CHECK e: PASS` (23 rows; 0 bad relations; 0 wrong d) |
| f (Section 6) | `f_free_word.py` | `CHECK f: PASS`; asserts the counts 313,896 and 331,576; for the **specified decoder**: all 5,988,904 unique cases decoded, 45,448 of 361,552 multi-witness cases accepted (all valid), 0 accepted with X = 0; and the reviewer's worked example (seeds (1,2), (1,22), target (6,14): X = 2, C = 25, accepted (0,6) + (7,11)) |
| g (§4.1, Remark 8.1) | `g_point_recovery.py` | `CHECK g: PASS (curves=3190, x-tests=78770, …, mismatches=0)` |
| Stage II toy (Prop. 7.2–7.3, Thm 7.5) | `toy_stage2.py 0` | `CHECK toy_stage2: PASS` (asserts: the unmodified congruences are feasible exactly in the summand cases, the anchored system is feasible and correct in all 8 cases, and no false verification occurs) |
| filter (Lemma 7.4(a)) | `filter_check.py` | `CHECK filter: PASS` (780 cases, 0 failures) |
| Ed25519 (§7.2) | `ed25519_check.py` | `CHECK ed25519: PASS` (Legendre(A²−4) = −1, \[ℓ\](u=9) = O, gcd(8,ℓ) = 1, Legendre(d) = −1, Legendre(−1) = 1) |
| k (Corollary 7.6) | `summand_criterion.py` | `CHECK k: PASS abstract shared-prime summands = 1100 ; curve shared-prime summands = 9805` (fails unless exactly these totals, 3,984 abstract cases, 3,190 curves and 78,770 points are reproduced) |
| l (Lemma 4.2, step 5) | `constants_check.py` | `CHECK l: PASS` (paper form 0.2239 / 0.2214, Lean form 0.2217 / 0.2187 at θ = 0.45 / 0.5, n = 99) |

Logs are in `code/out/*.log`, tables in `code/out/*.tsv`, `*.csv`, `*.txt`.

## Comparison with the recorded outputs

`code/recorded/` holds the outputs of earlier, independent runs, made before this package existed. The comparison falls into three kinds.

1. **Byte-identical tables** (`cmp`). These scripts' computations are unchanged; only comments, the output folder, the exit codes, the `NPROC` default and (for `f`) an added second decoder changed.

   | File | Result |
   |---|---|
   | `d_curves_all.tsv`, `d_descent_table.tsv`, `d_parity_table.tsv` | identical |
   | `e_bezout_table.tsv` | identical |
   | `f_free_word_table.tsv` (range-restricted decoder variant, old format) | identical |
   | `g_least_nonresidue.csv`, `g_summary.txt` | identical |

2. **Logs that differ only by added lines.** `toy_stage2.log` equals `recorded/toy_out_rev.txt` after its new final `CHECK toy_stage2` line is removed. The `d` and `e` logs differ from `recorded/d_parity_run.log` and `recorded/e_bezout_run.log` only in timing suffixes; the wrapper does not compare them.
3. **No archive.** `f_free_word_modular_table.tsv` (the specified decoder), `summand_criterion.log` and `constants_check.log` are new in this release. Their key numbers are asserted inside the scripts: `summand_criterion.py` fails unless it reproduces exactly 1,100 and 9,805, and `f_free_word.py` fails unless it reproduces 45,448 of 361,552 and the worked example. The decoder figures do not rest on one codebase: a reviewer (GPT-6.2 Astra) re-enumerated all 1,774,224 seed pairs over all 19 targets with separate code, twice (rounds 1 and 2), and obtained the same 5,988,904 unique cases, 45,448 of 361,552 multi-witness acceptances and 0 empty-case acceptances. That re-enumeration is a second implementation by the reviewer who proposed the decoder, not a check by an uninvolved party. Astra also reproduced 1,100 and 9,805.

**Mismatches: none.**

## Correction made during the pre-publication review

Version 1.0 of the note reported that, with X ≥ 2, "no count decoded to a valid tuple". That was the result of a **range-restricted variant** of the decoder: it discards C − 1 outside [0, 16) instead of decoding (C − 1) mod 16 as Section 6 specifies. A reviewer re-enumerated the instance and found that the specified decoder accepts 45,448 of the 361,552 multi-witness cases, all valid. `f_free_word.py` now runs both decoders, keeps the old table unchanged for comparison, writes the specified decoder's table separately, and asserts the reviewer's count and worked example. The theorem is unaffected, because every accepted tuple is verified.

## What these checks do not test

- The gadget network at wire level (version 1.2). Check d models the interface as hash-code bits, not wires. **Since version 1.3** `code/wire_test/` builds the network and checks Contract = X_R at small sizes, with a schoolbook multiplier in place of Bochum's Theorem 3 (see "Version 1.3" below); Theorem 3 and the size and degree bounds stay untested.
- Any engine (D.1, parity, or (E)) or any asymptotic cost. Lemma 7.4(b)–(c) are paper arguments; `filter_check.py` checks only the root statement (a).
- Check e uses a random 12-point factor base with m = 3 slots, not the hashed F_i. Its chi-square test shows consistency with uniformity of V; Lemma 4.6 is the proof.
- Check f covers one curve and one parameter set.
- Check g covers p ≤ 31 only. It tests output against enumeration, not GRH or any bound for large p.
- `toy_stage2.py` brute-forces the Stage II solution sets on 8 groups of order ≤ 9, with random small factor bases drawn until D + D = G. That is weaker than Theorem 7.5's hypothesis |D| ≥ (7/8)|G|. It does not run [LZR]'s Stage I, its filter contraction or its coset loop.
- `ed25519_check.py` takes #E = 8ℓ as a public fact; it does not run Schoof's algorithm.
- `constants_check.py` checks the arithmetic of Lemma 4.2's step 5 with exact rationals; the concavity and monotonicity that reduce it to two endpoints are paper arguments.

## Re-run after the repository restructure (27 November 2026)

The folder `scripts/` was renamed `code/`, and the only script changes are path strings in `run_all.sh` (a usage comment and the heading of the comparison block). No computation changed. `bash code/run_all.sh` was run again from the project root, from a clean `code/out/`. All nine checks exited 0, all seven archived tables and the toy log matched, and the wrapper ended with `ALL CHECKS PASS; ALL COMPARISONS MATCH` and exit status 0. The wall time was 3 min 17 s, because another long computation ran on the same machine at the same time (f took 136 s instead of 19 s).

## Version 1.3 (27 November 2026): wire-level test and Lean proofs of Section 7

### Wire-level test (`code/wire_test/`, run by `code/run_all.sh`)

Origin: an internal job of 2026-11-27. Checks made for this release:

1. *Re-run of the job's code* from a copy in a scratch folder, 8 worker processes on 8 cores, `OMP_NUM_THREADS=1`: all 132 configurations (`run_all.py 8 all`, then `extra`). Result: 132 of 132 PASS, and every deterministic field of every configuration (pass, both tensor checks, edges, vertices, degree, chain rows, seed mode, (seed, target) pairs checked, DP samples and mismatches) equal to the job's recorded `results.jsonl`; 10,977,249,164 (seed, target) pairs; 94 all-seed configurations; 38 curves, 20 non-cyclic.
2. *Packaging.* Files copied to `code/wire_test/`. Changes: comments and docstrings only (internal labels removed), `run_s1.py` renamed `wire_test.py` and `run_all.py` renamed `run_configs.py` (imports updated), the default worker count (now min(8, CPU count)), `test_gadgets.py` now exits 1 on failure, and two new files: `compare.py` (field-by-field comparison with the recorded run) and `run.sh`. Recorded outputs of the job: `recorded/`.
3. *Package run* (in place, from a clean `out/`, 8 workers, pinned Python 3.14.0 and numpy 2.5.5): `WIRE TEST: ALL PASS; ALL COMPARISONS MATCH`. 132 of 132 configurations PASS; `compare.py`: every deterministic field equals the recorded run; `summary_all.md` equal as a set of lines (rows with equal sort keys appear in completion order), `summary_curves.md` identical; sub-gadget check p = 5 (24 instances) and p = 7, 11, 13 (72 instances) identical to the recorded outputs after removing timings. The 132 configurations took 87–97 s with 8 workers.

**Final `code/run_all.sh` for version 1.3** (in place, from a clean state, pinned to 8 cores): all nine earlier checks exit 0, the wire-level test exits 0 (97 s), all seven archived tables and the toy log match, and the wrapper ends with `ALL CHECKS PASS; ALL COMPARISONS MATCH`, exit status 0. Wall time 155 s. (A first attempt failed only in the wrapper's comparison of the two summary tables: row order and a header block; `run.sh` was fixed to compare as described above, and the computation did not change. After the final run, the time estimate printed by `run_all.sh` was corrected from 5 to 1.5 minutes.)

Not re-run for this release (they are in `run.sh --extended`; their recorded outputs are from the job): the sub-gadget check for p = 17..31 (120 instances), the 2680 whole-network cross-checks, the negative controls and the size table. The job's exact-integer overflow replay covered 3 of the 132 configurations (no row merge occurred); the other 129 rely on the int64 overflow guard (see `code/wire_test/README.md`).

### Lean proofs of Section 7 (`code/lean/`, built by `code/lean/build.sh`, not part of `run_all.sh`)

1. *Re-build of the job's file* in a scratch project with a fresh `.lake` (Lake cloned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and its dependencies; `lake exe cache get` unpacked the prebuilt Mathlib files), `LEAN_NUM_THREADS=8`, `lake env lean` on the file: no error, no warning; 27 `#print axioms` lines, each within `[propext, Classical.choice, Quot.sound]` (three use only `[propext, Quot.sound]`); identical to the job's recorded axiom output. Wall time 46 s.
2. *Packaging.* The file became `code/lean/Section7/GroupTheory.lean`: the namespace of the job's file became `Section7`, the module docstring was reworded, and the `#print axioms` lines moved to `Axioms.lean`, which now covers all 30 theorems (three example lemmas `klein_card`, `z4z2_order`, `z4z2_order'` were not in the job's list). No proof changed. The project files are `lakefile.toml` (package `Section7`), `lean-toolchain` (v4.35.0) and `lake-manifest.json` (Mathlib pin as above). `grep` finds no `sorry`, `admit`, `axiom` or `native_decide`.
3. *Package build* (`bash code/lean/build.sh` on a scratch copy of `code/lean/`, from a clean `.lake`): `LEAN: BUILD OK; 30 theorems, standard axioms only; axiom report identical to axioms.txt`, exit status 0, wall time 44 s (Mathlib's prebuilt files were already in the local cache; on a first run the download takes longer). `lake build` built `Section7.GroupTheory` in about 5 s. Its one message is Lake's advisory warning that Mathlib "is designed for use with the module system"; it does not affect the proofs. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `prop_7_3_welldef`, `prop_7_3` and `prop_7_3_decode` use only `propext` and `Quot.sound`.

## Lean

The Lean proofs cited in the paper's §11 live in the companion repository `../grh-lean-consequences/`. Their clean build and `#print axioms` record are in that repository's own CHECKS file, not here. The Lean proofs of Section 7 (version 1.3) are in this package, `code/lean/`; see the section above.
