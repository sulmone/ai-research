# Computational checks

The v3.3 results are in the final section. The earlier sections record the checks for versions 3.1 and 3.2.

## Result

`bash scripts/run_all.sh` (now `bash code/run_all.sh`; see the last section) ran from a clean state (all `out/` and `__pycache__` directories deleted first) for version 3.1, after the round-3 script changes. It exited 0 after 527 s of wall time (about 9 minutes). It ended with:

```
26/26 recorded files matched
ALL CHECKS PASSED
```

"Matched" means equal after the normalization documented in `code/compare.py`. That normalization removes timing lines, package-installer lines, the PARI stack-size message, and one trailing `[exited with code 0]` line. Beyond that there is one exception, `parity/latticeA_out1.txt`. The recorded copy was produced by an earlier version of `hermite_lattice.py` that lacked the last column ($\kappa^*$). There, `compare.py` checks the 10 shared columns of all 7 rows against the recorded copy. Since round 3 it splits each row into its `|`-separated fields and requires exactly 11 fields per fresh row, with exactly one `kappa*=` field, in last place. It checks that added field against seven expected entries fixed in `compare.py`. These expected entries are **externally recomputed constants**: the first fresh values of the current code, recomputed independently by the reviewer Astra. No script in this package regenerates them, so the comparison is against fixed values and is not a self-check. Every other file matched in full after normalization. `partial_sums/recorded/prop5_states.txt` is new in round 2. It was produced when `prop5_states.py` was written, and the fresh run reproduces it.

## What was done

1. **Scripts.** The 19 original computation scripts came from the working folders; `partial_sums/prop5_states.py` was added in publication round 2. Their only edits are in comments:
   - line 1 (the opening docstring): internal job names replaced by barrier names;
   - in `net_lattice.py`, the docstring sentence claiming that every span element is a difference of two binary networks (publication review A3) was removed;
   - (round 3) in `prop5_check.py`, the docstring line saying that distinct prefix sums equal the fixed-$R$ rank now says that this holds for plain sums only (publication review round 3, Astra item 2). The line became two lines; no code changed.

   For the other 17 scripts, a `diff` of lines 2 onward against the originals shows no change. For `net_lattice.py` and `prop5_check.py` the only changed lines are those docstring lines. The Smith-profile docstring is now a raw string, which removes a `SyntaxWarning` and changes no behaviour.
2. **Recorded outputs.** The original outputs are in `code/<group>/recorded/`. Two `SyntaxWarning` lines that printed a local path were removed from `recorded/smith_a6_u5.txt`. Nothing else was edited.
3. **Runner.** `code/run_all.sh` (then `scripts/run_all.sh`) was rewritten after review A10:
   - each command's exit status is recorded and propagated;
   - each group is awaited explicitly;
   - `compare.py` runs at the end;
   - the runner exits nonzero on any failure or mismatch;
   - dependency versions are pinned.

   `compare.py` changed in round 2 (fixed $\kappa^*$ values) and in round 3 (field-by-field check of `latticeA_out1.txt`, item 4 below).
4. **Tests of the runner.** On a scratch copy of `scripts/` (now `code/`), we tested these failure modes:
   - changing one character of a fresh output makes `compare.py` report `MISMATCH`, with the first differing line, and exit 1;
   - deleting a fresh output gives `MISSING`;
   - a command that exits 3 makes the timing wrapper return 3 and print `FAILED`;
   - (round 2) changing one $\kappa^*$ entry of the fresh `latticeA_out1.txt` ($5.625\to5.500$) gives `MISMATCH` and exit 1;
   - (round 3, Astra item 4) inserting a duplicate field `| kappa*=5.500` immediately before the correct `| kappa*=5.625 …` field of row 2. The round-2 `compare.py` returned 0 on this file (26/26 matched). The round-3 `compare.py` reports
     ```
     MISMATCH parity/latticeA_out1.txt: fresh row 2 has 12 fields and 2 kappa* fields (expected 11 fields, exactly one kappa* field, in last place)
     25/26 recorded files matched
     ```
     and exits 1;
   - (round 3) with the round-3 `compare.py`, the value change $5.625\to5.500$, deleting the $\kappa^*$ field of row 1, and changing a shared column (`28`→`29` in row 2) each give `MISMATCH` and exit 1.
5. **Fresh run.** All `__pycache__` and `out/` directories were deleted, then `bash scripts/run_all.sh` (now `bash code/run_all.sh`) was run from the package root. The three groups ran in parallel, each serially (3 cores), for about 9 minutes of wall time in total (version 3.1 run: 527 s overall; parity group 527 s, partial_sums 111 s, modes 32 s).

## Environment

- Linux 7.0 (x86-64).
- System Python 3.12.3 for the standard-library scripts. Python 3.14.0 under uv 0.9.5 for the scripts with dependencies.
- Pinned packages: cypari2 2.2.9 (PARI 2.19.1), python-flint 0.9.0, numpy 2.5.5.
- d2 v0.9.0 for the figure.

## Commands and results

`UVPARI` is `uv run --no-project --with cypari2==2.2.9 python -I -B`. `UVFLINT` is `uv run --no-project --with python-flint==0.9.0 --with numpy==2.5.5 python -I -B`. Every command exited with 0. The wall times are from `code/<group>/out/TIMES.txt` of the version 3.1 run.

| Group | Command | Output | Wall | Compare |
|---|---|---|---|---|
| modes | `python3 -I -B smith_profile.py 6 5` | `smith_a6_u5.txt` | 1.0 s | match |
| modes | `python3 -I -B smith_profile.py 7 6` | `smith_a7_u6.txt` | 9.5 s | match |
| modes | `python3 -I -B smith_profile.py 7 6 64` | `smith_a7_u6_merged.txt` | 12.1 s | match |
| modes | `python3 -I -B padded_check.py` | `padded_check.txt` | 0.2 s | match |
| modes | `python3 -I -B subset_bound_check.py` | `subset_bound_check.txt` | 0.2 s | match |
| modes | `python3 -I -B tuple_counts.py` | `tuple_counts.txt` | 9.0 s | match |
| parity | `UVPARI hermite_lattice.py 2 2 3 2 2 4 3 2 2 3 3 2 3 2 3 3 3 3 3 3 4` | `latticeA_out1.txt` | 3.9 s | match on shared columns; one $\kappa^*$ field per row, matching the externally recomputed expected values |
| parity | `UVPARI hermite_lattice.py 2 2 2 3 3 2 3 3 4 4 2 2 4 3 2 4 4 2 4 4 3 4 4 4` | `latticeA_out2.txt` | 38.1 s | match |
| parity | `python3 -I -B net_test.py` | `netB_out.txt` | 249.8 s | match |
| parity | `python3 -I -B extra_tests.py` | `extraC_out.txt` | 1.3 s | match |
| parity | `python3 -I -B lemma_check.py` | `lemma_check_out.txt` | 0.6 s | match |
| parity | `UVPARI net_lattice.py 0 1 2 3 4` | `netlattice_out1.txt` | 0.4 s | match |
| parity | `UVPARI net_lattice.py 5 6 7 8 9 10` | `netlattice_out2.txt` | 10.2 s | match |
| parity | `UVPARI net_index.py` | `netindex_out.txt` | 200.2 s | match |
| parity | `UVPARI net_member.py` | `netmember_out.txt` | 22.4 s | match |
| partial_sums | `python3 -I -B validate.py .` | `validate_out.txt` | 11.2 s | match |
| partial_sums | `UVFLINT measure.py . out/measure.json` | `measure.json`, `measure_out.txt` | 80.9 s | match |
| partial_sums | `UVFLINT s3_robl.py . out/s3_robl.json` | `s3_robl.json`, `s3_robl_out.txt` | 0.3 s | match |
| partial_sums | `python3 -I -B scaling.py . out/scaling.json` | `scaling.json`, `scaling_out.txt` | 13.4 s | match |
| partial_sums | `UVFLINT expander.py out/expander.json` | `expander.json` | 5.1 s | match (floating-point eigenvalues, rounded to 3 decimals) |
| partial_sums | `python3 -I -B prop5_check.py .` | `prop5_check.txt` | 0.1 s | match |
| partial_sums | `python3 -I -B prop5_states.py .` | `prop5_states.txt` | 0.1 s | match |
| partial_sums | `python3 -I -B table.py out` | `tables.md` | 0.0 s | match |

## Numbers in the note, re-read from the fresh outputs

- **§2.5.** The closed form $e_k$ at every tested node; the merged-block $2^i$-copy lists at $a=6,7$; the example $7,9,13,15,21,\dots,121$.
- **§3.2.** $v^*=0$ at precision 1 in all 18 cases (`netlattice_out*.txt`, `netindex_out.txt`).
- **§3.3.**
  - Least tested $\kappa$ on the 1/8 grid, equal on $\Lambda_{\rm net}$ and $\Lambda$: 5.625, 12.125, 24.375, 18.625 (`netmember_out.txt`).
  - Uniform thresholds: 17, 35, 51. Sparse thresholds: 12/13, 24/26, 29/33, 36/39. Indices: $2^{74}$, $2^{285}$, $2^{759}$ (`netindex_out.txt`).
- **§3.4.**
  - 765 networks; the failures 40/127 (2+38), 47/127 (13+34) and 177/511 (47+130); pair counts $Z(G^+)=3,4,14$ (`netB_out.txt`).
  - Least tested $\kappa$ over the 13 distinct full-lattice triples (15 rows): 1.625 to 5.625. That is $2.62$ to $4.12$ times $M/u'$, and D.1's $8h$ is $5.82$ to $9.85$ times larger (`latticeA_out*.txt`).
- **§3.5.** Characteristic-2 ranks 2, 4, 8; $V$-adic losses 936, 408, 162, 54, 12; involution 300/300 and 145/300 (`extraC_out.txt`).
- **§4.3.**
  - Point-index networks: rank equals $\lvert I_j\rvert$ at every cut (`measure.json`).
  - $S_3$ chain at fixed $R$, $p=1009$, $m=4$, $j=2$: ranks 24 and 20 against a point-sum image of 48. With $x_R$ open: 40 and 35 (`s3_robl.json`).
  - Seed cuts: 130, 127, 172.
  - Scaling: largest gap 0.66 bits for hashed independent bases ($p=1048573$, $m=5$, $j=4$).
  - Proposition 4.6 checks: 11, 16 and 9 false accepts of the original chain (27/48/21 accepts, simulated in `prop5_states.txt`); 0, 0 and 0 with generic-prefix-sum states, with or without local tests; 6 to 9 and up to 32 states.
  - $S_3$ instances: fixed-target curve order 1021, with full unfolding ranks 4 ($\mathbb Q$) and 0 ($\mathbb F_2$); open-target curve order 1051.
  - Expander: $\lambda_2\le5.275$.

## Script hashes (SHA-256, first 16 hex digits)

Hashes of the files in `code/` after the repository restructure. Three files changed there, in comments and path strings only; their version 3.1 hashes were `run_all.sh` 8515b9f075a042fa, `compare.py` fc272066628ec826 and `parity/net_lattice.py` 097d6737c3ebef55.

```
f9b37139f17508e0  modes/padded_check.py
0c8884433c2a058f  modes/smith_profile.py
5c1efa0837c6ade8  modes/subset_bound_check.py
64763a1ddbcf6dba  modes/tuple_counts.py
f9a813f17161fae8  parity/extra_tests.py
894bd19bbbb8ec74  parity/hermite_lattice.py
1be1ce10ed767144  parity/lemma_check.py
4d829be36a87bccf  parity/net_index.py
1758b2433246c66e  parity/net_lattice.py
532c7c0c55b36566  parity/net_member.py
7c8769078609f05c  parity/net_test.py
44682ebcd8ff82ba  partial_sums/expander.py
4d99254a55db9712  partial_sums/measure.py
73ef07cf8a43a300  partial_sums/nets.py
5ce93c3f91a97ff3  partial_sums/prop5_check.py
4d0ea9b6b67c4c2e  partial_sums/s3_robl.py
e5db564c04f1c7cf  partial_sums/scaling.py
efbbe0a2859bddca  partial_sums/table.py
ca4cde4ad3b12d8a  partial_sums/validate.py
30b63326cbc68285  partial_sums/prop5_states.py
99723f84a3281246  compare.py
ad9cb5fd47d8f503  run_all.sh
```

## Re-run after the repository restructure (2026-11-27)

The folder `scripts/` was renamed `code/` and the figures moved to `paper/figures/`. Only path strings changed: in `run_all.sh` (comments and the three `cd "$ROOT/code/..."` lines, the `__pycache__` cleanup and the `compare.py` call), in the docstring of `compare.py`, and in one docstring line of `parity/net_lattice.py` (`note.md` became `paper/paper.tex`). No computation changed. `bash code/run_all.sh` was run again from the project root, after deleting every `out/` and `__pycache__` directory. Every command exited 0, `compare.py` reported `26/26 recorded files matched`, the runner printed `ALL CHECKS PASSED`, and the exit status was 0. The wall time was about 15 minutes instead of 9, because the machine was heavily loaded by other work at the time (parity group 913 s; `net_index.py` 439 s instead of 200 s). The timings in the table above are from the version 3.1 run.

## Version 3.2 (2026-11-27): the L = 16 computations, and a re-run of everything

**`code/run_all.sh`, re-run for version 3.2.** No script of `modes/`, `parity/` or `partial_sums/` changed. `bash code/run_all.sh` ran from the project root in a clean state (pinned to 8 cores). Every command exited 0, `compare.py` reported `26/26 recorded files matched`, the runner printed `ALL CHECKS PASSED`, and the exit status was 0. Wall time 494 s (parity group: `net_test.py` 236 s, `net_index.py` 190 s).

**`code/L16/` (new).** The $L=16$ computations of the paper's §3.3 ("The next length, L = 16"). Their origin is an internal job of 2026-11-27. They were checked in three steps:

1. *Re-run of the job's own scripts* from a copy in a scratch folder, on 8 cores (`OMP_NUM_THREADS=1`): `pinned_exhaustive.py` at a = 2, 3, 4, `center_lp.py 4`, `dual_check.py` at a = 2, 3, 4, all 16 chunk HNFs, the merge, the negative control and the L = 8 run. Every output equalled the job's recorded output (after removing timings and PARI stack messages), and the 16 chunk HNF files and the merged HNF were **byte-identical** to the job's. Wall time 237 s.
2. *Packaging.* The scripts were copied to `code/L16/`. Changes: comments only (internal labels removed); output paths (`../out/` became `out/`); one printed label (`C's Lambda_net` became `Lambda_net`); and a new check `level_profiles.py`, which reads the exhaustive data and asserts the numbers the paper uses (79, 35, the profiles (79, 1, 2, 4, 8) and (35, 18, 17, 6, 9), and the mixture value 79.5). `run.sh` runs everything and compares. Not copied: the numerical mixture LPs (`center_lp.py`, `mix_lp.py`, floating-point HiGHS), the row-lemma and periodic-state scripts, and the random-subset runs, which the paper does not use.
3. *Package run.* A first run of `code/L16/run.sh` in a scratch copy produced `recorded/`; it agreed with step 1 except for the changed label. Then, for this release, `bash code/L16/run.sh` was run in place from a clean `out/`:

   `L16: ALL CHECKS PASSED`, exit status 0, wall time 208 s on 8 cores. Every step exited 0 (16 chunk HNFs 117 s, merge and certification 66 s, negative control 17 s). The asserted lines held: v₂ det 7442 at both moduli (CERTIFIED), the four tapered witnesses in the module (also after adding 3000 general generators), 0 of the 497 monomials outside, the negative control rejected, and `CHECK level_profiles: PASS`. All 12 outputs were identical to `recorded/` (after removing timings and PARI stack messages), including the SHA-256 hashes of the 16 chunk HNFs.

Environment: PARI/GP 2.15.4 (`gp`, `nbthreads=1`), numpy 2.5.5 under uv 0.9.5, Python 3.14.0. Peak memory of one GP process: about 2 GB.

What the L = 16 checks do not cover: lengths $L\ge32$; the step from the computations to the bounds, which is a short paper argument (§3.3, items (i) and (ii), with Corollary 3.5); and the then-conjectured ceiling for all $L$ (retracted in v3.3). The chunk HNFs are about 20 MB; `run.sh` keeps only their SHA-256 hashes (`out/chunks.sha256`), which must equal `recorded/chunks.sha256`.

## What these checks do and do not cover

- They confirm that the computations are reproducible and that the numbers in the note match the scripts' outputs.
- They do not check the paper proofs. Those were checked only by AI reviewers (the paper's §9, `review/DEFENSE-R1.md`, `review/DEFENSE-R2.md`, `review/DEFENSE-R3.md`).
- The $\mathbb F_{11}$ local-test example of §4.3 (publication round 3) was checked by a short exact computation outside the package scripts; it is not part of `run_all.sh`.
- No proof assistant is involved in this package.
- The attribution corrections of version 3.2 (paper §3, §7, NOVELTY.md) rest on a reading of the cited notes, not on computation; every quoted sentence was string-checked against the pinned files.

## Version 3.3, 28 November 2026

The job replayed all five suites. Each used one CPU in an offline sandbox. The first two commands below write output directories, so they ran on working copies. For the base suite the test copy set PARI to one thread and a 512 MiB stack. The length-8 network-index calculation reached its address-space limit when building a single integer matrix. It was replayed using Hermite normal form on batches of 512 generators. Each reduction retains the exact integer column span for the next batch. All other base outputs came from the initial run. The package comparator checked the complete set of 26. The length-16 run used one GP process at a time. The three v3.3 suites used a 4 GiB job scope. The resumed inherited suites used per-process address-space limits. Run each command separately from the package root. Wall times include setup and comparison.

| Command | Result | Wall time |
|---|---|---:|
| `bash code/run_all.sh` | 26 of 26 recorded files matched under the original comparison rules | 8:52.11 + 2:47.04 retry |
| `L16_JOBS=1 bash code/L16/run.sh` | All 12 comparisons passed, including chunk hashes, the merged form and the negative control | 12:45.72 + 1:23.16 retry |
| `bash code/v33/run.sh witnesses` | Both algorithms gave 54,881 / 54,882 and 118,077 / 118,080 | 0:19.25 |
| `OMP_NUM_THREADS=1 bash code/v33/run.sh endpoints` | All 4,294,967,296 masks and 230 histogram bins matched. Only the two alternating masks scored 383. Exactly 32 masks scored 255 | 0:24.51 |
| `VERIFY_PROCS=1 bash code/v33/run.sh membership` | Regenerated the basis archive, checked all 4,096 sampled columns, and certified all 2,022 target vectors | 23:15.01 |

**Endpoint timing.** The earlier four-thread run took 6.27 seconds. The single-thread time above also includes compilation, coefficient generation and the histogram comparison. For each row and endpoint, the scanner precomputes sums for the two 16-bit mask halves. It packs coefficient bits in order of increasing valuation. For each high half it visits the low halves in disjoint tiles of 2,048. An AVX-512 XOR and leading-zero count compare 16 masks at once. The first differing bit gives the row valuation. Tied prefixes trigger more bits and, if necessary, a full 256-bit row computation. The checker requires zero unresolved rows and checks each histogram totals $2^{32}$. [Scanner](code/v33/endpoints/scan.c) · [Histogram comparison](code/v33/endpoints/check.py)

**Large witnesses.** The direct checker tests each row at 64 bits. If all its residues vanish, it recomputes that row at 128 bits and doubles precision until it finds the minimum. The replay found no unresolved row. The largest minima were 39 at length 4,096 and 41 at length 8,192. [Direct checker](code/v33/witnesses/content.py)

**Localized membership.** The sampled jet lattice has index $2^{63580}$ and largest Smith exponent 201. Thus 512 bits resolve the localized lattice, and the second discovery calculation at 576 bits cross-checks the first. Replay uses the saved form. Its scaled inverse checks integrality of every target and all 2,079 unselected columns. The 2,017 selected columns have full rank modulo two in lattice coordinates. The verifier checks the shared circuit symbolically using Newton's identities and Cayley–Hamilton. It checks exact divisibility for the integer weights and proves $AC=hV$ over the integers for the denominator-cleared basis $A$ and targets $V$. As a separate check it verifies all 4,078,374 stored weight residues modulo 65,537. The integer $h$ is odd. Its residue modulo 65,537 is 2102. [Verifier](code/v33/membership/verify_vectors.py) · [Previous host replay](code/v33/membership/host_verify_20261127-2239.log)

**Split certificate files (28 November 2026).** To keep every published file below 5 MB, `hnf.rows.gz` and `vector_residues.npy` are stored in parts of at most 4,500,000 bytes in `code/v33/membership/certificate/`. `bash code/v33/run.sh membership` now runs `certificate/assemble.sh` on its scratch copy before the verifier. The script concatenates the parts in order and stops unless each rebuilt file has its SHA-256 in `manifest.json`. A replay of `VERIFY_PROCS=1 bash code/v33/run.sh membership` from a clean copy of the package, under a 16 GiB memory cap with no swap, rebuilt both files with the recorded digests. The verifier output matched the earlier membership run line for line, and the run took 22:19.35 wall time at 1.10 GB peak resident memory. [Assembly script](code/v33/membership/certificate/assemble.sh)

The first length-16 run completed the 16 chunk forms. Under the address limit, the original GP stack settings gave an incomplete merge and three output mismatches. The retry checked each fresh chunk against its recorded SHA-256, set GP's maximum stack to 2.8 GB, and reran the merge, negative control and length-8 replication. All 12 original comparisons then passed. The dependencies were available offline. The length-16 run used the POSIX fork multiprocessing context. The rebuilt PDF has 29 pages. All 48 reference labels have their expected numbers. [Fidelity comparison](paper/FIDELITY.md) · [Dependencies and reproduction](code/v33/README.md)
