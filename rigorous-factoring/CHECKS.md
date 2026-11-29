# Checks

## T3 paper (release 2.0)

Run this command in Bash from the project folder. It needs Python 3.10 or newer, GNU coreutils and `cmp`. The PDF step also needs `latexmk`, pdfLaTeX with the packages in the TeX preamble, and Poppler's `pdftotext`. Pass `--no-pdf` to skip the PDF step. All steps run offline.

```sh
./code/verify-t3.sh
```

The script does three things.

1. It checks every file in [frozen/](frozen/) against [frozen/SHA256SUMS](frozen/SHA256SUMS).
2. It runs the frozen ledgers and checkers with `python3 -I` from an empty directory. That is 17 ledger outputs (r09, r11–r23, r42–r44) and 4 checker outputs (r09, r41, r42, r44). It compares each output byte for byte with the file in [code/checks-t3/](code/checks-t3/). Those files are the outputs that the independent audits recorded when they ran the same code. The digests of the audited sources equal the frozen digests. For r21–r23 and r41–r44 the script calls the round's entry point, as the audits did.
   - The r44 files (`ledger-r44.py`, `check-sol-r44.py`) are cumulative. They are byte-identical to the snapshot that the r44 audit read. Six of their entry points reproduce the outputs that the r41–r44 audits recorded from their own snapshots: the r41 checker, the r42 ledger and checker, the r43 ledger, and the r44 ledger and checker.
   - Two entry points do not: the r41 ledger prints the same lines in another order, and the r43 checker prints more fields on one line. The r41 and r43 audit records for those two are therefore not used. The r41–r43 snapshots are not frozen in this release.
3. It rebuilds the T3 paper from [paper-t3/](paper-t3/) with shell escape disabled. It compares the extracted text with the shipped PDF. It fails on any LaTeX warning, overfull box or undefined control sequence.

The ledgers use exact rational arithmetic. They check the cost rows and the finite conditions of each round. The analytic estimates and the running-time deduction are paper proofs.

### Recorded result, 29 November 2026

This run is from after the paper update for the 3/3 committee result at 1.9431417 (revision 2).

```text
frozen/SHA256SUMS: all 41 files matched
ledger-r09: ledger-c2.15463.py output matched (41766 bytes)
check-sol-r09: check-sol-c2.15463.py output matched (41750 bytes)
ledger-r11: ledger-r11.py output matched (44977 bytes)
ledger-r12: ledger-r12.py output matched (53119 bytes)
ledger-r13: ledger-r13.py output matched (84993 bytes)
ledger-r14: ledger-r14.py output matched (88953 bytes)
ledger-r15: ledger-r15.py output matched (169167 bytes)
ledger-r16: ledger-r16.py output matched (179385 bytes)
ledger-r17: ledger-r17.py output matched (771160 bytes)
ledger-r18: ledger-r18.py output matched (784927 bytes)
ledger-r19: ledger-r19.py output matched (850630 bytes)
ledger-r20: ledger-r20.py output matched (903359 bytes)
ledger-r21: ledger-r21.py:round_twenty_one output matched (6756 bytes)
ledger-r22: ledger-r22.py:round_twenty_two output matched (8172 bytes)
ledger-r23: ledger-r23.py:round_twenty_three output matched (703 bytes)
check-sol-r41: check-sol-r44.py:verify_round_forty_one output matched (3651 bytes)
ledger-r42: ledger-r44.py:round_forty_two output matched (7988 bytes)
check-sol-r42: check-sol-r44.py:verify_round_forty_two output matched (3445 bytes)
ledger-r43: ledger-r44.py:round_forty_three output matched (8128 bytes)
ledger-r44: ledger-r44.py:round_forty_four output matched (8701 bytes)
check-sol-r44: check-sol-r44.py:verify_round_forty_four output matched (6318 bytes)
paper-t3: rebuilt PDF text matched the shipped PDF
Frozen digests, 17 ledger outputs and 4 checker outputs matched.
```

The run took about one minute on one core with Python 3.12.3 (the ledger part took 64 seconds).

### Independent recompute of r44

The verifier replays the round's own code. A separate check recomputes the r44 arithmetic from the supplement text alone. [review/rb-r44-recompute/](review/rb-r44-recompute/RESULT.md) (verdict R44-CONFIRMED) uses its own exact-rational script. The script imports no audit or pair code and reads no file. It reproduces all 38 ideal rows and the rational entry tying at 1.9431417, the second-timer headroom 8.3891623662e-8, both exclusion covers (0.999999975174 and 0.999999818287, rounded upward, both below 1) and 999999975187/10^12. No witness coefficient differs from the recorded ones by more than 1e-15. It checks the arithmetic only, not the inherited asymptotic estimates.

To replay it, run this command in Bash from the project folder:

```sh
set -o pipefail
(cd "$(mktemp -d)" && python3 -I "$OLDPWD/review/rb-r44-recompute/recompute.py") | cmp - review/rb-r44-recompute/independent.out
```

On 29 November 2026 this replay matched byte for byte, in under one second, with Python 3.12.3. The comparison with the recorded audit and pair outputs (`comparison.out`) needs the audit's build folder, which is not in this release.

### Reviewer GNFS-repair bundle

[review/reviewer-gnfs-repair/](review/reviewer-gnfs-repair/RESULT.md) is the independent reviewer system's bundle, unchanged. Its `SHA256SUMS` covers every file in it. Its two scripts use exact arithmetic and read no file. To replay them, run this in Bash from the project folder:

```sh
set -o pipefail
(cd review/reviewer-gnfs-repair && sha256sum --quiet -c SHA256SUMS)
d=review/reviewer-gnfs-repair
(cd "$(mktemp -d)" && python3 -I "$OLDPWD/$d/forest.py") | cmp - $d/EXPECTED-FOREST.txt
(cd "$(mktemp -d)" && python3 -I "$OLDPWD/$d/thresholds.py") | cmp - $d/EXPECTED-THRESHOLDS.txt
```

The reviewer's round-30 note [review/reviewer-projected-repeats/](review/reviewer-projected-repeats/REVIEW.md) has one script, replayed the same way:

```sh
set -o pipefail
d=review/reviewer-projected-repeats
(cd $d && sha256sum --quiet -c SHA256SUMS)
(cd "$(mktemp -d)" && python3 -I "$OLDPWD/$d/check.py") | cmp - $d/EXPECTED.txt
```

On 29 November 2026 all three outputs matched byte for byte with Python 3.12.3. `verify-t3.sh` does not run them, because they are not frozen round ledgers with audit records. Our referee report on the bundle is [review/rb-reviewer-batch5-1129/](review/rb-reviewer-batch5-1129/RESULT.md).

### Reviewer order-window note (second proof of estimate (6))

[review/reviewer-order-window/](review/reviewer-order-window/RESULT.md) is the independent reviewer system's bundle. The paper reproduces its proof as Appendix A. One phrase in its `RESULT.md` is redacted, and its `SHA256SUMS` is updated for that file only ([REDACTION.md](review/reviewer-order-window/REDACTION.md)). To replay its finite check, run this in Bash from the project folder:

```sh
set -o pipefail
d=review/reviewer-order-window
(cd $d && sha256sum --quiet -c SHA256SUMS)
(cd "$(mktemp -d)" && python3 -I "$OLDPWD/$d/check.py") | cmp - $d/EXPECTED.txt
```

On 29 November 2026 the output matched byte for byte with Python 3.12.3.

### Lean

Lean 4.35.0 with Mathlib proves the r09 fine-grid ledger arithmetic. All \(2^{44}\) private screens attain exactly 21546302153/10^10. Every other row is strictly lower. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The verifier does not run this build. [Build instructions](lean-ledger/BUILD.md) · [Result](lean-ledger/RESULT.md)

The step-2 interface in [lean-step2/](lean-step2/) proves correctness and termination on every tape with no hypothesis. Its expected-cost theorem depends on seven open lemmas, so its axiom report lists `sorryAx`. [Status](lean-step2/PHASE-A.md)

## Staged-screening paper and two-width supplement

The 28 November 2026 replay matched nine Python logs and one Lean log byte for byte. Clean TeX builds also reproduced the extracted text of the 16-page main paper and the 17-page supplement. The replay covers the finite counting theorem, schedule arithmetic and finite examples. The fixed-input supply estimates, factor extraction argument and end-to-end running time are paper proofs. [Audit](review/AUDIT.md)

### Reproduce

From the project folder, use Bash, Python 3.10 or newer, GNU coreutils, standard Unix text tools (including `cmp`), and Lean 4.35.0 with its matching `leanchecker`. Put that toolchain's `bin` directory on `PATH`. The PDF check also needs `latexmk`, pdfLaTeX with the packages in the TeX preamble, and Poppler's `pdftotext`. All checks run offline after installation.

```sh
./code/verify.sh
```

The verifier first checks [SHA256SUMS](SHA256SUMS) from the project root. It runs the nine Python scripts, compiles `Admission.lean` into a fresh directory and replays the module with `leanchecker`. Each new log must match its counterpart in [code/checks/](code/checks/). It then builds both papers with shell escape disabled and compares each rebuilt PDF’s extracted text with the shipped text byte for byte. The verifier fails if either final TeX log contains ‘LaTeX Warning’, ‘Overfull’ or ‘Undefined control sequence’. The verifier prints the temporary directory containing the new logs.

To check a local copy of the 26 November KeyBreak manuscript too, run `./code/verify.sh path/to/factoring.pdf`. The expected SHA-256 is `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`. [KeyBreak manuscript](https://crypto.sjtu.edu.cn/factoring.pdf)

### Recorded results

| Check | Result |
|---|---|
| [Schedule](code/checks/schedule.log) | 768 integer band checks. All 128 weights are positive. The 128 private cost rows agree at zero slack. |
| [Two-width supplement](code/checks/two-widths.py) | 512 bands pass the geometry tests, with 248 low and 264 high. The second internal level gives the largest fixed-slack row, exactly $1972088177/790447500$. The margin below $2.495$ is $156671/1580895000$. [Recorded output](code/checks/two-widths.log) |
| [Transfer](code/checks/transfer.log) | Exact rational comparisons enclose the largest fixed-slack coefficient in $(2.50914981260740,2.50914981260743)$. |
| [Supply](code/checks/supply.log) | Three finite examples count pairs in the same square class and coprime distinct square ratios. |
| [Divisors](code/checks/divisors.log) and [cover](code/checks/cover.log) | In 24 cases the direct count was at most the divisor sum, which was at most the reciprocal bound. All 26 signed reciprocal-cover comparisons passed. |
| [Adaptive counts](code/checks/adaptive.log) | 108 finite square-fibre and divisibility bounds and 200 adaptive tail inequalities passed. |
| [Elimination](code/checks/elimination.log) | Rank, transform and kernel matched exhaustive spans for 4,497 small matrices. |
| [Integral roots](code/checks/lifts.log) | Recovered signed root pairs for 98 unit inputs and checked a reducible control. |
| [Lean](code/checks/kernel.log) | The kernel replay passed. The declaration `Admission.adaptive_tail` reports only `propext` and `Quot.sound`. |

The Python programs use integer and rational comparisons for their assertions. Rounded decimal summaries describe the resulting bounds. The Lean theorem allows the acceptance decision to depend on earlier draws. Its premise bounds the number of accepted choices at every history. The [upstream RH and Dirichlet GRH proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) has its own build and replay record.

To reproduce only the supplement’s arithmetic and compare it with the recorded output, run the following command in Bash from the project folder.

```sh
set -o pipefail
python3 -I code/checks/two-widths.py | cmp - code/checks/two-widths.log
```

The certificate uses rational bounds for square roots and logarithms. A release check also compared all 15 cost rows in both columns of the supplement with the reviewed PDF. The three analytic lemmas and the full conditional running-time argument are paper proofs. [Supplement](paper/supplement-two-widths.pdf) · [Review scope](review/AUDIT.md#two-width-supplement)

### Brox comparison

The two recurrence tests have the form $a+Cq^{1/3}<C$. For $C=14.1$, one can check the equivalent positive margin $(1-a/C)^3-q$ with rational arithmetic. The thresholds below are rounded. These checks evaluate the cost rows using the exponents in the public argument. A separate AI paper audit examined the supply, quota and retry estimates that justify those exponents. It found the unconditional argument complete. The work has not been peer reviewed. [Argument of 27 November 2026](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8)

| Recursive call | $a$ | $q$ | Threshold for $C$, rounded | Exact margin at $C=14.1$ |
|---|---:|---:|---:|---:|
| Coordinate | 2.908 | $1/2$ | 14.096013 | $9659059/87600656250$ |
| Algebraic value | 6.328 | $3011/18000$ | 14.093322 | $135796037/700805250000$ |
