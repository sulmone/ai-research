# Checks

The 28 November 2026 replay matched nine Python logs and one Lean log byte for byte. Clean TeX builds also reproduced the extracted text of the 16-page main paper and the 17-page supplement. The replay covers the finite counting theorem, schedule arithmetic and finite examples. The fixed-input supply estimates, factor extraction argument and end-to-end running time are paper proofs. [Audit](review/AUDIT.md)

## Reproduce

From the project folder, use Bash, Python 3.10 or newer, GNU coreutils, standard Unix text tools (including `cmp`), and Lean 4.35.0 with its matching `leanchecker`. Put that toolchain's `bin` directory on `PATH`. The PDF check also needs `latexmk`, pdfLaTeX with the packages in the TeX preamble, and Poppler's `pdftotext`. All checks run offline after installation.

```sh
./code/verify.sh
```

The verifier first checks [SHA256SUMS](SHA256SUMS) from the project root. It runs the nine Python scripts, compiles `Admission.lean` into a fresh directory and replays the module with `leanchecker`. Each new log must match its counterpart in [code/checks/](code/checks/). It then builds both papers with shell escape disabled and compares each rebuilt PDF’s extracted text with the shipped text byte for byte. The verifier fails if either final TeX log contains ‘LaTeX Warning’, ‘Overfull’ or ‘Undefined control sequence’. The verifier prints the temporary directory containing the new logs.

To check a local copy of the 26 November KeyBreak manuscript too, run `./code/verify.sh path/to/factoring.pdf`. The expected SHA-256 is `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`. [KeyBreak manuscript](https://crypto.sjtu.edu.cn/factoring.pdf)

## Recorded results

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

## Brox comparison

The two recurrence tests have the form $a+Cq^{1/3}<C$. For $C=14.1$, one can check the equivalent positive margin $(1-a/C)^3-q$ with rational arithmetic. The thresholds below are rounded. These checks evaluate the cost rows using the exponents in the public argument. A separate AI paper audit examined the supply, quota and retry estimates that justify those exponents. It found the unconditional argument complete. The work has not been peer reviewed. [Argument of 27 November 2026](https://github.com/JoseBrox/Factoring_after_Google/commit/c5ab29908929f466bd2ea88d0ce562ac1dd2f4a8)

| Recursive call | $a$ | $q$ | Threshold for $C$, rounded | Exact margin at $C=14.1$ |
|---|---:|---:|---:|---:|
| Coordinate | 2.908 | $1/2$ | 14.096013 | $9659059/87600656250$ |
| Algebraic value | 6.328 | $3011/18000$ | 14.093322 | $135796037/700805250000$ |
