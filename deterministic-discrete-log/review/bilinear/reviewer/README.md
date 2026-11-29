# Reviewed prime-field reduction

The agreed main result assumes the printed, ordinary closed Boolean contraction theorem D.1 and uses the explicit LZR two-word multiplier. It covers one arbitrary prime field and two units, the least logarithm or nonmembership, and all setup in 2^{O(b/√log b)} deterministic bit time and polynomial workspace. It requires neither GRH nor an additional speedup hypothesis. The kernel in the proof has classical precedents in Meletiou (1993) and Wells (1984). Priority for the complexity reduction remains open.

The initial manuscript and wire supplement were received in review receipts 173 and 174. Independent Codex and Opus break attempts found no failing step under D.1. The owner's committee (Astra, Carbon, and Fable) unanimously returned HOLDS-CONDITIONAL in receipt 175; these are AI reviews. The paper here updates the attribution and adds the optional packed first-moment refinement in response to the committee. The initially reviewed bit-query proof remains intact. The extension-field note is a separate follow-up, not a committee verdict on that variant.

Run each script using OMP_NUM_THREADS=1 taskset -c 4 python3 -IB. Compare orthogonality.py, digits.py, multiplier.py and moment.py to the respective EXPECTED files. In literal/, verify.py and driver.py have separate expected outputs. The executable Lean replay uses the pinned read-only mathlib, offline bwrap and leanchecker as described in literal/REVIEW.md. The optional follow-up has a standalone small-field check. Compile paper.tex with latexmk -pdf -no-shell-escape; the clean replay checks the extracted PDF text. The toy contraction engine enumerates small inputs; the large-input time claim is a reduction to D.1.

Independent evidence on the review host:
- <workspace>/night-1127/rb-bilinear-filter/RESULT.md
- <workspace>/bilinear-break-opus/REPORT.md
- <workspace>/committee/bilinear-dlp-1129/r1/ (including carbon.md)
- <reviewer-handoffs>/grh-20261127/replies/175-bilinear-committee-verdict.md
