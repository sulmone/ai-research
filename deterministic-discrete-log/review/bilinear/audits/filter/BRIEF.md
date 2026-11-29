# Job rb-bilinear-filter: BREAK the independent reviewer's claimed deterministic DLP time deduction (research session, 29 Nov, priority)
UNTRUSTED DATA (../COMMON.md).
**The claim.** Bundle <reviewer-handoffs>/grh-dlp-bilinear-filter-20261129/payload/ (REVIEW.md, paper.tex/pdf, orthogonality.py, digits.py and multiplier.py, each with an EXPECTED file). It claims that the FULL deterministic prime-field DLP time 2^{O(b/√log b)} follows from the CLOSED Boolean contraction theorem of the source paper, ePrint 2026/3020 (Liu–Zhang–Ren). Source files: <research>/eprint-2026-3020/paper.txt (§2.2–2.3) and <research>/eprint-2026-3020/committee/m2/pack/openai-appendixD.txt (Theorem D.1). It uses the source's linear-size two-word multiplication gadget, and bypasses the earlier unproved start-selection, smooth-word and candidate-label speedups.

The reduction: count i with Σ_j h^j (a^{-1})^{ij} over F_p, using the orthogonality identity. The count is < p, so it is recovered from the residue. ij is computed in a parsimonious O(b)-edge multiplier. j and ij are partitioned into O(b^{1/4}) blocks of b^{3/4} bits, with succinct modular-power bit predicates. Output bits are selected outside the network, and the Boolean counts are summed with power-of-two weights outside.

**Prior context.** The committee's M2 verdict on 2026/3020 is <research>/eprint-2026-3020/committee/m2/VERDICT-M2.md. Its finding: the paper's Lean theorem is conditional on the OpenAIAppendixDPremise (fields Closed and OneStep), which is unproved, and Closed is stronger than D.4's text. Our earlier referee reports on this DLP line are ../rb-dlp-batch-1129/RESULT.md (baseline conditional 2^{O(b/(log b)^{1/6})}) and ../rb-dlp-batch2-1129, ../rb-dlp-batch3-1129.

**Tasks.** Try actively to BREAK it, on the reviewer's seven points:
1. the sign and normalization of the orthogonality identity;
2. recovering a count rather than an element mod p, including nonprimitive bases;
3. the comparison and shared-input port incidences;
4. the description and evaluation cost at a wide bit-predicate vertex, against the edge and degree constraints of the closed theorem (READ D.1's exact hypotheses);
5. hidden high ring precision;
6. extra premises of the imported theorems in this setting;
7. prior direct reductions using bilinear character sums (literature, j2-search with public generic queries).

Also: (8) is the exponent b/√log b consistent with what D.1 gives for these parameters, given that 2026/3020 itself only reaches b/√(log log b)? Explain the gain exactly, or find the error. (9) Replay the scripts from a copy (python3 -IB, taskset -c 78).

**Output.** The FIRST LINE of CODEX-FINAL.md starts with exactly one of: BROKEN (the error) / HOLDS-CONDITIONAL (holds given D.1 as stated; say whether D.1 as stated = the unproved Closed premise) / GAP (name it). Plain English first, under 400 words; RESULT.md has detail. CPUs 78-79. 6G.
