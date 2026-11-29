# Does the deterministic F_p^× discrete-log bound survive without OpenAI's Theorem D.1?
Background: the committee voted 3/3 HOLDS-CONDITIONAL (bilinear-dlp-1129). Given printed Theorem D.1 of OpenAI's "The Exponential Time Hypothesis is False" (Appendix D), least discrete log and subgroup membership in F_p^× run in deterministic 2^{O(b/sqrt(log b))} time and polynomial space (filter-audit-RESULT.md). A new audit (d1-verification-RESULT.md) finds that D.1 is proved only by OpenAI, with no independent check. Two audits now claim the reduction needs only Boolean scalar counts, which other ETH refutations supply (rebuild-RESULT/PROOF/SPACE.md, d1-verification-RESULT.md):
- Anthropic's engine (Theorem A clique contraction, alpha = 1/2 from Appendix B; excerpts attached) gives the same 2^{O(b/sqrt(log b))} time, with polynomial workspace via splitting long strings.
- Mazor–Pass's GIR (ECCC TR26-347, full text attached) gives 2^{O(b (log log b)^2 / sqrt(log b))} time, polynomial workspace.
- Both use the unconditional Schönhage–Strassen multiplication gadget of ePrint 2026/3020, Lemma 2.3 (attached). 2026/3020 itself gets 2^{O(b/sqrt(log log b))} for F_p^× AND prime-order elliptic curves, assuming OpenAI's construction (abstract attached).
Each seat, under 300 words:
(1) Is the Anthropic transfer sound: does Theorem A (with its stated rate and its deterministic, uniform algorithm) actually count what the reduction needs, at the claimed rate, with every cost charged (groupings, recursion, table queries, the multiplier)? Cite lines.
(2) Same question for the Mazor–Pass transfer. Note that TR26-347 states 2^{eps N} for each fixed eps; is the explicit rate in rebuild-PROOF.md justified from their proof?
(3) Does Lemma 2.3 of 2026/3020 depend on D.1 or on any unproved premise?
(4) Does the same transfer improve 2026/3020's elliptic-curve bound, or does the curve case use something else?
(5) Verdict: UNCONDITIONAL-VIA-ANTHROPIC / UNCONDITIONAL-VIA-MAZOR-PASS-ONLY / STILL-CONDITIONAL. Give FATAL / GAP / MINOR for any problem. "Unconditional" here means: conditional only on the correctness of the cited published ETH refutation.
