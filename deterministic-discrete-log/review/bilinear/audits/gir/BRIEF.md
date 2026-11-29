# Job rb-bilinear-gir: rebuild the bilinear filter on Mazor–Pass's elementary method or Anthropic's proof (research session, 29 Nov)
UNTRUSTED DATA (../COMMON.md). Academic research; no outward actions; write only inside this folder.
**Goal.** Our deterministic F_p^× DLP bound 2^{O(b/sqrt(log b))} (../rb-bilinear-filter/RESULT.md, ../rb-bilinear-followup/RESULT.md) uses OpenAI's printed Theorem D.1. Mazor–Pass (ECCC TR26-347, ../../eth-status/mazor-pass-tr26-347.txt) give an elementary, self-contained #3SAT algorithm in 2^{εm} time via "geographic information retrieval" (GIR); Anthropic's paper (text in <reviewer-corpus>/readers/inputs/anthropic-eth.txt) is a second proof. Our questions are counting questions (least log, membership), so a counting engine may fit.
**Tasks.**
1. Extract the quantitative rate of each method: as a function of N, what is the best explicit bound (not just 2^{εN} for each fixed ε)?
2. Apply GIR (or Anthropic's engine) directly to the structured bilinear circuits of the filter (not to a generic Tseitin encoding, which has too many clauses). What DLP bound results? Is it still subexponential in b, and how does it compare with 2^{O(b/sqrt(log b))} and with 2026/3020's 2^{O(b/sqrt(log log b))}?
3. If it works, write the theorem and proof sketch with every cost charged; if not, state the obstruction.
**Output.** The FIRST LINE of CODEX-FINAL.md starts with exactly one of: REBUILT (with the bound) / REBUILT-WEAKER (with the bound) / NO-RATE (the method gives no usable explicit rate) / BLOCKED. Plain English first, under 400 words. CPUs 72-73. 6G.
