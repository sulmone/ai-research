D1-OPENAI-ONLY among the sources examined. OpenAI proves the full closed-network theorem in Appendix D. I found no independent published check of its ring, time, and space guarantees. OpenAI’s Lean proof covers exact counting on bounded-width CNFs.

The prime-field discrete-logarithm reduction needs only Boolean scalar counts. For that narrower problem, the audit derives two alternatives, with \(b\) the prime’s bit length.

- **Anthropic’s clique theorem recovers the target \(2^{O(b/\sqrt{\log b})}\) deterministic time.** A separate argument splits long strings into short pieces to retain polynomial workspace.
- **Mazor–Pass gives \(2^{O(b(\log\log b)^2/\sqrt{\log b})}\) deterministic time and polynomial workspace.** Assigning every port of a vertex the same address keeps its Boolean predicate local.

Both transfers still use LZR’s multiplier. They are paper arguments from this audit and await independent review. [Full report with the exact D.1 statement, source quotations, and derivations](RESULT.md)