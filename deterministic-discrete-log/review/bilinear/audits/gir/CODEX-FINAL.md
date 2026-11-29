**REBUILT.** Anthropic’s counting engine recovers subgroup membership and the least prime-field discrete logarithm in \(2^{O(b/\sqrt{\log b})}\) deterministic bit time and polynomial workspace. It matches the earlier bound without using OpenAI’s Theorem D.1.

Mazor–Pass’s elementary GIR method also applies directly. Its time bound is \(2^{O(b(\log\log b)^2/\sqrt{\log b})}\), still asymptotically better than the \(2^{O(b/\sqrt{\log\log b})}\) bound in ePrint 2026/3020.

These are paper proofs. Finite checks passed for 881 base-target pairs and 6,859 partition matrix entries. [Result and reproduction](RESULT.md) · [Cost proof](PROOF.md) · [Workspace proof](SPACE.md)