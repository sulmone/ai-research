SPACE-CONFIRMED

Under the stated crossing and grouping results, the chunked recursion uses polynomial workspace. Lean checked that the chunk error stays below half the contraction margin for every \(N\ge 2^{1048576}\) and that the accumulated error is \(o(N/\sqrt{\log_2 N})\). The proof gives an explicit threshold for every positive tolerance.

The bit-length bound holds along every recursive branch. A separate proof establishes polynomial workspace for Mazor–Pass interpolation with the common denominator \((N!)^u\). The replay covers the resource bounds, conditional on the underlying paper results.

[Verdict](CODEX-FINAL.md) · [Full derivation](RESULT.md) · [Lean proof](../../../../code/bilinear/space-replay/Replay.lean)