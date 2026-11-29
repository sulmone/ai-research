**AUDIT-PASS-WITH-GAPS.** The main finite-field theorem and signed packing argument hold under the stated counting assumptions. The coordinate-selector route also works on the Section 6 evaluator without OpenAI’s D.1.

Section 8 needs two explicit conditions. The pairing must send the base point to a value other than one, and its images must be supplied or computable deterministically in polynomial time. With those conditions, the claimed bound follows.

The staged verifier confirmed **6,292,076 unit pairs across 16 fields**. Its literal phase stopped during nested sandbox setup. A separate isolated run of the unchanged test matched the reference output byte for byte, including **385 circuits and 80,907 traces**.

[Short verdict](CODEX-FINAL.md) · [Full audit and reproduction](RESULT.md)