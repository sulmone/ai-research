PROVED

Under Anthropic’s stated counting premises, the least discrete logarithm in every explicitly presented \(\mathbb F_{p^n}\) can be found deterministically in \(2^{O(b/\sqrt{\log b})}\) bit operations and polynomial space, where \(b=\lceil\log_2(p^n)\rceil\). The algorithm also detects nonmembership.

The first doubled prefix containing a solution contains exactly one. This avoids factoring \(p^n-1\) and works even in characteristic two. An explicit carry bound keeps the packed integer contraction polynomial in bit length. [Full proof](PROOF.md)

All **6,292,076 unit pairs** across the 16 requested fields agreed with brute force. The tests included 9,158 intervals where a positive count vanished modulo the characteristic. These checks validate the finite networks and recovery algorithm. The asymptotic bound rests on the conditional proof. [Wire tests](WIRE-TEST.md) · [Results and prior work](RESULT.md)