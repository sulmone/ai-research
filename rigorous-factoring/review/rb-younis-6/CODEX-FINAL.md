**Estimate (6) is proved under ordinary RH.** The full mean-square error is \(O(X^{-13/50})\), which gives the required \(O(X^{5/6})\) exceptional primes per dyadic interval.

Actual draws can contain exceptional primes. The proof counts only shapes whose required primes lie outside that set. The probability of missing one of those primes anywhere in an epoch is \(o(1)\).

The same analytic input suffices from r08’s **2.169** through r14’s **1.998**. R09 adds a public-screen argument using the reciprocal sum of exceptional primes. The factoring bounds retain their other hypotheses. This was a paper audit with exact arithmetic checks, without a Lean replay.

[Full audit, reproduction steps, and library note IDs](RESULT.md)