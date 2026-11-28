# Xu’s primitive-root formalization

**The second machine compiled all 3,214 modules.** The endpoint axioms and challenge comparison passed. Its final stock ledger records 1,684 passes in 1,684 attempts, one for each scheduled module. [Final stock ledger](kernel.tsv) · [Compilation ledger](compile.tsv) · [Controls](controls.tsv)

For every integer a other than −1 which is not a square, infinitely many primes p satisfy ordₚ(a) = p − 1. The Lean set uses `p.Prime` and `orderOf (a : ZMod p) = p - 1`. This is the infinitude form. Xu credits OpenAI’s paper for the mathematics. This report makes no density claim. [Compiled statements](statements.log) · [Xu’s challenge](https://github.com/cadamcat/artin-primitive-roots-lean4/blob/c4e54a355cf5b96b389731e45676351fb23e0c0a/Challenge.lean) · [Author’s account](https://github.com/cadamcat/artin-primitive-roots-lean4/blob/c4e54a355cf5b96b389731e45676351fb23e0c0a/AUTHORS.md)

Lean 4.34.1 compiled all 3,214 modules at trust zero in 3,041 s. The run applied the pinned OpenAI compatibility patches and used prebuilt Mathlib. It used a disconnected network namespace and Landlock. Stock `leanchecker` selected Xu modules one at a time. For prefix collisions or unusual names, the checker read byte-identical objects under a unique basename. The other 1,530 source modules enter the compiler result. They lie outside the scheduled Xu stock-check set. [Source manifest and options](sources.jsonl) · [Build output](build.log) · [Patch digests](patches.sha256) · [Pins](../pins.tsv)

| Source package | Modules compiled |
|---|---:|
| Xu, including the challenge | 1,684 |
| ClassFieldTheory and its libraries | 1,008 |
| OpenAI | 435 |
| TauCeti | 55 |
| rellich-kondrachov | 15 |
| AINTLIB | 14 |
| PrimeNumberTheoremAnd | 3 |

The audit compared the theorem’s type, kind and universes with the challenge. It also compared the type, body and universes of the set of primes. The target, the cyclotomic Hecke strip, and the dyadic count each printed exactly `propext`, `Classical.choice` and `Quot.sound`. Only the reference challenge added `sorryAx`. Replacing primality with `True` broke the comparison. Dropping the nonsquare hypothesis caused a type error. Lean also accepted the square counterexample a = 1. [Axioms and comparisons](endpoints.log) · [Positive and negative controls](controls.tsv)

Of 368 objects available from an earlier partial build, 225 matched the second machine byte for byte. The other 143 differ. The cause remains open. A matching source hash alone cannot establish a stock kernel pass. The 1,682 hashes below cover the namespace directory. The build ledger also includes the umbrella and challenge modules. [Object comparison](object-comparison.tsv) · [Second-machine object hashes](objects.sha256) · [Reproduction](../../CHECKS.md#xu)
