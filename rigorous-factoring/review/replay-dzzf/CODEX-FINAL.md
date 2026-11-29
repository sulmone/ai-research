**PARTIAL for stock `leanchecker`.** All 5,510 modules compiled offline. Stock `leanchecker` accepted 5,507, including both endpoints. Three reached the 18 GiB memory guard. Lean’s default kernel accepted all three when it loaded imports as the source compiler does.

Both endpoints match the challenge and use only `propext`, `Classical.choice`, and `Quot.sound`. Lean rejected the planted false variant and proved its negation.

The Hecke corollary supplies Artin Theorem 1.2’s zero-free region, with the principal pole allowed. The downstream primitive-root argument remains separate.

[Full report](RESULT.md) · [Per-module timings and peak memory](timings.tsv) · [Reproduction script](reproduce.sh)