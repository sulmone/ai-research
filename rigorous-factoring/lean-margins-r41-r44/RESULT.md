# The four finite margin certificates pass

All 167 auxiliary raw searches attain their round’s coefficient. Every other witness cost lies below it. Round 41 has the smallest positive margin across these four ledgers. Round 44’s closest cost is the second residual timer. The finite cover also excludes 1.9431365 under the stated two-timer cost model. [Row margins](margins.tsv) · [Exclusion covers](covers.tsv)

| Round | Coefficient, exact | Ideal searches + entry | Runner-up | Headroom, rounded |
|---|---:|---:|---|---:|
| 41 | 19457/10000 | 53 + 1 | Lower harvest | 2.232837336742 × 10⁻⁸ |
| 42 | 7773/4000 | 36 + 1 | Second lower harvest | 5.471804569313 × 10⁻⁵ |
| 43 | 38863/20000 | 36 + 1 | Second residual timer | 8.383891623662 × 10⁻⁶ |
| 44 | 19431417/10000000 | 38 + 1 | Second residual timer | 8.389162366218 × 10⁻⁸ |

## Witness arithmetic

Each `roundMaximum` theorem gives the exact maximum, counts its occurrences and identifies the largest strictly lower price. The row inventory includes near, far and top raw and recognition costs, shape draws, lower harvests, both ordered timers where used, admissions, small-prime work, probes, signs, assembly, dependence and verified roots. Each auxiliary box contributes a raw and a recognition price. The round 41 Variant B epoch has its separate 382107/200000 cap and a restart debit of 7033/200000. [R41](Round41.lean) · [R42](Round42.lean) · [R43](Round43.lean) · [R44](Round44.lean)

For each private support, the certificate sums index squares exactly and checks the timer share between adjacent cubed dyadics. The harvest identity covers every index by cancellation of its current price against previously earned rebates. For each ideal level, Lean checks the clipped, rounded parent against its formula. Each entry uses debit twice the terminal cutoff. The smallest remaining area after both allowances occurs at levels 2, 2, 1 and 10 in rounds 41 through 44. Each exceeds the required positive slack. [All boxes](boxes.tsv) · [Supporting inequalities](guards.tsv)

The round 44 second timer uses the upward root 569953169/2³⁰ and multiplier 1.94326. Its exact price and headroom have the common denominator 459636810853649745130291200000000000. The price numerator is 893139415465061059536399992763884381. The headroom numerator is 38559678357420640771099155619. The first timer has about 1.613057213018 × 10⁻⁷ of room.

## Model exclusion

At c = a = 3886273/2000000, the unchanged-cutoff capacity rounds upward to 0.255945887190. For a positive cutoff increase, each cover spans the entire real interval [0,c]. Lean verifies the clipped quadratic maximum, encloses the field square root, checks both maximizing-root brackets and bounds their contributions with the correct signs. The `finiteExclusion` theorems combine both cutoff cases. [Root comparisons and coverage proof](Model.lean)

| Cover | Area leaves | Capacity leaves | Worst capacity, rounded upward to 10⁻¹² | Remaining size after upward rounding |
|---|---:|---:|---:|---:|
| Frozen ledger, 38 bisections | 12 | 16 | 0.999999975187 | 0.000000024813 |
| Frozen checker, 48 bisections | 12 | 16 | 0.999999975174 | 0.000000024826 |
| Pair audit, dyadic partition and 72-bit grid | 12 | 16 | 0.999999975174 | 0.000000024826 |
| Pair audit, ternary partition and 72-bit grid | 16 | 17 | 0.999999818287 | 0.000000181713 |

The witness and excluded budgets differ by exactly 13/2500000. For the separate 160-tick example, Lean checks every candidate first-timer start and the attained maximum at each end tick. The one-timer optimum is 3924251724709/4096000000000. The two-timer optimum is 8073561816903/8192000000000. Both continuous bracket calculations put their upper bound strictly between the latter value and that value plus 1/50. [Leaf margins](leaves.tsv) · [Discrete certificate](Discrete.lean)

## Evidence and scope

The frozen r44 ledger and checker contain all four rounds. I ran each of their four entry points. All six archived transcripts matched byte for byte. The two additional transcripts supply the r41 ledger and r43 checker arithmetic. The 2,855 source comparisons cover the eight replays, four pair audits and the independent r44 recomputation, including its per-leaf displays. All comparisons match at the precision each source prints. Exact fractions use rational equality. Decimal leaf displays use the source’s 24 significant digits. [Comparison table](comparison.tsv) · [Replays](reference/) · [Source digests](SOURCES.sha256)

The far and top recognition entries use upper square-root enclosures. The ledger uses a 10⁻¹⁵ grid, the checker uses 2⁻⁶⁴, the pair audits use their own dyadic grids, and the r44 recomputation uses 10⁻²⁴. Their upper fractions can differ while bracketing the same root. Each price was compared on its own grid. [Exact prices and headrooms](margins.tsv)

The finite inputs and closed arithmetic inequalities use `decide +kernel`, following the r09 project. Algebra proves the finite sum and constant harvest identities. Order and cast lemmas transfer rational endpoints to real roots and join adjacent cells. Each printed dependency list contains only `propext`, `Classical.choice` and `Quot.sound`. All 2,489 axiom reports passed the allow-list. [Axiom reports](AXIOMS.txt)

The factoring result still uses the source’s analytic and algorithmic premises. The exclusion assumes equations (120)–(122) bound the size a schedule can certify. The exact infimum within the model and the independent Variant B split-probability claim remain open. The finite integer geometry at n = 2⁸⁰⁰ + 37 checks a specific input. The small decoder, counting and restart experiments are illustrative fixtures in the reference scripts.

## Reproduction and prior work

The recorded run checked all eleven local modules one at a time, with a host launcher, in 2 minutes 4 seconds. Its maximum resident set was 4,228,852 KiB, about 4.03 GiB. A first attempt to reduce the entire discrete dynamic program in one theorem reached the 8 GiB cap. The delivered proof uses one certificate per end tick. [Build instructions](BUILD.md)

The source equations are in the frozen supplement, §§46–49. The pair audits supply the earlier per-round comparisons. The independent recomputation supplies the second r44 witness reconstruction and cover checks. The r09 project supplies the Lean and Mathlib pins and the kernel-decision precedent. The supplied CHECKS.md documents which transcripts the source release preserves. [Source inventory](SOURCES.sha256)
