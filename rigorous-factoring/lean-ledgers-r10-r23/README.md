# Exact rational certificates for factoring rounds 10–23

The build steps and pins are in [BUILD.md](BUILD.md). `Round10.lean` imports the r09 `Ledger` of [../lean-ledger/](../lean-ledger/), so BUILD.md checks it in that package.

## Read a certificate

| File | What to look for |
|---|---|
| [RESULT.md](RESULT.md) | Standing coefficients, runners-up, exclusions, assumptions and prior work |
| [ranking.tsv](ranking.tsv) | Exact runner-up cost, exact headroom and binding-row count for each of the 15 new fixed witnesses |
| [margins.tsv](margins.tsv) | Every fixed cost group, with each ordinary tier, bridge role, ideal level and entry priced separately |
| [carry-margins.tsv](carry-margins.tsv) | The inherited schedules for r10 and r23 |
| [guards.tsv.gz](guards.tsv.gz) | Rational inequalities and their signed slack for all fixed and rounded witnesses |
| [geometry.tsv](geometry.tsv) | Auxiliary degrees, ordered ceilings, widths and area debits |
| [comparison.tsv](comparison.tsv) · [printed-guards.tsv](printed-guards.tsv) | Exact frozen output comparisons and printed guard minima |
| [audit-prices.tsv](audit-prices.tsv) | Pair-audit comparisons on each audit's radical grid |
| [leaves.tsv](leaves.tsv) · [audit-leaves.tsv](audit-leaves.tsv) | Closed exclusion cells, reasons, root endpoints and margins |
| [contact-guards.tsv](contact-guards.tsv) | Fixed-point, derivative, curvature and limiting-guard signs on rational enclosures |
| [supplementary-margins.tsv](supplementary-margins.tsv) | The r10 separate-field subtotal and the r20, r22 and r23 conditional rows |
| [AXIOMS.txt](AXIOMS.txt) | Complete checked job-module axiom reports |
| [SOURCES.sha256](SOURCES.sha256) | Frozen source, archive, pair-audit and model-project pins |

In `RoundNN.lean`, `roundMaximum` gives the maximum, tie count and greatest strictly smaller row. For a particular cost, its `Price` theorem includes the exact difference from the coefficient. For an ordinary tier or an ideal level, the step theorem checks the floor against the preceding ceiling. The entry in a one-bank program charges both ceilings. The alternative programs have suffixes `Small` or `Original`.

[Schedules.lean](Schedules.lean) instantiates the all-band separation, finite-sum normalization, and real radical bounds. [PrintedMargins.lean](PrintedMargins.lean) proves each reported guard minimum equals its source fraction. Each `RoundedNN.lean` module checks the example exponent `2^800+37`, including least odd degrees and the point, period and area bounds on the rounded boxes. The r09 package [../lean-ledger/](../lean-ledger/) supplies the inherited fine-grid result. (The recorded run used a byte-identical copy of its sources.)

[ChainExclusion.lean](ChainExclusion.lean) applies the rational leaf decisions to an arbitrary real base, positive width and finite sequence of allowed tiers. [BridgeRange.lean](BridgeRange.lean) bounds the r16 parent polynomial at every real coordinate in the mesh. The `Contact` modules check the interval extensions used for the limiting contacts. [Bounds.lean](Bounds.lean) supplies the interval operations and their real enclosure lemmas.

## Large file

`guards.tsv` (9,047,978 bytes) is stored as `guards.tsv.gz` so that every file stays under 5 MB. Run `sh assemble.sh` to rebuild `guards.tsv`; it checks both files against the SHA-256 digests in [manifest.json](manifest.json). `generate.py` also regenerates `guards.tsv` in full, byte for byte. `printed.py` reads `guards.tsv` if it exists and `guards.tsv.gz` otherwise.

## Reproduce the source comparison

The proof sources are checked in. The replay transcripts in [reference/](reference/) are the stdout of the frozen round entry points in `../frozen/`; each matched its archived output in `../code/checks-t3/` byte for byte. The recorded replay ran them in a read-only, network-isolated sandbox with a host launcher, which is not published. To regenerate the Lean sources and tables from the transcripts, run the following from this folder (set `FACTORING` if the project root is not `..`).

```sh
for script in generate covers audit_covers contacts schedules audit_prices supplements printed carry; do
    python3 -IB "$script.py"
done
```

The generator reads printed fractions as data. Lean checks the equations, signs and rounded endpoints independently.
