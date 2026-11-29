# Exact rational certificates for rounds 41–44

The build steps and pins are in [BUILD.md](BUILD.md).

## Read the certificate

| File | Contents |
|---|---|
| [RESULT.md](RESULT.md) | Verdict, scope, margins and source differences |
| [margins.tsv](margins.tsv) | Exact price and headroom for each witness row, box and rounding convention. Variant B rows also give their headroom to the epoch cap. |
| [guards.tsv](guards.tsv) | Named rational comparisons with exact slack. An equality has slack zero. |
| [boxes.tsv](boxes.tsv) | All 167 ideal and entry boxes, in order, with child, parent, width, debit and remaining area |
| [leaves.tsv](leaves.tsv) | Every exclusion cell, its endpoints, reason and margin. Area margin is 4c − 9P². Capacity margin is one minus the unrounded upper bound. |
| [covers.tsv](covers.tsv) | Exact worst bound and upward ceiling for each cover |
| [comparison.tsv](comparison.tsv) | Printed source values against the reconstruction, including recognition costs on each source grid |
| [AXIOMS.txt](AXIOMS.txt) | Lean's axiom report for each audited theorem |

Each `RoundNN.lean` starts with exact input constants. Look for `roundMaximum` to see the maximum, the number of ties and the runner-up. Theorems `allFirstBands` and `allSecondBands` extend the harvest price across a support by algebra. Round 41 has a single lower support. [Ledger.lean](Ledger.lean) connects the index-square sum to its closed form. The rounded parent theorem at each ideal level connects the previous parent to its successor. The rational entry reuses the last child and pays twice its size.

[Model.lean](Model.lean) transfers bracket signs and rational upper bounds to the real roots in equations (121)–(122). Each `Cover*.lean` ends with `finiteExclusion`. It addresses both the unchanged cutoff and the positive-increase case on the entire real base interval. [Discrete.lean](Discrete.lean) separately certifies the 160-tick illustration one end tick at a time.

## Refresh the source comparison

The checked-in Lean files are sufficient for the proof. `generate.py` regenerates them and the comparison tables from the replay transcripts in [reference/](reference/). Those transcripts are the stdout of the frozen r44 ledger and checker entry points (`../frozen/ledger-r44.py`, `../frozen/check-sol-r44.py`); each matched the archived output in `../code/checks-t3/` byte for byte. The recorded replay ran them in a read-only, network-isolated sandbox with a host launcher, which is not published. Run `python3 -IB generate.py` from this folder (set `FACTORING` if the project root is not `..`). The generator reads the printed arithmetic as data. It emits readable Lean declarations, proposed root endpoints and rounded grid points. Lean checks the formulas at those points, their ordering, and the exact inequalities. Python also formats the tables and compares them with the source output.
