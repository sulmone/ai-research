# Exact row comparison

PASS. The exact diff has zero differing rows. Lean printed 18 charges.
The frozen ledger printed 16 labels, including its private-screen maximum.
The comparison expands its shared product and root row into two charges.
For the separate sorting pass it reads the independent audit’s sparse registration row.
All comparisons use reduced fractions. [Exact fractions and margins](values.tsv)

| Lean charge | Reference row | Leading coefficient, rounded | Exact difference |
|---|---|---:|---:|
| private screens | private screens | 2.1546302153 | 0 |
| shape draws | shape draws | 2.15463021529995539 | 0 |
| raw near | raw near | 2.15463021529878467 | 0 |
| recognition far | recognition far | 2.11230802966473304 | 0 |
| recognition top | recognition top | 2.09672439648957966 | 0 |
| raw far | raw far | 2.09553504920651692 | 0 |
| raw top | raw top | 1.93571667592117603 | 0 |
| recognition near | recognition near | 1.88575673391620895 | 0 |
| products | products and root upper | 1.87329543603701493 | 0 |
| root verification | products and root upper | 1.87329543603701493 | 0 |
| assembly | assembly | 1.81977270929310022 | 0 |
| dependence | dependence | 1.81977270929310022 | 0 |
| expanded signs | expanded signs | 1.81977270929310022 | 0 |
| admissions | admissions | 0.909886354646550210 | 0 |
| trial division and setup | trial division and setup | 0.909886354646550110 | 0 |
| retained signs | retained signs | 0.909886354646550110 | 0 |
| sorting | audit, atom signs / sparse registration | 0.909886354646550110 | 0 |
| short probes | short probes | 0 | 0 |

The separate frozen checker replay also passed. Its 14 nonradical values
agree exactly. Its other two values use upper bounds on a dyadic grid of spacing
\(2^{-64}\). Both differ from the ledger by less than the price times the sum
of the two grid spacings. The independent audit uses a third grid of spacing
\(2^{-144}\). [Square certificates](Ledger/Rows.lean)
