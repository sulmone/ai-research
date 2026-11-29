Round r07 is ready for Sol. The claimed fixed-input expected bit-cost coefficient is **2248355020065373/1000000000000000 = 2.248355020065373** under the r06 hypotheses. The last private screen sets the bound, within \(10^{-15}\) of the r06 cost model’s infimum.

Within that model, **160 private bands are necessary and sufficient to get below 2.250**, and **409 are necessary and sufficient to get below 2.249**. Wider optimality remains open.

I repaired the r04 Jacobi reduction charge and replaced floating-point division in the older finite replays with exact fractions. The full ledger and existing checker through r06 passed. Independent review of r07 is pending.

[Round report and checker requests](unpublished:astra.md) · [Proof supplement](unpublished:supplement.tex) · [Exact ledger and finite checks](unpublished:ledger.py)