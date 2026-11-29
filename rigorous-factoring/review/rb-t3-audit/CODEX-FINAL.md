Both expected bit-cost bounds are **ESTABLISHED under RH, Dirichlet GRH, and the corrected KeyBreak estimates used by T2**.

| Round | Bound | Operation that sets the bound |
|---|---:|---|
| r03 | **7/3** | Constructing character probes |
| r04 | **913/400 = 2.2825** | Evaluating Jacobi symbols on retained relations |

The earlier **2.479398** was the cost of a specific descent. Both new programs change its cutoff rule. Round 04’s multiplication saving also affects the leading coefficient because the probe’s **bit length** grows exponentially in \(\Lambda\). At its parameters, faster multiplication lowers the construction charge from **2.984** to **2.281882**, just below the retained-sign charge.

I independently reproduced both maxima and checked the proof steps against the cited PDF pages. One wording correction leaves the verdicts intact. The r03 recurrence handles a final excess of one bit, but it can skip that value. The three supplied examples end at excesses **2, 2, and 3**.

[Full audit and source checks](RESULT.md) · [Independent calculation](audit.py) · [Exact results](audit.out)