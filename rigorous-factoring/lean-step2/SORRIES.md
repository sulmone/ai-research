# Open proofs and premises (phase B)

**Two `sorry`s remain**, both in [Step2/Main.lean](Step2/Main.lean) and marked `-- PHASE B`:

| Lemma | Line | What it states | What blocks it |
|---|---|---|---|
| `epoch_split` | 35 | A fresh epoch on a large odd composite non-prime-power splits it with probability at least a fixed `p₀ > 0`. | The elliptic split lemma (H01, H02), the Wiedemann `7/16` bound, the Markov and union steps (H03–H06, H08) and E.5 (H10). It also needs a "reads only fresh bits" contract for the stages (PHASE-B.md, F5). |
| `epoch_cost` | 44 | The expected epoch cost is at most `exp((cR09+η)Λ(a))` eventually. | The size contract (H11 `shapeSize`, `entryCount`) is now in H11. The proof also needs the fresh-bits contract (F5) and a polynomial upper bound on the probe caps (F6), then the per-tag sums against the step-1 ledger. |

`sorryAx` appears in `main_r09`, `main_r09_multitape`, `epoch_split` and `epoch_cost` only ([AXIOMS.txt](AXIOMS.txt)). `main_r09_of_epochs` proves the full conclusion of `main_r09` with no `sorry`, from H11 and the two epoch statements taken as explicit premises.

**Premises.** `main_r09` takes `H : Bundle S`: the eleven hypotheses H01–H11 of [HYPOTHESES.md](HYPOTHESES.md), for an abstract stage signature `S : Stages`. H01 is estimate (6) at `l = Ledger.scalar`; [../lean-six/](../lean-six/) proves it from RH, the Weil explicit formula and a zero-window count (`Six.h01_of_rh`). H11 gained two fields in phase B, `shapeSize` and `entryCount` (the supplement's lines 2026–2029 and 2031–2035), with the author's approval. `main_r09_multitape` also takes `MultitapeRefinement`.
