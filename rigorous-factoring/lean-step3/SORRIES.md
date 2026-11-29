# Open proofs and premises (phase A)

**The r44 folder has eight open lemmas; six feed `main_r44`.** All are in [Step3/Main.lean](Step3/Main.lean) and marked `-- PHASE B`:

| # | Lemma | Line | Needs |
|---|---|---|---|
| 1 | `cost_measurable` | 277 | H11 `finiteRead` |
| 2 | `rootFibre_draw` | 286 | none (concrete draw); not used by `main_r44` |
| 3 | `epoch_split` | 316 | H01–H09, H11–H14 |
| 4 | `epoch_cost_tape` | 328 | H11, the caps, the r44 ledger |
| 5 | `epoch_bounded` | 351 | H11 `finite`, `costSlice` |
| 6 | `controller_cost` | 365 | none (generic) |
| 7 | `epoch_finiteRead` | 371 | H11 `finiteRead` |
| 8 | `main_r44_multitape` | 399 | `MultitapeRefinement` |

`main_r44` itself is an assembly with no `sorry` of its own; its `sorryAx` comes from lemmas 1 and 3–7. `epoch_cost` inherits `sorryAx` from `epoch_cost_tape`. Proved with standard axioms only: `correct`, `halts_every_tape`, `halts_ae`, `fastEpoch_exit_proper` and `fastEpoch_not_one` (every epoch exit is a proper divisor; release 2.1.0), `charges_le_cap`, `rowVal_le_c44`, `c44_eq_cap`, `Program.grid_matches_ledger` and the five `Vacuity` lemmas ([AXIOMS.txt](AXIOMS.txt)). Several r09 phase-B proofs ([../lean-step2/](../lean-step2/)) may transfer to lemmas 1, 5, 6 and 7; this has not been done.

**Premises.** `main_r44` takes `H : Bundle S`: thirteen hypotheses H01–H09 and H11–H14 of [HYPOTHESES.md](HYPOTHESES.md) (r09's H10 is now a proof obligation inside `epoch_split`). `main_r44_multitape` also takes `MultitapeRefinement`. H01 has the same body as r09's H01, at `l = Round44.scalar = .707107`. [../lean-six/](../lean-six/) proves it as `Six.h01_r44_of_rh`, from RH, the Weil explicit formula and the zero count. The two projects cannot import each other (each depends on a different module named `Ledger`), so lean-six restates this H01 byte for byte in `R44H01.lean`; Lean does not check that the two copies agree. In release 2.1.0, H03′(i), H05, H09 and H14 were amended so that a split exit counts only with a proper divisor ([HYPOTHESES.md](HYPOTHESES.md), "Amendment").

**Caveats** ([HYPOTHESES.md](HYPOTHESES.md), "Caveats for reviewers"): H03′ covers queries with distinct primes only; H06′ needs `G` to hold `43/64` of each cell; H13 assumes the r42 running-time result (the success law of a slice of the r42 program), so a full chain needs an r42 interface; the `1/(4K)` bound of H05 is our reading of KeyBreak, not yet confirmed against it.
