# Step 2 status (phase A, 2026-11-28)

**Phase A is done.** The project compiles from a clean build. The hypothesis table is frozen
([HYPOTHESES.md](HYPOTHESES.md)). The main statement `Step2.Main.main_r09` type-checks.

## Build

See [BUILD.md](BUILD.md). The recorded build used the same pinned toolchain and prebuilt Mathlib
as `../lean-ledger`, offline, with eight threads and a 24 GiB memory cap.

## Modules

| File | Lines | Content | `sorry` |
|---|---|---|---|
| `Step2/CostModel.lean` | 273 | tape, coin measure, `Prog`, bills and tags, controller, `Halts`, `output`, `totalCost`, `expectedCost`, `Λ`, `cR09` | 0 |
| `Step2/Program.lean` | 513 | schedules (step 1), caps, data types, `Stages` signatures, elliptic split tree, Wiedemann, epoch, `factorR09` | 0 |
| `Step2/Hypotheses.lean` | 423 | H01–H11, `Bundle`, `MultiTM`, `MultitapeRefinement` | 0 |
| `Step2/Main.lean` | 347 | correctness and termination (proved), reduction lemmas, `main_r09`, `main_r09_multitape` | 7 |
| `Step2/Vacuity.lean` | 80 | sanity lemmas, dead-program checks | 0 |

## Proved in phase A (standard axioms only)

* `Main.correct`: on every tape, any output is the complete prime factorization, for **every**
  epoch family, with no hypothesis.
* `Main.halts_every_tape` and `Main.halts_ae`: every run halts on every tape, for every epoch
  family, with no hypothesis.
* `cR09_eq_budget`: `c = Ledger.budget`.
* `Vacuity.shape_bound_le_one`, `Vacuity.dead_rootFibre`, `Vacuity.dead_not_fieldLaw`.

## Sorry list (all in `Step2/Main.lean`, all marked `-- PHASE B`)

| # | Lemma | Line | Needs | Plan item |
|---|---|---|---|---|
| 1 | `cost_measurable` | 272 | H11 `finiteRead` | B1 |
| 2 | `epoch_split` | 280 | H01–H06, H08–H11 | B4, B5, B6 |
| 3 | `epoch_cost` | 289 | H07, H11, step 1 `fineLedger` | B3 |
| 4 | `epoch_bounded` | 295 | H11 `finite` | B1 |
| 5 | `controller_cost` | 309 | none (generic) | B2 |
| 6 | `epoch_finiteRead` | 315 | H11 `finiteRead` | B1 |
| 7 | `main_r09_multitape` | 344 | `MultitapeRefinement` | B8 |

`main_r09` itself has no `sorry`. It assembles items 1–6 with the two proved lemmas.

## `#print axioms` (AXIOMS.txt)

```
'Step2.Main.main_r09' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step2.Main.main_r09_multitape' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step2.Main.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.halts_every_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.halts_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Vacuity.dead_rootFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Vacuity.dead_not_fieldLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Vacuity.shape_bound_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.cR09_eq_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorryAx` comes only from the seven phase-B lemmas. The project has no new axioms, no
`native_decide`, no `implemented_by`, no `opaque` and no `unsafe` (checked by `grep`).

## Honesty checks run

* `grep` for `fastEpoch|factorR09|ctrlRun|totalCost|expectedCost|cR09|Ledger.budget|output`
  in H01–H11 (`Hypotheses.lean` before the multitape section) finds only the doc comment that
  states the rule.
* `MultitapeRefinement` mentions `output` and `totalCost` by design. It bounds machine steps by
  the program's own charge. It never mentions `exp`, `Λ` or `c`.
* A quantifier error that would have made H08 false (and so the theorem vacuous) was found and
  fixed. See DESIGN.md T1.

## The main statement

```lean
theorem main_r09 (S : Stages) (H : Bundle S) :
    (∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ,
        output (factorR09 S) N ω = some fs → IsFactorization N fs) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ᵐ ω ∂coinMeasure, Halts (factorR09 S) N ω) ∧
    (∀ N : ℕ, Measurable fun ω => ((totalCost (factorR09 S) N ω : ℕ∞) : ENNReal)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost (factorR09 S) N ≤ ENNReal.ofReal (Real.exp ((cR09 + η) * Λ N)))
```

Here `Λ N = (log N)^{1/3} (log log N)^{2/3}` and `cR09 = 21546302153/10^10`.
`IsFactorization N fs` means `fs.prod = N ∧ ∀ p ∈ fs, p.Prime`, so multiplicities count.

**Open point.** `S : Stages` is still a parameter. The nine cited stages are signatures, so the
theorem holds for every implementation that satisfies the bundle. Phase B (item B9) pins the
fixed program by transcribing them (DESIGN.md §3).
