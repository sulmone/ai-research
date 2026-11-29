# Step 3 (r44) phase A (2026-11-29)

**Phase A is done.** The project compiles from a clean build. The hypothesis table is frozen
([HYPOTHESES.md](HYPOTHESES.md)). The main statement `Step3.Main.main_r44` type-checks. The
design is in [DESIGN.md](DESIGN.md), the statement checks in [FIDELITY.md](FIDELITY.md).

## Build

The public build steps are in [BUILD.md](BUILD.md). The recorded build linked the prebuilt
Mathlib and two built oleans of the kernel-checked r41–r44 ledger project
(`Ledger.olean` and `Round44.olean`, now [../lean-margins-r41-r44/](../lean-margins-r41-r44/))
with a host launcher, with no network and no Mathlib build. A clean build of the six local
modules took 8.1 s wall time and 3.8 GB peak memory.

## Modules

| File | Lines | Content | `sorry` |
|---|---|---|---|
| `Step3/CostModel.lean` | 296 | r09 cost model and controller; tags are `Round44.charges` indices; `c44`, `charges_le_cap`, `rowVal_le_c44` | 0 |
| `Step3/Program.lean` | 717 | r44 schedule, grid, groups (117)–(118), caps (116), slices (119), `Stages`, guard (29), private draw and rectangle recovery, elliptic tree, ordered sides with gates, timers and verification, Wiedemann, epoch, `factorR44` | 0 |
| `Step3/Hypotheses.lean` | 432 | H01–H09, H11–H14, `Bundle`, `MultitapeRefinement` | 0 |
| `Step3/Main.lean` | 380 | correctness and termination (proved), reduction lemmas, `main_r44`, `main_r44_multitape` | 8 |
| `Step3/Vacuity.lean` | 103 | sanity and dead-program checks | 0 |

## Proved (standard axioms only)

* `Main.correct`: on every tape, any output is the complete prime factorization, for every
  epoch family, with no hypothesis.
* `Main.halts_every_tape`, `Main.halts_ae`: every run halts on every tape, with no hypothesis.
* `Main.fastEpoch_exit_proper`, `Main.fastEpoch_not_one` (release 2.1.0): every epoch returns
  `none` or a proper divisor of its cofactor, never `some 1` (HYPOTHESES.md, "Amendment").
* `Main.epoch_cost` from the per-tape bound `epoch_cost_tape` (only the step from a tape
  bound to the expectation; the tape bound itself is phase B).
* `charges_le_cap`, `rowVal_le_c44`, `c44_eq_cap`: every r44 ledger row is at most
  `c = 19431417/10^7`, from the imported, kernel-checked `Round44.roundMaximum`.
* `Program.grid_matches_ledger`: the integers `m, A, B₀, D₀` of the program equal the ledger's.
* `Vacuity.invShapeProb_pos`, `shape_bound_le_one`, `dead_not_fieldLaw29`,
  `dead_not_bankCover`, `dead_not_timedCall`.

## Sorry list (all in `Step3/Main.lean`, all marked `-- PHASE B`)

| # | Lemma | Needs | Plan item |
|---|---|---|---|
| 1 | `cost_measurable` | H11 `finiteRead` | B1 |
| 2 | `rootFibre_draw` | none (concrete draw) | B5 |
| 3 | `epoch_split` | H01–H09, H11–H14 | B4 |
| 4 | `epoch_cost_tape` | H11 only, caps, ledger | B3 |
| 5 | `epoch_bounded` | H11 `finite`, `costSlice` | B1 |
| 6 | `controller_cost` | none (generic; r09 statement) | B2 |
| 7 | `epoch_finiteRead` | H11 `finiteRead` | B1 |
| 8 | `main_r44_multitape` | `MultitapeRefinement` | B6 |

`main_r44` itself has no `sorry`. `rootFibre_draw` is not used by `main_r44`; it records that
r09's H10 is now a proof obligation inside `epoch_split`.

## `#print axioms` (AXIOMS.txt)

```
'Step3.Main.main_r44' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step3.Main.main_r44_multitape' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step3.Main.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.Main.halts_every_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.Main.halts_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.Main.epoch_cost' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step3.Main.rootFibre_draw' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step3.Main.fastEpoch_exit_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.Main.fastEpoch_not_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.charges_le_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.rowVal_le_c44' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.c44_eq_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step3.Program.grid_matches_ledger' depends on axioms: [propext, Quot.sound]
'Step3.Vacuity.*' (five lemmas) depend on axioms: [propext, Classical.choice, Quot.sound]
'Round44.roundMaximum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`sorryAx` comes only from the eight phase-B lemmas (`epoch_cost` inherits it from
`epoch_cost_tape`). `grep` finds no `axiom`, `admit`, `native_decide`, `implemented_by`,
`opaque` or `unsafe` in `Step3/`.

## Honesty checks

* `grep -E 'fastEpoch|factorR44|collectRows|screenSide|lowerStages|timedCall|ctrlRun|totalCost|expectedCost|c44|Round44\.cap|rowVal|output'`
  over `Hypotheses.lean` before the multitape section finds only the doc comment stating the
  rule.
* H01 and H02 mention no program symbol (only `Round44.scalar` in a doc comment; the value
  `l` is passed in `Bundle`).
* `MultitapeRefinement` is r09 verbatim.

## The main statement

```lean
theorem main_r44 (S : Stages) (H : Bundle S) :
    (∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ,
        output (factorR44 S) N ω = some fs → IsFactorization N fs) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ᵐ ω ∂coinMeasure, Halts (factorR44 S) N ω) ∧
    (∀ N : ℕ, Measurable fun ω => ((totalCost (factorR44 S) N ω : ℕ∞) : ENNReal)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost (factorR44 S) N ≤ ENNReal.ofReal (Real.exp ((c44 + η) * Λ N)))
```

`c44 = 19431417/10^7 = Round44.cap`; `Λ N = (log N)^{1/3}(log log N)^{2/3}`.

**Open point (as r09).** `S : Stages` is a parameter, and one of its fields is a slice of
the frozen r42 program. H13 states that slice's success law. A full chain needs an r42
interface (and an r22 interface below it) whose main theorem implies H13.

## Fidelity

[FIDELITY.md](FIDELITY.md): the local model flagged three MISMATCHes (`batchCut`, H04,
`main_r44_multitape`). None is a real mismatch after a check against the supplement; two
docstrings were clarified. Open caveat: H03′ covers distinct primes only (rank one per prime).
