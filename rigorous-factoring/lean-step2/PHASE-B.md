# Step 2 status (phase B, 2026-11-29)

**Phase B is partly done.** Five of the seven phase-A `sorry`s are removed. Two remain:
`epoch_split` and `epoch_cost`, the two epoch milestones. H11 is not discharged.
The project builds from a clean build in about 10 s. It uses standard axioms only.

Diagram: [diagram/reduction.svg](diagram/reduction.svg) (source
[diagram/reduction.d2](diagram/reduction.d2)). Green boxes are proved. Orange boxes are open.

## What is proved now

| Lemma | Plan item | How | Uses |
|---|---|---|---|
| `cost_measurable` | B1 | The cost is an infimum over steps `k` of "cost if halted at step `k`". The state after `k` steps is measurable into a countable state space. | H11 `finiteRead` |
| `epoch_finiteRead` | B1 | `FiniteRead` is closed under `pure`, `bind`, coins, charges, `repeatCap` and branches. Each capped stage (elliptic trial and tree, screens, probes, shape attempts, requests, Wiedemann, epoch glue) is proved finite-read by structural induction. | H11 `finiteRead` |
| `epoch_bounded` | B1 | A finite-read program takes finitely many values from a fixed cursor. So its bill is bounded. | H11 `finiteRead` |
| `controller_cost` | B2 | A Lyapunov potential replaces the geometric tail (see below). | none (any epoch family) |
| `main_r09_multitape` | B8 | `multitape_transfer`: the coupling preserves the coin measure. Machine time is at most `c (n+1)^k (1 + cost)` on every tape. The polynomial is absorbed into `exp(η Λ / 2)`. | `MultitapeRefinement` |
| `main_r09_of_epochs` | new | The full conclusion of `main_r09`, with the two epoch milestones as explicit premises. It has no `sorry`. | H11 `finiteRead` |

### How `controller_cost` is proved

* Slice `k` of the tape has law `coinMeasure`. The slices are independent
  (`Nat.pair` is injective; Mathlib `iIndepFun_infinitePi`).
* The controller state after `k` steps is measurable for the σ-algebra of slices `0, …, k−1`.
  So it is independent of slice `k`.
* Each node `(a, t)` gets the weight `W(a, t) = Φ (2 log a − 1) + [a < A₀] D (a² + 1 − t)`.
  The potential of a state is the sum of its node weights.
* One step lowers the expected potential by at least the expected cost of the step:
  * A verified split `a = u v` lowers `Φ (2 log a − 1)` by `Φ`, because `log u + log v = log a`.
  * Below `A₀`, every step lowers the `D` term by at least `D`. `D` bounds one step there.
  * Above `A₀`, an epoch splits with probability at least `p₀`. Its expected cost is at most
    `exp((c + η/2) Λ)`. `Φ` is chosen so that `p₀ Φ` pays for this.
* Telescoping gives: expected cost of `k` steps ≤ `W(N, 2)` for every `k`. Monotone
  convergence gives the expected total cost.
* `W(N, 2) = Φ (2 log N − 1)`, with `Φ ≈ exp((c + η/2) Λ(N)) · poly(log N)`. This is at most
  `exp((c + η) Λ(N))` eventually, because `(log N)^k ≤ exp(δ (log N)^{1/3}) ≤ exp(δ Λ(N))`.

## What remains open, and why

| Lemma | Plan items | Why it is still open |
|---|---|---|
| `epoch_split` | B4, B5, B6 | It needs the elliptic split lemma on `ZMod a` from H01 and H02, the Wiedemann `7/16` bound, the Markov and union steps from H03–H06 and H08, and E.5 from H10. The phase-A estimate is 14–22 agent-days. This session did not start it. |
| `epoch_cost` | B3 | The size contract (F3) is now in H11. It still does not follow: it also needs F5 and F6, and then the per-tag sums against the step-1 ledger (3–5 agent-days). |

## Findings

* **F1. `controller_cost` was false as stated in phase A.** For `c + η < 0` the bound
  `exp((c + η) Λ)` tends to 0. But every run pays at least one control charge. An epoch family
  with zero bills that always splits satisfies all the phase-A premises. The lemma now assumes
  `0 ≤ c`. `main_r09` is not affected, because `cR09 > 0`. The lemma also no longer needs a
  bill bound: finite reads give it.
* **F2. The phase-A `epoch_bounded` does not follow from H11.** It bounded the bill for every
  start cursor `i`. H11 `finite` bounds the bills of the stage calls, but not the size of the
  shape coordinates. The private screens charge by coordinate size. Also, `finiteRead` gives a
  bound per cursor, not one bound for all cursors. The controller starts each epoch at cursor
  0 only. So the lemma now states the cursor-0 bound, and proves it from `finiteRead`.
  H11 `finite` is now unused.
* **F3. `epoch_cost` needs a size contract that the bundle does not contain.** Two charges in
  `Program.lean` grow with sizes that no hypothesis bounds:
  * Each private screen charges `z (bit c + 1)^8` per elliptic trial, with tree fuel
    `4 bit c + 4`, where `c` is a shape coordinate. No hypothesis bounds `bit c`. H06, H07 and
    H10 are probability statements. H11 `costShape` bounds only the bill of `drawShape` itself.
  * The Wiedemann charge is `k h (s_A + h)(n+1)^4`, where `s_A` is the number of matrix entries.
    H11 `assembleShape` bounds the row and column of each entry, not the number of entries.
  A shape law with rare huge coordinates can make the expected screen cost arbitrarily large.
  I did not build a full counterexample, because it must also satisfy H01–H10. But no
  hypothesis gives a path to the bound. A deterministic contract would close the gap, for
  example `bit(coords) ≤ (n+1)^k` for `drawShape` and `entries.length ≤ (C+1)(n+1)^k` for
  `assemble`. Both are facts about the code, so they belong in H11. The table is frozen, so this
  needs Diana's decision. I did not change H01–H11.
* **F3 resolved (2026-11-29).** Diana approved the size contract. H11 has two new fields,
  `shapeSize` and `entryCount` (HYPOTHESES.md, "Amendment to H11"). They state exactly the
  supplement's lines 2026–2029 and 2031–2035.
* **F5. Stage laws are stated at cursor 0 only.** `Prog.prob` and `Prog.expect` start at
  cursor 0. The epoch calls `drawShape`, `topRequest` and `probeSample` at later cursors.
  Nothing forces a stage to read only fresh bits from its cursor. A stage could read bit 0 at
  every cursor. Then H03–H10 say nothing about the calls the epoch makes. The phase-A comment
  on `Prog.prob` calls the transfer a "phase-B lemma". It is not provable for a general `Prog`.
  A deterministic contract closes it: each stage satisfies
  `p ω i = (p (shift ω i) 0)` with the cursor moved by `i` (the supplement's "fresh bits",
  line 1858). This also blocks `epoch_split`.
* **F6. No upper bound on the probe caps.** H08 bounds `t*` and `Q_pr` from below only. The
  epoch may make up to `Q_pr` proposals. So the expected probe cost has no bound. The
  supplement says the number of probes is polynomial in `n` (line 2030). A contract
  `probeCap a ≤ (bit a + 1)^k` closes it.
* F5 and F6 are not added. They need Diana's decision, like F3.
* **F4. H11 cannot be discharged yet.** Its fields are properties of the nine `Stages` fields.
  These fields are signatures. The supplement cites them from [K], [T2] and [R] and does not
  restate them (DESIGN.md §3; checked again at supplement lines 160–175). For an abstract `S`
  no field of H11 is provable. Discharging H11 is plan item B9 (transcription, 12–25
  agent-days). Of H11, the proved lemmas use `finiteRead` only. Every field of H11 is
  deterministic, so no split is needed.

## `#print axioms`

```
'Step2.Main.main_r09' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step2.Main.main_r09_multitape' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step2.Main.main_r09_of_epochs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.multitape_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.controller_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.cost_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.epoch_finiteRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.epoch_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Step2.Main.epoch_split' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Step2.Main.epoch_cost' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

The full list is in [AXIOMS.txt](AXIOMS.txt). `sorryAx` in `main_r09` comes only from
`epoch_split` and `epoch_cost`. The project has no new `axiom`, no `native_decide`, no
`implemented_by`, no `opaque` and no `unsafe` (checked by `grep`).

## Modules

| File | Lines | Content | `sorry` |
|---|---|---|---|
| `Step2/CostModel.lean` | 273 | unchanged | 0 |
| `Step2/Program.lean` | 513 | unchanged | 0 |
| `Step2/Hypotheses.lean` | 439 | H01–H10 unchanged; H11 gains `shapeSize`, `entryCount` | 0 |
| `Step2/Tape.lean` | 162 | new: finite reads, measurability, slice law and independence | 0 |
| `Step2/Asymp.lean` | 105 | new: `Λ` monotone, `poly(log N) ≤ exp(δ Λ)`, `bit N ≤ 2 log N + 1` | 0 |
| `Step2/Controller.lean` | 1050 | correctness and termination (moved from Main), measurability, the potential, `controller_cost` | 0 |
| `Step2/EpochRead.lean` | 179 | new: every capped stage and the epoch are finite-read | 0 |
| `Step2/Main.lean` | 216 | epoch milestones, `main_r09_of_epochs`, `main_r09`, `multitape_transfer`, `main_r09_multitape` | 2 |
| `Step2/Vacuity.lean` | 80 | unchanged | 0 |

The statements of `main_r09`, `main_r09_multitape`, `epoch_split` and `epoch_cost` are
unchanged from phase A. `Step2/Hypotheses.lean` changed only by the two new H11 fields. `controller_cost` (F1) and `epoch_bounded` (F2) changed. Both are
internal lemmas.

## Statement fidelity

The local model checked the changed files against supplement excerpts. The answers and my
resolution of each flag are in [FIDELITY.md](FIDELITY.md).
