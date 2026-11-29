# Step 3 design: the r44 interface (phase A)

This folder gives a Lean interface for the headline of the paper: round r44, expected bit
cost `L_N[1/3, 19431417/10^7]` (paper Theorem 1). It follows the r09 interface in
`../lean-step2` and copies its cost model, controller and proofs. That folder is not edited.

Diagram: [diagram/reduction.svg](diagram/reduction.svg) (source
[diagram/reduction.d2](diagram/reduction.d2)). It shows which rows feed which lemma.

Sources. `[S]` is the frozen cumulative supplement
`../frozen/supplement-r44.tex`. Line numbers refer to it.
`[P]` is `paper-t3/paper.tex`. `[K]` is the pinned KeyBreak primary, cited by printed page.

## 1. The r44 program as stages

The r44 program is the r43 program with a new auxiliary budget ([S] §49, lines 12082–12093).
r43 is r42 with a rectangle ([S] §48). r42 finishes one coordinate before the other ([S] §47).
Each residual coordinate is factored by timed calls of the **frozen r42 program**. r42 in
turn calls the frozen r22 program. The calls are not self-referential.

The controller is the controller of (112) and of r09: primality, perfect powers, a persistent
trial divisor, verified splits, fresh coins per node. It is copied unchanged.

One epoch on cofactor `a` (Lean: `Program.fastEpoch`):

| # | Stage | Reads | Writes | Random choices | Exits | Lean |
|---|---|---|---|---|---|---|
| 0 | Setup and finite-size guards | `a` | schedule | none | `none` if guards fail (backup) | concrete: `guardsOK` |
| 1 | H.3 individual-prime batch at `y = min(N−1, 2^{E_m})` ((115), lines 11665–11676) | `a` | split or "hard" | batch coins | proper divisor | cited: `smallBatch` |
| 2 | Old field draw H.1, acceptance | `a` | `F` | field coins | split, fail | cited: `rawField`, `acceptField` |
| 3 | Guard (29): `σ ≥ 2^{20A²t_d} Y₁² Y₂` (line 4998) | `F` | pass or fail | none | fail | concrete test `guard29`; `A`, `Y₁`, `Y₂` cited |
| 4 | Auxiliary bank of the one-bank geometry (28) | `a`, `F` | `Bank` | bank coins | split, fail | cited: `bankSetup` |
| 5 | Short probes until `t*` accepted (H.22–H.26) | `F` | probes | proposal coins | split, fail | concrete loop, cited `probeSample` |
| 6 | Up to `R_s` private draws | `a` | rows | see 6a–6e | split; overflow ends the epoch | concrete `collectRows` |
| 6a | Private draw: uniform `bit(N)`-bit root, unit test, `R = root² mod N`, rectangle recovery by Gauss reduction ((117), lines 11891–11921) | coins | pair `(u, v)`, `R`, root | root bits | proper gcd, reject | concrete `drawShape`, `rectRecover` |
| 6b | Side 1: lower stages `i ∈ S₁ = [1, A]` in increasing order; elliptic harvest; exactly `k_{1i}` distinct certified band primes; division; gate `q ∈ [1, 2^{L_{1m}}]`; up to `n` slices of r42; complete verification | `u`, counters | top parents | elliptic coins, slice coins | reject (counters kept), overflow abort | concrete `screenSide`, `lowerStages`, `timedCall`, `verifySide`; cited `slice42` |
| 6c | Side 2 on `S₂ = (B₀, D₀]`, same steps, own gate and timer | `v`, counters | top parents | as 6b | as 6b | as 6b |
| 6d | Admission (counted) and `K` top requests | parents, `F`, bank | trees, row | request coins | split, fail | concrete `descend`; cited `topRequest`, `assembleRow` |
| 6e | Invocation caps `2^{⌈(b+ξ+pending)d bit(n)/κ⌉}` at every harvest, timer and admission ((116), line 11787) | counters | counters | none | overflow ends the epoch | concrete `tick`, `invCap`, `pendingCoef` |
| 7 | Assembly, Wiedemann, lift, E.5 gcd (r09 verbatim) | rows, probes | proposed divisor | `v`, observers | split | concrete Wiedemann; cited `assemble`, `liftRoot` |

The controller verifies every proposed divisor. So correctness never depends on a stage.

## 2. How r44 differs from r09

| Point | r09 (`lean-step2`) | r44 (this folder) |
|---|---|---|
| Private draw | cited stage `drawShape` ([T2], [R] §2) | concrete: uniform root, `R = root²`, rectangle recovery (117) |
| Coordinates | both screened together over `2^44` bands | side 1 finished and verified before side 2 starts; `2^18` grid, supports `S₁`, `S₂`, terminal `m` |
| Residuals | none | exact division, size gate, `n` timed slices of the frozen r42 program, complete verification |
| Small divisors | none | H.3 batch first; "hard" inputs go to the descent |
| Field guard | KeyBreak H.1 (`Y₁³`) | guard (29) (`Y₁²Y₂`), a concrete test |
| Auxiliary bank | none | one bank (one-bank geometry (28)), 38 ideal boxes and the rational entry inside each request |
| Stage pass rule | cited `harvestPass` | concrete: at least `k_{ji}` distinct certified band primes, take exactly `k_{ji}` |
| Arrival counts | not capped; cost needs H07 | capped by integer invocation counters; **cost is bounded on every tape** |
| Root fibre | hypothesis H10 | proof obligation `Main.rootFibre_draw` (the draw is concrete) |
| Ledger | step 1 (`Ledger.fineLedger`, `2^44 + 17` rows) | `Round44.charges` (98 rows) and `Round44.roundMaximum` from `../lean-margins-r41-r44` |

The largest structural change is the cost side. In r44 every loop and every test has an
integer cap that the program text fixes. So the per-tape bound `epoch_cost_tape` needs only
the deterministic contracts of H11, the concrete caps and the ledger. The probabilistic rows
enter only `epoch_split`. In r09 the arrival law H07 entered the cost. In r44 the arrival law
H07′ enters only the success side: with the caps it shows that an overflow has probability
`o(1)` (Markov, line 11789).

## 3. What is concrete and what is cited

Concrete (transcribed): the degree, base, `Λ`-unit in bits (`lamBits`), grid `w_i = iΔ`,
`z_i`, band endpoints `E_i = ⌊z_i n/d⌋` with width `⌊E_i/(2m)⌋`, the group parameters
`L_j`, `L_{ji}`, `t_{ji}`, `k_{ji}`, `ℓ_{ji}` of (117)–(118), `K`, `P′`, `R_s`, the batch cutoff,
the invocation caps (116), the slice lengths (119), the private draw and rectangle recovery,
the r09 elliptic split tree with r44 caps (`l = t' = .707107`), the stage order, gates,
timers and verification, the r09 Wiedemann kernel and the epoch glue. The integers
`m, A, B₀, D₀` are tied to the ledger by `Program.grid_matches_ledger` (proved).

Cited (`Stages` fields, signatures only):

| Field | Source | Why not transcribed |
|---|---|---|
| `smallBatch` | (115); §32; [K] H.3 pp. 129–132 | The H.3 batch is defined in [K]. |
| `rawField`, `acceptField` | [K] H.1/H.2 pp. 104–110, 126–127; [T2] | The Gaussian sampler is in [K]/[T2]. |
| `guardA`, `rootY1`, `rootY2` | (29), line 4998; old path schedule (28) | `A` is [K]'s; `Y₁, Y₂` need the old path recurrence. |
| `bankSetup` | one-bank geometry (28), §§40–41 | The auxiliary field and its proposals are defined across [S] §§37–41. |
| `probeSample` | [K] H.22–H.26, [CT] | As r09. |
| `topRequest` | [K] H.2–H.4, H.15–H.17; (28); §49 | The old descent and the 38 + 1 auxiliary boxes. |
| `assembleRow`, `assemble`, `liftRoot` | [K] H.5, H.21, E.27, H.28–H.30; [R] §9 | As r09. |
| `slice42` | (119), (36); §47 | One slice of the frozen r42 program. That program has its own interface (see §6). |
| `columnBound`, `confidence`, `probeCount`, `probeCap` | [K] H.21, H.30–H.32, H.22, H.24 | As r09. |

## 4. Traps and transcription choices

* **T1 (kept from r09).** No `∀ k` inside caps (r09 trap T1). H08 is verbatim.
* **T2–T3 (r09).** The theorem states measurability and uses `∀ᵐ`. Unchanged.
* **T4.** H03′ refers to the **original** draw and includes guard (29) in the event. It is
  weaker than an unconditional law, as the paper only claims the law under (29).
* **T5.** The timer charge. Each slice charges its full length `sliceLen × poly` on every
  invocation, and the slice's own bill is kept and re-tagged to the timer row (`retag`). So
  no cited cost is hidden, and `MultitapeRefinement` is not made false by an under-reporting
  slice.
* **T6. Counters keep failures.** A rejected side returns its updated counters
  (`Att.reject c`). A rejection that reset the counters would make the caps meaningless.
* **T7. Exact quota.** A lower stage takes exactly `k_{ji}` primes ("take exactly the quota and
  check the whole factorization at the end", line 5574). The final `verifySide` checks
  squarefree product, all counts, primality and band membership, including the terminal band.
* **T8. `q = 1`.** A residual equal to one is treated directly. It passes only if the terminal
  group is empty (`k_{jm} = 0`). For large inputs `k_{jm} > 0`, so such draws are rejected.
* **T9. Gauss fuel.** Reduction uses fuel `8(bit(N)+1)`. If the fuel is short, the draw is
  rejected. Correctness is unaffected; phase B must show the fuel suffices (it is
  `O(log)` iterations).
* **T10. H06′ threshold.** The paper needs a retained fraction `11/16 − o(1)` of each cell
  (`3/4` good minus `1/16` public marking minus `o(1)` elliptic exceptions). H06′ quantifies
  over sets holding `43/64` of each cell. `43/64 < 11/16`, and the character mean
  `(21/64)/(43/64) < 1/2` still holds. The supply side gives `11/16 − o(1) ≥ 43/64` eventually.
* **T11. Two new contracts found.** `probePoly` (the proposal cap is polynomial) and
  `assembleSparse` (the matrix has polynomially many entries per row) are needed for the cost
  bound. r09's H11 lacks both; r09's `epoch_cost` will need them too.
* **T12. Band lower endpoint.** The band is `(2^{E_i − ⌊E_i/(2m)⌋}, 2^{E_i}]`. The supplement
  says the H.18 offsets "fit the rounded band width `⌊E_i/(2m)⌋`" (line 11998). If the band
  is defined differently in (35), phase B changes `bandLower`.
* **T13. Batch cutoff.** `y = min(N−1, max(B(v), 2^{E_m}))`. "For large `N` the maximum equals
  `2^{E_m}`" (line 11669), so `batchCut` drops `B(v)`. This changes only small inputs.
* **T14. Per-request prices (r09 T14).** Request rows are charged at row − `(b + ξ)` per
  request. The 39 auxiliary raw rows equal `c`, so each request pays `c − b − ξ`.
* **T15. Ledger constants (r09 T15).** Stage coefficients use the ledger's own row values
  (`coefOf`) and `Round44.b`, `Round44.offset`, `Round44.x`, `Round44.shrink`. No hypothesis
  names `c44`, `Round44.cap` or `rowVal`.
* **T17 (r09 G1).** Each lower stage runs the elliptic tree on the whole coordinate. The
  partial harvest of [S] §12 may screen only the cofactor left by earlier stages. This changes
  the per-test price only by a polynomial factor, but phase B must check it.
* **T16. The private draw is field-independent.** H06′ and H07′ quantify over every set `G`
  and every test, not over field draws. The good set may depend on the field.

## 5. Vacuity

Proved ([Step3/Vacuity.lean](Step3/Vacuity.lean)): `invShapeProb_pos`, `shape_bound_le_one`
(H06′ is a probability bound), `dead_not_fieldLaw29` (H03′ excludes a sampler that never
accepts), `dead_not_bankCover` (H14 excludes a bank that never covers, for any `covers`),
`dead_not_timedCall` (H13 excludes a slice that never returns, once an admitted residual
exists). The full oracle-model witness is the r09 phase-B plan (lean-step2 DESIGN §5), with
two more oracle stages: a batch that splits when a small prime exists, and an r42 slice that
returns `Nat.factors`.

## 6. Phase B plan

| # | Item | Notes |
|---|---|---|
| B1 | `cost_measurable`, `epoch_finiteRead`, `epoch_bounded` | as r09 B1; add counters and slices |
| B2 | `controller_cost` | identical statement to r09; share the proof |
| B3 | `epoch_cost_tape` | deterministic: per-tag sums, caps × prices, `allFirstBands`, `allSecondBands`, `rowVal_le_c44`; arithmetic `log P′ ∼ PΛ`, `lamBits · log 2 ∼ Λ` |
| B4 | `epoch_split` | r09 B4–B6 plus: H12 on non-hard inputs; H13 and `n` slices; H07′ + Markov for overflow; `rootFibre_draw` for E.5 |
| B5 | `rootFibre_draw` | bijection `r ↦ ζr mod a` on accepted roots |
| B6 | `main_r44_multitape` | as r09 B8 |
| B7 | Pin `slice42` | define it as `ctrlRun` of a frozen r42 epoch family for `T` steps, and derive H13 from an r42 main theorem by Markov and the finite-initial-segment argument of (36). That needs an r42 interface of this same kind, and r42 needs r22. |

## 7. Known risks

1. **The recursion of frozen programs.** H13 packs the headline of r42 (and, through r42, of
   r22) into one stage law. It is honest only if r42's own theorem holds. A Lean chain needs
   interfaces for r42 and r22 too.
2. **Thin margins.** The second timer row is `8.39·10⁻⁸` below `c` (kernel-checked in
   `Round44.timerTwoPrice`). Each `o(1)` in H13 and in the slice length must be uniform. The
   Lean statement uses `∀ η > 0`, so it hides no rate; but any lost constant factor in the
   exponent of a cap would break the bound.
3. **Cited stages.** As in r09, the theorem holds for every `S : Stages` that satisfies the
   bundle. Phase B must pin the stages.
