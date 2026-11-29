# Step 2 design (phase A: frozen interface)

Status: phase A is complete. The project compiles. Correctness on every tape and termination
on every tape are already proved, for every epoch family and with no hypothesis. The hypothesis table is frozen in
[HYPOTHESES.md](HYPOTHESES.md). The main statement `Step2.Main.main_r09` type-checks. Every
`sorry` is a phase-B reduction lemma (phase B status: [PHASE-B.md](PHASE-B.md)).

Diagram: [diagram/reduction.svg](diagram/reduction.svg) (source
[diagram/reduction.d2](diagram/reduction.d2)). It shows which hypotheses feed which reduction
lemma.

## 1. Choice of semantics: the coin-tape model

**Choice.** A program is a pure function of an infinite fair coin tape (`Tape := ℕ → Bool`).
It has explicit charges per operation and capped loops inside each epoch. The unbounded part is
a separate controller, indexed by a step counter. The expected cost is the lower Lebesgue
integral against `Measure.infinitePi` of fair coins.

**Reason.** Astra and Carbon recommend this model. I found no concrete reason against it, and
three reasons for it:

1. "Correct on every tape" is a direct statement (`∀ ω`). A PMF or `Measure` semantics has no
   tapes. There, "every tape" becomes "every point of the support", which is weaker for
   non-discrete laws.
2. Fresh epochs read disjoint sub-tapes (`slice ω k`, through `Nat.pair`). Independence across
   epochs is then a fact about product measures. It needs no conditional-law machinery.
3. Every capped stage is total. Only the controller is unbounded.

**Fable's warning is respected.** Fable warned that termination must not be definitional.
`ctrlRun` is defined for every step count, whether or not the work list empties. `Halts` is a
proposition. Halting with probability 1 is a separate clause of the theorem, proved from
`halts_every_tape`, which is proved in phase A by a decreasing potential. Fable's cost monad over PMF was not chosen. It would hide the tape, and its
`bind` cannot express "the public side reads no private bits". Here the types express that
(see §3, E.5).

## 2. The cost model and how it maps to the paper's accounting

* `Prog α := Tape → ℕ → Out α`. Here `Out` holds the value, the new cursor and a **bill**. A bill
  is a list of `(ChargeTag, ℕ)`.
* `ChargeTag` is a step-1 row `Ledger.Row` (one tag per private screen `screen (i : Fin 2^44)`
  and the 17 `OtherRow`s), or one of six sub-leading tags (coefficient 0, `exp(o(Λ))`).
* Charges are natural numbers written into the program text. They are not derived from the
  Lean code. They are tied to a machine only by `MultitapeRefinement`.

| Ledger row (step 1) | Where the program charges it | Count × per-call price |
|---|---|---|
| `screen h` (attains `c`) | `privateScreen`: `z (n+1)^8` per elliptic trial | H07 arrivals `exp((b+ξ+tailMass/3)Λ)` × concrete cap `z · 2^{⌈t'k_Y⌉} L_c = exp((τ w_h+o(1))Λ)` |
| `shapeDraws` | `collectRows`: `(n+1)^8` per attempt | `R_s = 32(C+1)P'` attempts |
| `admissions` | `collectRows`: `(n+1)^8` per admitted shape | H07 at the last stage |
| raw and recognition (6 rows), `trialDivisionSetup` | inside `topRequest` (contract `costRequest`) | admissions × `K_t` requests × per-request (row − `(b+ξ)`) |
| `assembly`, `retainedSigns`, `sorting`, `expandedSigns` | inside `assemble` (contract `costAssemble`) | once per epoch |
| `dependence` (`2b`) | `wiedemann`: `k h (s_A+h)(n+1)^4` | once per epoch |
| `products`, `rootVerification` (`35b/17`) | inside `liftRoot` (contract `costLift`) | once per epoch |
| `shortProbes` (0) | inside `probeSample` (contract `costProbe`) | `Q_pr` proposals |
| sub-leading | controller `(n+1)^{12}` per step; setup, field, final gcd | poly(n) per step |

The reduction (phase B) proves the per-tag expectation and sums over tags. There are `2^44 + 23`
tags, a constant number, so the sum costs a constant factor. `Ledger.fineLedger.maximum` then
collapses the rows to `c`.

## 3. The program: what is transcribed and what is not

Concrete (transcribed from the supplement):

* **Schedules.** These come from step 1's definitions: degree, base `e_B`, bands, first
  children, internal recurrence `descentPath`, `U`, elliptic exponents. The caps `K_t`, `M_c`,
  `L_s`, `q_s`, `P'` (with 1024) and `R_s` are concrete too.
* **The bounded elliptic split tree** (§12, §13): random `(A, x₀, y₀)` with rejection, the
  discriminant gcd, gcd-checked affine addition with all four branches, binary scalar
  multiplication, the H.13 odd prime powers up to `16a²`, trial division to `z`, prime and
  perfect-power leaves, and exhaustion.
* **The scalar-projection Wiedemann kernel** (§13): a uniform `v`, `k = bit(8h)` observers,
  the reversed stream `S(X)`, Euclid stopped at degree `< h`, the LCM, and the verified
  `z = (m/X)(A)v`.
* **The epoch glue:** one field per epoch, probes until `t*` accepted, at most `R_s` shape
  attempts until `C+1` rows, stopped private screens in band order, admission, tagged top
  requests at the first `k_h` band primes of each coordinate, assembly, kernel, lift, and the E.5 gcd.
* **The controller:** primality, perfect powers, the persistent trial divisor (one per epoch),
  verified splits, and fresh sub-tapes.

Stage signatures only (`Stages` fields). The supplement imports these by citation and does not
restate them, so I could not transcribe them faithfully from the supplement alone:

| Field | Cited source | Why not transcribed |
|---|---|---|
| `rawField`, `acceptField` | [T2] H.1/H.2, [K, pp. 104–110, 126–127] | The finite Gaussian lattice sampler and its guards are defined in [T2], not in the supplement. |
| `probeSample` | [K] H.22–H.26, [P] | Degree-one ideal proposals in `K(√γ)` need [K]'s number-field data. |
| `drawShape` | [T2] central tuples, [R] §2 | The private coordinate law and the padded root record are defined in [R]. |
| `harvestPass` | [R] §§3–6 | The certified partial-harvest pass rule is in [R]. |
| `topRequest` | [K] H.2–H.4, H.15–H.17, plus §13 | The whole public descent search (rank draws, rational opportunities, launches, H.3). |
| `assembleRow`, `assemble` | [K] H.5, H.21, E.27, H.27 | Column families, late registration, Jacobi signs. |
| `liftRoot` | [R] §9, [K] H.28–H.30 | The integral square root with the 18/17 multiplier. |
| `columnBound`, `confidence`, `probeCount`, `probeCap` | [K] H.21, H.30–H.32, H.22, H.24 | Defined there. |

**Consequence (risk 1).** In phase A the main theorem is proved for every `S : Stages` that
satisfies the bundle. It is not yet a theorem about one pinned `fineGridStages`. Phase B must
replace each field by a definition. H11's contracts then become theorems, and H03–H10 become
statements about concrete code.

**Other known gaps** (the program does not yet match the paper exactly):

* G1. Each private screen runs the elliptic tree on the whole coordinate. [R] may screen the
  cofactor that remains after earlier stages. The pass rule is abstract.
* G2. `ShapeIn` asks for "at least `k_h` band primes". [R] may ask for an exact central
  pattern. If so, change H06 and `passComplete` together.
* G3. (Fixed in phase A.) `screenAll` sends top requests only at the first `k_h` distinct
  band primes of each coordinate, so there are at most `K_t` requests per shape, as H05
  assumes. Which `k_h` primes [R] selects when more are present is part of G1.
* G4. The guards cover `d ≥ 3`, `B < U < Y_{1,1}` and nonempty bands. The tuple-fits-band
  guard (lines 1323–1355) and [T2]'s field guards are inside `acceptField` or missing.
* G5. The charges `(n+1)^{12}`, `(n+1)^8`, `z(n+1)^8` and `k h (s_A+h)(n+1)^4` are my choices
  of fixed polynomials. They must bound the true work, or `MultitapeRefinement` is false.
* G6. Probe proposals are capped globally (`Q_pr` proposals). [K] H.24 counts candidate
  positions per probe.
* G7. Primality and perfect-power detection are mathematical functions (`Nat.Prime`, `Nat.find`)
  at a polynomial charge. They are not algorithms. `MultitapeRefinement` covers them (AKS,
  root extraction).

## 4. Traps found

* **T1. A quantifier made a hypothesis false** (fixed). `ProbeSupply.caps` first read
  `∀ k, ∀ᶠ a, t* ≥ 40 d (n+1)^{k+1}`. That forces a super-polynomial `t*`. The real H.22 `t*`
  is polynomial, so the bundle would be false and the theorem vacuous. Now one existential
  exponent is shared with the class bound, and the acceptance exponent is separate.
* **T2. The lower integral undershoots.** For a non-measurable cost, Mathlib's `∫⁻` can be
  smaller than the true expectation. A cost bound would then be cheap. The theorem therefore
  states measurability of the cost as its own clause, and H11 `finiteRead` supplies it.
* **T3. Outer measure is not almost-sure.** `μ {halts} = 1` for a non-measurable set is
  weaker than almost-sure halting. The theorem uses `∀ᵐ ω`.
* **T4. Garbage inputs.** A stage hypothesis over all `FieldData` could be false for the real
  stage on fields the sampler never produces. It is now restricted to `IsDraw S a F`.
* **T5. Unbounded arguments.** "Every call is bounded for fixed `a`" is false for unbounded
  row lists. The bound now applies only when `pubs.length ≤ C+1`, `dep.length ≤ C+1` and
  `probes.length ≤ t*`.
* **T6. Termination is not definitional.** See §1.
* **T7. E.5 privacy is enforced by types.** Stage signatures receive `ShapePublic` only. The
  private root enters only `privateRoot` in the final gcd. A transcription that reads a root
  in the public side does not type-check.
* **T8. Raw trials, rational opportunities and launches** carry separate tags (raw and
  recognition rows) inside `topRequest`. Charging the elliptic test on the wrong count changes
  the exponent (Astra).
* **T9. "Before acceptance."** The paper's probabilities refer to the original draw. So the
  sampler has two parts: `rawField` (law statements) and `acceptField` (guards).
* **T10. `Λ` for small `N`.** `log log N < 0` for `N < 3`, and `rpow` of a negative base is
  not the real power. This does not matter under `∀ᶠ`. Phase B needs "`Λ` is eventually
  monotone" for cofactors.
* **T11. Free existential objects.** `good`, `classes`, `detects` and `valid` are data fields.
  Each is constrained on both sides: one row supplies it and one row uses it. A one-sided
  object would make its row empty.
* **T12. H07 at the first band** silently bounds `log P'` and `log C`. This is consistent with
  the step-1 `shapeDraws` row. Phase B checks it on the concrete `k_h`.
* **T13. Correctness needs no hypothesis.** `Main.correct` is proved for every epoch family:
  the controller verifies every proposed divisor and certifies primes. So the "always correct"
  claim can never depend on an analytic premise.
* **T14. Per-request prices.** `costRequest` charges each public row at row − `(b+ξ)` per
  request. This is my decomposition (admissions `e^{(b+ξ)Λ}` × `K_t` requests). If the ledger
  counts public rows per completed row instead, the contract must change.

* **T15. Parameters defined from `c`.** Step 1 defines `b = c − ξ − I` (about 0.90989).
  H07 and H11 `columnCoef` use `Ledger.b`, and H07 uses `tailMass`, which is also derived from
  `c`. This is the paper's own construction: the program's rationals are chosen from the
  target. These rows use `b` only as a fixed program constant (the coefficient of `C` and of
  the arrival count). They never use it as a bound on the total cost. A reader can substitute
  the rational value. No hypothesis mentions `c`, `budget` or `cR09` by name.

## 5. Vacuity

Implemented in [Step2/Vacuity.lean](Step2/Vacuity.lean), with standard axioms only:

* `invShapeProb_pos` and `shape_bound_le_one`: H06's bound is a genuine probability.
* `dead_rootFibre`: H10 is satisfiable.
* `dead_not_fieldLaw`: H03 excludes a dead sampler. So the bundle cannot hold for a program
  that never accepts a field.

**Plan for the full consistency witness (phase B, about 600 lines, 3–4 agent-days).** Build
`oracleStages`:

* `rawField` draws `Q`, `r₀` and the coefficients uniformly from a box. An explicit count gives
  `C/q` for the divisibility.
* `good := True`. Requests return a one-point tree. Probes accept and detect everything, and
  `classes := ∅`.
* `drawShape` draws coordinates as products of uniformly chosen band primes, so `1/P'` holds by
  counting. The root is uniform among square roots of a random unit square.
* `liftRoot` returns a square root of `∏ sq` (it is an oracle: `Nat.find`).

Then prove `Bundle oracleStages` minus H01 and H02 with no `sorry`. Prove also that
`main_r09`'s conclusion holds for it independently. That shows the parametric part is neither
contradictory nor too weak. H01 and H02 are closed statements: their consistency is not a Lean
question. They are cited theorems (Younis + RH; Deuring + Dirichlet GRH), and a referee checks
them against the cited lines.

## 6. Phase B plan and estimate

The order is chosen so that each item compiles and is useful on its own.

| # | Item | Lean lines | Agent-days |
|---|---|---|---|
| B1 | `cost_measurable`, `epoch_finiteRead`, shift invariance of `coinMeasure` (termination is already proved in phase A) | 300–500 | 1–2 |
| B2 | `controller_cost`: geometric tail per node, at most `2n+1` nodes, eventual monotonicity of `Λ`, polynomial charges absorbed, finite small range | 500–800 | 3–5 |
| B3 | `epoch_cost`: per-tag sums, H07 × concrete screen caps = `Ledger.privateScreen`, contracts × counts, `fineLedger.maximum` | 600–900 | 3–5 |
| B4 | Elliptic split lemma (CRT on `ZMod a`, odd scalar image of order 2, tree union) from H01 and H02 | 900–1400 | 6–10 |
| B5 | Wiedemann `7/16` and scalar-Euclid minimality for the concrete `wiedemann` | 600–900 | 4–6 |
| B6 | `epoch_split`: eq. (8), Markov and cell unions, Chernoff on `R_s` attempts, probe union, E.5 from H10 | 700–1000 | 4–6 |
| B7 | Oracle consistency witness (§5) | 500–700 | 3–4 |
| B8 | `main_r09_multitape` | 150–250 | 1 |
| | **Subtotal: a reduction proved over the `Stages` interface** | **4,200–6,400** | **25–39** |
| B9 | Transcribe the nine stage fields from [K], [T2] and [R], and discharge H11 | 2,000–4,000 | 12–25 |

Estimate: **25–39 agent-days** (Opus or Sonnet at medium effort, against prebuilt Mathlib) to
remove every `sorry` over the frozen interface. Another **12–25 agent-days** pin the program by
transcribing the stages. The largest uncertainties are B4 (elliptic-curve arithmetic modulo a
composite in Lean) and B9 (reading [K]'s H.1–H.34 exactly). Work in parallel is possible:
B1–B3, B4, B5 and B7 are independent.

Step 3 (outside step 2) discharges H01–H10 from RH, Dirichlet GRH and the corrected KeyBreak
estimates. The grh-lean theorems do not yet match any row statement.

## 7. Phase B progress (2026-11-29)

B1, B2 and B8 are done; B3–B7 and B9 are open. See [PHASE-B.md](PHASE-B.md). Two design
changes came from phase B:

* B2 uses a Lyapunov potential `W(a, t) = Φ (2 log a − 1) + [a < A₀] D (a² + 1 − t)` instead of
  a geometric tail per node. It needs only independence of slice `k` from the state after `k`
  steps, and it gives the bound for every epoch family with `0 ≤ c`.
* Trap T16 (new). No hypothesis bounds the size of the shape coordinates or the number of matrix
  entries, but the screen and Wiedemann charges grow with them. `epoch_cost` therefore needs a
  deterministic size contract that the frozen bundle lacks (PHASE-B.md F3).
