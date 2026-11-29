# Step 2 hypothesis table (FROZEN, phase A, 2026-11-28)

This table is the interface between the paper and Lean. The Lean structures are in
[`Step2/Hypotheses.lean`](Step2/Hypotheses.lean). The main theorem `Step2.Main.main_r09` takes one
bundle `Bundle S` holding H01 to H11. The multitape corollary also takes `MultitapeRefinement`.

Line numbers refer to the frozen supplement
`publish/release-1.1/frozen/supplement-c2.15463.tex` (SHA-256 `4db41ccc…9d941`). `[K, p. N]` refers
to the printed pages of the pinned KeyBreak primary, as the supplement cites them.

## Rules that every row obeys

1. No hypothesis mentions `fastEpoch`, `factorR09`, `ctrlRun`, `totalCost`, `expectedCost`,
   `cR09` or `Ledger.budget`. The `grep` check was run at each build (PHASE-B.md). The one exception is
   `MultitapeRefinement`, which must mention the program's cost because it transfers that cost
   to a machine. It never mentions `exp`, `Λ` or `c`.
2. A stage hypothesis speaks about one call of one stage, or about the law of one stage. No
   hypothesis speaks about a whole epoch, a whole run, or a total cost.
3. H01 and H02 are closed number-theory statements. They contain no program symbol.
4. Asymptotics use `∀ η > 0, ∀ᶠ a in atTop, …`. Here `a` is the cofactor that an epoch receives.
   Every moving index (band, cell, field, prime, request, public history) is inside `∀ᶠ`.
5. Rows H07 and H11 use the step-1 program constants `Ledger.b` (about 0.90989) and
   `Ledger.tailMass`. Step 1 derives them from `c` (`b = c − ξ − I`), as the paper does. They
   enter only as fixed rational coefficients of counts, never as a cost bound (DESIGN.md T15).
6. Each stage hypothesis quantifies only over fields that the sampler can produce
   (`IsDraw S a F`). So the behaviour of a stage on inputs that the program never makes cannot
   make the hypothesis false.

## Existential paper objects

Four objects of [K] are data fields of `Bundle`. The hypotheses constrain each object on two
sides: one row supplies it and one row uses it. A free object that only one row mentions would
make that row empty. Each object has both sides here.

| Object | Meaning in [K] | Supplied by | Used by |
|---|---|---|---|
| `good F p` | good top prime of its band on field `F` (G.40–G.55) | H04 (most primes are good) | H05 (good requests succeed) |
| `classes a F` | nontrivial classes of `H_{D_f}` (E.2, H.23) | H08 (probes detect them) | H09 (separation gives a square) |
| `detects a F γ p` | probe `p` detects class `γ` (H.23) | H08 | H09 |
| `valid a F r` | row `r` is a verified relation (H.5, H.21) | H11 `rowSound` | H09 |

## A. Closed number theory

| # | Lean name | Informal statement | Source | Quantifier form | Consumed by | Risk |
|---|---|---|---|---|---|---|
| H01 | `SmoothOrders l` (at `l = Ledger.scalar`) | There is one fixed set `S` of exceptional primes, with at most `C X^{5/6}` members in each cell `(X,2X]`. Every other prime `p` in `(X,2X]` has at least `√p · exp(−(1/(2l)+η) t_X)` integers `h` in `(p+2, p+√p/2)` with `h ≡ 2 mod 4` that are `exp(l t_X)`-smooth. | lines 1633–1721 (eq. (6)), 1809–1821 (general `l`); Younis Thm 1.3 and §7.1 under RH; [K, pp. 129–130] | `∃ S, (∃ C, ∀ X ≥ 2, …) ∧ ∀ η > 0, ∀ᶠ X, ∀ p ∈ (X,2X], p ∉ S → …` | `epoch_split`: the reciprocal tail eq. (8) (lines 1917–1932), private exceptions (lines 1826–1831), and the elliptic split lemma | Hides the conclusion: no. It is a statement about integers. Vacuous: only if false. `S` comes before `η`, as in the paper ("a deterministic set used only in the proof"). An `η`-dependent `S` would be weaker and would break eq. (8). |
| H02 | `CurveMass` | There is an absolute `c > 0`. For every prime `p > 3` and every trace `0 < |t| < √p/2`, at least `c p^{3/2}/(log p)²` nonsingular models `y² = x³ + Ax + B` over `𝔽_p` have exactly `p + 1 − t` points. | lines 1722–1753; Deuring, class-number formula, `L(1,χ_{D₀}) ≫ 1/log log p` under Dirichlet GRH; [L, §1] | `∃ c > 0, ∀ p > 3 prime, ∀ t, 0<|t|<√p/2 → …` | `epoch_split` (elliptic split lemma, with H01) | Hides: no. Vacuous: only if false. It is uniform in `t`, so it needs GRH; under Siegel it holds only with `p^{3/2−ε}`. It counts pairs `(A,B)`, which matches "dividing by `p³`" (line 1767). |

## B. Stage laws (each about one stage, one call)

| # | Lean name | Informal statement | Source | Quantifier form | Consumed by | Risk |
|---|---|---|---|---|---|---|
| H03 | `FieldLaw S` | (i) The original field draw passes acceptance, or exits with a factor, with probability at least `p₀ > 0`. (ii) Fix the rational environment `(Q, r₀)`. One raw divisibility `q ∣ F(x,y)`, at a point where `y` and `G(x,y)` are units mod `q`, for a prime `U < q ≤ Y_max` with `q ∤ a`, has probability at most `C/q`. The bound allows the finite-law error `C Y³ e^{−n^{10}}`. Both parts refer to the draw **before** acceptance. | lines 165–200 (H.1, G.20 conditioning, "one original field draw before acceptance"), 1933–1950 (G.20 at the top); [K, pp. 104–110] | (i) `∃ p₀ > 0, ∀ᶠ a, …`; (ii) `∃ C > 0, ∀ᶠ a, ∀ e x y q, … → P[env = e ∧ q ∣ F] ≤ (C/q) P[env = e] + err` | `epoch_split`: the marked-point count `E L_p ≪ |R| U^{−1/6}` (line 1950) and the acceptance of a favourable field | Hides: no. Vacuous: (ii) conditions only on `(Q, r₀)`. A uniform bound under finer conditioning implies it, by averaging. If [K]'s admissibility demands more than units mod `q`, then (ii) is stronger than G.20, and a reviewer must check this against [K, p. 109]. `Vacuity.dead_not_fieldLaw` proves that (i) excludes a sampler that never accepts. |
| H04 | `GoodSupply S good` | There is `ε(a)` with `#cells(a) · ε(a) → 0`. For every complete private cell, the expected fraction of primes that are not `good` is at most `ε(a)`, under the original field law. | lines 352–378 (G.46–G.55, profile union), 971–1003 (tagged paths: expected bad fraction `D^{−Ω(A)} + e^{−Ω(Λ_d)}`, Markov, union over `D^{O(1)}` cells); local inputs G.6–G.38 at lines 201–351 and 1177–1254; [K, pp. 105–125] | `∃ ε, Tendsto (#cells · ε) atTop (𝓝 0) ∧ ∀ᶠ a, ∀ cell, E[badFrac] ≤ ε a` | `epoch_split`: Markov at 1/4 and the union over cells (proved in Lean) give the simultaneous three-quarter supply | Hides: partly. Together with H05, it says "most top primes have requests that succeed". That is the core of [K]'s descent. It does not mention cost, `c` or the epoch. Vacuous: only if `good` cannot satisfy H04 and H05 together. It packs about 30 [K] lemmas into one per-cell expectation. See DESIGN.md §4, trap T11. |
| H05 | `GoodRequest S good` | One top request at a good prime of its band fails (returns neither a tree nor a factor) with probability at most `1/(4 K_t)`. This holds uniformly in the field, the band, the prime and the public history. | lines 404–416 (caps, H.4 tails close), 1971–2022 (§13 top test, 16-fold caps, launch ratio 1/16, completion 7/8); [K, pp. 128–134] | `∀ᶠ a, ∀ F h p, IsDraw → InBand → good F p → P[fail] ≤ 1/(4 K_t a)` | `epoch_split`: every request of a good shape succeeds with probability at least 3/4 | Hides: this is the coarsest row. It is a stage-level success bound, not an analytic estimate. The number `1/(4K_t)` is my reading of "the capped tails close". [K] H.4 and H.15–H.17 must confirm the actual tail. If the true tail is only `o(1)` per request, then phase B must restate H05 per launch and prove the tree union in Lean. |
| H06 | `PrivateShapes S` | Let `G` be any set of primes that holds at least half of every complete cell. One shape draw gives both coordinates at least `k_h` primes from band `h ∩ G`, for every `h`, with probability at least `1/P'`. | lines 386–394 (`P'`), 1822–1839 (half-cell supply, constant 1024, one product set for both coordinates); [K, pp. 134–136]; [R] §2 (H.20) | `∀ᶠ a, ∀ F G, IsDraw → (∀ cell, |cell| ≤ 2|cell ∩ G|) → 1/P' ≤ P[ShapeIn G]` | `epoch_split`: the expected number of good shapes among `R_s` attempts is at least `32(C+1)` | Hides: no. Vacuous: it uses "at least `k_h`", which is weaker than the exact central tuple. The paper's statement implies it. It must match [R]'s pass rule (H11 `passComplete`). If [R] needs an exact central pattern, phase B changes `ShapeIn` and `passComplete` together. `Vacuity.shape_bound_le_one` checks that `1/P' ≤ 1`. |
| H07 | `StoppedArrivals S` | `R_s` times the probability that a shape draw is divisible through stage `h` (the required `k_l` band primes for every `l < h`, on both coordinates) is at most `exp((b + ξ + Σ_{l≥h} A_l/3 + η) Λ)`. | lines 394–400 (arrival coefficient, factorial rebates, first-band square classes under GRH), 1840–1847 (full-band cover holds for every screen implementation); [R] §§4–6; [K, pp. 129–136] | `∀ η > 0, ∀ᶠ a, ∀ F h, IsDraw → R_s · P[DivisibleThrough h] ≤ exp((b+ξ+tailMass(h+1)/3+η) Λ a)` | `epoch_cost`: arrivals at screen `h` times the screen cap `exp((τ w_h + o(1))Λ)` gives `Ledger.privateScreen = c` | Hides: no. It is a statement about the shape law and the full bands. Vacuous: at the first band it also bounds `log R_s = log 32(C+1)P'`. This matches the step-1 `shapeDraws` row `b + ξ + tailMass(1)/3`. Phase B must check that `log P' ≤ (tailMass(1)/3 + o(1))Λ` really holds. It is a closed computation on concrete `k_h`. |
| H08 | `ProbeSupply S classes detects` | The class set has at most `2^{(n+1)^{k₁}}` elements, and `t* ≥ 40 d (n+1)^{k₁+1}`. A proposal is accepted with probability at least `1/(n+1)^{k₂}`, and `Q_pr ≥ 8 (n+1)^{k₂} t*`. An accepted proposal detects any fixed class with conditional probability at least `1/(20d)`. | lines 1028–1066 (Cureton–Thorner strip `β ≤ 31/32`, Lagarias–Odlyzko, `X/(10 log X)` of `≤ 2dX/log X`, acceptance `≫ 1/(dS*)`, miss `≤ e^{−t*/(20d)}`); [K, pp. 87–89, 136–138]; [CT, Thm 1.1]; [P] | `∃ k₁, ∀ᶠ a, …`; `∃ k₂, ∀ᶠ a, …`; `∀ᶠ a, ∀ F γ, …` | `epoch_split`: probe separation fails with probability `o(1)`, by Chernoff and a union over classes | Hides: no. Vacuous: an earlier draft had `∀ k` in the caps. That forced a super-polynomial `t*` and would have made the theorem vacuous (trap T1, fixed). The two exponents `k₁` and `k₂` are separate on purpose. |
| H09 | `Backend S classes detects valid` | Take valid rows, a probe table that separates the classes, and a verified dependence of the assembled matrix. Then the integral lift returns a public `X` with `X² ≡ ∏ sq_i (mod a)`, or a factor exit. It never fails on such inputs, on every tape. | lines 2024–2041 (sparse matrix, late registration), 2088–2107 (products, 2-adic lift, verification); [K, pp. 90–96, 135–142] (E.17, E.27, H.21, H.28–H.30); [R] §9 | `∀ᶠ a, ∀ F probes pubs dep ω i ω' j, IsDraw → valid → Separates → IsDependence → …` | `epoch_split`: the square congruence before E.5 | Hides: no. It is deterministic and per call. Vacuous: `valid` is constrained by H11 `rowSound`. The `.fail → False` clause is strong. It needs H.30's height bound on all valid inputs. |
| H10 | `RootFibre S` | Given the public part of a shape, its private root is uniform on the fibre of square roots. The shape law does not change when the root is multiplied by any square root of unity mod `a`. | lines 417–421 (separate padded root per row), 485–489 (E.5 uniform fibre), 1856–1859 (screens leave the hidden root uniform), 2147–2152 (kernel reads no private record); [K, pp. 90–93] | `∀ᶠ a, ∀ F ζ, IsDraw → gcd(ζ,a)=1 → ζ² ≡ 1 → ∀ pub r < a, P[⟨pub,r⟩] = P[⟨pub,ζr⟩]` | `epoch_split`: the E.5 split `≥ 1 − 2^{1−ω(a)} ≥ 1/2`. The Lean types guarantee that the public side reads no root: stages receive only `ShapePublic`. | Hides: no. Vacuous: `Vacuity.dead_rootFibre` shows that it is satisfiable. A real shape sampler must draw the root with this symmetry. That is [K]'s construction. |

## C. Stage contracts (deterministic; phase B removes them by transcription)

| # | Lean name | Content (one field each) | Source | Consumed by | Risk |
|---|---|---|---|---|---|
| H11 | `StageContracts S valid` | `acceptSame` (acceptance keeps `F`); `shapeRoot` (the root is a reduced unit with `root² ≡ sq`); `rowSound` (rows are valid and carry `sq`); `passSound` and `passComplete` ([R] pass rule ⇔ `k_h` distinct band primes in each harvest); `assembleShape` (`h = C+1`, fewer than `C` columns); `columnCoef` (`C+1 ≤ e^{(b+η)Λ}`); `confidence` (`L_c` is polynomial and `n e^{−64 L_c} → 0`); `costField`, `costProbe`, `costShape`, `costRequest`, `costAssemble`, `costLift` (per-call bills by ledger tag; a request pays row − `(b+ξ)`); `finiteRead` (each call reads a bounded tape prefix); `finite` (each call is bounded for fixed `a`) | lines 168–170, 404–421, 464–486, 1852–1853, 1971–2107; [K, pp. 128–144] | `epoch_split`, `epoch_cost`, `epoch_bounded`, `cost_measurable`, `epoch_finiteRead` | Hides: no. Each field is a property of one stage's code, not a probability estimate. Vacuous: the bounds hold only on bounded inputs (`pubs.length ≤ C+1` and so on), so unbounded garbage inputs cannot falsify them (trap T5). The per-request coefficient "row − admission" is my decomposition of the ledger rows (trap T14). |

### Amendment to H11 (2026-11-29, approved by Diana Sulmone)

Two fields are added to `StageContracts`. H01–H10 do not change. Both fields are deterministic
facts about the code of the cited stages.

| Field | Statement | Source in the supplement | Why |
|---|---|---|---|
| `shapeSize` | `∃ k, ∀ᶠ a`, every accepted shape has `bit(coords) ≤ (bit a + 1)^k` | lines 2026–2029 ("all numerical values have polynomial bit length") | The screen charges `z (bit c + 1)^8` per trial with `4 bit c + 4` tree nodes (lines 1754–1808, 1971–1976). The screen row `τ w_h` (lines 394–400) assumes `bit c = poly(n)`. |
| `entryCount` | `∀ η > 0, ∀ᶠ a`, the assembled matrix has at most `(C+1) exp(η Λ)` entries | lines 2031–2035 (`s_A ≤ h exp(o(Λ))`) | The Wiedemann charge `k h (s_A + h) poly(n)` and the `dependence` row `2b` assume it (lines 2036, 2081–2084). |

## D. Multitape cost transfer

| Lean name | Informal statement | Source | Consumed by | Risk |
|---|---|---|---|---|
| `MultitapeRefinement E` | There is one fixed probabilistic multitape machine `M` (alphabet `Fin 4`, one coin per step), one measure-preserving coin coupling `φ`, and one polynomial `c (n+1)^k`. Suppose the program halts on tape `ω` with output `fs`. Then `M` on coins `φ ω` halts within `c (n+1)^k (1 + cost)` steps with `encode fs` on tape 1. | §5 lines 516–628 (18/17 multiplier, Barrett, block reads "fit on tapes"); "by scans" claims at lines 449–455, 2031–2036, 2066–2084 | `main_r09_multitape` | Hides: no. It bounds machine steps by the program's own charge and never by `exp(cΛ)`. Vacuous: it is false if a charge written in Program.lean is smaller than the true cost of its operation. The charges are deliberately generous (`n^{12}` control, `z n^8` per elliptic trial). Phase B must audit each one. |

## What is proved, not assumed (phase B obligations, no new hypothesis)

The committee agreed that these items must be Lean proofs. None of them is a hypothesis.

* Eq. (8) `Σ_{q∈S, q>U} 1/q ≪ U^{−1/6}` from H01's count. The marked-point Markov step at
  `τ_p/8`, the 1/16 cell average and the union over cells (lines 1917–1970).
* Markov at 1/4 and the union over `D^{O(1)}` cells for the three-quarter supply (lines 994–997).
* The elliptic split lemma. From H01 and H02 with CRT on `ZMod a`, the concrete `ecmTrial` splits
  a useful prime with probability `≥ exp(−(1/(2l)+o(1))t_X)/24`. The tree misses a useful prime
  with probability `≤ 2n e^{−64L_c}` (lines 1754–1808).
* Wiedemann `≥ 7/16` and the minimality of scalar Euclid for the concrete `wiedemann`
  (lines 2042–2084).
* E.5 from H10. The result is `≥ 1 − 2^{1−ω(a)} ≥ 1/2` on odd, composite, non-prime-power `a`.
* The screen cost `τ w_h` from the concrete elliptic caps. The per-tag expectation sums. The
  collapse to `c` by `Ledger.fineLedger.maximum` (step 1).
* The geometric tail per node, at most `2n+1` nodes, all-tape termination, measurability.

## How the committee lists merge

| This table | Astra fields | Carbon records | Fable rows |
|---|---|---|---|
| H01 | `smoothOrders` | 6 (part) | `H_smooth_order` |
| H02 | `curveMass` | 6 (Deuring part) | `H_prime_ideal_count` (renamed: curve models, not ideals) |
| H03 | `fieldAcceptance`, `finiteGaussian` | 1 | `H_lattice_gauss`, `H_survival` (input) |
| H04 | `rationalPopulation`, `pointMean`, `localMoments`, `badIncidence` | 2, 3 | `H_joint_yield`, `H_concentration`, `H_three_quarter` |
| H05 | search part of `pointMean` + H.4 contracts | 2 (quotas), 7 | (none; Fable folds it into `H_joint_yield`) |
| H06 | `centralTuples` | 4 (shape part) | (none) |
| H07 | `arrivalCover` | 4 (arrival part) | (none) |
| H08 | `probeCounts` | 5 | `H_probe_sep` |
| H09 | `integralLift` | 8 (height part) | (none) |
| H10 | `rootFibre` | 8 (fibre part) | `H_split_prob` |
| H11 | operational contracts (H.3, H.30–H.32, costs) | 7 (H.3) | `H_jacobi_cost`, `H_mult_cost` |
| proved | §13 kernel, eq. (8), Markov | Wiedemann, eq. (8) | `H_wiedemann` (here a proof, not a row) |
| `MultitapeRefinement` | `MultitapeRefinement` | `H_tm_transfer` | `H_tm_transfer` |

RH and Dirichlet GRH are provenance, not Lean arguments. RH enters H01. Dirichlet GRH enters H02,
H07 (first-band square classes) and, through [K], H04. The grh-lean theorems do not yet match
any row statement. Linking them is step 3 work (DESIGN.md §6).
