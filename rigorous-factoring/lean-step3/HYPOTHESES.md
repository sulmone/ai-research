# Step 3 hypothesis table: r44 (FROZEN, phase A, 2026-11-29)

The Lean structures are in [`Step3/Hypotheses.lean`](Step3/Hypotheses.lean). The main theorem
`Step3.Main.main_r44` takes one bundle `Bundle S`. The multitape corollary also takes
`MultitapeRefinement`.

Sources: `[S]` = `frozen/supplement-r44.tex` (line numbers), `[P]` = `paper-t3/paper.tex`,
`[K, p. N]` = KeyBreak primary, `r09` = `../lean-step2/HYPOTHESES.md`.

Paper premises ([P] §3): A1 = RH and Dirichlet GRH; A2 = corrected KeyBreak estimates,
including guard (29); S1 = Cureton–Thorner strip (claimed unconditional); S2 = Younis (under
A1). Each row below names the premise it rests on.

**Size.** 14 rows: 2 closed number theory, 10 stage laws, 1 contract row, plus
`MultitapeRefinement`. Against r09 (11 rows): four rows verbatim (H01, H02, H04, H08);
five rows changed (H03 → H03′, H05, H06 → H06′, H07 → H07′, H09: proper divisor required on split); r09 H10 removed (now a proof
obligation); 3 rows new (H12, H13, H14); H11 adapted.

## Rules (as in r09)

1. No hypothesis mentions `fastEpoch`, `factorR44`, `collectRows`, `screenSide`, `ctrlRun`,
   `totalCost`, `expectedCost`, `c44`, `Round44.cap` or `rowVal`. PHASE-A.md records the
   `grep`. `MultitapeRefinement` mentions `output` and `totalCost` by design.
2. A stage hypothesis speaks about one call of one stage or about one stage law.
3. H01 and H02 are closed number theory. They contain no program symbol.
4. Asymptotics use `∀ η > 0, ∀ᶠ a in atTop`. Every moving index is inside `∀ᶠ`.
5. Stage coefficients use the ledger's own row values and parameters (`Round44.b`,
   `Round44.offset`, `pendingCoef`), never the cap (r09 rule 5, DESIGN T15).
6. Stage laws about cited stages quantify over field draws only (`IsDraw S a F`).
   H06′ and H07′ speak about the **concrete** private draw `drawShape`.

## Existential paper objects (each has a supplier row and a user row)

| Object | Meaning | Supplied by | Used by |
|---|---|---|---|
| `good F p` | good old parent (G.40–G.55) | H04 | H05 (and the `G` of H06′, in the proof) |
| `classes`, `detects` | probe classes (E.2, H.23) | H08 | H09 |
| `valid a F r` | verified row (H.5, H.21) | H11 `rowSound` | H09 |
| `covers a F bank` | the bank covers the fixed numerical demands (shared base) | **H14** | H05 |

## A. Closed number theory

| # | Lean | Statement | Source | Premise | Change vs r09 |
|---|---|---|---|---|---|
| H01 | `SmoothOrders l` at `l = Round44.scalar = .707107` | Estimate (6): one exceptional set `S` with `O(X^{5/6})` per cell; every other prime `p ∈ (X, 2X]` has `≥ √p·exp(−(1/(2l)+η)t_X)` integers `h ∈ (p+2, p+√p/2)`, `h ≡ 2 (4)`, that are `exp(l t_X)`-smooth. | [P] §8.1 and App. A; [S] lines 1633–1821 (r09 numbering); used by the r44 lower harvests "since `2lt' > 1`" (line 11701) and the public top | A1 (+ S2) | verbatim; only `l` changes (r09: step-1 scalar) |
| H02 | `CurveMass` | `≥ c p^{3/2}/(log p)²` nonsingular models with `p + 1 − t` points, uniform in `0 < |t| < √p/2`. | Deuring; `L(1,χ) ≫ 1/log log` | A1 | verbatim |

## B. Stage laws

| # | Lean | Statement | Source | Premise | Consumed by | Change vs r09 / risk |
|---|---|---|---|---|---|---|
| H03′ | `FieldLaw29 S` (amended 2.1.0) | (i) The original draw passes acceptance **and guard (29)**, or exits with a factor, with probability `≥ p₀`. (ii) One single query: at most three distinct primes `B < q ≤ Y₁` with `∏q ≤ Y₁²Y₂`, each at a unit point. Given the environment and (29), all divisibilities hold with probability `≤ C^k/∏q` times the environment mass, plus `C Y₁²Y₂ e^{−n^{10}}`. | lines 4991–5045 (guard (29), single-query count, CRT, "conditional TV cost `O(Y₁²Y₂e^{−n^{10}})`"); [K, pp. 104–110, 123, 126–127]; audits rb-guard29, rb-guard29-recheck | A2 (guard-29 form) | `epoch_split` (favourable field; marked-point count) | **changed**: r09 H03 had one prime and error `Y³`. Risk: the paper allows a repeated parent of rank two; H03′ takes distinct primes only. |
| H04 | `GoodSupply S good` | Expected bad fraction of every complete cell is `≤ ε(a)` with `#cells·ε → 0`. | lines 11694–11697 ("at least three quarters ... good old parents"); G.40–G.55 [K, pp. 105–125] | A2 | `epoch_split` (Markov 1/4, union) | verbatim, over r44 cells |
| H05 | `GoodRequest S good covers` (amended 2.1.0) | Given a covering bank, one top request at a good prime of an occupied band fails with probability `≤ 1/(4K)`. | lines 11853–11860, 12215–12218; [K, pp. 128–136, 140–144] | A2 | `epoch_split` (rows) | **changed**: takes the bank and `covers`. Same risk as r09 H05 (coarsest row). |
| H06′ | `RectShapes` | On a hard odd composite non-prime-power, for every prime set `G` holding `≥ 43/64` of every cell, one private draw recovers a pair whose coordinates have the counted patterns from `G` (squarefree, exactly `k_{ji}` primes per occupied band, terminal product `≤ 2^{L_{jm}}`) with probability `≥ 1/P′`. | lines 11694–11742 (character sums, `1/(2I)`, `P′`), 11964–11988 (§48 allocations), 11891–11921 (unique recovery); [K, H.18–H.20, pp. 134–136]; [R] Sect. 5 | A1 (Dirichlet GRH), A2 | `epoch_split` | **changed**: r09 H06 was about a cited sampler with "at least `k_h`". Here the sampler is concrete, the counts are exact, two sides differ, and `G` needs `43/64` (DESIGN T10). |
| H07′ | `PrefixArrivals S` | On hard inputs, `R_s` × P[one draw has certified the prefix of test `t`] `≤ exp((b + pending_t + η)Λ)`, for every harvest, timer and admission test. | (116), lines 11768–11782, 12008–12016 (rectangle count `⌊X₁/D₁⌋⌊X₂/D₂⌋`, `(Σ1/p)^k/k!`); [R] Sects. 4–6 | none beyond Mertens-type counts | `epoch_split` (overflow `o(1)` by Markov) | **changed**: r09 H07 fed the cost. Here the caps bound the cost, and H07′ only shows the caps rarely overflow. |
| H08 | `ProbeSupply S classes detects` | r09 verbatim. | lines 1028–1066 (r09 numbering); [CT]; [K, pp. 87–89, 136–138] | S1, A2 | `epoch_split` | verbatim |
| H09 | `Backend S classes detects valid` (amended 2.1.0) | r09 verbatim, except that a split exit must carry a proper divisor. | [K, pp. 90–96, 135–142]; [R] §9 | A2 | `epoch_split` | changed: proper divisor required on split |
| H12 | `SmallBatch S` | On a composite non-prime-power with a prime divisor `≤ y`, one H.3 batch returns a proper divisor with probability `≥ p₀`. | (115), lines 11665–11676; §32 individual-prime H.3; [K, H.3, pp. 129–132] | A2 | `epoch_split` (non-hard inputs) | **new** |
| H13 | `TimedCall S` | Eventually, for each side and every residual `2 ≤ x ≤ 2^{L_{jm}}`, one slice of `2^{⌈1.94326·u_j·d bit(n)/κ⌉}` steps of the frozen r42 program returns the factorization of `x` with probability `≥ 1/2`. | (119), lines 12018–12034; (36), lines 5598–5614 (finite initial segment, monotonicity, Markov); r42 theorem §47 at `7773/4000 < 1.94326` | the r42 theorem (A1, A2, S1, S2) | `epoch_split` (both timers pass within `n` slices) | **new**. The two-timer stage law. Risk 1 of DESIGN §7. |
| H14 | `BankCover S covers` (amended 2.1.0) | The bank setup covers the fixed numerical demands (or exits with a factor) with probability `≥ 1 − ε(a)`, `ε → 0`. | lines 11848–11851 ("failure at most `B(v)2^{−n} = o(1)`"), 12213 ("fixed-prime coverage union precedes the private draws"); one-bank geometry (28) | A2 | `epoch_split` | **new**. The shared-base stage law. |

r09 H10 (`RootFibre`) is not a hypothesis here. The r44 draw is concrete, so the E.5 fibre
law is the theorem `Main.rootFibre_draw` (phase B; DESIGN §2).

## C. Stage contracts

| # | Lean | Content | Source | Change vs r09 |
|---|---|---|---|---|
| H11 | `StageContracts S valid` | `acceptSame`, `rowSound`, `assembleShape`, `columnCoef` (`C_col` coefficient `b`), `confidence` (polynomial; misses vanish), **`probePoly`** (`Q_pr` polynomial), **`assembleSparse`** (polynomially many entries per row), **`rootModuli`** (`Y₂ ≤ Y₁ ≤ a`; `log Y₁²Y₂ ≤ ((2+r)x + η) log M`), per-call bills `costBatch` (row 12), `costField` (row 4), `costBank` (rows 4, 20–97), `costProbe` (row 8), `costRequest` (rows 0–3, 13, 14, 20–97, per request), `costAssemble` (rows 5, 9, 10), `costLift` (row 7), **`costSlice`** (a slice of `T` steps charges `≤ T`), `finiteRead`, `finite` | lines 11787–11798, 12036–12052; [K, pp. 128–144] | adapted: `shapeRoot`, `passSound`, `passComplete` removed (concrete now); five fields added. `probePoly` and `assembleSparse` are also missing in r09 (DESIGN T11). |

## D. Multitape cost transfer

| Lean | Statement | Source | Change |
|---|---|---|---|
| `MultitapeRefinement E` | One machine, one measure-preserving coin coupling, one polynomial: on every halting tape the machine halts within `c(n+1)^k(1 + cost)` steps with the output. | [P] §2 "Machine", risk 2 | verbatim |

## Amendment (release 2.1.0): factor exits must be proper

A review found that H14 counted a bank exit `.split 1` as success, and that H12 let the small
batch return `some 1` on hard inputs. Either could end the epoch without a proper divisor while
the hypotheses still counted it as a success. The fix, approved by Diana Sulmone:

* **Program.** `fastEpoch` now passes every exit through `properExit`: a claimed factor `u`
  is kept only if `1 < u < a` and `u ∣ a`. A small-batch output that is not proper no longer
  ends the epoch; the epoch goes on to the field draw. The filter adds no charge. Continuing after an improper batch
  result can incur further stage costs.
* **Lean rules out both trivial exits.** `Main.fastEpoch_exit_proper`: on every tape and from
  every cursor, `fastEpoch` returns `none` or a proper divisor. `Main.fastEpoch_not_one`: it
  never returns `some 1`. Both use only the three standard axioms.
* **Hypotheses.** Every stage exit that the split argument counts as a success now requires a
  proper divisor: H03′(i) (`AcceptedWith29`, `.split u`), H05 (a split exit with a divisor that
  is not proper counts as a failure), H09 (`.split u` branch of the backend), H14 (`.split u`).
  H12 already counted only proper divisors and is unchanged. The concrete private draw returns
  `.split g` only when `1 < g < a` and `g = gcd(·, a)`, so it needs no change.
* Every other row is unchanged.

## Caveats for reviewers

* **H03′ (distinct primes).** H03′(ii) covers queries with at most three **distinct** primes.
  The paper also allows a repeated parent of rank two at one prime. Phase B must check whether
  `epoch_split` needs that case.
* **H06′ (43/64).** `G` must hold at least `43/64` of every complete cell (r09 used 1/2). The
  supplier rows (H04, H14) must be shown to deliver it, against KeyBreak.
* **H13 (the r42 result).** H13 assumes the success law of a time slice of the frozen r42
  program, that is, the r42 running-time theorem at `1.94326`. It is the heaviest premise. A
  full chain needs an r42 interface (and an r22 one below it).
* **H05 (1/(4K)).** The failure bound `1/(4K)` per top request is our reading of KeyBreak's
  request bounds ([K, pp. 128–136, 140–144]). It has not been confirmed against the source and
  may be stronger than it.

## What is proved, not assumed

Proved now (standard axioms): `correct`, `halts_every_tape`, `halts_ae` (no hypothesis);
`epoch_cost` from `epoch_cost_tape`; `charges_le_cap`, `rowVal_le_c44`, `c44_eq_cap` (from
the kernel-checked `Round44.roundMaximum`); `grid_matches_ledger`; the vacuity lemmas.

Phase-B obligations (no new hypothesis): the E.5 fibre law of the concrete draw; Markov from
H07′ to `o(1)` overflow; `n` slices from H13 (`2^{−n}` exhaustion, union over `2R_s` calls);
the hardness facts `ω(N)/d ≤ 1/z_m + o(1)` and `(I−1)2^{−K} = o(1)` (ledger guard
`3P/κ − 1/z_m > 2`, `privateGuards`); the unique rectangle recovery; eq. (8) and the
elliptic split lemma from H01–H02 (as r09); Wiedemann 7/16; the per-tape cost bound from the
caps and the ledger.
