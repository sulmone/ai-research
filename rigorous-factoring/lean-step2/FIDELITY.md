# Statement fidelity log (phase B, 2026-11-29)

A locally hosted open-weight reasoning model checked each changed Lean file
against an excerpt of the frozen supplement `supplement-c2.15463.tex`. It is a cheap first
pass, not an authority. My resolution of each flag follows its answer.

Excerpts used:
* controller: supplement lines 480–495, 1076–1084, 2145–2154 (fresh epochs, persistent trial
  division, verified recursion, the geometric-tail expectation), plus a one-line model note.
* epoch: supplement lines 400–421 and 1971–1994 (the caps of every capped stage).

All three asks finished on the first run (exit 0).

## Resolution of the flags

| File | Flag | Resolution |
|---|---|---|
| Main.lean | `main_r09` and `main_r09_of_epochs` claim halting almost surely; the paper claims all-tape termination. | True, and not a defect. The `main_r09` statement is frozen and is weaker than the paper here. All-tape termination is proved separately as `halts_every_tape` (no hypothesis). No change. |
| Main.lean | `main_r09` is conditional on H01–H11; the paper states it as proved. | By design: the bundle is the interface to the cited results. No change. |
| Main.lean | `epoch_cost` is a per-epoch bound; the excerpt states only the total. | Correct reading: the per-epoch bound is the input to the controller sum (`controller_cost`). The paper states it at lines 464–486. No change. |
| Main.lean | `cost_measurable`, `epoch_finiteRead`, `epoch_bounded`, `measurable_time`, `multitape_transfer`: UNCLEAR, not in the excerpt. | These are modelling obligations (DESIGN.md T2, T3, §1). The paper has no statement for them. No change. |
| Controller.lean | Many helpers marked MISMATCH as "infrastructure". | Not real mismatches: they have no paper counterpart. |
| Controller.lean | `drift`, `telescope`, the weights: a potential argument instead of the paper's geometric tail. | A different proof of the same conclusion. The statement of `controller_cost` is what matters; the model marks it MATCH. No change. |
| Controller.lean | `controller_cost` leaves `c` free. | By design: it is generic. `main_r09` uses it at `c = cR09`. No change. |
| Controller.lean | `correct`, `halts_every_tape`, `halts_ae`: MATCH. | — |
| EpochRead.lean | Every lemma MISMATCH: finite reads are not the caps the excerpt states. | Not a defect. Finite reads are the formal consequence of the caps ("every capped stage is total and reads finitely many bits", DESIGN.md §1). They are used only for measurability and boundedness. The caps themselves are written in Program.lean, which did not change. No change. |

No flag showed a real statement error. No Lean statement was changed because of this check.

My own check found one real statement error that the local model did not flag:
`controller_cost` was false for `c + η < 0` (PHASE-B.md F1). It is fixed.

## The new H11 fields (2026-11-29)

Excerpt: supplement lines 394–400, 1971–1976, 2022–2037, 2081–2084. Lean: the two fields
`shapeSize` and `entryCount`. Exit 0 on the first run.

* `shapeSize`: MATCH, with a caveat. The bound is in `bit a` (the cofactor of the epoch), not
  in `bit N`. Resolution: correct as written. The stage runs on the cofactor `a`, and every
  stage row uses `n = bit a` in the same way. Since `a ≤ N`, the two forms agree on every
  input the controller produces. No change.
* `entryCount`: MATCH (`exp(o(Λ))` as `∀ η > 0, ∀ᶠ a, … exp(η Λ)`).

Raw answer:

**`shapeSize`** — **MATCH** (with a caveat). The paper (lines 2026–2029) asserts "all numerical values have polynomial bit length"; Lean states the shape coordinates' bit length is bounded by `(bitLen a + 1)^k` for some k, i.e. polynomial bit length. Caveat: the paper's polynomial is in n = bit(N), while Lean's is in bitLen a (the cofactor); since bit a ≤ n this is a (mild) strengthening / formalization choice, not a contradiction.

**`entryCount`** — **MATCH**. The paper states s_A ≤ h·exp(o(Λ)) with h = C+1 (lines 2031–2035); Lean bounds the assembled matrix's entry count by (columnBound a + 1)·exp(η·Λ a) for every η > 0 eventually, which is exactly the formalization of exp(o(Λ)), with columnBound + 1 = C + 1 = h. The probe/public length hypotheses correspond to "with the enlarged caps."


## Raw answers

### Step2/Main.lean

**cost_measurable** — UNCLEAR. The excerpt never states measurability of cost; it is a technical prerequisite, not a claim in the excerpt.

**epoch_split** — MATCH (approximately). Excerpt: "constant conditional split probability per fresh epoch", "positive conditional probability per fresh epoch for every sufficiently large nonterminal input", "E.5 still gives conditional probability at least 1/2 at the first private gcd". Lean's `∃ p₀ > 0` with guards (odd, composite, non-prime-power, no perfect root) matches "sufficiently large nonterminal input"; the excerpt's 1/2 is the concrete value behind the generic `p₀`.

**epoch_cost** — UNCLEAR. The excerpt states the *overall* expected bound ("Summing the conditional geometric tail yields the claimed expectation", "The expected cost includes failed epochs"), not the per-fresh-epoch form `E[cost] ≤ exp((c+η)Λ a)` that Lean asserts; that per-epoch ledger statement is the (unstated) input to the geometric-tail sum.

**epoch_finiteRead** — UNCLEAR. The excerpt only says the kernel step "reads no private records"; bounded-prefix reads are not stated.

**epoch_bounded** — UNCLEAR. "Covering all tapes" in the excerpt refers to termination via persistent trial division, not to a per-epoch bill bound.

**main_r09_of_epochs** — MISMATCH (in strength) / partial MATCH. Correctness ("complete factorization"), measurability, and the `exp((c+η)Λ N)` expectation match; but the excerpt claims **all-tape termination** ("Persistent trial division and verified recursion prove all-tape termination"), while the Lean conclusion asserts only almost-sure halting (`∀ᵐ ω, Halts`).

**main_r09** — MISMATCH (in strength) / partial MATCH, same two reasons: (a) halting is only a.s. in Lean vs all-tape in the paper (`halts_every_tape` exists but is not in the conclusion); (b) the paper proves this unconditionally, Lean states it conditionally on the hypothesis bundle H01–H11 (with `epoch_split`/`epoch_cost` as `sorry`ed premises). Cost bound with `c = 21546302153/10^10` and `Λ(N) = (log N)^{1/3}(log log N)^{2/3}` matches the header.

**runFor_dependsOn** — UNCLEAR. Technical lemma about the multitape model; excerpt only describes the single-tape coin model in the header.

**measurable_time** — UNCLEAR. Purely technical; not stated in the excerpt.

**multitape_transfer** — UNCLEAR. Cost transfer to a multitape machine is not discussed in the excerpt.

**main_r09_multitape** — UNCLEAR. The excerpt's expected bound is for the coin-tape program; the leaderboard multitape model and its expected-time statement do not appear.

### Step2/Controller.lean

**Verdicts**

- `Inv`, `inv_splitHead`, `perfectRoot_dvd`, `ctrlStep_inv`, `ctrlRun_inv` — MISMATCH (infrastructure; excerpt states no invariant, only the headline claims).
- `correct` — **MATCH**: "complete factorization" on every tape (excerpt: "all-tape termination and the stated expected bound for complete factorization", "covering all tapes").
- `NodeOK`, `pot`, `nodeOK_fresh`, `split_ok`, `perfectRoot_spec`, `pot_cons`, `ctrlStep_pot` — MISMATCH (termination proof details; excerpt asserts the result, not the potential argument). The trial-divisor-advance case does correspond to the excerpt's "persistent trial divisor advances on failed epochs".
- `halts_every_tape` — **MATCH**: "covering all tapes".
- `halts_ae` — **MATCH** (a.e. version; weaker than but consistent with "covering all tapes").
- `ctrlStep_nil`, `ctrlRun_nodeOK`, `ctrlRun_le`, `ctrlRun_stop`, `ctrlRun_cost_mono`, `totalCost_eq_iSup` — MISMATCH (infrastructure).
- Countable/Measurable instances, `embed`, `slice_embed`, `stepT`, `ctrlStep_eq_stepT`, `stepT_dependsOn`, `Fstep`, `measurable_Fstep`, `ctrlRun_succ_eq` — MISMATCH (formalization scaffolding; consistent with the excerpt's preamble "step k reads disjoint sub-tape slice k", which the excerpt does not state as a claim).
- `mPast`, `mPast_le`, `mPast_mono`, `slice_le_mPast`, `measurable_Y` — MISMATCH (infrastructure).
- `indep_past`, `lintegral_step` — MISMATCH (independence of slices is in the excerpt only as a model description, not a claim).
- `cost_measurable_of_finiteRead` — MISMATCH (measurability is not claimed in the excerpt).
- `wR`, `gapR`, `Vp`, `two_log_sub_one_nonneg`, `wR_nonneg`, `gapR_nonneg`, `wR_split`, `wR_advance`, `wR_advance_big`, `gapR_le_wR` — MISMATCH: the excerpt derives the expectation by "summing the conditional geometric tail"; the Lean file explicitly uses a Lyapunov/supermartingale potential instead.
- `Verified`, `cBill`, `stepT_prime`, `stepT_root`, `stepT_trial`, `stepT_epoch` — MISMATCH (case analysis infrastructure; loosely echoes "verified recursion", "expected cost includes failed epochs").
- `Vp_cons`, `Vp_work`, `drift` — MISMATCH: excerpt's mechanism is a geometric tail; `drift` is a per-step supermartingale inequality (same conclusion, different stated method).
- `telescope` — MISMATCH (supporting lemma for `controller_cost`; again tail-vs-potential).
- `final_real` — MISMATCH (pure arithmetic helper; the excerpt's numeric constants 364796…/72934859…/61763103…/7/16 appear nowhere).
- `controlCharge_mono` — MISMATCH (infrastructure).
- `controller_cost` — **MATCH** in substance: eventually-constant positive split probability per fresh epoch for sufficiently large nonterminal inputs (`p₀`, for `¬ Prime`, `Odd`, `perfectRoot = none`), persistent trial division and verified recursion, yielding the expected-cost bound `exp((c+η)·Λ(N))` with `Λ(N)=(log N)^{1/3}(log log N)^{2/3}` and `c = 21546302153/10^10` (Lean leaves `c` a free variable, so the exact constants are not pinned). The specific probe-margin numbers and the "1/2 at first private gcd" bound in the excerpt are not stated in Lean.

### Step2/EpochRead.lean

**MISMATCH (all items, same reason):** The Lean file proves only *finite-readness* (each stage reads a bounded tape prefix, via `FiniteRead`). The excerpt proves something different: *caps and their consequences* — numeric search caps ($K_t$, $M_c$, $L_s$, $q_s$, $R_s$), per-request draw/opportunity quotas, admission coefficients, conditional exhaustion probabilities ($e^{-64L_c}$), and charge bounds ($\tau\sqrt{2x_m/(3\kappa)}$). The excerpt never asserts that any stage is finite-read; the Lean file never states any cap, quota, or probability. The excerpt's closest remark ("every attempt and every small-cutoff call is priced") concerns charges, not tape reads.

Per-theorem:

- `fr_ecmTrial` — MISMATCH (finite-read of elliptic trial vs. excerpt's split-tree caps/attempts).
- `fr_ecmTree` — MISMATCH (finite-read of ECM tree vs. excerpt's bounded split tree / exhaustion probabilities).
- `fr_privateScreen`, `fr_screenAll` — MISMATCH (finite-read vs. excerpt's private-screen caps, e.g. $R_s$ shape attempts).
- `fr_randVec`, `fr_observers`, `fr_wiedemann` — MISMATCH (finite-read vs. excerpt's raw rank draw quota $4096\,2^{u_D}(q_s+L_s)$).
- `band0` — MISMATCH/UNCLEAR (a bookkeeping index; no counterpart in excerpt).
- `fr_rawField`, `fr_acceptField`, `fr_probeSample`, `fr_drawShape`, `fr_topRequest`, `fr_assemble`, `fr_liftRoot` — MISMATCH (finite-read hypotheses extracted from H11-style contracts; excerpt states caps and probabilities, not read-boundedness).
- `fr_buildProbes`, `fr_descend`, `fr_collectRows` — MISMATCH (finite-read loops vs. excerpt's arrival caps and occurrence bounds).
- `fr_fastEpoch` (theorem **B1**) — MISMATCH. The Lean B1 says "the fine-grid epoch reads a bounded tape prefix at every cursor"; the excerpt establishes caps making stages *bounded in attempts/charges* (a prerequisite, arguably), but the theorem-level content (caps, quotas, probabilities, charges) is not what B1 states.

**UNCLEAR (meta-level):** The file's module docstring ("every capped stage ... is a finite-read program whenever the cited stages are") is loosely compatible in *spirit* with the excerpt's cap-setting, but no single Lean statement matches any claim in the excerpt.

