## Framing (the reduction that matters)

(33) requires `Pr(ℓS=1) ≤ K·Pr_Q(ℓU=1) + η/2` with `K = e^{(κ+o(1))Λ}`. Since `Pr(ℓS=1) ≤ 1`, a *sufficient* target for every heavy `ℓ` is

> **(T):** `Pr_Q(ℓU=1) ≥ e^{-(κ+o(1))Λ}·c₀` for some fixed `c₀>0`, OR `Pr(ℓS=1) ≤ η/2`.

This is the "sub-exponential suffices" observation, and it is stronger than it looks: we do **not** need cancellation / equidistribution of Liouville parity. We need only that the minority sign class is **not super-exponentially rare** (rate `< 0.0083`), or that we can **kill `Pr(ℓS=1)` by construction**. That reframing favors Paths 1–2 and almost kills Path 3.

---

### Path 2 — random-prescribed-ideal sampler + parity stability (STRONGEST)

**Statement.** Let `Q₀` be the ordinary-relation law; let `Q₁` prescribe one extra registry ideal `x`, `x` uniform in the registry, via a special-`q` lattice with the cofactor coprime to `x` (so `x` enters with odd exponent). Take `Q = ½Q₀ + ½Q₁`. Claim: for every heavy `ℓ` (`|supp ℓ| ≥ δD`), `Pr_Q(ℓU=1) ≥ ¼ e^{-(κ+o(1))Λ}` with `κ→0`.

**Mechanism.** If the `Q₁`-cofactor law equalled `Q₀`, then on the event `x∈supp ℓ` (probability `≥δ`) the flip is deterministic: `Pr_{Q₁}(ℓ=1 | x∈supp ℓ) = 1 − Pr_{Q₀}(ℓ=1)`, so the mixture gives exactly `½`. We need this only up to a sub-exponential `e^{κΛ}` slack, i.e. a *very loose* stability.

**First lemma (parity stability).** For registry ideals `x` and functionals `ℓ`,
`Pr_{Q₀}(ℓ-cofactor = b | value divisible by x, odd) = (1+o_sub(1))·Pr_{Q₀}(ℓ-cofactor = b)`, uniformly, where `o_sub` is `e^{o(Λ)}`-multiplicative. This is a correlation statement between the presence of one prime and the exponent-parity of other primes under smoothness — exactly the regime of the G.6/G.9 one- and two-prescribed-ideal counts, plus averaging over `x∈supp ℓ` to dilute adversarial `x`.

**Probability of rigorous proof in a week: ~12–15%.** **Barrier:** the stability lemma hides a *residual* parity barrier — proving the cofactor's `ℓ`-parity is uncorrelated with the `x`-prescription. Two-prescribed-ideal counts control pair correlations (second moment); they do **not** control the full joint parity law of `|supp ℓ|`-many columns. If a single column's presence can near-deterministically fix `ℓ`-parity (think `ℓ` ≈ Legendre direction of Lemma B's `ℓ_p`), stability fails for that `x`; averaging over `x` is the only escape and must be proved to beat the worst column. This is where it can collapse.

---

### Path 1 — design heavy functionals away (free partial kill, not a full solution)

**Statement.** Post-select the private row onto the *majority* total-Liouville-parity class. That class has probability `≥½` by definition (no equidistribution needed), costs a factor `≤2`, and makes `𝟏(S)` deterministic, so `Pr(𝟏S=1)=0` and (33) holds for `ℓ=𝟏` with any `K`.

**First lemma.** "An E.4 block admits majority-parity rejection sampling at `O(1)` overhead, and `𝟏(S)` is then constant" — immediate from Prop. C (the top pair contributes `2k≡0`).

**What inverse theorem remains.** Killing `𝟏` removes exactly one direction. Every *large-but-not-full* subset `ℓ` is still a Liouville-type parity over a sub-collection of primes. Fixing `S`'s parity on a codimension-`r` known subspace costs `~2^r`; killing the whole heavy cone is infeasible. So the remaining inverse theorem is still "generation of the heavy parity space," unchanged.

**Probability (as a complete fix): ~3%.** As a free preprocessing step feeding Path 2: useful, ~70%. **Barrier:** controls only `O(1)` directions, not the `e^{bΛ}`-dimensional heavy cone.

---

### Path 4 — weaken (33): random subfamily / spectral rank

**Statement.** Replace "every `ℓ`" by control of the *average* Fourier mass of `Q` plus a spectral-gap / expansion argument on the `F_2^D` Cayley structure, so that `span(U₁,…,U_m)` grows and captures `S` using only `E_ℓ`-type bounds.

**First lemma.** A second-eigenvalue bound: `max_{ℓ≠0} |Pr_Q(ℓU=1)−½|` controls span growth. But that maximum **is** the worst heavy functional — so a genuine average-only version needs `Pr(S∉W_m)` to be insensitive to the single worst direction, which requires `W_m^⊥` to be generic (a random-matrix/rank theorem for dependent heavy-tailed `F_2` rows).

**Probability: ~5%.** **Barrier:** this is literally the open rank step of rigorous NFS-DL (Lee–Venkatesan Conj. 7.82). (34)'s Markov step already *is* the averaged argument; the per-`ℓ` input is where the worst direction re-enters. No known expansion result tolerates the alignment of `S`'s bias with a structured sparse `U`-support.

---

### Path 3 — Liouville cancellation over smooth binary-form values

**Statement.** Show `Pr_Q(λ(|G(P)|)λ_K((a−bα)) = −1) ≥ e^{-(κ+o(1))Λ}` for smooth relations of a fixed NFS field. Even a *trivial* non-degeneracy (`|Σλ| ≤ (1−e^{-κΛ})·count`) suffices.

**First lemma.** Fouvry–Tenenbaum / Hildebrand give cancellation of `λ`,`μ` over `y`-smooth **integers** (and fixed-degree polynomial values). Needed extension: smooth **values of a binary form of degree `d→∞`** on a lattice (special-`q`), which does not exist.

**Probability: ~1–2%.** **Barrier:** degree `d→∞` and growing field. Type-I/Type-II (Friedlander–Iwaniec, Harman) bilinear structure needs a serviceable factorization of the relation variable; the algebraic-norm side of a growing-degree field gives no usable Type-II range uniformly. This is the pure parity barrier and sieves do not cross it here. (Note: the Bonferroni "exactly one odd column ⇒ prime×square" obstruction in the note is about *that* route, not about (T), but the degree-growth barrier is fatal either way.)

---

## Ranking

**2 > 1 > 4 > 3.** Path 2 is the only one with a plausible route to `κ`-small for the *whole* heavy cone, and the loose `e^{κΛ}`-slack genuinely helps. Path 1 is free and should be composed with Path 2 (kill `𝟏` exactly, balance the rest by mixing). Path 4 restates the open rank problem. Path 3 is blocked by degree growth.

## Verdict

**PATH — thin, with a single decisive milestone that may also expose a BLOCK.**

Concrete path: **Path 1 ∘ Path 2** — majority-parity post-selection (free) to pin `𝟏`, then the `½Q₀+½Q₁` random-prescribed-ideal mixture to balance all heavy `ℓ` to probability `≥¼·e^{-κΛ}`.

**First milestone (decisive, ~2–3 days of real work):** prove the **parity-stability lemma** in its loosest useful form from the existing G.6/G.9 counts: for heavy `ℓ`, `E_{x∈supp ℓ}[Pr_{Q₁(x)}(ℓU=1)] ≥ ¼ − e^{-cΛ}`, via the second-moment (two-prescribed-ideal) estimate and averaging over `x`. If the averaging provably beats the worst column, the gap closes at `κ=0` (floor 1.9105, MNFS). If a single column can fix `ℓ`-parity and averaging cannot dilute it, the path **collapses to BLOCKED** and confirms the parity barrier is intrinsic. Either outcome is a clean, checkable resolution within a week.

Honest odds the milestone *succeeds*: ~15%. Odds it produces a *definitive* go/no-go: ~70%.

---

## Next steps

1. **Formalize the stability lemma against the exact G.9 hypotheses** (not the sketch). *Payoff:* either closes `κ=0` for heavy `ℓ` or pinpoints the obstruction. *Milestone:* a written statement `Pr_{Q₁(x)}(ℓU=1) = Pr_{Q₀}(ℓ-cofactor=¬ℓ(x)) + e^{o(Λ)}`-error, checked term-by-term against (G.6),(G.9),(G.25).

2. **Stress-test the averaging-over-`x` step on the Legendre directions `ℓ_p`** (Lemma 5), the known adversarial family. *Payoff:* decides whether `x`-averaging beats a parity-fixing column — the crux. *Milestone:* a numeric/symbolic check that `E_x` dilution exceeds the worst single-column bias for `ℓ=ℓ_p` on a toy field.

3. **Add the majority-parity rejection step to `leverB.py`'s cost model** and confirm the `O(1)` overhead does not perturb the binding rows `35D/17`. *Payoff:* verifies Path 1 is truly free before investing in Path 2. *Milestone:* re-run reproduces `f(0)=1.9105179` with the rejection factor folded in.