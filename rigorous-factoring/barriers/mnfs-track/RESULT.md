# MNFS track: can multiple number fields push T3 below 1.9230?

Builder note, 2026-11-28. Script: `floor_mnfs.py` (stdlib, about 80 s). Its output: `floor_output.txt`.

## Plain English

**Verdict: NO-GO for the pair.** The pair should not build a multiple-field (MNFS) variant now.

- Coppersmith's gain is real at the last descent step. With every other charge free, the step reaches 1.9019, which is below 1.9230.
- The gain disappears when we add back the charges that every old row pays. The private screen is the cause, not Astra's obstruction.
- The private screen costs each row `D + P(T)`, and `P(T)` is at least `(4/3)^{1/3} = 1.1006`. So the column exponent `D` must stay below about `c − 1.10`. At that small `D`, extra fields give almost nothing. The gain is 0.00004 at `D = 0.84`, and zero at `D = 0.80`.
- The honest floor with MNFS is **1.94637**. Without MNFS it is **1.94643**. Both are lower bounds: they give the chain, the bridges and the roughness check for free.
- Astra's obstruction is real (supplement §"Cancelling the old ideal", GAP (transfer)), but it does not bind. Removing it changes nothing in the sixth decimal.
- An MNFS variant could cross 1.9230 only if the private screen also became at least 11.4% cheaper (ECM term × 0.886). That condition is necessary, not sufficient.

## Model

Units: `L[x] = exp((x+o(1))Λ)`. One tier serves one rational request `p ≈ L[r]`. `k = L[δ]` algebraic fields share one rational form `G = QX − r₀Y` (the H.1 draws `F⁽ᵐ⁾ = F₀ + 2G·R_c⁽ᵐ⁾` on one environment).

- Each field has degree `κ·(log N/log log N)^{1/3}` and coefficients `M^{1+o(1)}`, because `log σ = o(log M)`. Sharing does not change the size of a norm.
- Rational loss `R = 1/(3κr)`. Algebraic loss `A = (1/κ + κe)/(3a)`, where `a` is the per-field cutoff and `L[e]` is the box width.
- Raw draws per success: `X = R + max(A − δ, 0)` (at least one field is smooth). Algebraic tests: `A`.
- Area: `2e − r ≥ X`. The parent congruence leaves `L[2e − r]` points.
- Columns: `D = max(r, a + δ, b_old)`. Rows: `L[D]`. Every row is a private old row (supplement l.475, "C+1 completed rows"; l.477, private root per row).
- Rows charged: tier `D + max(X, A)`; dependence `2D`; products and roots `35D/17` (l.2205); private screen and old near (formulas from §sweep-contact, (26)). The r15 sweep is `v_r ≤ c`. In r16 it is free (small-divisor race).
- Old near (single field, prescribed old ideal): `κ(b+j) + 2(1 + b/v_r)/κ + 3T² ≤ 6bj`, with `j = c − D` and `P(T) ≤ j`.

**Checks against the supplement.** The script solves (26) again and gets `c* = 1.996390458118`, the same as the supplement. With r16's proven reach bound `v_r ≤ (117/20)D` it gets 1.95536; r16 proves `≥ 1.955`. So the model matches the ledger's own floor arithmetic.

## Infima

| Row | Charges | Infimum of c | Binding rows at the optimum |
|---|---|---|---|
| (a) | one field, δ = 0, tier only | **1.9229994** = (64/9)^{1/3} | tier draws = dependence 2D (D = c/2) |
| (b) | k = L[δ] fields, global Coppersmith form | **1.9018836** = (92+26√13)^{1/3}/3 | 2e = D + A = 2D; δ = 0.125, κ = 1.402 |
| (b) | same, descent tier (box pays r, not D) | 1.9010629 | tier = 2D; r = 0.884 < D = 0.950 |
| (b+) | (b) + products and roots 35D/17 | 1.9105 (global), 1.9104 (descent) | products 35D/17 = tier; D = 0.928 |
| (c0) | δ = 0 + old near + private, v_r = ∞ | 1.9464277 | tier, old near, private screen |
| (c1) | MNFS on rational requests and at old near (obstruction ignored) | **1.9463663** | tier, old near, private screen; δ ≈ 0.008 |
| (c2) | MNFS on rational requests only (**obstruction imposed**) | **1.9463663** | same; D = 0.843, r = D, a = 0.835 |
| (c3) | c2 with the r15 sweep v_r ≤ c | 1.9963905 | tier, sweep, old near, private |
| (c4) | c2 + top-level MNFS, optimistic (private arrival term −δ, old cutoff D−δ, no test charge) | 1.9367106 | tier, old near, private |
| (c5) | tier + private screen only (old near free), MNFS | 1.9453742 | tier, private screen |
| closed form | GNFS tier + private screen only | 1.9454866 = p + 2(1+√13)/(9p²), p = (4/3)^{1/3} | tier, private |

The (c) rows are lower bounds for their architectures, because the chain, the bridges, entry, cleanup, probes and signs cost zero there. No (c) row reaches 1.9230. Even the optimistic top-level variant (c4) stays 0.014 above it.

All guards hold at both optima (point `A < 36κ/25`, joint `X < 25κ/12`, G.38 `eκ² > 6/5`, G.57 `1/κ³ < 15/4`).

**Why (b) descent is below Coppersmith.** In a descent step the box for request `p` pays only `r`. The `L[D]` rows come from the old field, and (b) does not charge them. This is not a better MNFS. When the rows are charged, the effect is gone (c).

## Obstruction analysis (task 2)

**Is it real? Yes.** See supplement §"Cancelling the old ideal and transferring its rational correction", paragraph **GAP (transfer)** (l.2465 today). An incoming good prime ideal of the old field needs its odd valuation cancelled *in that field*. A fresh field's root hit has probability `O(1/q)`, and no identity carries the valuation across fields. E.4 imposes parity per field. The current design respects this. The cleanup (21) is "in the same field" (l.3371). The old near step cancels an old-field ideal.

**Does it bind? No.** Under the obstruction, MNFS can act only on rational requests: the chain tiers and the bridge entries. That is Astra's "shared screening on one prescribed rational prime". It is the (c2) model above. Removing the obstruction (c1) gives the same number. The real block is that each of the `L[D]` private rows pays `D + P(T)`, so `D ≤ c − 1.1006`. Extra fields need `a = D − δ`, so they lower the algebraic cutoff. For `D ≲ 0.84` the loss in `a` cancels the gain in `δ` (script table "MNFS gain at fixed D").

**Cleanest architecture that avoids the obstruction.** Share one rational form across `L[δ]` fields only at rational-request steps: the chain tiers and the bridge entries. A cleanup of an entry in field m stays in field m, which is already how (21) works. Do the old near step and the private stages in the old field. This needs no transfer identity. Its floor is (c2) = **1.94637**, a gain of 0.00006. A top-level choice (each tree in one of V fields) also avoids the obstruction. Even with free private gains it stays at 1.9367 or more (c4).

## The missing lemma (task 3)

For the (c2) architecture the new input is:

> **Shared-environment union lemma.** Fix N, a rational request `p ∈ (L[r], L[r]^{1+o(1)}]`, and a rational-good environment `g₀ = (Q, r₀)` (the G.18 event). Draw `V = ⌈L[δ]⌉` independent H.1 coefficient vectors given `g₀`. Let `Z` count pairs `(P, m)` in the p-box with `−G(P)/p ∈ S_{L[r]}` and `0 < |F⁽ᵐ⁾(P)| ∈ S_{L[a]}`. Then `E[Z | g₀] ≥ μ = L[2e − r − R − A + δ − o(1)]` and `E[Z² | g₀] ≤ μ²(1 + o(1)) + V·S₁`. Here `S₁` is the single-field second moment of (25). Hence `Pr[Z > 0 | g₀] → 1` when `μ → ∞`. The cost, including failed tests, is `L[max(R + A − δ, A)]` evaluations.

**Does it follow from existing tools?** Yes, without new GRH, as far as I can see.

- The first moment is V copies of the single-field conditional mean given `g₀` (G.6, G.25), on the rational population of (23) (G.18, Dirichlet GRH, Younis/RH).
- Pairs with m ≠ m′ factor exactly, because the draws are independent given `g₀`. Pairs with m = m′ are the G.9 bound already used in (25).
- Ordinary tiers need no ideal-child control, because both sides are base-smooth. The guards hold at the new cutoff `a < b`.
- Probes for L[δ] fields use the Cureton–Thorner strip with `t* ∝ dδΛ`. The E.27 late columns grow by `L[δ] < L[D]`.
- No Dedekind GRH for a growing family is needed: the smoothness is integer smoothness of Gaussian-random values, not a prime-ideal count. The second moment has not been written out against KeyBreak's exact G.9 hypotheses.

The lemma is cheap, but it buys only 0.00006.

## What would make it GO

1. **A cheaper private screen.** Multiply the ECM term of `P(T)` by `λ < 0.886`, so `min P ≤ 1.015`. This is necessary for any MNFS variant to cross 1.9230 with v_r = ∞. A finite chain reach costs more. With δ = 0 no private price is enough, because the tier alone forces 1.9230. This is the batched-harvest lever (floor round 1128, Astra §3), and it now needs about 11.4%.
2. **Public rows (outside this track).** Rows that need no private screen would remove the coupling. Then MNFS plus the products row gives **1.9105** (single field: 1.9240). This needs a new E.5: a split with probability ≥ 1/2 from a dependency that contains public rows, with the private rows guaranteed to appear. It also needs the union lemma at `L[D]` distinct relations in one environment. I have not checked E.5 in [K, pp. 89–95]. Treat this as a question for the committee, not a plan.

## Verdict

**NO-GO** for the pair on MNFS as briefed. The exact reason: the private-screen row `D + P(T)`, with `P ≥ (4/3)^{1/3}`, caps the column exponent near 0.84. At that size the shared-rational gain is at most 0.0004. The honest floor is 1.94637, more than 0.023 above GNFS, with or without Astra's obstruction. Recheck MNFS only if a private-screen saving of at least 11.4% or a public-row E.5 is proved first.

```d2
direction: right
priv: "Private screen\nD + P(T), P ≥ 1.1006"
cols: "Column exponent D\n≤ c − 1.10 ≈ 0.84"
tier: "MNFS tier\ngain ≈ 0 at D ≤ 0.84"
floor: "Floor 1.9464\n(> 1.9230)"
priv -> cols: caps
cols -> tier: "a = D − δ"
tier -> floor
```
