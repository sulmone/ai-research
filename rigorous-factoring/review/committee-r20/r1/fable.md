## (1) Do the Younis and F4 audits close the red‑team caveats?

**Younis (6)/(7) — yes, resolved.** Fable's Finding 1 was that the *trivial* size of the finite product, `log|ζ(3/5+it,y)| ≍ y^{2/5}/log y = exp(0.3 t_X)/t_X ≫ log X`, sits on the wrong side of (7), so (7) can only be a cancellation estimate asserted without replay. `rb-younis-6` supplies exactly that estimate: it bounds the finite von‑Mangoldt sum via Younis Lemma 2.3, with the worst term `y^{2/5}/T`. Since `T=X^{1/20}=exp((1/20)log X)` and `0.3 t_X = o(log X)`, this term →0, so no near‑resonant `t∈[X^{1/20},X]` escapes — the trivial bound is never used. Mean square `O(X^{-13/50})` is stronger than the `O(X^{-1/5})` consumed. This retires F1 and Fable‑1. **Affected constants: all of r08–r14 (2.169→1.998) — now sound.**

**F4 (23)–(25) — yes, but only the single same‑field cleanup.** `rb-f4-moments` proves the fixed‑`p`, fixed‑`q` moments with entry margin **0.12533** and cleanup **0.02990**, deriving `C=C'=24`, `A=(j_old+10)^3`, and charging `pq` in the population. This closes Opus‑F4 and Fable‑2 **for §fixed‑p‑child (one entry + one cleanup, the r14/1.998 step).** It does **not** cover the multi‑level machinery below.

**F5/CT** is a Lean theorem (replayed, standard axioms); the `[CT] Hexagon 2610.00200v2` identifier is a citation error to fix. F2/F3 are cosmetic.

## (2) Uncharged / non‑uniform in r15–r20; binding row

The caveats r15–r20 inherit are **not** the ones the two audits addressed. The new load‑bearing device, appearing first in §one‑bank (r18, ν=22) and carrying everything down to r20, is the **"Propagating bad ideal mass from the base" recurrence** over a *same‑field ideal descent of ν levels*:
`δ_i ≤ D^{O(1)}(δ_{next}+D^{-3A/2}+e^{-Ω(Λ)})`, iterated ν=119 times with `A=(j_old+ν+10)^3`.

This chains the F4 estimates across 119 correlated levels of one field draw via pass‑through profiles `W_q=q^{γ-1}`. **No audit covers it.** `rb-f4-moments` proves a *single* cleanup and explicitly brackets the extension off: "An arbitrary family with growing rational tier count would require its own uniformity argument." Opus red‑teamed only r03–r14; Fable only r05–r14. So the per‑level constants `C'` (the audit's `16+4s`, raised to `28` in §eleven‑banks), the `g<sy`, `8yb>2a` preconditions, the `D^{O(ν)}` accumulation vs `D^{-3A/2}`, and the simultaneous‑coverage union over 100+ tiers / up to 252 fields on one old draw are asserted and ledger‑checked but **analytically un‑refereed** exactly where F4 warned. Within a fixed program ν is finite (so `A log D=o(Λ)` is fine), but the *uniformity of the recurrence constants across the 119 varying boxes* is the open point.

The MNFS certificate is consistent but irrelevant to the upper bound: it is a *floor* on model charges (excludes ≤1.923; traps the relaxed infimum in `[1.946366259242, …]`). r20's 1.946427657… sits above that floor, as it must; feasibility of the upper bound still rests on the un‑audited supply argument.

**Binding row (recomputed).** By construction `J=C_20−b−2ξ`, so every auxiliary raw search equals `b+J+2ξ = C_20 = 1.946427657089792817269` exactly; private screening is `C_20 − 2.672×10⁻²²`. Thus the raw price is *defined* to be the budget — the real content of the binding row is the **area surplus ≥ 3ξ (net ≈ 1.0000766 ξ at cleanup 20) and the mean ≥ D^{6A}** holding simultaneously at all 119 descent levels. That is precisely the un‑audited recurrence. **The binding row's correctness = the open gap.**

## (3) Verdict for 1.946428: **GAP (exact)**

Not FLAWED: no step is shown false, the two named audits are valid, the CT strip and the exclusion certificate check out, and the arithmetic/ledger is internally consistent. But the gain from 1.998 to 1.946428 is carried entirely by the ν=119 same‑field bad‑mass recurrence (plus the stacked‑bank uniformity of r15–r17), which is unaudited and un‑red‑teamed and lies in the exact regime F4 declined to certify. So 1.946428 is **not established** on the present evidence.

**Lowest c I would call ESTABLISHED: 999/500 = 1.998 (r14).** It is the deepest round that is (a) red‑teamed with no FATAL (Opus) and (b) whose sole load‑bearing novelty is now a *proved* lemma (F4, single same‑field cleanup) resting on *proved* (6) and the Lean CT strip. Everything strictly below 1.998 adds un‑refereed descent/bank uniformity.

Do **not** headline release 2.0 with 1.946428. You may headline **1.998, conditional on RH, Dirichlet GRH, KeyBreak, CT and Younis**, and state 1.946428 as "pending audit of the multi‑level same‑field descent."

## Next steps
1. **Commission a dedicated audit of the §one‑bank/§bank‑floor "base‑to‑top" bad‑mass recurrence** (the ν‑level analogue of F4), checking the per‑level `C'`, the `D^{O(ν)}` vs `D^{-3A/2}` accounting, and the `g<sy`, `8yb>2a` preconditions over all 119 r20 boxes. *Payoff:* directly promotes or breaks 1.946428. *First milestone:* confirm a single clean statement "(23)–(25) + pass‑through ⇒ δ_in ≪ D^{-A}" with explicit uniform constants, replayed on the r20 geometry.
2. **Red‑team r15–r17 (stacked/eleven banks) end‑to‑end**, focusing on the single‑old‑field coverage union over 100+ tiers and ≤252 fields. *Payoff:* an intermediate established rung (e.g. 1.9554) even if the deep descent stalls. *Milestone:* verified simultaneous‑supply lemma independent of bank count.
3. **Fix the `[CT]` identifier** to the actual Lean‑backed Cureton–Thorner reference and re‑pin the SHA/axiom list in the frozen supplement. *Payoff:* removes the one concrete citation defect Opus flagged. *Milestone:* arXiv/Hexagon id matches the `15f9d0d3` theorem on both machines.