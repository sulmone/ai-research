# Final Referee Report — release 2.0 (full paper)

## (a) Verdict

This remains an extraordinary claim — a conditional-but-rigorous L_N[1/3, 1.9431417] for complete factorization, matching the GNFS heuristic to two decimals and sitting 0.0201 above the paper's own (64/9)^{1/3} barrier — assembled by AI in ~40 margin-shaving rounds and reviewed only by AI. On this maximum-effort pass I found **no error I can confirm as FATAL**, and I can report one concrete positive result: having recomputed the disputed step myself, the recorded FATAL objection against estimate (6) (Carbon's "wrong sign") appears to be a **misdiagnosis** — the contour shift to ℜs = 3/5 contributes an x^{−6/5} factor that dominates the kernel's ∫|K_δ|² = Θ(δ⁻¹) = Θ(X^{1/2}), giving mean square ≲ X^{−0.66}, comfortably inside the claimed X^{−13/50}, with large slack. That said, (6) is **not established**: it rests on Younis-type inputs (bound (7); the long-window lower bound A_∆ ≥ r_X) and a uniformity-over-almost-all-primes claim that neither I nor any human has verified — so the new independent check and the alternative proof avoiding Younis are exactly the right next steps. The result's honest status is: conditional on A1, A2, **estimate (6)**, the **multitape refinement**, S1 (a surprisingly strong unconditional claim), guard (29), and several correlation/uniformity arguments resolved by AI audit only, with sub-r22 gains of 10⁻⁵–10⁻⁷ living outside any analyzed barrier. The lowest rung I will personally certify (granting the unrefereed A2) is **r03 = 7/3 ≈ 2.3333** (long probes; needs neither S1 nor (6)); granting S1, **r07 = 2.2483550**. Everything at or below 2.248 inherits (6). For an openly labelled, AI-produced, unrefereed preprint the disclosures are now adequate; it is publishable as such, not as an established theorem.

## (b) Findings table

No finding is confirmed FATAL. The recorded FATAL (Carbon, estimate (6)) is, on my computation, incorrect; see Finding 1.

| # | Location | Issue | Severity |
|---|----------|-------|----------|
| 1 | §8.1, estimate (6) | New half-Hasse smooth-order transfer, presented PROVED. Mean-square step is sound on my check (contour shift beats the kernel). Load-bearing, **unverified**: bound (7) via Younis Lemma 2.3 uniformly to ℜs=3/5; long-window A_∆≥r_X via Younis Thm 1.3; uniformity of o(1) over p∉S and dyadic cells; step-4 prime-centre conversion. | **GAP (critical)** |
| 2 | §3 (S1), §7.2 | "Unconditional ζ_F(s)≠0 for ℜs>31/32, all F." A field-uniform unconditional strip excludes Siegel zeros β>31/32 for all number fields — far beyond known results; likely stronger than what "quasi-RH" [49] proves. Lean replay now disclosed as **partial** (3 of 5,510 modules not stock-checked). De facto premise. | **GAP (critical)** |
| 3 | §§18–20 | Same-field bad-mass recurrence over ν≤119 **correlated** levels of one field draw; "truncation keeps the recurrence linear" resolved by AI audit [23] only. | **GAP** |
| 4 | §§15–17 | Stacked-bank uniformity across up to 252 banks; AI-audit-only resolution [23]. | **GAP** |
| 5 | §3 (A2), §19 | Guard (29) replaces KeyBreak's Y₁³ by Y₁²Y₂ *inside* the unrefereed proof (pp.109,123,126); AI-audit-only [24]. Affects r19(right)–r44. | **GAP** |
| 6 | §24.1 (r41) | **New.** The mechanism by which the recovery branch's amortized cost is strictly below r22's 1.94571 (so that r41 = 1.94570) is not exhibited in the paper; the gain is 10⁻⁵ and the recovery itself calls r22. | **GAP** |
| 7 | §2, §29 (Lean) | Multitape refinement asserted at paper level only; Lean interface leaves seven cost lemmas unproved. Now cited in Thms 1–2. | **GAP (disclosed)** |
| 8 | §3 (A2) | Entire descent rests on unrefereed KeyBreak (~30 analytic lemmas G.6–G.55); AI-only, three errata found. | **GAP (disclosed premise)** |
| 9 | §7.4, §17 | r06 diagonal (Σ E(f_P−d_P)²≤5µ) and moments (23)–(25): plausible second-moment bookkeeping, unverified. | **MINOR** |
| 10 | §4 | Multitape refinement is a genuine *assumption* but appears only as a parenthetical "the proof uses…", not in the "Assume" clause. | **MINOR** |
| 11 | §§25–26 | Floor/barrier scripts explicitly do **not** model r41–r44; so the headline has no proven model-barrier beneath it that covers its own devices. Disclosed. | **MINOR (context)** |
| 12 | §6.5 (r04) | Exposition gaps (Toom–Cook denominators; expanded-operand reduction). Repaired/cited; no coefficient changes. | **MINOR** |
| 13 | throughout | "ESTABLISHED/established" used for AI-audit/committee outcomes; disclosed, but the verb systematically overstates epistemic status. | **MINOR (disclosed)** |
| 14 | §24, §28.12 | r41–r44 margins 8.4·10⁻⁸ etc. depend on uniformity of inherited o(1); recompute [18] checks arithmetic only. | **MINOR/GAP (disclosed)** |

## (c) For each GAP: closing statement and check type

- **1 (estimate 6):** Needs a human analytic-number-theorist to confirm (i) Younis Lemma 2.3 yields |ζ′/ζ(s,y)| ≪ ε log X *uniformly* for 3/5 ≤ ℜs ≤ 1, X^{1/20} ≤ |t| ≤ X under RH (→ bound (7)); (ii) Younis Thm 1.3 (θ=7/10) gives A_∆(x) ≥ r_X uniformly on [X,3X]; (iii) all o(1) are uniform over p∉S and dyadic cells. **Human check** (the independent reviewer's new verification and Younis-free alternative are the ideal input). I have verified the Mellin/mean-square step myself; that part is sound.
- **2 (S1):** Quote [49] Thm 1.1 verbatim and confirm it literally asserts a zero-free *strip* ℜs>31/32 for *every* F unconditionally (not a density/average/exceptional-set statement), and that the probe fields L′=K(√γ) of growing degree 2d are covered uniformly. **Human check against [49]**, plus a statement that the Lean replay is complete with no `sorry` on the exact theorem used. If [49] is weaker, r05+ lose short probes → fall back to r03.
- **3,4 (recurrence / stacked banks):** Re-derive, independently of [23], that conditioning on one field draw across ν levels keeps δ_i ≤ D^{O(1)}(δ_{i+1}+…) valid against the correlated bad-child indicator, and that the 252-bank union bound is o(1). **Human check** (or a formal proof of the recurrence lemma).
- **5 (guard 29):** Verify against KeyBreak pp.109/123/126 that at most one child (<Y₂) and two parents (<Y₁) enter any query, so Y₁²Y₂ suffices. **Human check against the KeyBreak manuscript** (requires A2's source).
- **6 (r41 amortization):** Exhibit the recovery-branch cost c_rec and prove c_rec ≤ 1.945700 < 1.94571, i.e., show explicitly why calling r22 inside recovery (gated at α_N) does not re-import r22's full coefficient. **Author edit + referee check**; possibly a **formal/exact-arithmetic** check of (111)–(112).
- **7 (multitape):** Write the reduction of each step (lattice reduction, Wiedemann, ECM, sort/merge) to the multitape model with exp(o(Λ)) overhead, or discharge the seven Lean lemmas. **Formal check** (Lean interface already scaffolded).
- **8 (A2):** Referee the KeyBreak manuscript. **Human check.**

## (d) Prioritised concrete edits for 2.0.1

1. **Theorem 1 & 2 hypothesis clause (highest priority).** Separate a *claimed theorem* from an *assumption*. Replace the parenthetical with: *"Assume A1, A2, and the multitape refinement of §2. The proof also uses estimate (6) of §8 (a new paper proof, §8.1) and the supporting theorems S1, S2."* The multitape refinement is not proven and must sit in "Assume," not in "the proof uses."
2. **§8.1, resolve the (6) sign dispute in-text** rather than by "other reviews recompute as written." Add one sentence: *"Moving the contour to ℜs=3/5 contributes x^{−6/5}, which dominates ∫|K_δ|² = Θ(δ⁻¹); the net bound is ≲ X^{−0.66}, so the +1/2 from the kernel does not reverse the sign."* This answers the standing FATAL rating head-on and relocates the genuine risk to bound (7).
3. **§3 (S1).** State [49] Thm 1.1 verbatim; add: *"A field-uniform unconditional strip of this kind excludes Siegel zeros β>31/32 for all F and is far stronger than classical zero-free regions; readers should verify it against [49]."* Correct the replay description to flag that 3/5,510 modules were not stock-checked.
4. **§24.1 (r41).** Add the recovery-branch cost line and the inequality c_rec ≤ 1.945700, or re-label the 10⁻⁵ gain as conditional on it.
5. **Global vocabulary.** Add once, prominently: *"'Established'/'ESTABLISHED' means: passed AI audit and/or AI committee; no human has verified any step."* Then the many status lines need no individual change.
6. **Abstract.** Add "(6)" and "a multitape refinement" to the premise sentence, matching §1.1.

## (e) What a human expert should check first, in order

1. **Estimate (6), §8.1 steps 1–2** — specifically Younis Lemma 2.3 (→ bound (7)) and Younis Thm 1.3 (→ A_∆ ≥ r_X), and uniformity of o(1) over p∉S. (The Mellin/mean-square step 3 is sound; do not spend time re-litigating the "sign.") Cross-check against the independent reviewer's new verification and the Younis-free alternative proof.
2. **S1 vs [49] Thm 1.1** — read the actual Cureton–Thorner statement; confirm it is the literal unconditional strip and that the Lean proof has no `sorry` on it. Everything below r03 depends on this.
3. **KeyBreak premise A2 + guard (29)** — referee the source manuscript's G.6–G.55 and verify (29) at pp.109/123/126.
4. **Same-field recurrence (ν≤119) and stacked-bank uniformity** (§§15–20) — re-derive the correlation step independently of the AI audits.
5. **r41 recovery amortization** (§24.1) and the multitape reduction (§2) — the former gates the sub-r22 gains; the latter gates the running-time claim itself.

I cannot verify: KeyBreak (A2), the Younis inputs to (6), the truth of S1/[49], the correlated recurrence, guard (29) against KeyBreak's text, the frozen-supplement ledgers, or the r41 amortization details. I say so plainly; none of these should be read as confirmed.