**FABLE seat.**

**(1) Recurrence audit vs. my objection.** It answers all five named points.
- *Per-level constants:* now derived, not asserted. C′=16+4s (dilation D^{6+2s} per coordinate × two, +log D +totient D) gives D^{16+4s}; at s=2 this reproduces F4's C=C′=24, at s=3 the bank value 28. Internally consistent.
- *Preconditions g<sy, 8yb>2a:* generated and asserted >0 for every box by check.py (first v-hits 22,40,59,112,119); radius slack 5.08, width .267, net area >ξ at cleanup 20.
- *D^{O(ν)} vs D^{−3A/2}:* explicit — δ_in ≤ D^{3ν+1}e, amplification 358 at ν=119, while A≥129³≈2.1·10⁶. The margin (358 ≪ A/2) is overwhelming and unambiguous; my core worry dissolves because A grows cubically in ν while amplification is only linear.
- *Correlation:* truncate each band *before* summing, then conditional Cauchy–Schwarz E[S_I U]≤(3/2)μE[U]+(ES_I²)^{1/2}Pr^{1/2} — the KeyBreak G.11 device, valid for arbitrarily correlated U, no band-count factor.
- *Union over tiers/fields:* §5, (t+d′)B(v)2^{−n}=o(1), coverage before adaptive selection.

*What it misses:* it imports (not re-derives) KeyBreak's corrected G.9/G.37/G.38 and the external analytic premises; no numerical N. These are inherited from 1.998, not new. No step I can find is wrong.

**(2) Guard (29).** Convincing. The claim reduces to a combinatorial fact — any single pair query charges ≤ two parents (≤Y₁) and one smaller child (≤Y₂), with repeated parents handled (ℓ² in D_E, ℓ in m₀) — giving L=Y₁²Y₂, not Y₁³. Page-by-page enumeration covers every query type and explicitly brackets off "three arbitrary roots." Surplus 2H−(2+r)x=.376H>0 vs cube −.10H. Sound and properly scoped.

**(3) Vote: 1.94643.** The recurrence (SOUND) + guard (SAFE) refereed exactly the devices carrying 1.998→1.9464276. r22–r23 (1.94571) additionally needs the public-row sampler, which the supplement itself labels **GAP** (hypothesis (38)); neither audit touches it.

**Dissent:** My dissent **does not stand** for r15–r20; I lower my accepted rung from 1.998 to **1.94643**. I **retain dissent only on 1.94571 (r22–r23)**, for the un-refereed public-sampler/coverage GAP.

**Next steps:**
1. Commission a focused audit of the §mixed-screen public-row sampler (33)/(34) and point-order bound (31)–(32a). *Payoff:* promotes or kills 1.94571. *Milestone:* an executable sampler meeting the cost, root and coverage hypotheses simultaneously, replayed on the r23 ledger.
2. Independently re-verify the *corrected* KeyBreak G.9/G.37/G.38 pair estimates (the shared premise under every rung including 1.998). *Payoff:* removes the one inherited analytic dependency. *Milestone:* a self-contained statement of the diagonal/thin-pair bounds with explicit constants.
3. Fix the `[CT]` Hexagon identifier and re-pin SHA/axioms. *Payoff:* clears the lone citation defect. *Milestone:* arXiv/Hexagon id matches the Lean theorem on both machines.