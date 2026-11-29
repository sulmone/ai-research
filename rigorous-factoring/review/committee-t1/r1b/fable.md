## Verdict: ESTABLISHED

Conditional on Dirichlet GRH (incl. RH) and corrected KeyBreak, exactly as the base. `c = 79700976721/32099715000 < 2483/1000`, strict by `2615624/32099715000 = 326953/4012464375 ≈ 8.1484e-5`.

### (1) Reused lemmas and their hypotheses

The supplement reuses **[B] Lemmas 1–3** (rational counts; separate periods; one-field transfer), **[R]**'s staged procedure / partial harvest / divisor cover / bounded arithmetic, and KeyBreak B.26–B.29, E, H. Note this is *not* a drop-in of [B]: the parameter tuple is new (κ=.742, b=.939, v_H=.259, m from .425, s=.51, h=247/300, r=51/430, x₁=.061), so every lemma hypothesis must be re-verified at these numbers. The ones that actually bind and still hold:

- **Band geometry** `max(z_{a-1},v,x₁)<f·z_a<z_a<min(U,2v)`: holds, 272 low / 240 high.
- **Slope `s/r = 43/10`** (so `log(2X)/log y ≤ (43/10)d`, even clamped): exact.
- **Density floors (the "original KeyBreak" choice):** point `a<36κ/25` and joint `a+R_b s_R<25κ/12`. Smallest margins `371/75000` and `135770089/64199430000` — positive.
- **Bottom mean using the old floor:** `(5/3)b/κ−25/12−1/50 = 649/111300 ≈ 5.83e-3 > 0` (this is what licenses reusing the floor).
- **Separate-period decay** `P = 6849495/817036976 ≈ 8.38e-3 > 0`. I recompute `15(1+2v_H+(4/3)bκ²)−33 = 0.1096 > 0` at v_H=.259 — positive but *small and v_H-sensitive* (it was .279 in [B]).

I found **no reused hypothesis that fails** at the new tuple. Flag: P and the 649/111300 mean margin are genuinely small; they are fixed positive constants, so they survive, but they are the tightest structural inequalities and merit the auditors' attention.

### (2) Uncharged cost / non-power margins

All margins that enter the *exponent* `c` are fixed positive rationals; the many `o(1)`/`o(log M)` absorptions live only in the `+o(1)` of `exp((c+o(1))Λ)` and do not perturb the rational `c`. The one honest caveat (stated by both checkers and the Codex audit) is that the requested `o(log M)` smallness **does not hold term-by-term**: at upper levels `log B_ν` can exceed `log M`, and only the separate-period saving of a fixed fraction of `d log V` closes it; near the bottom the rational margin is exponential in Λ_d (smaller than log M). This is inherited from [B]/KeyBreak and is covered *conditionally*. No operation's coefficient is missing from the 526 recomputed rows; nothing uncharged raises `c`.

### (3) Binding row and runners-up (recomputed independently)

Suffix raw at i=2: `K·v₂/(3·x₃) = (43/30)κ` since `v₂/x₃ = s/r = 43/10`; `(1+v₂)/(3κb)` with `v₂ = s·r·x₁ = 0.00368979`.
- `43κ/30 = 1.06353333`
- `(1.00368979)/(3·.742·.939=2.090214) = 0.48018624`
- `+ b + ε + δ = 0.9392`
- **= 2.48291854 = 79700976721/32099715000** ✓ (headroom 8.1484e-5).

Runner-ups:
- **First internal raw:** `κ·v₁/(3x₂)=κ·(0.501/r)/3 = 1.044771`; `(1+v₁)/2.090214 = 0.493040`; `+0.9392 = 2.477011` ✓ (≈2.477007).
- **High top raw:** `κ·(v_H/x₁)/3 = κ·4.245902/3 = 1.050166`; `1/2.090214 = 0.478419`; `+0.9392 = 2.467785` ✓ (≈2.467773).

Largest private (stage 512) ≈2.4372, products+root ≈2.4273 — both well below. Ordering and binding identity confirmed.

### (4) "Below 2.483" at every admissible slack

The binding row is **raw**, so η (recognition) never enters it; the suffix recognition row is 2.058, so no slack choice flips the maximum. The slacks ε, δ enter the raw max **linearly**: `c = b + ε + δ + 43κ/30 + (1+v₂)/(3κb)`. At the stated δ=ε=1e-4 the headroom is 8.1e-5. Admissibility only requires δ,ε>0 (any fixed positive suffices for the quota/recognition tails); **decreasing** the slacks only decreases `c` (infimum `2.482719` as δ,ε→0⁺), so "below 2.483" is safe across all admissible slacks and is not a knife-edge in the slack direction. It *is* a knife-edge in the parameters: the 8.1e-5 margin means any upward drift in b, κ, v₂ (or in the v_H that feeds P) could breach it — but at the fixed stated rationals the inequality is exact and strict.

### Remaining statement
None. The result is established as a conditional paper proof: for fixed N≥2 the program returns the verified factorization and terminates, with expected bit cost `exp((c+o(1))Λ)`, `c = 79700976721/32099715000 < 2.483`, contingent on Dirichlet GRH and the corrected KeyBreak inputs. As with the base, this is not a verified end-to-end bound (KeyBreak's analytic estimates and the GRH inputs are assumed, not formalized).