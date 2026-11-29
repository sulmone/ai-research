# Lever A: can the private screen be made 11.4% cheaper?

Builder note, 2026-11-28. Scripts: `leverA.py` (driver) and `floor_leverA.py` (copy of
`../mnfs-track/floor_mnfs.py` with two hooks, `PRIV_FN` and `TMAX`). Output: `floor_output.txt`
(about 30 s, stdlib only).

## Plain English

**Verdict: NO-GO.** No option we found gives a rigorous λ < 0.8857.

- The private screen is an ECM search for big primes (size `L[2/3]`) inside the two short
  lattice coordinates. Its price is the ECM constant √2. The 11.4% saving needs a constant of
  1.2526 or less. That is a faster general method to find a prime factor than ECM. Nobody
  knows such a method, even heuristically.
- Early abort is already in the price. `P(T)` is the limit of infinitely many abort stages.
  The supplement proves `P(T)` is the exact minimum over all private mass laws.
- Batch smoothness (Bernstein) does not apply. The primes to find are `L[2/3]`-sized, so a
  product tree over them costs `L[2/3]`. This is far above the `L[1/3]` budget.
- p−1, p+1 and genus-2 curves are worse. Class-group methods are priced by the cofactor, not
  by the prime, so they are worse too.
- One small rigorous gain exists. After the low ECM stages, factor the rest of the coordinate
  by a recursive call of the algorithm itself (KeyBreak Lemma 5.1 already does this). This
  lowers the floor from 1.94643 to **1.94570** (single field) and from 1.94637 to
  **1.94561** (MNFS). That is a gain of 0.0007, not the 0.023 needed.

## 1. What the screen must decide

Source: supplement §"Elliptic-curve screening on a dense private prime set", §"The floor of
these charges", §4 (masses), KeyBreak §5.1 (Lemma 5.1).

- **Input.** One private row draws `h`, releases `R = h² mod N`, and reduces the lattice
  `u ≡ Rv (mod N)`. The two coordinates have `|u|, |v| < √(2N)`.
- **Shape.** Each coordinate must be a product of exactly `k_h` distinct primes in each band
  `h`, with `k_h → ∞` like `α_h d/2`. A band-`h` prime has `log p = z_h log M`,
  `z_h = 3κw_h²/2 < 1`. Its ECM scale is `√(log p log log p) = w_h Λ`. So each private
  prime is `L_N[2/3]`-sized.
- **Task of stage h.** On each arriving cofactor (bands below `h` already removed), find all
  band-`h` primes and certify them by exact division. The primes are needed explicitly: each
  one is a top descent request. False negatives are allowed (the coupling absorbs them).
  False positives are impossible (verified division). Each prescribed useful prime must be
  found except with probability `2n·exp(−64L_c)`; a constant per-prime success would also do,
  because `c^{k_h} = exp(O(d)) = L[o(1)]`.
- **Arrivals.** Stages run from the smallest band up. Stage `h` sees `L[b + Σ_{l≥h} A_l/3]`
  candidates, failed ones included (`A_h = κα_h`, and `A_h/3` is the `log (k_h!)²` shape cost
  of band `h`).
- **Price.** ECM with scalar `L[λ_s w]` and `L[w/(2λ_s)+]` curves costs `τw`,
  `τ = λ_s + 1/(2λ_s) ≥ √2`.

**Derivation of P(T).** Let `T(w) = Σ_{w_h ≥ w} A_h` and `u = c − b`. Each stage needs
`T(w)/3 + τw ≤ u`, so `T(w) ≤ 3(u − τw)`. The mass law is normalised:
`1 = Σ (3w_h²/2)A_h = ∫_0^T 3w T(w) dw ≤ ∫_0^T 9w(u − τw) dw = 9uT²/2 − 3τT³`. Hence

    u ≥ P(T) = 2/(9T²) + (2τ/3)T,   τ = √2 (the 2λ/3 of the brief is this 2τ/3).

**Where (4/3)^{1/3} comes from.** `P'(T) = 0` gives `T³ = 2/(3τ) = √2/3` (T = 0.778). There
`(2τ/3)T = 4/(9T²)`, so `P = 2/(3T²) = 2^{2/3}/3^{1/3} = (4/3)^{1/3} = 1.1006`. With a
multiplier `λ` on τ, `min P = (4/3)^{1/3} λ^{2/3}`; `λ = 0.8857` gives 1.0151. For comparison,
one abort stage (all mass at T, price √2T) gives `3^{1/3} = 1.442`, the classical ECM
"booting step" constant. The factor `2/3` on τ is the continuous early-abort gain.

## 2. Options

Floors use the mnfs-track model (old near, private screen, tier, 2D, 35D/17; chain, bridges,
probes free; `v_r = ∞`), so they are lower bounds. "c0" = single field, "c2" = MNFS on rational
requests with the obstruction imposed.

| Option | New price | inf | Rigorous? New lemma? | Floor c0 / c2 |
|---|---|---|---|---|
| Baseline ECM | `P(T)`, τ = √2 | 1.1006 | yes (supplement (6), Younis, Dirichlet GRH) | 1.94643 / 1.94637 |
| (a) Bernstein batch / remainder trees | product tree over band primes costs `≥ π(2^{E_h}) = L_N[2/3]`; per candidate `L[2/3]/L[≤2]` | ∞ | n/a; the "L[1/3, o(1)] amortised" claim holds only when the bound is below the candidate count, false here | — |
| (a′) one ECM run modulo the product of candidates | same total group operations | 1.1006 | yes, no gain | baseline |
| (b) more abort stages | already the continuum limit; supplement proves `P(T)` optimal over all mass laws | 1.1006 | — | baseline |
| (b′) partial-confidence ECM inside a stage | per-prime loss `L[−εw]` multiplies by `k_h ∝ d`: cost `≫ Λ` | ∞ | — | — |
| (c1) Pollard p−1 / p+1 | one group per prime; good-prime density `L[−w/(2λ_s)]` enters the tuple count `2k_h` times | ∞ | — | — |
| (c2) genus-2 HECM (KeyBreak H.3, LPP fibre bound) | τ = 2 (λ = √2) | 1.3867 | yes | 2.08008 |
| (c3) LPP hyperelliptic I/II | `L_p[2/3]` rigorous | ∞ on Λ scale | — | — |
| (c4) class group (Lenstra–Pomerance, SQUFOF) | `L_a[1/2,1]` in the cofactor `a`; `a` is `L_N[1]`-sized; equals ECM only when `a = p²` | ∞ | — | — |
| (d1) other private mass law | `P(T)` is already the infimum | 1.1006 | — | baseline |
| (d2) private special-q (`q | u` by lattice) | det becomes `Nq`; box holds `1/q` vectors; net zero | 1.1006 | E.5-safe but no gain | baseline |
| (d3) public `B`-smooth part / unbalanced coordinates | Dickman cost `L[2/3]` / worse by convexity | ∞ / ≥ 1.1006 | — | — |
| (d4) screen products of band primes | both orders must be smooth; dearer | > 1.1006 | — | — |
| **(d5) Hybrid R**: ECM on `[0,w*]`, then factor the cofactor recursively | `θ/3 + c_rec(3θT²/4)^{1/3} ≤ u`, mass `θ` at T | `P_hyb(0.736) = 1.1019` at the floor T; → 0.993 only as T → ∞ (invalid, z < 1) | **yes**, by the algorithm's own expected-cost bound on every input (KeyBreak Lemma 5.1 route); needs a mixed-screen lemma (below) | **1.94570 / 1.94561** (c_rec = c, self-consistent); 1.94625 / 1.94618 with c_rec = 2.169 |
| hypothetical λ = 0.90 | — | 1.0260 | open | 1.92973 / 1.92575 |
| hypothetical λ = 0.8857 | — | 1.0151 | open (sub-ECM finder) | 1.92809 / **1.92300** |
| hypothetical λ = 0.85 | — | 0.9876 | open | 1.92495 / 1.91637 |

Notes.
- The c5 rows in `floor_output.txt` drop old near. Old near carries the top-band size, so
  c5 is not meaningful for Hybrid R (it lets T reach 1.5, where `z_m > 1`).
- With a hypothetical recursive constant `c_rec = 1.0`, Hybrid R gives c2 = 1.9206. This needs
  a rigorous factoring constant near 1, far below GNFS, so it is circular.
- Single field: no λ suffices, because the δ = 0 tier alone forces 1.92300.

**Why λ < 0.8857 is out of reach.** Any recognizer that pays (scalar bound) × (inverse
probability that a group of order about p is smooth) pays `λ_s + 1/(2λ_s) ≥ √2` by AM–GM.
This covers every dimension-one group (G_m, tori, elliptic curves). Higher dimension makes
the order `p^g` and the price worse. A finder for almost all primes of a band at
`L_p[1/2, 1.2526]` would be a new factoring result, not a lemma from RH, Dirichlet GRH,
Cureton–Thorner, Younis or KeyBreak.

## 3. Honest floor with the best option

Best rigorous option: Hybrid R, `c_rec` equal to the floor itself (fixed point after two
iterations; optimistic for the recursion).

| | ECM only | Hybrid R | gain |
|---|---|---|---|
| single field (c0) | 1.9464277 | **1.9457007** | 0.00073 |
| MNFS, obstruction imposed (c2) | 1.9463663 | **1.9456117** | 0.00075 |
| GNFS target | 1.9229994 | | gap 0.0226 |

Binding rows are unchanged (tier, old near, private screen). The optimum top band is
`T ≈ 0.736`. The old-field H < 1/2 guard (`T² < 2/(3κ_o)`, κ_o ≈ 1.01) does not bind there.

## 4. GO / NO-GO

**NO-GO** for the 11.4% target. The obstacle is the ECM constant √2 itself, not the screen
design. The design already has optimal early abort and an optimal mass law. The two levers
left are outside this folder: public rows (mnfs-track "What would make it GO", item 2), or
a smaller shape cost per unit mass (the `2/(9T²)` term from KeyBreak's Lemma 5.1 count).

### Optional small lemma (Hybrid R), if the researcher wants the 0.0007

> **Mixed screen lemma.** Fix `0 < w* ≤ T` and a top mass `θ > 0`. Run the ECM stages of
> §private-ecm on the bands with `w_h ≤ w*`. On each surviving cofactor `a` of a shape
> coordinate, call the full factoring algorithm on `a`, and accept iff the result has the
> prescribed top-band shape. Then (i) the success probability on favourable shapes is that of
> the ECM stages times `1 − o(1)`; (ii) arrivals at the recursive stage are bounded by the
> full-band reciprocal divisor cover, `L[b + θ/3]`; (iii) each call costs
> `L_{a}[1/3, c_rec] ≤ exp((c_rec μ^{1/3} + o(1))Λ)`, `μ = 3θT²/4`, in expectation on every
> input, including non-shaped cofactors.

*Proof sketch.* (i) The recursion is Las Vegas and returns the full factorization, so it never
misses a top prime. (ii) A passed lower stage certifies true divisors, so the arrival
domination of §"Which prime sets enter" applies unchanged. (iii) The T3 bound holds for every
fixed input with expectation over fresh coins. `log a ≤ μ log N + O(1)` gives the Λ scaling.
Recursion depth is bounded because `μ < 1/2`. E.5 is unaffected: the call reads only the public
coordinate. The price constraint is `θ/3 + c_rec μ^{1/3} ≤ u`; the normalisation adds
`3θT²/2 − ∫_{w*}^T 3wθ dw` to the ECM integral. `leverA.py` (`P_hybrid`) solves it.

```d2
direction: right
draw: "Private row\n√N lattice coords"
ecm: "ECM stages\nprice √2·w\n(early abort optimal)"
rec: "Recursive factor\nof top cofactor\n(Hybrid R)"
floor: "Floor 1.9457\n> 1.9230"
need: "Needed: finder at\nL_p[1/2, 1.25]\n(unknown)"
draw -> ecm -> rec -> floor
need -> floor: "would give 1.9230"
```
