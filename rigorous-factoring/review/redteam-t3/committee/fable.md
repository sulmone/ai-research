## Red‑team review: locating the shared crack in the T3 chain (r05→r14)

I cannot execute the ledgers, so I grade by locating the single load‑bearing input that every sub‑2.25 round shares, and the places where novel claims are justified only by paper re‑derivation. Findings are ranked by severity.

---

### FINDING 1 — Estimate (6) and the high‑frequency bound (7). **GAP (the shared crack).**
**Location:** `supplement-r14.tex`, `\section{Elliptic-curve screening...}` (`sec:private-ecm`), eqs (6)–(7); same text verbatim in `supplement-c2.15463.tex`. Corroborated by `fable-on-2169.md §4`.

Every coefficient below **2.2484** rests on the ECM screen slope τ→√2, which exists only because of (6); and (6) is deduced from the pointwise bound (7):
> `|F(v+it)| ≪ (log X) X^{ε(β-v)} ≤ X^{1/50}`, for `σ=3/5 ≤ v ≤ β`, `T=X^{1/20} ≤ |t| ≤ X`, with `F(s)=2^{-s}(1-2^{-s})ζ(s,y)`, `y=exp((3/4)t_X)`.

The concern is specific, not generic. `ζ(s,y)` is a *finite* Euler product: it has no zeros and no poles, so "RH gives an open zero‑free rectangle" buys nothing — the left‑ward growth is governed directly by the product. Its trivial size at the stated line is

  `log|ζ(3/5+it,y)| ≤ Σ_{p≤y} p^{-3/5} ≍ y^{2/5}/log y = exp(0.3 t_X)/t_X · O(1)`.

Since `exp(0.3 t_X)=exp(0.3 (log X·loglog X)^{1/2}) ≫ log X`, the *maximal* size of `|F|` on `Re s=3/5` is `≫ X^{1/50}` by an unbounded margin. Hence (7) is **not** a convexity/zero‑free statement at all; it can only hold as a genuine **high‑frequency cancellation** estimate (a Younis‑type Lemma‑2.4 bound), asserted here *pointwise and uniformly* over the whole range `[X^{1/20},X]` and over all `2^{44}` band scales. That is exactly the kind of bound that fails at near‑resonant `t` (where `p^{-it}≈1` simultaneously), and whether such `t` are excluded from `[X^{1/20},X]` is unproven. The supplement supplies only three paper re‑derivations ("the RH range extension, Sect. 7.1"), with **no formal replay** — in contrast to the CT strip, which is machine‑checked. Fable's caveat already isolates this as the sole new load‑bearing input; I confirm the vulnerability is sharper than "weaker verification depth": the trivial bound is on the wrong side of the claim, so (6) survives *only* if the cancellation estimate is true pointwise and uniformly, and that is unverified.

Secondary, inside the same finding: the measure→primes step ("each integer `p` whose unit interval misses all good centers consumes one unit of exceptional measure") is sound as *counting*, and the exceptional‑prime/required‑prime interface is actually safe (per‑prime bad fraction is `X^{-1/6}`, exponentially small in `n`, so all‑good shapes survive). So the historic ECM obstruction is **not** the hole; the hole is (7)'s uniformity.

**Invalidates:** every coefficient from r08 (2.169) through r14 (1.998). **Severity GAP**, but the burden is entirely on the authors; until (7) is proved I would not treat anything below 2.2484 as established.

---

### FINDING 2 — The r14 same‑field cleanup: (25) and the double charge (22). **GAP.**
**Location:** `supplement-r14.tex`, `\section{A rational parent with one same-field ideal step}` (`sec:fixed-p-child`), eqs (22)–(25); researcher note `r14-researcher.md`, Requests 2 ("needs neither independence of the two searches within a field nor a simultaneous good-root assertion").

This is the only place the chain crosses 2. It drops the r12/r13 mechanism (fresh *independent* auxiliary fields, where "the old field is independent of the banks ⇒ zero bad indicators" is clean) and instead clears ideals *in the entry field itself*. Two problems:

1. **The double‑area charge (22b) is marginal to the digit.** `(2g_e−v−h)b − j_e − 2ξ`. With `k=1.05, b=.774, g_e=2.90, v=2.58, h=1.50, R=1/(3kb)=.4102, u=1.604370`: `a_e=(1.05·2.90/3+.4102)/1.5=.9501`, `d_R=.2557`, `j_e=1.2058`; `(5.80−4.08)·.774=1.3313`; surplus `=1.3313−1.2058−.0002=0.1250`. The whole r14 gain lives on this `0.125`, and (25)'s diagonal `(R'/m)/(m c_e(q))` is bounded *only* by this quantity being positive. A single sign/cutoff slip here flips the result; there is no headroom.

2. **(25) is a novel use of the KeyBreak concentration lemmas.** The researcher states plainly that for a *fixed* parent the incoming reference is `V_e²ρ/(pq log V_e)` and "the diagonal in (25) needs the extra area in (22)… This is a new use of the underlying estimates." G.53–G.55 were proved for descent children found by the *same* search; here entry and cleanup are two *correlated* slope‑searches in one field, with the parent `p` fixed before the draw. The claim that the linear bad‑mass recurrence still applies without any within‑field independence or simultaneous‑good‑root assertion is a genuine extension, verified only by paper. The r10 audit already records the direct‑transfer analogue as an open GAP; r14 routes around it but inherits the same correlation difficulty in (24)–(25).

**Invalidates:** 1.998 specifically. Falls back to the r13/r11 mechanism (independent banks), i.e. **≈2.0179**, conditional on Finding 1.

---

### FINDING 3 — Dedekind‑GRH for auxiliary fields. **Checked — no violation (candor).**
**Location:** `ct-premise-head.md` "Hypothesis bookkeeping"; `sec:rational-bridge`/`sec:bridge-chain` supply arguments ("the character group modulo `Q_j` alone"; G.18).

A natural suspicion is that the auxiliary fields need GRH for their Dedekind zetas beyond Dirichlet GRH. They do **not**, by design: (a) relation *supply* is reduced to counting rational `B`‑smooth numbers in progressions sieved by Dirichlet characters **mod `Q_j`** (a rational modulus), covered by Dirichlet GRH; (b) algebraic smoothness uses the self‑contained finite‑Gaussian coefficient law H.1, not the field's zeta; (c) character *probes* for the matrix use the unconditional CT all‑field strip (31/32). So no hidden Dedekind‑GRH assumption enters. This is the one place the design is genuinely robust; I flag it only to forestall a wrong objection.

---

### FINDING 4 — Cost model / tape vs RAM. **Checked — no error found (candor).**
**Location:** `sec:public-ecm` "binary sparse kernel"; `sec:fast` Jacobi/Barrett.

The authors are visibly tape‑aware: the Wiedemann matrix‑vector product is charged as sort/merge, `(s_A+h)·poly(n)` per iteration with `log s_A = O(n^{1/3}polylog) ⊂ poly(n)` absorbed, total `exp(2bΛ)` → coefficient `2b`; Jacobi symbols by single‑bit scans; Barrett/Toom reductions in `s^{18/17}`. I found no `L[1/3]`‑size table accessed by random address and no RAM step miscounted. The 2b, 35b/17, 259b/100 backend rows all sit below `c`. No squaring‑of‑time error.

---

### FINDING 5 — Uniformity / barrier consistency. **No inconsistency, thin margin.**
The floor round's `c ≥ (64/9)^{1/3}=1.9230` is exactly GNFS and bounds the *whole* framework (terminal yield + search area, all else free; `sec:floor` "Why GNFS appears"). r14's 1.998 sits **above** it, so there is no contradiction — the auxiliary tiers lower the effective terminal cutoff `u` (from `u_30≈2.18` toward the fixed point `U`), legitimately descending toward GNFS. The "fixed finite program with `2^{44}`/`2^{54}` bands" is uniform in `N` (finitely many band scales, max over thresholds). The one uniformity that is *asserted not proved* is (6)'s `o(1)` across bands/good‑primes — folded into Finding 1.

---

## Verdict

- **ESTABLISHED (conditional on RH, Dirichlet GRH, corrected KeyBreak, CT):** down to **r07 ≈ 2.2484** (`2248355020065373/10^{15}`). These rounds use short probes (CT, unconditional strip) and the r06 diagonal second moment, and do **not** invoke estimate (6) or the auxiliary‑field bridge. Conservatively, if one also discounts the r06 diagonal refinement, fall back to the frozen **r05 = 2.2531831856**.
- **GAP (pending (7)):** everything from r08 (2.169) through r14 (1.998).
- **Lowest c I would call ESTABLISHED after this attack: ≈ 2.2484 (r07).** The headline 1.998 is *not* established; even granting (6), it rests on the marginal double‑charge (22b)=0.125 and the novel fixed‑parent correlation bound (25), which would cap the defensible figure at ≈2.0179.

---

### Next steps
1. **Formalize (7) as a stand‑alone high‑frequency lemma.** Payoff: converts the sole shared load‑bearing input to CT‑level confidence or exposes the resonance obstruction. *First milestone:* a self‑contained proof that `sup_{X^{1/20}≤|t|≤X}|ζ(3/5+it,y)| ≤ X^{1/50}` for `y=exp((3/4)t_X)`, with every constant uniform in `X`, including an explicit argument that no near‑resonant `t` lies in the range.
2. **Stress‑test (25)/(22) for multiple required ideals per entry point.** Payoff: determines whether the single‑`h` area charge survives a `B(h)`‑smooth norm with several large ideals, i.e. whether 1.998 holds or collapses to 2.0179. *First milestone:* re‑derive the bad‑mass recurrence with `≥2` simultaneous correlated cleanup slopes at fixed `p`, tracking the area debit per cleared ideal.
3. **Add a numeric adversarial replay for (6) at a mid‑scale band.** Payoff: a cheap empirical check of the exceptional‑set exponent and the `X^{-1/5}` mean‑square before investing in the full formalization. *First milestone:* tabulate `A_δ` vs `A_Δ` at one band scale and confirm the `O(X^{5/6})` exceptional length empirically.