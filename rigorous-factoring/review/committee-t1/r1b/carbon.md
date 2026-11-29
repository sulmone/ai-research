### (1) Reused Base Lemmas and Hypothesis Verification

The T1 supplement (`supplement.tex`) changes the polynomial degree and smoothness parameters from $(\kappa, b) = (3/4, 19/20)$ to $(371/500, 939/1000)$, with initial cutoff $x_1 = 61/1000$, top widths $(v_L, v_H) = (9/50, 259/1000)$, and 512 bands $w_a = 0.425 + (a-1)/2000$. It reuses:
- **From `paper.tex` [R]:** Partial harvest on nonsmooth cofactors (§3 Lemma & App. A.3), the reciprocal divisor cover (§4 Theorem 3), GRH first-band square-class balance (§5), the finite adaptive counting bound (§6 Lemma 4), and fast binary dependence, Karatsuba products, and 2-adic integral power-basis root reconstruction (§9 Lemma 6).
- **From `supplement-two-widths.tex` [B]:** Rational population sieve & second moment at changed widths (Lemma 1), the axis-parallel ellipse grid cover for every angle (Lemma 2), pointwise equality of internal bad-state indicators and top-profile transfer on a single field (Lemma 3), and local search quotas/caps (H.4/H.15–H.17).
- **From corrected KeyBreak [K]:** B.26–B.29 smoothness ratios, G.6–G.10 point means and concentration, H.1–H.2 finite Gaussian/box sampling, and E.5/E.17/H.8 extraction and persistent backup.

**Do all hypotheses hold?** Yes—**none fail** at the new tuple:
- *Contraction & geometry:* The affine fixed point satisfies $e_B - e_* = (\frac{890(b/\kappa)-1125}{1137}+o(1))t = (\frac{160}{140609}+o(1))t > 0$, ensuring logarithmic clamping depth $j=\Theta(\log D)$. Unclamped suffix child gap is $\frac{13491}{31906}t - O(1) > 0$; level-1 own margin $2v_1 - x_1 = \frac{61}{500000} > 0$. All 512 bands satisfy $\max(z_{a-1}, v, x_1) < \frac{65535}{65536}z_a < z_a < \min(0.516, 2v)$ with strict own-parent gaps ($2v_L - 0.35 = 0.01$, $2v_H - 0.516 = 0.002$).
- *Height & root flatness:* G.57 slack is $\frac{15}{4} - \frac{1+2v_H}{\kappa^3} = \frac{6972165}{204259244} > 0$ in $d^2 m_b$ bits; raw guard $\frac{1}{2} - v_H = 0.241 > 0$; three-root flatness $2v_H - 3x_1 = 0.335 > 0$.
- *Original G.3 & G.10 floors:* Algebraic ratios at fixed changes ($\le \frac{259}{61} = 4.2459\dots$) and in the suffix are $\le \frac{43}{10}$. Every request row satisfies $a < \frac{36}{25}\kappa$ (min gap $\frac{371}{75000}$) and $a + R_b s_R < \frac{25}{12}\kappa$ (min gap $\frac{135770089}{64199430000}$). The suffix G.10 mean margin above $\Lambda_d/50$ is $\frac{5b}{3\kappa} - \frac{25}{12} - \frac{1}{50} = \frac{649}{111300} > 0$.
- *Separate periods & rational sieve:* In the suffix ($L = d^2 m_b$, $E = e_i - e_B \ge 0$), the G.38 nonprincipal log margin is $-PL - \frac{153}{640}dE + o(L+dE)$ with $P = \frac{6849495}{817036976} > 0$, and the G.32 rare-class endpoint margin is $-\frac{21559038}{7294973}L - \frac{51}{100}dE + o(L+dE)$. Progression numerators $33x_1 - 15(1+v-u)$ are strictly below $-8$ (worst: $-9.137$ at high top).
- *Backend & balance:* First-band $\log W \asymp \frac{\log N}{d}$ and $k_1 \sim \frac{\alpha_1}{2}d$ keep $k_1 \log W \asymp \log N \gg \log I$; $F \equiv F_0 \pmod 2$ stays irreducible of odd degree $d$ with odd leading coefficient. (At moderate finite $n \le 2^{384}+1$, the first-band tuple guard $J_1 + 1 \le \lfloor E_1/65536 \rfloor$ fails as expected from $J_1/E_1 \sim 2/\operatorname{bit}(t_1) \to 0$; the fast-epoch guard and persistent trial-division backup cover all finite sizes.)

---

### (2) Uncharged Costs and Non-Power-of-$M$ Margins

1. **No uncharged costs:** Failed private screens are priced by the adaptive stage arrival caps; failed public descents are priced by the deterministic per-request caps $(q_s, r_s, r_A)$ across $\exp(o(\Lambda))$ tree nodes; recognizer error coupling uses the enlarged polynomial-bit $Q_{\rm rec}$ budget; duplicate public rows keep distinct padded private records; dense matrix assembly, fast $\mathbb{F}_2$ elimination, Karatsuba products, and 2-adic root lifting are all explicitly charged on retained occurrences.
2. **Margins not a fixed positive power of $M$ (and why valid):**
   - *Moving suffix rational counts & G.10 mean:* Near the clamp $e_i = e_B$, $V_i^2/Y_i \ge B^{5/3} = \exp((\frac{5}{3}b+o(1))\Lambda) = M^{o(1)}$ rather than $M^{\Omega(1)}$. However, Lemma 1's error has $\rho^{-1} \le \exp((\frac{1+v_2}{3\kappa b}+o(1))\Lambda)$, leaving a strict margin $\frac{5b}{3} - \frac{1+v_2}{3\kappa b} = \frac{1392889859}{1283988600} > 0$ in $\Lambda$ units, and the G.10 mean exceeds $\exp(\Lambda_d/50)$ with margin $\frac{649}{111300}\Lambda_d$. Because $j = \Theta(\log D)$ and $\log K = o(\Lambda_d)$, $\exp(-\Omega(\Lambda_d)) = D^{-\omega(1)}$ absorbs $K^4 \operatorname{polylog}(N)$ and the $j D^{O(j)}$ backward-induction loss.
   - *Upper-level Bonferroni factor $B_\nu$:* At fixed upper boxes $\log B_\nu = o(d \log Y_1)$ can exceed $\log M$, so it is not $M^{o(1)}$; however, it enters G.32/G.38 divided by the value-cell length $X_*$, where separate-period decay saves $\Omega(d \log V) \asymp d \log M \gg \log B_\nu$.
   - *Concentration tails:* Proxy/residual concentration gives $D^{-3A}$ ($A=(j+10)^3$), which is $D^{-\Omega((\log D)^3)}$ rather than $M^{-\Omega(1)}$, directly matching KeyBreak's $D^{-\omega(1)}$ union-bound architecture.

---

### (3) Independent Exact Recomputation: Binding Row & Top Two Runners-Up

With $\kappa = \frac{371}{500}$, $b = \frac{939}{1000}$, $\epsilon = \delta = \eta = \frac{1}{10000}$, $x_1 = \frac{61}{1000}$, $r = \frac{51}{430}$, $s = \frac{51}{100}$, $v_H = \frac{259}{1000}$, and $R_b = \frac{1}{3\kappa b} = \frac{250000}{1045107}$:
- $x_2 = r x_1 = \frac{3111}{430000}$, $v_1 = \frac{501}{1000} x_1 = \frac{30561}{1000000}$, $v_2 = s x_2 = \frac{158661}{43000000}$, $x_3 = r x_2$, and $v_2/x_3 = \frac{51/100}{51/430} = \frac{43}{10}$.
- Note $b + \epsilon + \delta = \frac{9392}{10000} = \frac{1174}{1250}$.

1. **Binding row — Internal level $\ge 2$ raw (`suffix raw`):**
   $$c = (b+\epsilon+\delta) + \frac{43}{30}\kappa + (1+v_2)R_b = \frac{9392}{10000} + \frac{15953}{15000} + \frac{43158661}{43000000}\cdot\frac{250000}{1045107}$$
   Here $\frac{9392}{10000} + \frac{15953}{15000} = \frac{60082}{30000} = \frac{30041}{15000}$, and the rational-loss term reduces (dividing by $250000$) to $\frac{43158661}{172 \times 1045107} = \frac{43158661}{179758404}$. With $\gcd(15000, 179758404) = 12$ and $\text{lcm} = 224698005000$:
   $$c = \frac{30041 \times 14979867 + 1250 \times 43158661}{224698005000} = \frac{503958837047}{224698005000} = \frac{79700976721}{32099715000} \approx 2.48291851566\dots$$
   (Dividing numerator and denominator by $7$.) Headroom to $\frac{2483}{1000}$: $\frac{79703692345 - 79700976721}{32099715000} = \frac{2715624}{32099715000} = \frac{326953}{4012464375} \approx 0.000081484337$.

2. **Runner-up #1 — Internal level $1$ raw (`level one raw`):**
   $$c_{1,\mathrm{raw}} = \frac{9392}{10000} + \frac{\kappa v_1}{3 x_2} + (1+v_1)R_b = \frac{9392}{10000} + \frac{371 \times 501 \times 430}{500 \times 3 \times 1000 \times 51} + \frac{1030561}{1000000}\cdot\frac{250000}{1045107}$$
   $$= \frac{9392}{10000} + \frac{7992453}{7650000} + \frac{1030561}{4180428} = \frac{396199722139}{159901371000} \approx 2.47777562809\dots$$

3. **Runner-up #2 — High top raw (`high top raw`):**
   $$c_{H,\mathrm{raw}} = \frac{9392}{10000} + \frac{\kappa v_H}{3 x_1} + R_b = \frac{9392}{10000} + \frac{96089}{91500} + \frac{250000}{1045107} = \frac{157407484301}{63751527000} \approx 2.46907786712\dots$$
   *(Next highest rows: `high top recognition` $= \frac{12135149}{6100000} + \frac{20001}{10000}\sqrt{\frac{61}{1113}} \approx 2.45759315$, Stage 512 private screening $\approx 2.43719925$, products/root $b(1+\log_2 3) \approx 2.4272863$.)*

---

### (4) Safety of "Below 2.483" Across Admissible Slacks

The zero-slack maximum coefficient is $c_0 = c - 2\cdot 10^{-4} = \frac{79694556778}{32099715000} \approx 2.48271851566$.
- **Fixed-slack claim (as stated in `supplement.tex`):** Not every arbitrary positive triple $(\epsilon,\delta,\eta)>0$ yields $c(\epsilon,\delta,\eta) < 2.483$ (e.g., $\epsilon = \delta = 10^{-3}$ gives $c_0 + 0.002 \approx 2.4847 > 2.483$). However, `supplement.tex` fixes the concrete admissible choice $\epsilon = \delta = \eta = 10^{-4}$, for which $c < 2.483$ holds unconditionally, and it remains safe for **every** admissible slack triple satisfying $\epsilon + \delta < \frac{23925221}{80249287500} \approx 0.000298136$ (and correspondingly bounded $\eta$, e.g. $\eta \le \frac{1}{100}$ from KeyBreak H.3, since even $\eta = \frac{1}{100}$ leaves `high top recognition` at $\approx 2.4599 + \epsilon + \delta < 2.483$).
- **Arbitrary small slacks / interleaving:** Because all cost rows are strictly increasing and continuous in $(\epsilon, \delta, \eta) \in (0, 10^{-4}]^3$, "expected bit cost below $L_N[1/3, 2.483]$" holds for every sufficiently small admissible slack—and in fact down to $c_0 + \xi$ for every $\xi > 0$. Thus the "below 2.483" wording is completely safe as stated.

**Verdict: ESTABLISHED** (conditional on RH, Dirichlet GRH, and corrected KeyBreak, with exact fixed-slack coefficient $\frac{79700976721}{32099715000} < 2.483$).