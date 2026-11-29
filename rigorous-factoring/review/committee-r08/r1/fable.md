## 1. Which lever, and is the new charge proved?

**Lever pulled: the private screen itself.** r08 replaces r07's rigorous ECM *smoothness-recognition* of each private cofactor (cost slope **2** per stage, i.e. the $\phi(T)=\tfrac{2}{9T^2}+\tfrac43 T$ barrier with floor $(8/3)^{1/3}\approx1.387$) by a rigorous ECM *split* screen à la Lenstra on a **dense recognizable prime set**. The enabling new input is the short-interval smooth-order estimate (6): for all but $O(X^{5/6})$ primes $p\in(X,2X]$, $\ge\sqrt p\exp(-(2/3+o(1))t_X)$ orders in the Hasse window are $y$-smooth with $y=\exp(\tfrac34 t_X)$. This is **not** "batched/early-abort harvest" and **not** per-level Gaussian norms (the global $H=v_m$, ratio $3/5$ are kept); it is a cheaper recognizer.

New slope: scalar cutoff exponent $3/4$ + trial exponent $17/25$ = $\tau=143/100=1.43$, vs. the single-screen infimum $\min_\lambda(\lambda+\tfrac1{2\lambda})=\sqrt2$. I verified: useful-curve probability $=\;p^3\exp(-\tfrac23 t_X)/(\log^2p\cdot p^3)=\exp(-(2/3+o(1))t_X)$; since $17/25>2/3$ the per-node exhaustion bound $e^{-64L_c}$ holds with margin $1/75$. **Failed arrivals** are charged: the per-node cost $z\,2^{\lceil17k_Y/25\rceil}\mathrm{poly}(n)$ is paid whether or not the node splits, and the $<2n$-node compressed tree gives miss probability $2ne^{-64L_c}$. **Partial harvest/supply decoupling** is handled by charging arrivals against the *full* original bands (certified divisibility), while the lower success count intersects only the **non-exceptional** primes of (6); the first-discrepancy coupling error $2mR_s\cdot2ne^{-64L_c}\to0$ since $L_c=\mathrm{poly}(n)\gg\Lambda\ge\log R_s$. These are internally consistent **provided (6) holds** — see Verdict.

## 2. Anything now uncharged?

No. The r08 change is confined to §12 (private screen). All backend rows are inherited verbatim from the audited r07 base: short-probe construction $0$, retained signs $b$ (atom operands; $2b$ conservatively), sparse sort $b$, assembly $2b$, dependence $5b/2=2.0933$, products+root $2.585b$–$2.59b$. Probe arithmetic unchanged. Nothing that was charged is dropped.

**Binding row (recomputed).** Fixed program: $m=128$, $T=103/200$, $\kappa=34/25$, $\tau=1.43$. Tied-screen identity $S_h/3+\tau w_h=A_m/3+\tau T$ (independent of $h$) gives $c=b+\xi+2/(9T^2)+\tfrac23\tau T$ (+finite corrections), yielding $b\approx0.83729$ and screen $=2.169$ exactly — self-consistent.

- **Binding:** private screens 1–128 = **2.169000** (tied by construction).
- **Runner-up 1:** products + verified root = $2.59b\approx2.168584$ (or $2.585b\approx2.16444$ with $3^{200}<2^{317}$; ranking flips but theorem unchanged). Headroom $\approx4.2\times10^{-4}$.
- **Runner-up 2:** near-base raw draws $\approx2.168116$. Headroom $\approx8.8\times10^{-4}$.

Both confirmed $<2.169$; the private screen is genuinely the maximum.

## 3. The 913/400 schoolbook-reduction gap

**Repaired, and does not survive into r08.** The $913/400=b+4\kappa/3$ figure was the **r04 long-probe** retained-Jacobi row, binding only because expanded $L[1/3,b]$ operands were reduced schoolbook. Two things close it: (i) r08 uses **short probes** throughout (sec:paths/diagonal/private-ecm), where H.27 evaluates individual atoms of bit-length $O(n)$, so reduction is polynomial and the row is $b$; (ii) the "round-07 repair" block-Horner Barrett scan (precomputed reciprocal, Toom-$2^{17}$, cost $H_{\mathrm{in}}s^{1/17}$ ⇒ row $b+p_s/17$, $2b$ conservatively) covers any expanded-operand variant. I checked the Barrett recurrence ($2^sr+v<2^{2s}$, one correction) is sound. In r08 this row sits at $b$ or $2b\approx1.67$ — nowhere near binding.

## 4. Verdict

**ESTABLISHED under RH, Dirichlet GRH and the corrected KeyBreak estimates — with one sharp, load-bearing caveat.** I found no arithmetic, charging, or inheritance error: the ledger is internally consistent, the slope-1.43 screen is correctly derived (incl. failed arrivals and partial harvest), the Lenstra class-number bound legitimately uses **Dirichlet** GRH only (the characters $\chi_{D_0}$ are genuine Dirichlet characters — no new field-family hypothesis, unlike the CT probe branch), and nothing previously charged is dropped.

The **entire** sub-2.248→2.169 gain now rests on a single new theorem, estimate (6), via the claimed RH-range extension of Younis's Lemma 2.4 at $\Re s=3/5$ (transfer from the $X^{3/4}$ window, where Younis Thm 1.3 applies at $\theta=7/10$, to the $X^{1/2}$ window via mean-square $\ll X^{-13/50}\ll X^{-1/5}$). I re-derived the exponents ($u\log u=(2/3)t_X$; exceptional length $X^{4/5}\exp(\tfrac43t_X)=O(X^{5/6})$; saddle $\to1$ so $\Psi(2w,y)=(2+o(1))\Psi(w,y)$) and they check out. But unlike CT, (6) has **no formal replay** — the finite scripts test only the elliptic/CRT arithmetic, explicitly *not* the analytic density. The "PROVED" rulings are three paper re-derivations. So 2.169 is **established to the same rigor standard as the KeyBreak estimates, but strictly weaker verification depth than the CT-backed rounds**. I would not yet treat it as parity-locked.

## Next steps

1. **Formalize/independently audit (6) end-to-end, especially the Lemma-2.4 transfer at $\Re s=3/5$.** Payoff: converts the sole load-bearing new input to CT-level confidence (or catches a hidden non-uniformity across dyadic scales). *Milestone:* a self-contained lemma deriving the $X^{-1/5}$ mean-square from Younis's stated hypotheses with every constant uniform in $X$.
2. **Stress-test the exceptional-prime/required-prime interface.** Payoff: confirms no required private prime can be exceptional (where the $2^{-(2/3)k_Y}$ success bound fails). *Milestone:* a written proof that shape-selection draws only from the good set of (6) at every stage, with the coupling error re-summed.
3. **Recompute the ECM-screen infimum $c_\circ^{\mathrm{ECM}}$** (sec:finite-mesh analogue with $\tau=\sqrt2$) to see how much of the $2.169\to\sim2.08$ private/LA barrier remains. *Milestone:* the tangent-exclusion certificate at $\tau=\sqrt2$, $\lambda=1/\sqrt2$.