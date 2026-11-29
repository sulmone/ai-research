### (1) Which lever did r08 pull, and is its new charge proved?

Rather than batching/early-aborting private candidates or decoupling per-level Gaussian norms, r08 pulled a **different lever inside the private-screen recognizer itself**: it replaced KeyBreak’s uniform genus-2 hyperelliptic recognizer H.3 (price $(2+\xi)w_h$) on the **private** coordinates with **Lenstra’s elliptic-curve method (ECM) restricted to a dense subset of "useful" primes** in each dyadic cell, dropping the private recognition slope from $2w_h$ to $\tau w_h$ with $\tau = 3/4 + 17/25 = 1.43$ (with single-screen infimum $\sqrt{2} \approx 1.4142$).

Why is genus-1 ECM rigorous here when uniform ECM over all primes requires the unproved short-Hasse-interval smooth-number heuristic? Because private shapes only need a dense *supply* of primes per dyadic cell $(X,2X]$, whereas public descent must recognize *arbitrary* smooth ideals uniformly (and therefore keeps H.3 at $2.01$).

**Audit of the new charge (including failed arrivals and partial harvest):**
1. **Analytic prime supply (RH + Younis):** Setting $t_X = \sqrt{\log X\log\log X}$ and smoothness cutoff $y = \exp(3t_X/4)$, Younis’s RH Theorem 1.3 ($\theta = 7/10 < 3/4$) gives normalized smooth $h \equiv 2 \pmod 4$ density $\ge r_X = \exp(-(2/3+o(1))t_X)$ in long windows $\Delta = X^{-1/4}$. Shifting $F(s) = 2^{-s}(1-2^{-s})\zeta(s,y)$ to $\sigma = 3/5 > 1/2$ via Younis Lemma 2.4 + §7.1 gives $|F(\sigma+it)| \ll X^{1/50}$ on $[X^{1/20}, X]$. Plancherel in $\log x$ bounds the $L^2(dx/x)$ discrepancy to short windows $\delta = X^{-1/2}/64$ by $\ll X^{2(-2/5)+2/50+1/2} = X^{-13/50} \ll X^{-1/5}$ (connectors $\pm T$ contribute $O((X^{-9/50})^2) = O(X^{-9/25})$; low-frequency integral $[-T,T]$ contributes $O((X^{-3/20}\log X)^2)$). Thus the exceptional set where $A_\delta(x) < r_X/2$ has Lebesgue measure $O(X^{4/5}/r_X^2) = O(X^{5/6})$. Disjoint unit intervals $[p,p+1)$ force at most $O(X^{5/6}) = o(X/\log X)$ exceptional primes, and for every surviving $p$, $(xe^\delta, xe^{2\delta}) \subset (p+2, p+\sqrt{p}/2)$ yields $\ge \sqrt{p}\exp(-(2/3+o(1))t_X)$ smooth orders $h \equiv 2\pmod 4$.
2. **Checked ECM split (Dirichlet GRH + Deuring):** Each $h$ gives ordinary $D_t = (p+1-h)^2 - 4p = f^2 D_0$ ($|D_t| \asymp p$). Even for $f > 1$ or $D_0 \in \{-3,-4\}$, $|\mathcal{O}_{D_t}^\times|$ cancels in $h(D_t)/|\mathcal{O}_{D_t}^\times| = \frac{\sqrt{|D_t|}}{2\pi}L(1,\chi_{D_0})\prod_{\ell\mid f}(1-\chi_{D_0}(\ell)/\ell) \gg \frac{\sqrt{p}}{\log p \log\log p}$ under Dirichlet GRH, giving $\gg p^{3/2}/\log^2 p$ short models per $h$ and $\ge \exp(-(2/3+o(1))t_X)$ useful-curve probability on uniform triples $(A,x_0,y_0)$. Because $2 \parallel h$, the odd scalar kills the odd part of $E(\mathbb{F}_p)$ and maps the $h-1$ affine points onto $(h/2 - 1)$ identities and $h/2$ order-2 points. Fixing the triple at any companion $q \mid a$ (including prime powers $q^e \parallel a$ via CRT), opposite identity statuses force a proper $\gcd$ in the checked affine addition law with probability $\ge \frac{1}{8}\cdot\frac{1}{3}(1-o(1))$. With $2^{\lceil 17k_Y/25\rceil}L_c$ trials ($17/25 - 2/3 = 1/75 > 0$) and cutoff $z = 2^{\lceil 3k_Y/4\rceil}$, deterministic work per node is $L_N[1/3, (3/4 + 17/25)w_h] = L_N[1/3, 1.43w_h]$, and the compressed factor tree ($\le 2n$ nodes) bounds the miss probability on any required useful prime by $2n e^{-64L_c}$.
3. **Failed arrivals, partial harvest, and coupling:** Intersecting the $3/4$-good field primes with useful primes leaves $\ge 1/2$ of each cell. Forming *both* private coordinates from the *same* restricted product set $U$ gives $\ge U^2/2^{\omega(N)}$ square-class pairs by Cauchy–Schwarz without needing character equidistribution on the ECM-useful subset. Conversely, on **any** partial harvest or failed arrival at stage $h$, every passed earlier stage $j < h$ certified true prime divisors in the **full** band, so the full-band $(k_j!)^2$ reciprocal divisor cover and $j=1$ GRH character bound still cap all stage-$h$ arrivals (failed or successful) at $b + \xi + S_h/3$, and every visited node pays the deterministic $1.43w_h$ cap. Coupling to an oracle that repairs missed useful primes *only* on favourable shapes preserves true divisibility (hence the same arrival cover) with total discrepancy $\le 2mR_s \cdot 2n e^{-64L_c}$, without leaking the E.5 private root fibre. **The new charge is proved.**

---

### (2) Uncharged rows & Exact Recomputation of Binding Row and Runners-Up

**Nothing previously charged was dropped.** Every backend, probe, and search row remains explicitly priced in §12 (`supplement-c2.169.tex`):
* **Probes & Sorting:** Short-probe setup $= 0$ ($\operatorname{poly}(n)$ via CT + LO77); retained Jacobi signs on tree atoms $= b \approx 0.837291$; conservative streamed sign scan on expanded integers $= 2b \approx 1.674582$; sparse merge-sort $= b$.
* **Linear algebra & Root recovery:** Dense matrix assembly $= 2b \approx 1.674582$; verified $\mathbb{F}_2$ block elimination $= 2.5b \approx 2.093228$; Karatsuba product expansion + 2-adic integral root recovery $= (1+\log_2 3)b < 2.585b \approx 2.164397$ (enclosed in the text by $2.59b$).

**Exact parameter & row recomputation:**
With $m=128$, $T = 103/200$, $\kappa = 34/25$, $\tau = 143/100$, $\xi = 10^{-5}$, $c' = 2169/1000$:
* $\frac{2}{9T^2} = \frac{80000}{95481}$, and $\tau T\left(\frac{2}{3} + \frac{1}{256} - \frac{1}{98304}\right) = \frac{14729}{20000}\cdot\frac{65919}{98304} = \frac{32366229}{65536000}$.
* Subtracting from $c' - \xi = \frac{216899}{100000}$ gives exact factor-base exponent
  $$b = \frac{261965039136407}{312872140800000} \approx 0.8372910367367935.$$
* $z_{128} = \frac{3}{2}\kappa T^2 = \frac{541059}{1000000}$, $H = v_{128} = \frac{12802}{25600}z_{128} = \frac{3463318659}{12800000000} = 0.270571770234375$.
* $A_h = \frac{3\tau T}{128} = \frac{44187}{2560000}$ ($h \le 127$) and $A_{128} = \frac{7449472697809}{4171628544000} > 0$. By telescoping, $S_h/3 + \tau w_h = c' - b - \xi$ for every $h$, so **all 128 private screens tie at $2.169$**.
* Terminal width $g = \frac{b + (2+2H)/(3\kappa b) + 3\xi}{2b - \kappa/3} \approx 1.312594932270$, giving $J = \frac{\kappa g}{3} + \frac{2+2H}{3\kappa b} = (2g-1)b - 3\xi \approx 1.330805168108$, and near-base raw charge $b + 2\xi + J \approx \mathbf{2.168116204844}$.
* Top public recognition ($x_{128} = \frac{3}{5}H = 0.162343062141$): $b + 2\xi + \frac{5\kappa}{9} + 2.01\sqrt{\frac{2x_{128}}{3\kappa}} \approx \mathbf{2.159885890886}$.

| Rank | Ledger Row | Formula | Coefficient (under $2.59b$ bound) | Coefficient (under $2.585b$ / $(1+\log_2 3)b$) |
|---:|---|---|---:|---:|
| **1 (Binding)** | **Private screens ($h=1,\dots,128$)** | $b + \xi + S_h/3 + 1.43w_h$ | **$2.169000000000$** | **$2.169000000000$** |
| **2 (Runner-up 1)** | **Products & verified root** *(submitted enclosure)* | $2.59b$ | **$2.168583785148$** | *(drops to 3rd: $2.164397$ at $2.585b$, $2.164366$ exact)* |
| **3 (Runner-up 2)** | **Near-base raw draws** | $b + 2\xi + J$ | **$2.168116204844$** | **$2.168116204844$** *(becomes 2nd)* |
| **4** | **Initial shape draws** *(or $2.585b$ root)* | $b + \xi + S_1/3$ | $2.163246484375$ | $2.164397329964$ *(for $2.585b$ root)* |

Notice why r08 stopped right near $2.169$: $b \approx 0.8373$ has now risen high enough that the $2.59b$ Karatsuba root-recovery enclosure ($2.16858$) is only $0.000416$ below $c'$!

---

### (3) Fate of the $913/400$ Schoolbook-Reduction Gap (Fable)

**It was completely repaired in §4 (`\paragraph{Reduction before the retained Jacobi signs (round 07 repair)}`) and does not affect r08 in any branch:**
1. In the short-probe architecture used by r05–r08, H.27 evaluates $(a' - b'u) \bmod p'$ on **stored tree atoms** $|a'|,|b'| = 2^{O(n)}$ *before* row dependencies are multiplied out, costing $\operatorname{poly}(n)$ per occurrence (coefficient $b$).
2. Even if an implementation feeds expanded $L_N[1/3, b]$-bit integers into H.27, §4 now streams the operand in $s$-bit MSB blocks ($r \gets (2^s r + v) \bmod p'$ using precomputed Barrett reciprocal $h = \lfloor 2^{2s}/p'\rfloor$ and Toom-$2^{17}$ multiplication in $O((1 + H_{\mathrm{in}}/s)s^{18/17})$ bit ops). For r04 ($p_s = 2\kappa/3$), $b + \max(2p_s, \frac{18}{17}p_s, b + \frac{1}{17}p_s) = 913/400$ rigorously; for r08’s short probes ($p_s = 0$), expanded-input streaming costs $2b \approx 1.6746 \ll 2.169$.

---

### (4) Verdict

**ESTABLISHED** ($c = 2169/1000 = 2.169$ under RH, Dirichlet GRH, and the corrected KeyBreak estimates).

---

### Next steps

1. **Replace expanded Karatsuba square-root ($2.585b$) + dense LA ($2.5b$) with Montgomery/Couveignes CRT square-root ($b$ or $2b$) and Block Wiedemann ($2b$).**
   * *Expected payoff:* Removes the new backend ceiling ($2.585b \approx 2.164$), which is now within $0.0046$ of binding and will otherwise block any further drop in $c$ as $b$ rises above $0.84$. Combining this with tuning the ECM cutoff exponent $\lambda$ from $3/4$ ($\tau=1.43$) toward $1/\sqrt{2}$ ($\tau \to \sqrt{2} \approx 1.4142$) and optimizing the finite mesh drops $c$ to **$\approx 2.156$**.
   * *First checkable milestone:* Prove a rigorous CRT algebraic square-root verification lemma modulo primes inert/split in $K$ (avoiding $L_N[1/3, b]$-bit conjugate-height expansion in E.17/H.29) with bit cost $L_N[1/3, 2b+o(1)]$, and compute the exact new $(b, T, \kappa)$ optimum at $\tau \to \sqrt{2}$ in `ledger.py`.
2. **Decouple the Gaussian field norm $\sigma$ at internal descent steps from the top private width $V(H)$.**
   * *Expected payoff:* Eliminating $2H \approx 0.541$ from the terminal smoothness loss $J = \frac{\kappa g}{3} + \frac{2+2H}{3\kappa b}$ is multiplicative with r08’s ECM private screen and drops the rigorous exponent by **$\approx 0.09$–$0.10$** (from $\sim 2.156$ down to **$\approx 2.06$**), provided backend root/LA is reduced below $2.585b$.
   * *First checkable milestone:* Write and check a lattice/polynomial transition lemma at the near/far boundary $E = \lfloor\sqrt{d}\rfloor e_B$ that represents near-base ideals with polynomial coefficient scale $M^{1+o(1)}$ while preserving G.20’s two-point Gaussian kernel independence.
3. **Add a two-stage Early-Abort / Bernstein batch-smoothness pre-screen on the private coordinates before ECM.**
   * *Expected payoff:* Lowers the private recognition slope below the single-stage ECM infimum $\tau = \sqrt{2}$, yielding a further **$\approx 0.04$–$0.07$** reduction toward the $2.00$ barrier.
   * *First checkable milestone:* Extend Younis’s short-interval smooth-order lemma to doubly constrained orders (or batch-test candidate coordinates for a medium smooth factor before spending $2^{k_Y/\sqrt{2}}$ ECM curves) and verify the resulting screen price $\tau_{\text{EA}} < \sqrt{2}$.