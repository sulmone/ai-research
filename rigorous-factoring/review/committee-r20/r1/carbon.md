### 1. Resolution of Red-Team Caveats (Younis & F4)

**Both load-bearing caveats are closed** under the stated premises (RH, Dirichlet GRH, Lean-proved CT strip, Younis 2024, and corrected KeyBreak).

* **Younis (6)–(7) (Fable Finding 1, Opus F1):** Fable rightly noted that $\zeta(s,y)$ is a finite Euler product whose trivial bound on $\Re s = 3/5$ is $\exp((0.3+o(1))t_X) \gg X^{1/50}$, so (7) requires genuine pointwise high-frequency cancellation. Both `rb-younis-6` and the explicit lemma in `supplement-r20.tex` (§12) resolve this: applying Younis Lemma 2.3 under RH ($\eta=1/2$) bounds the finite Dirichlet polynomial $|\sum_{n\le y}\Lambda_{\rm vM}(n)n^{-s_0}| = o(\log X)$ uniformly for $T = X^{1/20} \le |t| \le X$ and $3/5 \le v \le \beta$. Integrating the logarithmic derivative horizontally from $\beta = 1+1/\log X$ (where $|\zeta(\beta+it,y)| \ll \log X$) yields $|F(v+it)| \ll (\log X)X^{\epsilon(\beta-v)} \le X^{1/50}$. Plancherel gives mean square $O(X^{-13/50})$, securing all coefficients below $2.2484$ (r08 onward).
* **Fixed-prime moments (23)–(25) (Fable Finding 2, Opus F4):** `rb-f4-moments` and §18 establish (23)–(25) with explicit exponents $C_W=2$ and $C=C'=16+4s$ ($24$ for $s=2$, $28$ for $s=3$). Fixing $p$ selects a rational congruence ($d_P \equiv ((r_0-Qs_q)/p)b' \bmod Qq$); only $q$ conditions the polynomial coefficients. Because $A=(j_{\rm old}+\nu+10)^3$ gives $A\log D = o(\Lambda)$, Cauchy–Schwarz in the joint root measure ($O(D^{10+2s}\sqrt{D^{-3A}+e^{-\Omega(\Lambda)}})=o(1)$) controls same-field bad incidences without assuming within-field independence. This secures all coefficients from $2.144$ down to $1.946428$ (r14–r20).
* **Minor/Premise items:** Opus F1 and F3 are repaired in r20; F2 is harmless (the $\exp(o(\Lambda))$ H.3 bound at $U$ holds via $\log U = O(D^{1/2}\lambda)$); F5 (CT strip) is Lean-verified (`15f9d0d3`), and its `arXiv` collision is fixed to `Hexagon 2610.00200v2`. Only the proposed r20 mixed-screen $1.937642\dots$ remains an open **GAP** (explicitly separated from the headline claim).

---

### 2. Audit of r15–r20: Uniformity, Accounting, and Binding Row

No uncharged operations or hidden non-uniformities were found in r15–r20:
* **Uniformity & Timed Restarts:** Every fixed witness (including r18's $\nu=40$ and r20's $\nu=119$, $m=v=2^{65}$) fixes all constants *before* $N\to\infty$, requiring only finite unions over fixed tier/level counts without uniform-in-depth KeyBreak bounds. In the limiting restart schedules (r15, r17, r19), slot 1 runs deterministic trial division while other slots decode and time setup, memory, and verification within $2^h\operatorname{poly}(n+h)$ bit steps, taking the $N\to\infty$ limsup per fixed slot before the infimum.
* **Small-divisor race (r16–r20):** Replacing the $B(v)$ sweep (which would cost $bv \approx 2^{65}b$ in r20!) by a 3-tape round-robin race with H.3 genus-2 splitting ($y=\min(N-1,B(v))$) is clean: each batch costs $2^{O(\sqrt{\log B(v)\log\log B(v)})}\operatorname{poly}(n) = \exp(o(\Lambda))$. On $B(v)$-rough $N$, roughness is deterministic before coins are drawn, so the descent tape suffers zero conditioning bias.
* **One-bank ideal descent & abandoned subtrees (r18–r20):** In §23, internal ideal steps sum over active parent bands *before* variance (costing one prime debit, $(2g-h)b$), while entry pays both debits ($(2g(v)-2v)b$, vanishing at $q=p$ by homogeneity on rough $N$). At fixed $\nu$ ($40$ in r18, $119$ in r20), every full try caps total tree nodes (including failed prefixes) at $S=(\nu+1)(1+q_s M_c)^\nu = n^{O(1)} = \exp(o(\Lambda))$. Recognizer calls at $O(\Lambda)$-bit cutoffs cost $\exp(o(\Lambda))$ each, so raw searches add rather than multiply.
* **Local root modulus (r19–r20):** Replacing $Y_1^3$ by $Y_1^2 Y_2$ in (29) is sound because expanding two semismooth tests at level $i\ge 1$ exposes at most child $q\le Y_{i+1}$ and two parents $\ell_1,\ell_2 \le Y_i$. With $q_0=0.70, r=0.32$, the surplus is $H(2 - (2+r)q_0) = 0.376H > 0$, and G.17 at $\epsilon=1/512$ has positive exponent $[255(1-H)-359.1H]/512 > 0$ since $H \approx 0.41421 < 255/614.1 \approx 0.41524$.

**Recomputation of the r20 binding row:**
With $C_{20} = 1.946427657089792817269$, $b = 0.842642213371009990601261$, $\kappa = 1.013668298044794996773370$, $T = 0.738131251976306480604599$, $l = 0.707106781186547524401$ ($2l^2 > 1$), $m=v=2^{65}$, $\xi = 10^{-22}$:
1. **Entry & all 119 cleanup raw searches (binding):** $J = C_{20} - b - 2\xi = 1.103785443718782826467739$. Setting $k = 4/(3bJ)$ gives $R = 1/(3kb) = J/4$ and $g(y) = 3((J-R)y - R)/k = \frac{27}{16}bJ^2 y - \frac{9}{16}bJ^2$. At every box, algebraic loss is $(kg(y)/3 + R)/y = 3J/4$ and joint loss is $3J/4 + J/4 = J$. Adding row-count $b$ and admission+quota slacks $2\xi$ gives **exact** coefficient $b + J + 2\xi = \mathbf{1.946427657089792817269}$. (At $y=1$, $g(1) = \frac{9}{8}bJ^2 \approx 1.155249 > 1$, and $2g(1) - (J+3\xi)/b \approx 1.000000000000000000043 > 1$, confirming the first mesh step $h_1$ and slope $\frac{27}{16}bJ^2 \approx 1.73287 > 1$.)
2. **Private screens (second):** With $\tau = 2l = 1.414213562373095048802$, $2/(9T^2) \approx 0.40792154998810185889347$ and $\frac{2}{3}\tau T \approx 0.69586389373068096750754$ sum to $I \approx 1.10378544371878282640101$ (the $1/(2m)$ finite-band term is $\approx 2.84 \times 10^{-20}$, absorbed by $I$'s gap below $J+\xi$). Thus $b + \xi + I = \mathbf{1.946427657089792817268733}$, strictly below $C_{20}$ by $\approx 2.67 \times 10^{-22}$.
3. **Backend & old near:** Old near raw is $\dots 7268057 < C_{20}$; Wiedemann kernel ($2b \approx 1.6853$) and root lifting ($35b/17 \approx 1.7349$) are well below $C_{20}$.

---

### 3. Verdict

**ESTABLISHED** (conditional on the stated RH, Dirichlet GRH, Lean-proved Cureton–Thorner strip, Younis 2024, and corrected KeyBreak estimates). `c = 1.946427657089792817269` is rigorously established and ready as the Release 2.0 headline.

---

### Next steps

1. **Formalize the RH Younis Lemma 2.4 extension (eq. (7)) and fixed-prime moments (eqs. (23)–(25)) in Lean 4.**
   * *Expected payoff:* Brings the two novel analytic number-theory bridges of the sub-$2.25$ and sub-$2.00$ regimes up to the same machine-checked standard as the Cureton–Thorner strip and GRH premises.
   * *First checkable milestone:* A compiled Lean 4 proof deriving $|F(v+it)| \le X^{1/50}$ from an axiomatized Younis Lemma 2.3 interface on $[X^{1/20}, X]$.
2. **Construct or rule out the cheap public-row sampler for §25's mixed-screen reduction.**
   * *Expected payoff:* Either breaks the single-bank barrier (30) to establish $c < 1.938$ (via the already-proved rank coverage (33)–(34) and Wiedemann solver), or yields a matching lower-bound obstruction against public-row domination.
   * *First checkable milestone:* Price and test linear-functional parity bias $\Pr_Q(\ell U = 1)$ on a candidate batch/sieving public-row law without private coordinates, checking whether $K \le \exp(0.005\Lambda)$ is attainable at cost $\le 1.09$.
3. **Audit multi-polynomial / batch smoothness sharing for ECM private screening.**
   * *Expected payoff:* Bypasses the single-input scalar-loop lower bound $\tau \ge \sqrt{2}$ proved in (31)–(32a), the sole remaining bottleneck in `rb-mnfs-exclusion` preventing descent toward $1.90$.
   * *First checkable milestone:* Write down a rigorous batch-remainder tree for testing $M_0 = \exp(\alpha\Lambda)$ simultaneous private candidates against $z$-smoothness and verify whether its amortized multitape bit-cost beats $\sqrt{2}w_h$ without breaking E.5 root independence.