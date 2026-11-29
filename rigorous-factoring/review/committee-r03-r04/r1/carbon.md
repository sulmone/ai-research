### 1. Algorithmic changes and end-to-end completeness

Relative to the KeyBreak / T2 staged-screening descent, the T3 programs (`r03` and `r04`) change four algorithmic components while retuning $(\kappa, b)$ and the box schedule:

1. **Internal cutoff rule:** T1/T2 used an affine cutoff recurrence whose unrounded fixed point $e_* = (247 e_B + 1125 t)/1137$ stayed below the base $e_B$ only when $b/\kappa > 225/178$. Both `r03` and `r04` violate this ratio, so T3 replaces the recurrence by contracting the positive integer excess $E = e_i - e_B > 0$ directly via $e_{i+1} = e_B + \lfloor r E \rfloor$ with width $V_i = 2^{\lceil g e_B + 0.51 E \rceil}$ ($r=0.17$ in `r03`, $r=0.22$ in `r04`), alongside a depth-dependent near/far density split at $E = \lfloor \sqrt{d} \rfloor e_B$ and **three** top widths serving the 512 private bands on one common field.
2. **Retained character evaluations (H.27):** Instead of modular exponentiation $(a'-b'u)^{(p'-1)/2} \bmod p'$ ($O(s^3)$ schoolbook bit operations per retained entry), both rounds compute the binary Jacobi symbol $\bigl(\frac{a'-b'u}{p'}\bigr)$ in $O(s^2)$ bit operations on completed rows only (agreeing with Euler's criterion at every true prime probe, while composite table entries are already absorbed by H.25's first-error coupling).
3. **Character-probe proposals (H.6, `r04` only):** `r03` keeps schoolbook arithmetic inside probe generation; `r04` keeps the identical H.22 prime-ideal proposal distribution and root-splitting logic, but replaces schoolbook arithmetic modulo candidate $p$ by Toom-$2^{17}$ multiplication ($Q_0 = 2^{17}$) plus one precomputed reciprocal $h = \lfloor 2^{2s}/p \rfloor$ per candidate for one-subtraction Barrett reduction, and restricts polynomial divisions inside powering loops to pre-normalized monic moduli.

**Completeness:** Yes, both remain complete, verified, all-tape-terminating randomized factoring algorithms for every fixed $N \ge 2$ with multiplicities, bounding total expected bit cost—not a single stage. Failed epochs advance a persistent trial divisor (handling finite exceptional $N$ and bad tapes), verified public squares split $N$ with conditional probability $\ge 1/2$ via the E.5 private root fibre, geometric fresh-epoch tails give expected split cost, and the verified recursion tree has $O(\log N)$ nodes.

---

### 2. What has bit length $\exp(\Theta(\Lambda))$, batch methods, and the $O(s^{18/17})$ audit

* **What object has exponential bit length and why:** A character probe is **not** a product of $L[1/3]$-many primes. It is a **single** probable-prime integer $p \in (2^{S^*-1}, 2^{S^*}]$ (paired with a root $u$ of $f \bmod p$ representing a degree-1 prime ideal) used to separate non-squares unconditionally without assuming GRH for $L'/K = K(\sqrt{\gamma})/K$. In KeyBreak H.22, the unconditional Lagarias–Odlyzko Chebotarev threshold sets $S^* = (2d)!(T^*)^4$ bits, where $d \sim \kappa (\log N / \log\log N)^{1/3}$ and $T^* = \operatorname{poly}(n)$. By Stirling's formula, the bit length $s = \operatorname{bit}(p) = S^*$ of **each individual candidate prime** satisfies
  $$\log s = 2d \log d + O(d + \log n) = \left(\tfrac{2}{3}\kappa + o(1)\right)\Lambda, \quad\text{so } s = \exp\bigl((\tfrac{2}{3}\kappa + o(1))\Lambda\bigr).$$
* **Why product trees / Bernstein batch methods do not apply:** Candidates are tested sequentially by strong probable-prime tests and degree-$d$ polynomial root-splitting ($\gcd(X^p - X, f) \bmod p$ and Cantor–Zassenhaus powers $A^{(p-1)/2} \bmod h$). Each power requires $\Theta(s)$ squarings of $s$-bit residues modulo $p$. There is no multi-prime product to form and no batch of small inputs; every modular multiplication inside the binary powering loop has $s$-bit operands. (At the `r04` parameters, keeping `r03`'s $O(s^4)$ construction would cost $8(1.119)/3 = 2.984 \Lambda$, making arithmetic the bottleneck until accelerated; after `r04` drops it to $4849/2125 \approx 2.28188$, retained Jacobi signs at $2.2825$ become binding.)
* **Does $O(s^{18/17})$ hide an uncharged factor?** No. Although standard FFT/Schönhage–Strassen ($O(s \log s \log\log s)$) would give $s^{1+o(1)}$ and drop probe construction to $2\kappa$, Toom-$Q_0$ with fixed $Q_0 = 2^{17}$ is completely rigorous as an asymptotic bound for fixed $Q_0$:
  - Splitting into $Q_0$ limbs evaluates at $0, \dots, 2Q_0 - 2$, giving $m = 2Q_0 - 1$ recursive subproblems of bit length $\le \lceil s/Q_0 \rceil + C_{Q_0}$.
  - Since $(2Q_0 - 1)^{17} < (2Q_0)^{17} = 2^{17} \cdot (2^{17})^{17} = Q_0^{18}$, we have $m / Q_0^{18/17} < 1$ strictly. Above a fixed constant base threshold $s_0(Q_0)$, $m(\lceil s/Q_0 \rceil + C_{Q_0})^{18/17} \le (1 - \varepsilon)s^{18/17}$, absorbing all $O_{Q_0}(s)$ Vandermonde matrix scans and exact constant divisions by induction.
  - One $O(s^2)$ schoolbook division per candidate computes $h = \lfloor 2^{2s}/p \rfloor$. Since $0 \le \frac{z}{p} - \frac{zh}{2^{2s}} < \frac{z}{2^{2s}} < 1$ for $0 \le z < 2^{2s}$, $q = \lfloor zh/2^{2s} \rfloor \in \{\lfloor z/p \rfloor - 1, \lfloor z/p \rfloor\}$, so $z - qp \in [0, 2p)$ needs at most one subtraction and costs $O(s^{18/17})$.
  - Polynomial mod-$h$ reduction inside powering uses pre-normalized monic $h$ (no inversions inside the $s$-bit exponent loop); Euclidean step inversions compute $v^{p-2} \bmod p$, check $v \cdot v' \equiv 1 \pmod p$, and occur at most $\operatorname{poly}(n,d)$ times per candidate. Per-candidate cost is $\operatorname{poly}(n,d)(s^2 + s \cdot s^{18/17}) = \operatorname{poly}(n,d) s^{35/17}$; across $Q_{\rm pr} = \operatorname{poly}(n,d) S^*$ proposals (H.24), total bit cost is $\operatorname{poly}(n,d)(S^*)^{52/17}$.

---

### 3. Coexistence with the ~2.479 / 2.508 floors

Three distinct restricted-model assumptions are dropped successively:
1. **Stage-limit floor (`2.5076`):** Fixed $(\kappa, b) = (3/4, 19/20)$, one top width, and private bands restricted to $(17/60, 5/9)$.
2. **T1/T2 affine-descent design (`2.4794`):** Kept the **affine internal cutoff recurrence** ($b/\kappa > 225/178$ required so the fixed point $e_* < e_B$) and **schoolbook H.27 modular exponentiation** ($b + 2\kappa$).
3. **T3 §1 "schoolbook ledger" floor ($3(8/15)^{1/3} \approx 2.43288$, or $3(1/2)^{1/3} \approx 2.3811 > 7/3$ for any $\epsilon_G > 0$):** Assumes the ledger **charges H.27 schoolbook modular powering at $b + 2\kappa$** alongside the G.13/G.38 separate-period terminal constraint ($b + 16/(15\kappa b)$).

`r03` breaks through $2.479$ and $2.4329$ to $7/3 \approx 2.3333$ by **dropping the affine cutoff rule** (using excess contraction $\lfloor r E \rfloor$, allowing $b/\kappa < 1$) **and dropping schoolbook modular powering on retained relations in H.27** in favor of $O(s^2)$ binary Jacobi evaluation (lowering $b + 2\kappa$ to $b + \frac{4}{3}\kappa$). `r04` then also drops schoolbook $O(s^2)$ multiplication in **H.6 probe construction** (lowering $\frac{8}{3}\kappa$ to $\frac{104}{51}\kappa$).

---

### 4. Recomputation of the two binding rows

Recall $\log S^* = (\frac{2}{3}\kappa + o(1))\Lambda$ and retained occurrence count $A_{\rm occ} = \exp((b + o(1))\Lambda)$.

* **`r03` binding row (probe construction at $\kappa = 0.875 = 7/8$, $b = 0.865 = 173/200$):**
  H.24 tests $\operatorname{poly}(n,d) S^*$ candidates; each takes $\operatorname{poly}(n,d) s^3$ bit ops with schoolbook multiplication ($O(s)$ steps $\times O(s^2)$ mod-$p$ mult), totaling $\operatorname{poly}(n,d)(S^*)^4$:
  $$c_{\text{probe}} = 4 \cdot \frac{2\kappa}{3} = \frac{8}{3}\kappa = \frac{8}{3} \cdot \frac{7}{8} = \frac{7}{3} \approx 2.333333\ldots$$
  *(Check other rows: retained Jacobi signs give $b + \frac{4}{3}\kappa = \frac{173}{200} + \frac{7}{6} = \frac{1219}{600} \approx 2.03167$; private screen 512 is $\approx 2.332867 < 7/3$.)*

* **`r04` binding row (retained Jacobi evaluations at $\kappa = 1.119 = 1119/1000$, $b = 0.7905 = 1581/2000$):**
  Each retained occurrence runs binary Jacobi on an $s$-bit probe in $O(s^2)$ bit ops, totaling $\operatorname{poly}(n) A_{\rm occ} (S^*)^2$:
  $$c_{\text{signs}} = b + 2 \cdot \frac{2\kappa}{3} = b + \frac{4}{3}\kappa = \frac{1581}{2000} + \frac{4}{3} \cdot \frac{1119}{1000} = \frac{1581}{2000} + \frac{1492}{1000} = \frac{1581 + 2984}{2000} = \frac{4565}{2000} = \frac{913}{400} = 2.2825.$$
  *(Check probe construction in `r04`: $\frac{52}{17} \cdot \frac{2\kappa}{3} = \frac{104}{51} \cdot \frac{1119}{1000} = \frac{104 \cdot 373}{17 \cdot 1000} = \frac{4849}{2125} \approx 2.281882 < 2.2825$; private screen 512 is $\approx 2.282477 < 2.2825$.)*

---

### 5. Verdicts

* **`c = 7/3` (`r03`):** **ESTABLISHED** (conditional on RH + Dirichlet GRH + corrected KeyBreak; with the harmless wording note already flagged by the audit that the discrete recurrence handles terminal excess $E=1$ when visited rather than visiting $E=1$ on every $N$).
* **`c = 913/400 = 2.2825` (`r04`):** **ESTABLISHED** (conditional on RH + Dirichlet GRH + corrected KeyBreak).