# Independent Adversarial Referee Report

**Manuscript:** *Factoring every integer $N \ge 2$ in expected randomized bit time $L_N[1/3,\, C_m + o(1)] = L_N[1/3,\, 1.901883612\dots]$ assuming RH and Dirichlet GRH* ([paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex))  
**Companion artifacts audited:** All 9 Lean 4.35 modules in [lean/](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/lean), [run_corank_free_experiments.py](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/scripts/run_corank_free_experiments.py), and [corank_free_experiments.json](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/results/corank_free_experiments.json)

---

## Overall Verdict: **MAJOR REVISIONS**

The paper's core architectural idea—closing the $C_\triangle \to C_m$ gap without dense $\FF_2$-corank hypotheses via one-pass ($M = 1$) upfront bulk unary anchor peeling and lazy minimum-$\lpf$ interleaved upper-triangular instantiation—is mathematically sound, novel, and impressively clean. The variational identities, the exact rational schedules (`peelingSteps19019` and `ladderStepsR`), the ideal-level valuation soundness for Stage-3A/3B/4, the interleaved upper-triangularity, and the 9-module Lean 4.35 formalization (52 `#print axioms` checks, zero `sorry`/`admit`/`native_decide`) all check out.

However, the manuscript cannot be accepted in its current form because of **1 BLOCKING** analytic scale-collision bug in Links 2–3 (which makes the discrete-Gaussian Banaszczyk–Poisson equidistribution bound vacuous as written) and **4 MAJOR** mathematical/tabular defects (an invalid $m^\varepsilon = L_N[2/3,\varepsilon/\kappa]$ Perron bound in Link 1, 12 stale/incorrect `min slack` entries in Table 2, unfinished `\dots` placeholders and broken scalings in the proof of Proposition 4.1(a), and transpose/Moore-bound errors in Proposition 5.1(a)–(b)). Every defect has a concrete repair detailed below.

---

## Numbered Findings

### **[F1] BLOCKING — Scale collision in Links 2 & 3: $\sigma_Z$ collapses to $O(1)$ infinitely often, and $Q_z \approx \exp((\log N)^3)$ exceeds both $\sigma_Z$ and $|F_{m,k}(a,b)|$, making Banaszczyk–Poisson equidistribution vacuous**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L213), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L472), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L476-L482).
- **Issue:**
  1. **Collapse of $\sigma_Z$ (line 213):** With $d_3 = \lfloor \kappa (\log N/\log\log N)^{1/3}\rfloor = \kappa (\log N/\log\log N)^{1/3} - \theta$ ($\theta \in [0,1)$) and $M_3 = \lfloor N^{1/(d_3+1)}\rfloor$,
     $$\log\!\left(M_3^{-1}\exp\!\big(\kappa^{-1}(\log N)^{2/3}(\log\log N)^{1/3}\big)\right) = \frac{1-\theta}{\kappa^2}\ell(N) + O\!\big((\log\log N)^{4/3}\big).$$
     Whenever $\theta \to 1$ (infinitely many $N$), $1-\theta$ can be $O((\log N/\log\log N)^{-1/3})$, causing $\sigma_Z = O(1)$ (even $\sigma_Z = 1$), which destroys all discrete-Gaussian smoothing. Even at $\theta = 0$, $\sigma_Z \le L[1/\kappa^2 + o(1)]$.
  2. **Catastrophic blow-up of $Q_z$ (lines 472 & 476):** Choosing $z = (\log N)^3$ yields
     $$Q_z = \prod_{p \le z} p^{\lfloor \log z / \log p \rfloor} = \exp\!\big((1+o(1))(\log N)^3\big),$$
     which is super-exponentially larger than $\sigma_Z$, than $L[O(1)]$, and even than the entire algebraic norm $|F_{m,k}(a,b)| = \exp((\kappa^{-1}+\kappa B+o(1))(\log N)^{2/3}(\log\log N)^{1/3})$. Consequently, in line 472,
     $$24 d_3 \exp\!\left(-\frac{\pi \sigma_Z^2}{Q_z^2 L[O(1)]}\right) \longrightarrow 24 d_3 \gg 1,$$
     NOT $\exp(-L[\omega(1)])$.
  3. **Two additional formula errors in line 472:**
     - $\sigma_Z V_{\mathrm{bulk}}^{d_3 - 2}$ has exponent $(\kappa B + o(1))(\log N)^{2/3}(\log\log N)^{1/3}$ (not $(\kappa^{-1} + o(1))(\log N)^{2/3}(\log\log N)^{1/3}$; note $\kappa B \approx 1.333 \ne 0.713 \approx \kappa^{-1}$).
     - The conditional bivariate Gaussian correlation factor is inverted: $\sqrt{1 - \rho_{12\mid *}^2} \asymp |\Delta_{1,2}| / V_{\mathrm{bulk}}^2$ (vanishing for near-collinear pairs $|\Delta_{1,2}| \ll V_{\mathrm{bulk}}^2$), NOT $V_{\mathrm{bulk}}^2 / |\Delta_{1,2}|$ (which diverges as $|\Delta_{1,2}| \to 0$).
- **Drop-in fix:**
  - At line 213, replace the definition of $\sigma_Z$ by
    $$\sigma_Z := \big\lceil \exp\!\big((\log N)^{3/5}\big) \big\rceil.$$
    Since $\log \sigma_Z = (\log N)^{3/5} = o((\log N)^{2/3}(\log\log N)^{1/3})$, the algebraic norm log-size $(\kappa^{-1}+\kappa B+o(1))(\log N)^{2/3}(\log\log N)^{1/3}$ and its $L[1/3]$ smoothness exponent are completely unaffected, while $\sigma_Z$ never collapses with $\theta$.
  - At lines 472 and 476, replace $z = (\log N)^3$ by $z := (\log N)^{1/2}$. Then $Q_z = \exp((1+o(1))(\log N)^{1/2}) \ll \sigma_Z / L[O(1)]$, so $\exp(-\pi \sigma_Z^2 / (Q_z^2 L[O(1)])) = \exp(-\exp((2-o(1))(\log N)^{3/5}))$ is genuinely super-exponentially small.
  - At lines 480–482, tighten the number of pass-1 prime ideals in $(L[a_0], L[a_{1,j}]]$ dividing $(F_{m,k^*}(a^*,b^*))$ from the loose $d_3 n_b \asymp (\log N)^{4/3}(\log\log N)^{-1/3}$ to the actual bound
    $$\Omega_{(L[a_0], L[a_{1,j}]]}(F_{m,k^*}(a^*,b^*)) \le \frac{\log |F_{m,k^*}(a^*,b^*)|}{\log L[a_0]} = O\!\left(\left(\frac{\log N}{\log\log N}\right)^{1/3}\right) = O(d_3),$$
    so that the $k > z = (\log N)^{1/2}$ residual variance $O(z^{-1}(\log z)^{O(1)}) = O((\log N)^{-1/2+o(1)})$ and the Markov tail on $s(n) > \exp(20(\log z)^2)$ are both rigorously $o(1/d_3)$, while $t_{0,1}^{1-\beta_0} = 1 + o(1)$ continues to hold.
  - At line 472, change `(\kappa^{-1} + o(1))` to `(\kappa B + o(1))` and `V_{\mathrm{bulk}}^2 / |\Delta_{1,2}|` to `|\Delta_{1,2}| / V_{\mathrm{bulk}}^2`.

---

### **[F2] MAJOR — Link 1 smooth character-sum variance argument omits non-principality, invokes an unusable $m^\varepsilon = L_N[2/3,\varepsilon/\kappa]$ Perron bound, and prints an incorrect numerical bound ($2B - P_j - \frac{1}{3\kappa P_{j-1}} \ge 0.69$ is false)**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L458).
- **Issue:**
  1. The character-sum bound $|\sum_{n \le x,\, n \in S_y} \chi(n)| \ll_\varepsilon x^{1/2+\varepsilon} m^\varepsilon$ fails for the **principal** character $\chi_0 \pmod m$ (where the sum is $\Psi_m(x,y)$); it must specify **non-principal** $\chi \pmod m$.
  2. More fundamentally, here $m = Q_{3,m} \asymp M_3 = \exp(\kappa^{-1}(\log N)^{2/3}(\log\log N)^{1/3})$. Any fixed-$\varepsilon$ factor $m^\varepsilon = L_N[2/3, \varepsilon/\kappa]$ (and even the sharp GRH Lindelöf factor $\exp(O(\log m/\log\log m)) = \exp(O((\log N)^{2/3}(\log\log N)^{-2/3}))$) is exponentially larger than $L_N[1/3, 2B]$ and cannot be absorbed into $L_N[1/3, o(1)]$!
  3. The printed exponent $2B - P_j - \frac{1}{3\kappa P_{j-1}}$ evaluates to $0.649 < 0.69$ at $P_j = 1.0173$ ($B = 0.95095, P_{j-1} = 1.009648, \kappa = 1.40175$) and to $0.637 < 0.69$ at $P_j = 1.03$, contradicting the stated $\le L[-0.69 + o(1)]$.
- **Drop-in fix:** Replace the Perron $\zeta_y(s,\chi)$ shift with the cleaner, strictly valid **prime-GRH + Parseval** argument over $r_{3,m} \in (\frac{1}{2}M_3, \frac{3}{4}M_3]$:
  - For every non-principal $\chi \pmod{Q_{3,m}}$, Dirichlet GRH on the prime $b$-sum gives $|\sum_{\frac{1}{2}V < b \le \frac{3}{4}V,\, b\text{ prime}} \chi(b)| \ll V^{1/2}(\log(V Q_{3,m}))^2$ (with NO $Q_{3,m}^\varepsilon$ factor!).
  - Applying Fejér/Riesz majorization on $r_{3,m}$ and Parseval over $\chi \pmod{Q_{3,m}}$ to $\sum_{v \in I \cap S_y} \bar\chi(v)$:
    * On the source strip (6), $|I| = \frac{M_3 V_j}{16 q} \ll Q_{3,m}$, so distinct $v_q \in I$ are distinct $\bmod\, Q_{3,m}$, giving $\operatorname{Var}(Z_{\mathrm{rat}})/(\mathbb{E} Z_{\mathrm{rat}})^2 \ll \frac{q}{V_j^2} L[+\frac{1}{3\kappa P_{j-1}} + o(1)] = L[-(B + 2\zeta - \frac{1}{3\kappa P_{j-1}}) + o(1)] \le L[-0.70 + o(1)]$.
    * On the bulk strip (5), at most $\lceil |I|/Q_{3,m}\rceil \le V_{\mathrm{bulk}}$ integers $v \in I$ fall in any residue class $\bmod\, Q_{3,m}$, giving $\operatorname{Var}(Z_{\mathrm{bulk}})/(\mathbb{E} Z_{\mathrm{bulk}})^2 \ll V_{\mathrm{bulk}}^{-1} L[+\frac{1}{3\kappa P_{L-1}} + o(1)] = L[-(B + \zeta - \frac{1}{3\kappa P_{L-1}}) + o(1)] \le L[-0.71 + o(1)]$.
  - Both exponents genuinely satisfy $\le L[-0.69 + o(1)]$, preserving the $n_b$-sub-pool failure bound $\pi(L[R_{\mathrm{aux}}]) L[-0.69]^{n_b} \ll N^{-\omega(1)}$.

---

### **[F3] MAJOR — All 12 `min slack` entries in Table 2 are wrong (5 of them overstate the true slack)**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L308-L313) vs [CoppersmithUnaryPeeling.lean](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/lean/CoppersmithUnaryPeeling.lean#L291-L304) and [corank_free_experiments.json](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/results/corank_free_experiments.json#L18-L115).
- **Issue:** While all 12 rational triples $(P_{j-1}, P_j, a_{1,j})$ in Table 2 match `peelingSteps19019` identically and satisfy $\min(\text{bulk\_slack}, \text{src\_slack}) \ge 1.034 \times 10^{-6} > 10^{-6}$, **every single one** of the 12 printed `min slack` values in Table 2 is incorrect (likely stale from an earlier candidate ladder), and Steps 2, 5, 6, 8, and 9 overstate the true minimum slack:

  | Step $j$ | Printed in `paper.tex` | True `min slack` (= `bulk_peeling_slack`) |
  |---:|---:|---:|
  | 1 | $1.00 \times 10^{-6}$ | $1.91 \times 10^{-6}$ (`1.9071e-6`) |
  | 2 | $1.23 \times 10^{-6}$ | $1.21 \times 10^{-6}$ (`1.2052e-6`) |
  | 3 | $1.04 \times 10^{-6}$ | $1.85 \times 10^{-6}$ (`1.8481e-6`) |
  | 4 | $1.21 \times 10^{-6}$ | $1.43 \times 10^{-6}$ (`1.4294e-6`) |
  | 5 | $1.62 \times 10^{-6}$ | $1.31 \times 10^{-6}$ (`1.3087e-6`) |
  | 6 | $1.04 \times 10^{-6}$ | $1.03 \times 10^{-6}$ (`1.0344e-6`) |
  | 7 | $1.39 \times 10^{-6}$ | $1.59 \times 10^{-6}$ (`1.5912e-6`) |
  | 8 | $1.63 \times 10^{-6}$ | $1.14 \times 10^{-6}$ (`1.1389e-6`) |
  | 9 | $1.10 \times 10^{-6}$ | $1.04 \times 10^{-6}$ (`1.0351e-6`) |
  | 10 | $1.18 \times 10^{-6}$ | $1.25 \times 10^{-6}$ (`1.2466e-6`) |
  | 11 | $1.50 \times 10^{-6}$ | $1.78 \times 10^{-6}$ (`1.7827e-6`) |
  | 12 | $1.59 \times 10^{-6}$ | $1.88 \times 10^{-6}$ (`1.8786e-6`) |

- **Drop-in fix:** Replace the 12 `min slack` entries in lines 308–313 with the true rounded values above (`1.91`, `1.21`, `1.85`, `1.43`, `1.31`, `1.03`, `1.59`, `1.14`, `1.04`, `1.25`, `1.78`, `1.88`, each $\times 10^{-6}$).

---

### **[F4] MAJOR — Proof of Proposition 4.1(a) contains literal `\dots` placeholders, a `\sum`/`\prod` typo, and broken asymptotic scalings**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L296).
- **Issue:** Equation (6) itself is mathematically exact, and Part (b) is proved rigorously (and verified in Lean). However, the proof of Part (a) at line 296 has five defects:
  1. Two literal unfinished placeholders appear inside displayed formulas: `\log\frac{a_1 e}{\dots}` and `\log(\dots)`.
  2. The scaling of $n_1$ is wrong: $y_1^j / y_0^j = \exp((a_1 - a_0)\xi (\log N)^{2/3}(\log\log N)^{1/3})$, not $e^{t\ell(N)}$ with $0 \le t \le \frac{1}{3}(a_1 - a_0)\xi$.
  3. The prime-shell entropy is wrong: for $j = \xi L_0$ ($L_0 := (\log N/\log\log N)^{1/3}$), $\frac{1}{j!}(\sum_{y_0 < p \le y_1} p^{-1})^j = \frac{(\log(a_1/a_0)+o(1))^j}{j!} = \exp(-j\log j + O(j)) = \exp(-\frac{1}{3}\xi\ell(N) + o(\ell(N)))$, NOT $\exp((\frac{1}{3}\xi\log\frac{a_1}{a_0} - \frac{1}{3}\xi\log\xi + O(\xi))\ell(N))$.
  4. The tilted Dirichlet series writes `\sum_{p \le y_0}(1 - p^{-\sigma})^{-1}` instead of `\prod_{p \le y_0}(1 - p^{-\sigma})^{-1}`.
  5. The saddle-point shift $\sigma = 1 - \frac{\ell(N)}{3 a_0 \log y_0}\log(\dots)$ has $\frac{\ell(N)}{\log y_0} = \frac{1}{a_0} = \Theta(1)$ instead of $o(1)$.
- **Drop-in fix:** Replace the proof of (a) at line 296 with the elementary, self-contained derivation:
  > Write $L_0 := (\log N/\log\log N)^{1/3}$ so $\log X = \alpha L_0 \ell(N)$, $\log y_i = a_i \ell(N)$, and $\log L_0 = (\frac{1}{3}+o(1))\log\log N$. Factor $n = n_0 n_1 \le X$ with $P^+(n_0) \le y_0$, all primes of $n_1$ in $(y_0, y_1]$, and $j = \Omega(n_1) \le m_{\mathrm{cap}}$. Writing $j = \xi L_0$ ($\xi \in [0,c]$) and partitioning $n_1 \le X$ into $O(\log X)$ dyadic shells $n_1 \asymp \exp(\tau L_0 \ell(N))$ with $a_0 \xi \le \tau \le \min(\alpha, a_1 \xi)$, standard Canfield–Erdős–Pomerance / Hildebrand–Tenenbaum estimates give $\Psi(X/n_1, y_0) = (X/n_1)\exp(-(\frac{\alpha-\tau}{3 a_0} + o(1))\ell(N))$, while $\sum_{\Omega(n_1)=j,\, P^-(n_1)>y_0,\, P^+(n_1)\le y_1} n_1^{-1} \le \frac{1}{j!}(\sum_{y_0 < p \le y_1} p^{-1})^j = \frac{(\log(a_1/a_0)+o(1))^j}{j!} = \exp(-(\frac{\xi}{3}+o(1))\ell(N))$. For each $\xi$, the exponent loss $\frac{\alpha-\tau}{3 a_0} + \frac{\xi}{3}$ is minimized at $\tau = \min(\alpha, a_1\xi)$, giving $\frac{\alpha - (a_1-a_0)\xi}{3a_0}$ for $\xi \le \alpha/a_1$ and $\frac{\xi}{3} > \frac{\alpha}{3a_1}$ for $\xi > \alpha/a_1$; minimizing over $\xi \in [0,c]$ yields the upper bound $\max\{\frac{\alpha}{3a_1}, \frac{\alpha-(a_1-a_0)c}{3a_0}\} = E_{\mathrm{cap}}(\alpha, a_0, a_1, c)$. The matching lower bound follows by taking $j = \lfloor \min(c, \alpha/a_1) L_0\rfloor$ and restricting all prime factors of $n_1$ to $[y_1^{1-\eta}, y_1]$ (for arbitrary $\eta \in (0,1)$, where $\sum_{y_1^{1-\eta} \le p \le y_1} p^{-1} = \log\frac{1}{1-\eta} + o(1) > 0$), then letting $\eta \downarrow 0$.

---

### **[F5] MAJOR — Proposition 5.1(a)–(b): transpose error (`row` vs `col`) in Part (a) and eq. (11); Moore-bound-violating girth construction in Part (b) for all $w \ge 3$**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L421-L432).
- **Issue:**
  1. **Part (a) & eq. (11) (lines 421, 423, 431):** With $Q \in \FF_2^{U \times V}$ and $A_k \in \FF_2^{\Omega_k \times N_k}$, a vector $\psi \in \FF_2^V$ satisfies $Q\psi \in \operatorname{col}_{\FF_2}(Q) \subseteq \FF_2^U$ (not $\operatorname{row}_{\FF_2}(Q) \subseteq \FF_2^V$), and $R_k \psi \in (\ker A_k^\top)^\perp = \operatorname{col}_{\FF_2}(A_k) \subseteq \FF_2^{\Omega_k}$ (not $\operatorname{row}_{\FF_2}(A_k) \subseteq \FF_2^{N_k}$).
  2. **Part (b) (lines 426 & 431):** The proof constructs blocks of $w+1$ weight-$w$ rows with active column weights $\ge 2$ and pairwise overlap $\le 1$. By edge-counting, each block is the vertex-edge incidence matrix of $K_{w+1}$, whose bipartite Tanner graph has **girth $6$** for every $w \ge 3$ (from any triangle in $K_{w+1}$), NOT girth $\ge 2(w+1)$. Indeed, by the bipartite Moore bound, any $w$-regular incidence matrix with active column degree $\ge 2$ and Tanner girth $\ge 2(w+1)$ has at least $m_0(w) = \Omega((w-1)^{\lfloor w/2\rfloor})$ rows per connected component (and per nonzero vector in $\ker_{\FF_2}(A_k^\top)$), so disjoint components give nullity $\Theta(M / m_0(w))$ rather than $\Theta(M/w)$!
  3. **Part (c) (lines 427 & 431):** Since $W_k \subseteq W$ has $\dim W = \lfloor V/w\rfloor$, $\dim(W_k) = \Theta(M)$ only holds when $M = \Theta(V/w)$ (not for arbitrary $M \gg V$). Moreover, if $w$ is even, strictly $w$-weight rows all lie in $1_V^\perp$, so $\operatorname{rank}_{\FF_2}(Q) \le V - 1 < V$; getting $\operatorname{rank}_{\FF_2}(Q) = V$ requires either odd $w$ or interpreting "$w$-sparse" as row weight $\le w$.
- **Drop-in fix:**
  - In lines 421, 423, and 431, replace `row` with `col` in both $L_U$ (`\operatorname{col}_{\FF_2}(A_k)`) and eq. (11) (`\operatorname{col}_{\FF_2}(Q) \cap L_U`).
  - In Part (b) (lines 426 & 431), replace `M - \Theta(M/w)` with `M - \Theta(M / m_0(w))` (for $m_0(w) \mid M$ and $N_k > \frac{w}{2}M$), and replace the "$(w+1)$-cycle" construction with $B = M / m_0(w)$ disjoint copies of an explicit even-order $w$-regular graph $G_0$ of girth $\ge w+1$ (e.g., bipartite Erdős–Sachs / Ramanujan graphs; vertex-edge incidence matrix gives row weight $w$, column weight $2$, overlap $\le 1$, Tanner girth $\ge 2(w+1)$, and unique component kernel vector $1_{V(G_0)}$), pairing the $m_0(w)$ shared rows in each component into $m_0(w)/2$ identical pairs so $1_{V(G_0)}^\top R_k = 0$.
  - In Part (c) (lines 427 & 431), state $\dim_{\FF_2}(W_k) = \lfloor V/w\rfloor$ (with $M > N_k$ and $M = \Theta(V/w)$) and clarify row weight $\le w$ (or odd $w$) for $\operatorname{rank}_{\FF_2}(Q) = V$.

---

### **[F6] MINOR — Incorrect rounded values for the universal $M = 1$ slope constant**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L196), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L513).
- **Issue:** Exact evaluation to 50 digits (and [corank_free_experiments.json](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/results/corank_free_experiments.json#L12)) gives:
  $$\frac{12 a_{\mathrm{copp}}\eta_{\mathrm{copp}}}{1.03} = 1.203094034\dots, \qquad \frac{\kappa_u}{2} = 0.700876618\dots, \qquad \text{difference} = 0.502217417\dots$$
  Line 196 prints `1.202` (should be `1.203`) and line 513 prints `0.5015` (should be `0.5022`, directly contradicting `universal_M1_slope_excess_at_103: 0.5022174...` in the companion JSON!).
- **Drop-in fix:** Change `1.202` to `1.203` at line 196 and `= 0.5015 > 0.50` to `\approx 0.5022 > 0.50` at line 513.

---

### **[F7] MINOR — Per-epoch complexity mismatch ($2B + 2\zeta$ vs $2B$), Stage-3B index-$q$ strip enumeration when $q \gg V_j$, and multitape TM lookup cost for the Stage-3A anchor table**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L233-L235), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L252-L263), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L438), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L505).
- **Issue:**
  1. For a fixed schedule index $k$ ($\zeta = \zeta_k > 0$), $N_{\mathrm{bulk}} = \lceil L[2B + 2\zeta]\rceil$ and $N_{\mathrm{src}} = \lceil L[B + 2\zeta]\rceil$ give per-epoch complexity $L[2B + 2\zeta + o(1)]$ (still $< L[C_m + 2^{-k} + o(1)]$), NOT $L[2B + o(1)]$ as stated at line 438. (In fact, since `PeelingStepValidAt` already supplies strict positive slack $\mathrm{margin}_k > 0$ at $\zeta = 0$, setting $\zeta = 0$ in $V_{\mathrm{bulk}}, N_{\mathrm{bulk}}, V_j, N_{\mathrm{src}}$ eliminates the $2\zeta$ excess altogether!)
  2. In Stage 3B (lines 253–260), when $q \approx L[P_j] \gg V_j = L[(P_j+B)/2+\zeta]$ (e.g., $P_j = 1.0173$, $(P_j+B)/2 = 0.9841$), scanning all primes $b \in (\frac{1}{2}V_j, \frac{3}{4}V_j]$ per prime $q$ would cost $L[B + 0.984] = L[1.935] > L[C_m]$. Also, at $q = L[P_j]$, strip (6) contains $\asymp V_j^2/(q\log V_j) = L[B+2\zeta-o(1)]$ pairs (slightly below $N_{\mathrm{src}} = \lceil L[B+2\zeta]\rceil$). To run in $L[B + o(1)]$ per prime $q$, one must enumerate strip (6) directly over the $2$D sublattice $\Lambda_{q,m} = \{q \mid r_{3,m} b - Q_{3,m} a\}$ via Gauss reduction (including $\lambda_1(\Lambda_{q,m}) \ge \sqrt{q}/(\log N)^C$ in the rational-address-good check at line 252) and test $b$ for primality.
  3. On a **multitape Turing machine** (Theorem 1.1), the Stage-3A anchor table has size up to $T_{\mathrm{anc}} = L[\mu + a_{1,L} + o(1)] \approx L[0.965]$. Sequential random lookups per $q \in \mathcal{Q}_{3,j}$ would take $L[B + \mu + a_{1,L}] \approx L[1.916] > L[C_m]$ tape steps!
- **Drop-in fix:**
  - Either set $\zeta = 0$ in $V_{\mathrm{bulk}}, N_{\mathrm{bulk}}, V_j, N_{\mathrm{src}}$ (relying on `margin > 0`), or change line 438 to $L_N[1/3, 2B + 2\zeta + o(1)] \le L_N[1/3, C_m + 2^{-k} + o(1)]$.
  - In Stage 3B (lines 252–253), explicitly state 2D Gauss lattice enumeration of $\Lambda_{q,m}$ inside strip (6) (with $\lambda_1(\Lambda_{q,m}) \ge \sqrt{q}/(\log N)^C$ in the good-address check, enumerating up to $N_{\mathrm{src}}$ pairs).
  - In Stage 3A/3B/Section 6.3, state that on a multitape TM the Stage-3A anchor table is merge-sorted once by key $(m,k,q',s')$ ($L[\mu+a_{1,L}+o(1)]$), and each Stage-3B band $j$ resolves anchor lookups in batch via merge-sort + linear merge-join against the sorted table in $L \cdot L[2B - 0.1 + o(1)] \ll L[2B]$ bit operations.

---

### **[F8] MINOR — Machine-checked vs paper-only boundary slightly overstated; uniqueness clause of Theorem 1.2(c) unproved in text and unformalized in Lean**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L145), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L349-L356), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L521-L524), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L544), [CoppersmithUnaryPeeling.lean](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/lean/CoppersmithUnaryPeeling.lean#L102-L107), [CoppersmithUnaryPeeling.lean](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/lean/CoppersmithUnaryPeeling.lean#L611-L621).
- **Issue:**
  1. Theorem 1.2(c) (line 145) claims equality holds *uniquely* at $(B_{\mathrm{col}}, e_{\mathrm{bulk}}, \kappa, a) = (b_{\mathrm{copp}}, b_{\mathrm{copp}}, \kappa_u, a_{\mathrm{copp}})$. This is mathematically true, but the proof at lines 349–355 stops after $\max(2B_{\mathrm{col}}, 2e_{\mathrm{bulk}}) \ge C_m$, and `global_polynomial_sieve_coppersmith_lower_bound` only proves the inequality `C_m ≤ max (2 * B_col) (2 * e_bulk)` (despite its docstring at line 102; only the symmetric slice `bulk_margin_eq_zero_iff` is formalized in `CoppersmithConstants.lean`).
  2. Lines 521 and 544 characterize "everything else" not in Lean as purely analytic/complexity-theoretic, overlooking four paper-only items not formalized in the 9 Lean modules: Proposition 4.1(a), Proposition 5.1 (dense $\FF_2$ block-pooling obstructions), Proposition 6.1 (input reduction), and the uniqueness clause of Theorem 1.2(c).
  3. In `CoppersmithUnaryPeeling.lean` (lines 611–621), `exists_corank_free_peeling_schedule_lt_C_m_add_eps`'s conclusion asserts `A_10 < B`, `auxTerminalLoss + margin ≤ B`, and `PeelingChainValidAt`, without explicitly including the Stage-1 rate `< 1.897` (mentioned in its docstring at line 611) or Stage-2 slope `< 1`.
- **Drop-in fix:**
  - Append two lines to the proof of Theorem 1.2(c) (line 355): if $\max(B_{\mathrm{col}}, e_{\mathrm{bulk}}) = b_{\mathrm{copp}}$, then $0 \ge \mathrm{bulk\_margin}(\kappa,a) \ge (\frac{1}{3\kappa B_{\mathrm{col}}} - \frac{1}{3\kappa b_{\mathrm{copp}}}) + \frac{6a-\kappa}{3a}(b_{\mathrm{copp}} - e_{\mathrm{bulk}}) \ge 0$, forcing $B_{\mathrm{col}} = e_{\mathrm{bulk}} = b_{\mathrm{copp}}$ (since $\kappa < 6a$) and $\mathrm{bulk\_margin}(\kappa, a) = 0$, hence $(\kappa, a) = (\kappa_u, a_{\mathrm{copp}})$ by `bulk_margin_eq_zero_iff`.
  - Update lines 521 and 544 to explicitly list Proposition 4.1(a), Proposition 5.1, Proposition 6.1, and the asymmetric uniqueness clause of Theorem 1.2(c) among the paper-only proofs (or formalize the uniqueness clause in Lean).

---

### **[F9] MINOR — Omitted Stage-2 rational emission in the displayed dimension bound, and undefined symbols in Section 6**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L272), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L461), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L478), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L502).
- **Issue:**
  1. Line 272 writes $H \le |\mathcal{Q}_2| n_b^{O(1)} + (1 + d_3 n_b)(2 d_3 n_b^2)^L M_{\mathrm{priv}} n_b$. Stage 2's auxiliary trees have depth $D_2 = O(\log(1/\delta_k)) = O(k)$ (not $O(1)$ as $k$ grows under dovetailing), and Stage-2 rows also emit rational primes into Stage 3, so the base of $(2 d_3 n_b^2)^L$ should be $(M_{\mathrm{priv}} + |\mathcal{Q}_2| n_b^{O(k)}) n_b$. Since $k \ll L_k = O(2^k) = O((\log N/\log\log N)^{1/6})$, the asymptotic bound $H = n_b^{O(L_k)} L[B+o(1)] = L[B+o(1)]$ remains completely valid.
  2. Line 461 uses $\mathcal{B}_q$ and $Z_{\mathrm{src},1}$ without defining them.
  3. Line 478 uses $Z'_{\mathrm{anc}}(\mathfrak{p})$ without defining it (should either be $\mathbb{E}[Z_{\mathrm{anc}}(\mathfrak{p}) \mid \mathcal{E}_1]$ or explicitly defined as the $g_z$-proxy count).
  4. Line 502 (Proposition 6.3) uses $X(c)$ without defining $X(c) := X$ if $\sum_{i\in S} c_i = 0$ and $X'$ if $\sum_{i\in S} c_i = 1$.
- **Drop-in fix:** Include Stage-2's $n_b^{O(k)}$ tree size inside the Stage-3 base factor at line 272, and add one-clause inline definitions for $\mathcal{B}_q$, $Z_{\mathrm{src},1}$, $Z'_{\mathrm{anc}}(\mathfrak{p})$, and $X(c)$.

---

### **[F10] NIT — Minor notation, rounding, and wording polish**
- **Location:** [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L181), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L261), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L409), [paper.tex](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/paper/paper.tex#L550).
- **Details & fixes:**
  1. Line 181: in the $M=0$ discussion, `a_0 = B - \mu \approx 0.826` cites Coppersmith's $a_{\mathrm{copp}} \approx 0.826$, whereas at $C_\triangle$ the unpeeled optimum has $a_0 = B_\triangle(1 - z_*/6) \approx 0.831$ (and Table 3 spans $0.8268$–$0.8310$). Change `0.826` to `0.831` (or `0.827\text{--}0.831`).
  2. Line 261: `v_q` collides as both the cofactor integer `v_q := G_{3,m}(a,b)/q` and the valuation `v_q(G_{3,m}(a,b))` in `v_q-valuation v_q(...) = 1`. Change to `$q$-adic valuation $\operatorname{ord}_q(G_{3,m}(a,b)) = 1$`.
  3. Line 409: says `scale terminal loss by \sqrt{(r-1)/r} > 1/\sqrt{2} (linear_sieve_elements_optimal)`, whereas Lean proves the equivalent squared ratio `1/2 < (r-1)/r`. Clarify wording to `(squared ratio (r-1)/r > 1/2)`.
  4. Line 550: alongside noting that `[CT26]` is an unrefereed preprint, note for completeness that `[Bro26]` and `[Sul26]` are also preprints.

---

## Summary of Verified Components

The following mathematical, algorithmic, numerical, and formal components were independently audited and verified to be sound:

1. **Exact Constants, Variational Identities, and Table 1:**
   - Verified to 50 digits: $x_c = 0.8685170918\dots$, $C_m = 1.9018836118648394\dots$, $b_{\mathrm{copp}} = 0.9509418059\dots$, $a_{\mathrm{copp}} = 0.8259092118\dots$, $\eta_{\mathrm{copp}} = 0.1250325942\dots$, $\kappa_u = 1.4017532353\dots$, $z_* = 0.7623050650951572\dots$, $G(z_*) = 1.0630042991\dots$, $B_\triangle = 0.9519062931\dots$, $C_\triangle = 1.9038125862423582\dots$, $(64/9)^{1/3} = 1.9229994270765445\dots$.
   - Confirmed both Coppersmith balance identities $\frac{1}{3\kappa_u b_{\mathrm{copp}}} = 2\eta_{\mathrm{copp}}$ and $\frac{1}{\kappa_u} + \kappa_u b_{\mathrm{copp}} = 3 a_{\mathrm{copp}}^2$, the exact $M=1$ algebraic slack identity at lines 191–194, Lemma 4.2(a)–(b), double-root identity (8), and all Table 1 exponents and gap-closure percentages ($0.00\%, 89.98\%, 90.86\%, 99.92\%, 100.00\%$).
2. **Exact Rational Ladders (Tables 2 & 3):**
   - Verified 100% exact fraction match between Table 2 and `peelingSteps19019` (`CoppersmithUnaryPeeling.lean`, all 12 steps satisfy every `PeelingStepValidAt` constraint with bulk slack $\ge 1.034 \times 10^{-6}$ and source slack $\ge 2.995 \times 10^{-6}$), and between Table 3 and `ladderStepsR` (`MultiFieldRationalLadder.lean`, all 25 steps satisfy `StepValidReal` with hit slack $\ge 2.001 \times 10^{-5}$).
3. **Ideal-Level Valuation Soundness & Interleaved Upper-Triangularity (Section 3):**
   - Verified that Stage-3A filtering to $L[P_{L-1}]$-smoothness guarantees $j(\mathfrak{p}) \in \{1,\dots,L\}$ is always well-defined, and that the Stage-3A work bound $2B - \frac{1}{3\kappa P_{L-1}} + \mu \le 2B - \frac{1}{10}$ holds.
   - Rigorously verified the ideal-level vs norm-level distinction: for primitive $(a,b)$ with $q' \nmid a_{F_{m,k}}\operatorname{disc}(F_{m,k})\,b$, Kummer–Dedekind applies at $q'$, $(a - b\alpha)\OO_{K,(q')}$ is divisible *solely* by the unique degree-1 prime ideal $\mathfrak{p}_{i_0} = (q', \alpha - a b^{-1}\bmod q')$ with exact valuation $v_{\mathfrak{p}_{i_0}}(a - b\alpha) = v_{q'}(F_{m,k}(a,b))$ and $v_{\mathfrak{p}}(a - b\alpha) = 0$ at every other prime ideal $\mathfrak{p} \mid q'$ (including all degree-$\ge 2$ ideals). Thus even $v_{q'} \ge 2$ requires no anchor, odd $v_{q'}$ is made even at *every* prime ideal above $q'$ by adding the valuation-1 anchor row, $b > \frac{1}{2}V > L[a_{1,L}] \ge q'$ prime rules out $q' \mid b$, and ramified/index-dividing primes $\le L[a_{1,L}]$ dividing $a_{F_{m,k}}\operatorname{disc}(F_{m,k})$ are consistently handled upfront in $\mathcal{D}_0$ (with denominator ideal $\mathfrak{J}$ squared out by per-field parity columns in $c_{\mathrm{obs}}(f)$).
   - Verified that the interleaved column ordering $\mathcal{A}_{1,1}^{\mathrm{act}} \prec \mathcal{Q}_{3,1} \prec \dots \prec \mathcal{A}_{1,L}^{\mathrm{act}} \prec \mathcal{Q}_{3,L} \prec \mathcal{Q}_{2,\mathrm{alg}} \prec \mathcal{Q}_2$ (7) produces a 100% strictly upper-triangular $H \times H$ pivot submatrix with $1$s on the diagonal, and that $H = n_b^{O(L_k)} L[B+o(1)] = L[B+o(1)]$ holds across all dovetailed $2^k \le (\log N/\log\log N)^{1/6}$.
   - Verified zero unstated Dedekind GRH assumption enters anywhere, Link 2's $r=1$ Vandermonde orthogonal projection scale cancellation $(V_*/V_{\mathrm{bulk}})^{d_3-1}$ (line 471) and $\det(\mathcal{L}_{12}) = |\Delta_{1,*}\Delta_{2,*}\Delta_{1,2}|$ (line 472), and Link 4's conditional independence and Paley–Zygmund boosting across $K = \lceil L[\mu]\rceil$ shifts.
4. **Nine Lean 4.35 Modules & Deterministic Diagnostic Suite:**
   - Audited all 9 `.lean` files line-by-line: zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations in code; exact total of 52 `#print axioms` checks (`7 + 8 + 6 + 7 + 3 + 5 + 7 + 4 + 5 = 52`); all 20 Lean theorem/lemma names cited in `paper.tex` exist verbatim in `./lean/*.lean`.
   - Replayed all four diagnostic functions of [run_corank_free_experiments.py](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/scripts/run_corank_free_experiments.py) in memory: 100% exact match with [corank_free_experiments.json](file:///tmp/agy-referee-neon-v4-20261217090743-3165474-SFS623/pack/results/corank_free_experiments.json), confirming the finite lazy two-tier $34 \times 34$ rank-$34/34$ trial, the 4 squarefree/non-squarefree $U$-switch trials, and the supercritical/subcritical dense corank diagnostics.
   - Checked title-page attribution, Section 8 provenance/AI/vendor-overlap disclosure (remarkably thorough and candid), and all 9 bibliography entries (all cited, properly ordered, zero broken references).
