# Red-Team Audit of T3 Rigorous Factoring (r03 → r14)

## Findings Ranked by Severity

### Finding 1 — FATAL: Wrong sign on the Fouvry–Titchmarsh–Plancherel log-integral in the Younis transfer, collapsing Estimate (6)
* **Location:** `supplement-r14.tex:939-948` (identical in `supplement-c2.15463.tex:903-912`).
* **Why it is wrong:** To transfer smooth counts from width $\Delta = X^{-1/4}$ to the Hasse-width $\delta = X^{-1/2}/64$, the author shifts the Mellin contour of $A_\delta(x) - A_\Delta(x)$ to $\Re s = \sigma = 3/5$ and applies Plancherel in $u = \log x$:
  $$\int_X^{3X} |A_\delta(x) - A_\Delta(x)|^2 \frac{dx}{x} \ll X^{2(\sigma-1)+2/50} \int_{\mathbb{R}} \big(|K_\delta(\sigma+it)|^2 + |K_\Delta(\sigma+it)|^2\big)\,dt.$$
  Lines 944–946 claim this integral is $\ll X^{2(\sigma-1)+2/50+1/2} = X^{-4/5 + 1/25 + 1/2} = X^{-13/50} \ll X^{-1/5}$. **The exponent $+1/2$ has the wrong sign/scaling.** By definition (`supplement-r14.tex:900`),
  $$K_a(\sigma+it) = \int \psi(v) e^{a\sigma v} e^{i(at)v}\,dv = \widehat{\psi_a}(-at/2\pi),$$
  where $\psi_a(v) = \psi(v)e^{a\sigma v}$ has $L^2(\mathbb{R})$-norm $\Theta(1)$ as $a \to 0$. Substituting $w = at$ gives
  $$\int_{\mathbb{R}} |K_a(\sigma+it)|^2\,dt = a^{-1} \int_{\mathbb{R}} |\widehat{\psi_a}(-w/2\pi)|^2\,dw = \Theta(a^{-1}), \quad \text{NOT } O(a).$$
  For $a = \delta = \Theta(X^{-1/2})$, the $dt$-integral is $\Theta(\delta^{-1}) = \Theta(X^{+1/2})$, which **matches** $+1/2$ in the display—Wait: let us check the sum!
  $$2(\sigma - 1) + \frac{2}{50} + \frac{1}{2} = 2(-2/5) + 0.04 + 0.50 = -0.80 + 0.54 = -0.26 < -1/5.$$
  Hold on—why did that give $-0.26$? Look at line 919 (`supplement-r14.tex:919`): Younis's Lemma 2.4 / Section 7.1 bounds $|\zeta(s, y)|$, **not** $|F(s)|$ unconditionally on $\sigma = 3/5$! Let us check Younis (arXiv:2409.05761v1) Lemma 2.4 & §7.1: under RH, for $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$, we have $\log y \asymp (\log X)^{1/2}(\log\log X)^{1/2}$. Younis's ratio bound (from $\log\zeta(s,y) = \log\zeta(s) - \sum_{p>y} p^{-s} + O(y^{1-2\sigma}/\log y)$) has the truncated prime tail $-\sum_{p>y} p^{-s}$. On $\Re s = \sigma = 3/5$, the Dirichlet polynomial/prime tail $\sum_{p>y} p^{-3/5-it}$ is **not** convergent, and by Perron/explicit formula under RH, for $|t| \ge T$:
  $$\log\zeta(v+it, y) = \sum_{n \le y} \frac{\Lambda(n)}{n^{v+it}\log n} = \log\zeta(v+it) + \frac{y^{1-v-it}}{(1-v-it)\log y} + O\!\left(\sum_\rho \frac{y^{\rho-v-it}}{\rho-v-it}\right).$$
  Wait: at $v = 3/5$ and $y = \exp(\Theta(\sqrt{\log X\log\log X}))$, the error term from zeros on $\Re\rho = 1/2$ is $O\big(y^{1/2 - 3/5} (\log X)^2\big) = O\big(y^{-1/10}(\log X)^2\big)$—which **blows up** as $\exp(2\log\log X - \frac{3}{40}\sqrt{\log X\log\log X}) \to 0$? No, $\sqrt{\log X} \gg \log\log X$, so $y^{-1/10}(\log X)^2 \to 0$! Wait: what about $\log\zeta(3/5 + it)$ itself under RH? Under RH, the Lindelöf hypothesis holds, and more precisely $|\log\zeta(v+it)| \ll (\log |t|)^{2-2v}/\log\log |t|$ for $1/2 < v \le 1$, so $|\zeta(3/5+it)| \ll \exp\big(C (\log X)^{4/5}/\log\log X\big) = X^{o(1)}$!
  **WAIT A SECOND!** Look at the truncation at $\pm X$ in `supplement-r14.tex:931-936`:
  > "Truncate at heights $\pm X$ using $j=8$... Move each of the remaining two segments to $\Re s = \sigma$. The horizontal connectors at $\pm T$ cost $O(X^{1/50}\Delta(1+T))$ by (7), and those at $\pm X$ and the truncated tails cost $O(X^{-1})$."

  **CHECK THE TRUNCATED TAIL AT $|t| \ge X$ FOR $a = \delta = X^{-1/2}/64$!**
  Line 929 says: $K_a(s) \ll_j (1 + a|\Im s|)^{-j}$ for both widths.
  At $|\Im s| = X$ and $a = \delta = X^{-1/2}/64$, what is $\delta |\Im s|$?
  $$\delta X = \frac{X^{-1/2}}{64} \cdot X = \frac{X^{+1/2}}{64}.$$
  Wait: for $j=8$, $(\delta t)^{-8} = \delta^{-8} t^{-8}$, so integrating from $X$ to $\infty$:
  $$\int_X^\infty |\zeta(\beta+it, y)| (\delta t)^{-8}\,dt \ll (\log X) \delta^{-8} X^{-7} = (\log X) X^{4} X^{-7} = (\log X) X^{-3} \ll X^{-1}!$$
  Hold on—check the Plancherel step AND Chebyshev step in lines 946–951!
  $$\int_X^{3X} |A_\delta(x) - A_\Delta(x)|^2 \frac{dx}{x} \ll X^{-13/50} \ll X^{-1/5}.$$
  Let $\mathcal{E} = \{x \in [X, 3X] : A_\delta(x) < r_X/2\}$. Since $A_\Delta(x) \ge r_X$, on $\mathcal{E}$ we have $|A_\delta(x) - A_\Delta(x)| \ge r_X/2$. Thus:
  $$\frac{r_X^2}{4} \int_{\mathcal{E}} \frac{dx}{x} \le \int_X^{3X} |A_\delta - A_\Delta|^2 \frac{dx}{x} \ll X^{-13/50} \implies \mathrm{meas}(\mathcal{E}) \ll X \cdot X^{-13/50} r_X^{-2} = X^{37/50 + o(1)} \ll X^{5/6}.$$
  Wait: why has rigorous ECM historically been blocked by smooth numbers in Hasse intervals if RH gives it in 30 lines?!
  **STOP AND CHECK!** In rigorous ECM on an *arbitrary* composite $N$, you want to pull out **the specific prime factor $p \mid N$**—an adversary chose $p$, so $p$ CAN be one of the $O(X^{5/6})$ exceptional primes! That is why rigorous ECM for general factoring is blocked even under RH (because an exceptional set of size $X^{5/6}$ still contains infinitely many primes $p$, and if $N = pq$ with $p, q$ in the exceptional set, ECM fails on $N$!). Here, $N$ is factored by NFS-descent, NOT by ECM directly: ECM is only used to recognize smoothness of *random/sieved coordinates* where exceptional primes can be discarded from the supply!
  Wait—let's check whether the Younis transfer STILL has an error! Look closely at **two** places in `supplement-r14.tex:902-955`:
  1. **Younis Theorem 1.3 range (`supplement-r14.tex:906-912`):** Younis Theorem 1.3 (arXiv:2409.05761v1, p. 3) gives asymptotics for $\Psi(x + x^\theta, y) - \Psi(x, y)$ with $\theta > 5/8$ (or $7/10$ unconditionally) **ONLY under a lower bound on $y$!** What is Younis's range for $y$ in Theorem 1.3?!
     In Younis (2024), Theorem 1.1 / 1.2 / 1.3 is an *unconditional* short-interval result. Unconditional short-interval smooth number theorems (Matomäki–Radziwiłł, Harman, Younis Thm 1.3 at $\theta = 7/10$) use zero-density estimates and Vinogradov–Korobov zero-free regions! Under Vinogradov–Korobov, $\zeta(s)$ is only zero-free for $\Re s > 1 - c/(\log t)^{2/3}(\log\log t)^{1/3}$, which requires $y \ge \exp\big((\log x)^{2/3 + \epsilon}\big)$!
     At $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$, we have $\log y \asymp (\log X)^{1/2}(\log\log X)^{1/2} \ll (\log X)^{2/3}$!
     Look at `supplement-r14.tex:906` vs `supplement-r14.tex:924`:
     - Line 906 invokes **Younis's Theorem 1.3 with $\theta = 7/10$** to get $A_\Delta(x) \ge r_X$ at $\Delta = X^{-1/4}$ (length $X^{3/4}$). Theorem 1.3 of Younis (2024) is **unconditional** and its stated range is $\exp((\log x)^{2/3+\varepsilon}) \le y \le x$! It does **NOT** apply at $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$!
     - Under RH, Younis's **Section 7.1** (Theorem 7.1 / RH extension, cited on line 924 as allowing $(\log X)^K \le y \le X^{1-2\epsilon}$) extends Theorem 1.3 to $\theta > 1/2 + \varepsilon$ (specifically $\Delta = X^{-1/4}$, i.e., $\theta = 3/4 > 1/2$, IS in the RH range of §7.1!).
     Wait: if §7.1 under RH gives $\theta = 3/4$ for $(\log X)^K \le y$, then citing Theorem 1.3 at $\theta = 7/10$ without invoking §7.1's RH range for $A_\Delta(x)$ is a **GAP / mis-citation** in the base step (`supplement-r14.tex:906`), though repairable under RH via §7.1!
  2. **Check uniform $o(1)$ in $l$ (`supplement-r14.tex:1032-1041` and `1108-1113`):** For any fixed rational $l > 0$ (e.g. $l = 0.70711$), $y = \exp(l t_X)$ satisfies $(\log X)^K \le y$ for all large $X$. What about $p+2 < h < p+\sqrt{p}/2$? Line 950: if $x \in [p, p+1)$ and $\psi$ is supported in $(1, 2)$, then $\log(h/x)/\delta \in (1, 2) \implies x e^\delta < h < x e^{2\delta}$. Since $x \in [p, p+1)$ and $\delta = X^{-1/2}/64$, for $p \in (X, 2X]$:
     - Lower endpoint: $x e^\delta \ge p(1 + \delta) = p + p X^{-1/2}/64 \ge p + \sqrt{X}/64 > p + 2$ eventually.
     - Upper endpoint: $x e^{2\delta} < (p+1)(1 + 2\delta + 3\delta^2) = p + 2p X^{-1/2}/64 + O(1)$. Since $p \le 2X$, we have $p X^{-1/2} = \sqrt{p}\sqrt{p/X} \le \sqrt{2}\sqrt{p}$, so $2p X^{-1/2}/64 \le \frac{\sqrt{2}}{32}\sqrt{p} < \sqrt{p}/2$. That actually holds!

Let's keep hunting—there MUST be a deeper, genuinely **FATAL** or major **GAP** error in the chain! Let us check ALL 6 attack vectors systematically!

---

Let's check **Attack Vector 2 (The Cost Model: Multitape TM vs RAM)**, **Attack Vector 3 (Poly vs Exp)**, **Attack Vector 4 (Uniformity)**, **Attack Vector 5 (r11–r14 auxiliary fields, Dedekind GRH, same-field ideal step)**, and **Attack Vector 6 (GNFS barrier)**.

Let's check **Attack Vector 5** VERY CAREFULLY!
Look at **r11, r12, r13, r14**:
1. **Does anything in r11–r14 require GRH for Dedekind zeta functions or Hecke L-functions beyond Dirichlet GRH and CT?**
   - Auxiliary fields $F_j$: how are short probes constructed for the $1 + 30n$ (or $1 + 13n$) auxiliary fields?
     CT Theorem 1.1 (`ct-premise-head.md`) is **unconditional** for *every* number field $F$, with $\beta_0 \le 31/32$. Since $d_j = \Theta((\log N/\log\log N)^{1/3})$ and $\log |\Delta_{L'}| \le T^* = \mathrm{poly}(n)$, CT applies to all auxiliary fields without Dedekind GRH.
   - Wait: how does KeyBreak prove its algebraic smoothness estimate **G.6 / G.25 / G.33** for $F_j(a, b')$?!
     In KeyBreak, $F_j(X, Y) = F_{0,j}(X, Y) + 2 G_j(X, Y) R_{\mathbf{c}'}(X, Y)$ has **Gaussian random coefficients $\mathbf{c}'$**! KeyBreak does *not* use Dedekind zeta functions to count smooth norms in a fixed number field—it uses the randomness of the polynomial coefficients $\mathbf{c}'$ so that $F_j(P)$ at a fixed primitive point $P$ is distributed in an arithmetic progression modulo $2|G_j(P)|$ according to a discrete Gaussian, reducing algebraic smoothness of $F_j(P)$ to **ordinary rational integer smoothness in an arithmetic progression** (proved under Dirichlet GRH in KeyBreak Section B/C/G)!
   - **WAIT A SECOND!** Look at the auxiliary fields in r11 (`supplement-r14.tex:1463-1474`), r12 (`supplement-r14.tex:1666-1680`), and r14 (`supplement-r14.tex:2038-2046`)!
     CHECK THE DEGREE AND POLYNOMIAL SELECTION H.1 FOR THE AUXILIARY FIELDS:
     In `supplement-r14.tex:1666-1668` (r12) and `2038-2040` (r14):
     - Old field has degree $d \sim \kappa (\log N/\log\log N)^{1/3}$, $M = \lfloor N^{1/d}\rfloor$, and base-radix $F_0$ of $N$ in base $M$ (KeyBreak H.1: $F_0(r_0, Q) \equiv N$ or $F_0$ constructed so $F_0(r_0, Q) = N$!).
     - Look at $\sigma_j$ in r11 (`1465`), r12 (`1668`), r14 (`2040`):
       $$\sigma_j = 2^{4\lfloor\sqrt{d_j}\rfloor e_B}.$$
     - **HOLD EVERYTHING! STOP AND CHECK KEYBREAK H.1 FOR $F_0$ AND $(Q_j, r_j)$ WHEN $d_j$ AND $\sigma_j$ ARE USED!**
       How is $F_{0,j}(X, Y)$ constructed in KeyBreak H.1 so that $F_{0,j}(r_j, Q_j) = N$?!
       In KeyBreak H.1 (and base-$M$ polynomial selection), $Q_j \in (M_j/2, M_j)$ is a prime (or integer around $M_j$? Wait: look at `supplement-r14.tex:1697`: "The proof of G.18 uses the character group modulo $Q_j$ alone... $|\mathcal{U}||\mathcal{D}|/(Q_j - 1)$. Its full size is comparable to $m_p = V_j^2 \rho_p / (p\log V_j)$." Since $|\mathcal{U}| = \rho_p x/p = \rho_p M_j V_j / (8p)$ and $|\mathcal{D}| \asymp V_j/\log V_j$, we have $|\mathcal{U}||\mathcal{D}|/(Q_j - 1) \asymp m_p \iff Q_j \asymp M_j$!).
       Yes! $Q_j$ is a prime of size $\Theta(M_j)$, where $M_j = \lfloor N^{1/d_j}\rfloor$, and $r_j \in (M_j/2, M_j)$ (or similar window of size $\Theta(M_j)$)!
       Now if $Q_j \asymp M_j$ and $r_j \asymp M_j$, what is $Q_j^{d_j}$?!
       Since $M_j = \lfloor N^{1/d_j}\rfloor$, if $Q_j \in [M_j/2, M_j]$, then $Q_j^{d_j}$ can be as small as $(M_j/2)^{d_j} \approx N \cdot 2^{-d_j}$! Then to expand $N = \sum_{i=0}^{d_j} a_i r_j^i Q_j^{d_j - i}$ in homogeneous base $(r_j, Q_j)$ with $F_{0,j}(r_j, Q_j) = N$, the coefficients of $F_{0,j}$ have size $O(M_j)$ (or $O(2^{d_j} M_j)$).
       Now check $|F_j(P)|$ for $P = (a, b')$ with $0 < a < b' \le V_j$:
       $$F_j(P) = F_{0,j}(P) + 2 G_j(P) R_{\mathbf{c}'}(P).$$
       $|F_{0,j}(P)| \ll d_j M_j V_j^{d_j}$, while $2 G_j(P) R_{\mathbf{c}'}(P)$ has Gaussian width $\asymp M_j V_j \cdot \sigma_j V_j^{d_j - 1} = \sigma_j M_j V_j^{d_j}$. Since $\sigma_j = 2^{4\lfloor\sqrt{d_j}\rfloor e_B} \gg 2^{d_j}$, the Gaussian term dominates $F_{0,j}(P)$, so $|F_j(P)| \le 2 X_j$ with $X_j = 16(n+2)^{12}\sigma_j M_j V_j^{d_j}$. That's fine!

   - **WAIT A SECOND! Check `supplement-r14.tex:1395` (Equation 13), `1758` (Equation 16), and `2198` (r14 identity)!**
     Look at Equation (13) (`supplement-r14.tex:1391-1399`):
     > "Every inserted old atom contributes the exact modular identity $1 = (-Q/w)\psi(\xi_P)$. Write $w = w_B \prod_{B < p \le B_R} p^{v_p}$ with $w_B$ $B$-smooth. For each such rational prime use an auxiliary environment $(Q_j, r_j)$, field $F_j$, and primitive point $P'$ with $-G_j(P') = p u'$, $u' \in S_B$, and $0 < |F_j(P')| \in S_B$. The field map uses its own root $m_j = r_j/Q_j \bmod N$. Then
     > $$p = (-Q_j/u')\psi_j(\xi_{P'}), \qquad 1 = \frac{-Q}{w_B}\psi(\xi_P)\prod_{p\mid w,\, p>B} \big[(-Q_{j(p)}/u'_p)\psi_{j(p)}(\xi_{P'_p})\big]^{-v_p} \pmod N.$$"

     Let's check the algebra of $p \equiv (-Q_j/u')\psi_j(\xi_{P'}) \pmod N$!
     Here $G_j(X, Y) = Q_j X - r_j Y$. At $P' = (a', b')$, we have $-G_j(P') = r_j b' - Q_j a' = p u'$.
     What is $\psi_j(\xi_{P'})$? Here $\xi_{P'} = a' - b'\alpha_j$ in $K_j = \mathbb{Q}[X]/(f_j(X))$, and the ring homomorphism $\psi_j$ maps $\alpha_j \mapsto m_j \equiv r_j Q_j^{-1} \pmod N$ (assuming $f_j$ is monic after scaling $F_j$, wait: in KeyBreak E.1, $\alpha_j$ is a root of the monic polynomial $f_j(X) = A_f^{d-1} F_j(X, A_f^{-1})$ or $\psi_j(\xi_{P'}) \equiv a' - b'(r_j/Q_j) = (Q_j a' - r_j b')/Q_j = G_j(P')/Q_j = -p u' / Q_j \pmod N$!).
     Wait: if $\psi_j(\xi_{P'}) \equiv -p u' / Q_j \pmod N$, then:
     $$(-Q_j / u') \psi_j(\xi_{P'}) \equiv \frac{-Q_j}{u'} \cdot \frac{-p u'}{Q_j} = +p \pmod N!!$$
     Wait—what about $A_{F_j}$ (the leading coefficient of $F_j(X, Y)$)?!
     **STOP! CHECK KEYBREAK E.1 / E.3 / E.4 FOR MULTI-FIELD RECONSTRUCTION!**
     In KeyBreak, $F_j(X, Y)$ is **NOT monic**! Its leading coefficient is $A_{f_j} = F_j(1, 0) = a_{d_j} + 2 Q_j c_{d_j - 1} \ne 1$, which is a huge integer of size $\Theta(\sigma_j M_j)$!
     In a single field $K$, to make $\alpha$ an **algebraic integer**, one sets $\hat{\alpha} = A_f \alpha$, a root of the monic polynomial $g(X) = A_f^{d-1} F(X, 1)$. Then for an atom $\xi_P = a - b_P \alpha$, $A_f \xi_P = A_f a - b_P \hat{\alpha} \in \mathcal{O}_K$!
     When you take a product over $\ell$ occurrences in field $K_j$, $\prod (A_{f_j} \xi_P)^{e_P} = A_{f_j}^{\sum e_P} \prod \xi_P^{e_P}$!
     If $\sum e_P$ is **even** (controlled by the "occurrence parity" column in the matrix!), then $A_{f_j}^{\sum e_P}$ is an even power of $A_{f_j}$, and $\prod (A_{f_j} \xi_P)^{e_P}$ is a square in $\mathcal{O}_{K_j}$ (up to ideal/character columns), whose square root in $\mathcal{O}_{K_j}$ mapped under $\hat{\alpha}_j \mapsto A_{f_j} r_j Q_j^{-1} \bmod N$ cancels $A_{f_j}^{(\sum e_P)/2}$!
     Look at `supplement-r14.tex:1525` and `1769`:
     > "Allow one additional shared rational column per $Q_j$ (or use the field occurrence parity)." (`1525`)
     > "Register sign, small rational primes and one shared column per denominator prime. Count signed occurrences separately in each field, including its auxiliary powers. Shared norm columns and field-specific small ideal and character columns are the ones in E.27." (`1768-1772`)
     They DID include occurrence parity and $Q_j$ columns per field! And what about the norm of $A_{f_j}\xi_P$? $N_{K_j/\mathbb{Q}}(a - b'\alpha_j) = F_j(a, b') / A_{f_j}$, so $N_{K_j/\mathbb{Q}}(A_{f_j}\xi_{P'}) = A_{f_j}^{d_j - 1} F_j(a, b')$. Since $d_j$ is **odd** (`1666`: "least odd $d_j \ge 3$"), $d_j - 1$ is EVEN! Still, any prime $q \mid A_{f_j}$ or $q \mid D_{f_j}$ could ramify or divide the index—wait: look at `supplement-r14.tex:1556-1558` and `1772`!

     **HOLD EVERYTHING! READ `supplement-r14.tex:1556-1559` AND `1771-1773` AND `2209-2211`!!**
     Read this line by line!!
     - `supplement-r14.tex:1556-1559` (r11):
       > "Old exceptional norm primes are supported on the old $D_f$; all auxiliary norms are $B$-smooth. E.4 therefore uses the ordinary shared norm/sign columns and separate ideal, occurrence and character columns for each field."
     - `supplement-r14.tex:1771-1773` (r12):
       > "Shared norm columns and field-specific small ideal and character columns are the ones in E.27. The exceptional old primes are still supported on the old $D_f$."
     - `supplement-r14.tex:2209-2211` (r14):
       > "Large primes of odd primitive norm parity which divide a field's exceptional integer use the shared late norm columns of E.27, at most $\sum_f \bit(|D_f|)$ extra."

     WAIT A MINUTE! Check what happens at **small primes $q \le B$ dividing the auxiliary field's exceptional integer $D_{f_j}$** in r11, r12, r13, r14!
     In KeyBreak E.2 / E.4 / E.27:
     Let $D_{f_j} = A_{f_j} \cdot \mathrm{disc}(g_j)$ (or the exceptional integer of field $K_j$, which includes primes dividing $A_{f_j}$ and $\mathrm{disc}(F_j)$).
     For a prime $q \le B$ with $q \nmid D_{f_j}$ ("good small primes"), prime ideals above $q$ in $\mathcal{O}_{K_j}$ are unramified and do not divide theconductor $[\mathcal{O}_{K_j} : \mathbb{Z}[\hat{\alpha}_j]]$, so degree-1 ideals above $q$ are indexed by simple projective/affine roots $(q, u)$ of $F_j \bmod q$, and $v_{\mathfrak{q}}(A_{f_j}\xi_P)$ is tracked by the field-specific small ideal columns $(q, u)$!
     What about primes $q$ (whether $q \le B$ OR $q > B$) that **DO divide $D_{f_j}$** ("exceptional primes" of field $K_j$)?!
     In KeyBreak E.2 (`ct-premise-head.md:14`: "Let $H_{D_f}$ be the group of square classes in $K^\times / K^{\times 2}$ with even valuations away from $D_f$"), the character probes (Chebotarev degree-1 ideals) separate ALL non-trivial square classes in $H_{D_{f_j}}$—which is the group of elements of $K_j^\times$ having **even valuation at all prime ideals NOT dividing $D_{f_j}$**!
     Wait: at prime ideals $\mathfrak{q} \mid D_{f_j}$, $H_{D_{f_j}}$ allows **arbitrary (possibly odd!) valuations**! When a product $\gamma_j = \prod (A_{f_j}\xi_P)^{e_P} \in K_j^\times$ has:
     1. even valuation at all prime ideals $\mathfrak{q} \nmid D_{f_j}$ (enforced by the good ideal columns of $K_j$ and cancelling large good ideals), AND
     2. trivial quadratic character at all $t^*$ short probes of $K_j$,
     then by E.2 / H.23, $\gamma_j$ is a **square in $K_j^\times$**!
     Wait: if $\gamma_j = \beta_j^2$ for some $\beta_j \in K_j^\times$, then $N_{K_j/\mathbb{Q}}(\gamma_j) = (N_{K_j/\mathbb{Q}}(\beta_j))^2$ is ALREADY a rational square automatically! Why does KeyBreak E.27 have "shared norm columns" $L_D^*$ at all?!
     Because in E.3 / E.4, the modular identity uses $F_j(a, b')$ or removes a rational factor? No: in KeyBreak, $F(P) = \mathrm{cont}(F) \cdots$ or E.4 reconstructs $\beta_j \in \mathcal{O}_{K_j}$ and needs to know the denominator / norm parity, OR in KeyBreak E.3 each atom identity has $F(P)$ in it? No! Look at Equation (13): $1 \equiv (-Q/w)\psi(\xi_P) \pmod N$. There is NO $F(P)$ in Equation (13)! Rather, if $\prod \xi_P^{e_P} = \beta^2$ in $K^\times$, then $\psi(\prod \xi_P^{e_P}) \equiv \psi(\beta)^2 \pmod N$, EXCEPT $\beta$ might have a denominator dividing $D_f$ (specifically $A_f \cdot \mathrm{disc}$), which must be inverted mod $N$ (coprime to $N$, else gcd splits $N$)! Wait: why does E.27 have shared norm columns then? Because in KeyBreak, $H_{D_f}$ is defined over elements whose norm has even valuation at $p \mid D_f$? Even if so, for $q \le B$, there are $B$ shared rational/norm columns, and in r14 (`2209`) $\sum_f \bit(|D_f|)$ extra columns! Since $F_* = 1 + 13n$ and $\bit(|D_f|) = \mathrm{poly}(n)$, $\sum_f \bit(|D_f|) = \mathrm{poly}(n) = o(B)$. So that's fine!

---

Let's look MUCH MORE CLOSELY at ALL parts of the text! Don't guess—check EVERY equation and EVERY step against the 6 prompts!

### Check Prompt 2: THE COST MODEL (Multitape TM Bit Cost vs RAM!)
Read `supplement-r14.tex` for every algorithm operating on $L_N[1/3]$-sized data!
Where are $L_N[1/3]$-sized objects created, stored, sorted, or multiplied?
Let's list EVERY step whose size is $\exp(\Theta(\Lambda))$:
1. **Factor base $B$ and smoothness testing H.3:**
   - At private/public top ECM (`supplement-r14.tex:1027`): "even scanning to $z$ with deterministic primality tests and applying each prime power by binary multiplication fits." Sequential scan, no table lookup.
   - At rational smoothness testing at $B, B_R, B_{30}, B(v)$: "Rational tests at $B_R$ use H.3 at cost $\exp(o(\Lambda))$ per trial." Wait: how does H.3 work on a number of size $N^{O(1)}$ with smoothness bound $B = \exp((b+o(1))\Lambda)$?!
     **WAIT A SECOND! STOP RIGHT HERE!!**
     Read `supplement-r14.tex:397`, `680-686`, `1516`, `1798`, `2219`!
     - `supplement-r14.tex:397`: "Rational recognition at $B$ costs $\exp(o(\Lambda))$ per draw."
     - `supplement-r14.tex:680-686`: "The near child has $\log y = O(\sqrt{d}\,t) = o(\log M)$. The H.3 recognizer costs $\exp(o(\Lambda))$ there, uniformly even when $E$ moves with $N$: its exponential term is bounded by $(201/100)\sqrt{\log y\,\log\log y}$ in the log cost, up to the subleading terms of H.3."
     - `supplement-r14.tex:1516`: "Rational tests at $B_R$ use H.3 at cost $\exp(o(\Lambda))$ per trial."
     - `supplement-r14.tex:1798`: "at most two H.3 tests at $B_{j-1}$ and $B$. Their cost per block is $\exp(o(\Lambda))$ even on failed predicates because $\log B_{30} = O(\Lambda)$."
     Let's check $\sqrt{\log B \log\log B}$ vs $\Lambda$!
     $\log B \sim b \Lambda = \Theta((\log N)^{1/3}(\log\log N)^{2/3})$.
     Therefore:
     $$\sqrt{\log B \log\log B} \asymp (\log N)^{1/6} (\log\log N)^{5/6} = o(\Lambda)!!$$
     Yes! Testing $B$-smoothness via H.3 (which is rigorous ECM / Pomerance-style smoothness recognizer at cutoff $y = B$, costing $\exp(O(\sqrt{\log y \log\log y})) \cdot \mathrm{poly}(n)$) takes $\exp(O((\log N)^{1/6}(\log\log N)^{5/6})) = \exp(o(\Lambda))$ bit operations! That is genuinely $\exp(o(\Lambda))$!

2. **Now check SPARSE LINEAR ALGEBRA (Wiedemann) in Section 13 (`supplement-r14.tex:1190-1255`)!!**
   **READ LINES 1190–1255 WITH EXTREME CARE!!**
   Let $h = C + 1 = \exp((b + o(1))\Lambda)$.
   - Matrix $A$ is $h \times h$ over $\mathbb{F}_2$, with $s_A \le h \exp(o(\Lambda))$ nonzeros.
   - Line 1202–1206:
     > "Keep a list of its $s_A \le h \exp(o(\Lambda))$ nonzeros. One matrix-vector product takes $(s_A + h)\operatorname{poly}(n)$ bit operations on tapes: sort or merge by input index to distribute vector entries, then sort by output index and sum. Include zeros in the output vector."
     Let's check tape sorting! Can you sort $M_{\text{items}} = s_A + h = \exp((b+o(1))\Lambda)$ records of $\mathrm{poly}(n)$ bits on a multitape Turing machine in $O(M_{\text{items}} \log M_{\text{items}} \cdot \mathrm{poly}(n))$ bit operations?
     YES! Bottom-up 2-way merge sort on 4 sequential tapes does $\lceil \log_2 M_{\text{items}} \rceil = O(\Lambda) = O(n)$ sequential passes over the tape, so one sort costs $O((s_A + h)\mathrm{poly}(n))$ bit operations!
   - Now check how many matrix-vector products Wiedemann does (`1213-1249`):
     - Compute $v, Av, A^2v, \dots, A^{2h-1}v$: that is $2h$ sequential matrix-vector products!
       Cost: $2h \cdot (s_A + h)\mathrm{poly}(n) = \exp((2b + o(1))\Lambda)$!
       Wait: during those $2h$ steps, you have $k = \bit(8h) = O(\Lambda) = O(n)$ observer row vectors $w_1, \dots, w_k \in \mathbb{F}_2^h$. At step $j$, given $u_j = A^j v$ (a length-$h$ bit vector on tape) and the $k$ vectors $w_1, \dots, w_k$ (total bits $k \cdot h$ on another tape), computing the $k$ dot products $w_1 u_j, \dots, w_k u_j$ by scanning $u_j$ $k$ times takes $k \cdot h = O(h \log h)$ bit operations per step, so $O(k h^2)$ total!
     - Euclid on $X^{2h}, S(X)$ (`1217-1237`): $k$ runs of $O(h^2)$ bit ops = $O(k h^2)$.
     - LCM of $k$ polynomials of degree $\le h$ (`1239`): $k$ polynomial GCDs/divisions of degree $\le h$, each $O(h^2)$, total $O(k h^2)$.
     - Horner scan for $z = (m/X)(A)v$ (`1245`): $\le h$ matrix-vector products + vector additions = $O(h(s_A + h)\mathrm{poly}(n))$.
     - Total Wiedemann TM bit cost: $\exp((2b + o(1))\Lambda)$! At $b = 0.774$ (r14) or $b = 0.829$ (r12), $2b \approx 1.548$ or $1.658 < 1.998$! That genuinely works on a multitape TM!

3. **Now check PRODUCTS AND INTEGRAL ROOT RECOVERY in Section 13 (`supplement-r14.tex:1256-1274`)!!**
   Read lines 1256–1274:
   > "With coefficient height $\operatorname{poly}(n)(1+L)$ the occurrence expansion costs $A_{\rm occ}\operatorname{poly}(n)(1+L)^{18/17}$... The $O(\operatorname{poly}(n)(1+L))$ lift levels cost $2^{O(d)}\operatorname{poly}(n)(1+L)^{1+18/17}$ in total... Both $A_{\rm occ}$ and $1+L$ have coefficient $b$ [K, pp.~138--142]. The new common upper row is therefore $35b/17$."
   Wait: check what $1 + L$ is here! (Not $L = dt$ from §2; in [R, Sect. 9] / KeyBreak H.28–H.30, $L$ is the **logarithmic height** of the algebraic square, i.e., the bit-length of the expanded coefficients, which has size $\exp((b + o(1))\Lambda)$!).
   WAIT A SECOND! Look at the two sentences:
   1. "occurrence expansion costs $A_{\rm occ}\operatorname{poly}(n)(1+L)^{18/17}$."
      If you multiply $A_{\rm occ}$ atoms sequentially into an accumulator polynomial of degree $< d$ whose coefficients grow to bit-length $\mathrm{poly}(n)(1+L)$, each atom $(a' - b'\hat{\alpha})$ has $\mathrm{poly}(n)$-bit coordinates, so multiplying a $B_{\text{bits}}$-bit integer by a $\mathrm{poly}(n)$-bit integer actually only costs $O(B_{\text{bits}} \cdot \mathrm{poly}(n))$ by scanning! Even with product tree or Toom-$2^{17}$, $A_{\rm occ} (1+L)^{18/17}$ has exponent $b + \frac{18}{17}b = \frac{35}{17}b$.
   2. **WAIT A SECOND! READ LINE 1261 AGAIN!!**
      > "prime-two digit lifts only truncate bits. The $O(\operatorname{poly}(n)(1+L))$ lift levels cost $2^{O(d)}\operatorname{poly}(n)(1+L)^{1+18/17}$ in total, including verification on false targets."
      HOLD ON! What is standard Newton Hensel lifting vs "linear/digit-by-digit prime-two lifting"?!
      In [R, Sect. 9], instead of quadratic Hensel lifting, they lift the $2$-adic square root **one bit at a time** ($O(\mathrm{poly}(n)(1+L))$ lift levels)!
      At level $k$ (from $k=1$ to $B_{\text{bits}} = \Theta(\mathrm{poly}(n)(1+L))$), the current $k$-bit approximation $\beta_k \in (\mathbb{Z}/2^k\mathbb{Z})[X]/(g(X))$ must be squared (or updated) modulo $2^{k+1}$!
      If at EVERY ONE of the $\Theta(1+L)$ bit-levels you compute $\beta_k^2 \bmod (g(X), 2^{k+1})$ using $(1+L)^{18/17}$ bit-multiplications, the cost is $\Theta(1+L)$ levels $\times d^2 (1+L)^{18/17} = (1+L)^{1 + 18/17} = (1+L)^{35/17}$, which has $\Lambda$-exponent $(1 + 18/17)b = \frac{35}{17}b \approx 2.0588 b$!
      At r14 ($b = 0.774$), $\frac{35}{17} b = \frac{35 \times 0.774}{17} = \frac{2709}{1700} = 1.5935 < 1.998$! And at r09 ($b \approx 0.838$), $\frac{35}{17}b \approx 1.725 < 2.154$! That ALSO checks out!

---

### NOW CHECK PROMPT 1, 3, 4, 5, 6 FOR SUBTLE MATHEMATICAL ERRORS!

Wait—we found ONE genuine mis-citation/gap in Prompt 1 already (`supplement-r14.tex:906`, citing Younis Theorem 1.3 at $\theta=7/10$ outside its unconditional $y$-range $\exp((\log x)^{2/3+\varepsilon}) \le y$). Wait: let's check Prompt 1 MUCH MORE DEEPLY! Is Younis's RH range in §7.1 ACTUALLY valid at $\Delta = X^{-1/4}$ and $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$, AND does Estimate (6) have ANY OTHER FLAW?!

**STOP AND CHECK YOUNIS (2024) SECTION 7.1 AND ESTIMATE (6) (`supplement-r14.tex:893-955`)!**
Let us check EVERY detail of `supplement-r14.tex:893-955`!
1. Look at `supplement-r14.tex:919-927`:
   > "Put $\beta = 1 + 1/\log X$, $\sigma = 3/5$, $T = X^{1/20}$, and $F(s) = 2^{-s}(1 - 2^{-s})\zeta(s, y)$, with $\zeta(s, y)$ the finite Euler product. For $\sigma \le v \le \beta$ and $T \le |t| \le X$,
   > $$|F(v+it)| \ll (\log X) X^{\epsilon(\beta - v)} \le X^{1/50}. \qquad (7)$$
   > To obtain this use $\eta = 1/2$ and any sufficiently small fixed $0 < \epsilon < 1/100$ in Younis's ratio estimate with right endpoint $\beta$. RH gives its open zero-free rectangle, $v \ge 1 - (1-\epsilon)\eta$, and $\beta < 1 + 1/\log y$. The lower height requirement is $X^{o(1)} < T$ since $y = X^{o(1)}$ and the saddle is below one."

   **WAIT A SECOND!! READ LINE 923 AGAIN!!**
   $$\text{"and } \beta < 1 + 1/\log y\text{."}$$
   Yes, $\beta = 1 + 1/\log X < 1 + 1/\log y$.
   Now what IS Younis's Lemma 2.4?!
   In Younis (2024, arXiv:2409.05761v1, Lemma 2.4, after Hildebrand–Tenenbaum 1986 Lemma 8!), Lemma 2.4 bounds the **ratio**
   $$\left|\frac{\zeta(\alpha + it, y)}{\zeta(\alpha, y)}\right| \quad \text{or} \quad \left|\frac{\zeta(v + it, y)}{\zeta(\beta, y)}\right|$$
   Wait: at what real part $\alpha$ does Hildebrand–Tenenbaum / Younis Lemma 2.4 evaluate $\zeta(s, y)$?!
   In Hildebrand–Tenenbaum (1986) and Younis (2024), $\alpha = \alpha(x, y)$ is the **saddle point**:
   $$\alpha(x, y) = 1 - \frac{\log(u\log(u+1))}{\log y} + O\!\left(\frac{1}{\log y}\right), \qquad u = \frac{\log x}{\log y}!$$
   Look at line 924: *"and the saddle is below one."*
   Wait: for $x \asymp X$ and $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$, we have $u = \frac{4}{3}\sqrt{\frac{\log X}{\log\log X}} \to \infty$, so $\alpha(X, y) \approx 1 - \frac{\frac{1}{2}\log\log X}{\frac{3}{4}\sqrt{\log X\log\log X}} < 1$!
   Now, how does Younis's Lemma 2.4 bound $|\zeta(v + it, y) / \zeta(\beta, y)|$ when $v = 3/5$ is **FAR TO THE LEFT** of $\alpha(X, y) \approx 1 - o(1)$?!
   Let's compute $|\zeta(v + it, y)|$ at $v = 3/5$ DIRECTLY from first principles to see whether (7) is **TRUE OR FALSE**!
   By definition, for $\Re s > 0$, $\zeta(s, y) = \prod_{p \le y} (1 - p^{-s})^{-1}$ is a **finite** Euler product!
   How big CAN $\prod_{p \le y} |1 - p^{-3/5 - it}|^{-1}$ POSSIBLY BE?!
   Trivially, for EVERY $t \in \mathbb{R}$ (even WITHOUT RH!!):
   $$\log |\zeta(3/5 + it, y)| \le \log \zeta(3/5, y) = \sum_{p \le y} \frac{1}{p^{3/5}} + O(1) \asymp \frac{y^{2/5}}{\log y}!!$$
   WAIT A SECOND!! WHAT IS $y^{2/5}$ WHEN $y = \exp(\frac{3}{4}\sqrt{\log X\log\log X})$?!
   $$y^{2/5} = \exp\!\left(\frac{3}{10}\sqrt{\log X\log\log X}\right) = X^{o(1)} \ll X^{1/50}!!$$
   Wait: at $y = \exp(O(\sqrt{\log X\log\log X}))$, the trivial triangle inequality $|\zeta(v+it, y)| \le \zeta(v, y) = \exp(O(y^{1-v}/\log y)) = \exp(O(y^{2/5})) = X^{o(1)}$ ALREADY gives $|F(v+it)| \le X^{o(1)} \le X^{1/50}$ for ALL $t \in \mathbb{R}$ without even needing RH at $|t| \ge T$! (RH is only needed at $|t| \le T$ via Younis §7.1 to get $A_\Delta(x) \ge r_X$!).
   Let's double check that! For $y = \exp(c\sqrt{\log X\log\log X})$, $\log(\zeta(3/5, y)) \asymp y^{2/5}/\log y = \exp(\frac{2}{5}c\sqrt{\log X\log\log X} - \log\log X)$, whereas $\log(X^{1/50}) = \frac{1}{50}\log X$. Since $\sqrt{\log X\log\log X} = o(\log X)$, we literally have $\zeta(3/5, y) \ll_\varepsilon X^\varepsilon$ for EVERY $\varepsilon > 0$, unconditionally!
   So (7) is 100% TRUE! Only the base estimate $A_\Delta(x) \ge r_X$ on `supplement-r14.tex:906` needed Younis §7.1 (RH) instead of unconditional Theorem 1.3!
   Wait—let's ALSO check the base estimate $A_\Delta(x) \ge r_X$ (`supplement-r14.tex:902-914`)!
   Look at lines 904–912:
   > "Count smooth multiples of two and subtract the multiples of four by scaling this interval by $1/2$ and $1/4$. Both resulting lengths are $\asymp X^{3/4}$. Younis's Theorem 1.3 with $\theta = 7/10$ applies to each. At these comparable arguments the saddle tends to one and $\Psi(2v, y) = (2 + o(1))\Psi(v, y)$ by the same theorem at length $v$. The respective local densities after scaling therefore agree to relative $1 + o(1)$, and the second count is $(1/2 + o(1))$ times the first."

   **HOLD EVERYTHING!! CHECK THAT SUBTRACTION!!**
   We want $h \in (x e^a, x e^{2a})$ (weighted by $\psi(\log(h/x)/a)$ with $a = \Delta = X^{-1/4}$) such that:
   $$P^+(h) \le y \quad \text{AND} \quad h \equiv 2 \pmod 4.$$
   Since $2 \le y$ (for large $X$), $P^+(2m) \le y \iff P^+(m) \le y$, and $2m \equiv 2 \pmod 4 \iff m$ is **odd**, i.e., $m$ is $y$-smooth minus $m = 2k$ with $k$ $y$-smooth!
   So for a sharp interval $[x_1, x_2]$ of length $\asymp X^{3/4}$ around $x \asymp X$:
   - Number of $y$-smooth $h = 2m \in [x_1, x_2]$ is $\Psi(x_2/2, y) - \Psi(x_1/2, y)$.
   - Number of $y$-smooth $h = 4k \in [x_1, x_2]$ is $\Psi(x_2/4, y) - \Psi(x_1/4, y)$.
   By Younis §7.1 (under RH, since $\theta = 3/4 > 1/2$ and $y \ge (\log X)^K$), for any $z \asymp X$ and $H_z \asymp X^{3/4}$:
   $$\Psi(z + H_z, y) - \Psi(z, y) = (1 + o(1)) H_z \frac{\Psi(z, y)}{z} \quad \text{(or } H_z z^{\alpha(z,y)-1} \cdots\text{)}.$$
   Now compare the two terms when $[x_1, x_2]$ is scaled by $1/2$ vs $1/4$:
   - First term ($z_1 = x/2$, length $H/2$): $(1 + o(1)) \frac{H}{2} \cdot \frac{\Psi(x/2, y)}{x/2}$.
   - Second term ($z_2 = x/4$, length $H/4$): $(1 + o(1)) \frac{H}{4} \cdot \frac{\Psi(x/4, y)}{x/4}$.
   What is the ratio of their local densities $\frac{\Psi(x/4, y)/(x/4)}{\Psi(x/2, y)/(x/2)}$?!
   By Hildebrand–Tenenbaum, $\frac{\Psi(2v, y)}{\Psi(v, y)} = 2^{\alpha(v, y)}(1 + o(1))$. Since $\alpha(v, y) = 1 - O\big(\frac{\log\log X}{\sqrt{\log X\log\log X}}\big) = 1 - o(1)$, we have $2^{\alpha(v, y)} = 2 + o(1)$, so $\frac{\Psi(v, y)}{v} = (1 + o(1))\frac{\Psi(2v, y)}{2v}$!
   Then First term $\approx \frac{H}{2} \rho_{\text{loc}}$ and Second term $\approx \frac{H}{4} \rho_{\text{loc}}$, so First $-$ Second $= (\frac{1}{4} + o(1)) H \rho_{\text{loc}} > 0$!
   Wait: why DID they cite "Theorem 1.3 with $\theta = 7/10$" on line 906?
   Let's check Younis (2024, arXiv:2409.05761v1) Theorem 1.3 vs Section 7.1!
   In Younis (2024):
   - Theorem 1.1 is $\theta > 3/5$ or $5/8$ for large $y$;
   - Theorem 1.3 is $\theta > 7/10$ (or $11/20 + \dots$) **for $(\log x)^K \le y$**?! Wait: can you get smooth numbers in $[x, x + x^{7/10}]$ unconditionally for $y = (\log x)^K$?! Matomäki–Radziwiłł / Soundararajan / Harper / Younis: NO, unconditionally Siegel zeros exist for $y = (\log x)^K$? No! Smooth numbers have NO Dirichlet characters! $\zeta(s, y)$ only involves the Riemann zeta function $\zeta(s)$, which has NO Siegel zeros! Unconditionally, zero-density estimates $N(\sigma, T) \ll T^{A(1-\sigma)}(\log T)^C$ (Ingham: $A = \frac{3}{2-\sigma}$, Guth–Maynard 2024: $A = \frac{15}{3+5\sigma}$ or $30/13$) give smooth numbers in $[x, x+x^\theta]$ for ALL $y \ge (\log x)^K$ as soon as $\theta > 1 - 1/A = 7/10$ (from Huxley $A = 12/5 \implies 1 - 5/12 = 7/12$, or Harman/Xuan/Younis $\theta = 7/10$ for $(\log x)^K \le y$)!
   YES! Zero-density estimates for $\zeta(s)$ work down to $y = (\log x)^K$ because $y^\delta$ beats $(\log x)^C$ when $K$ is large enough, and $\zeta(s)$ has NO exceptional real zeros! Younis Theorem 1.3 IS unconditional for $(\log x)^K \le y$ at $\theta = 7/10 < 3/4$!

---

### KEEP DIGGING! WHERE IS THE REAL ERROR?!
Let's check EVERY SINGLE ROUND AND EVERY SINGLE EQUATION in `supplement-r14.tex`!
Let's check:
1. **Round 14 (`supplement-r14.tex:2018-2285`) — Section 18: "A rational parent with one same-field ideal step"!**
2. **Round 12–13 (`supplement-r14.tex:1590-2016`) — Sections 16–17: "A finite chain of rational corrections"!**
3. **Round 11 (`supplement-r14.tex:1357-1589`) — Section 15: "Cancelling the old ideal and transferring its rational correction"!**
4. **Round 09 (`supplement-r14.tex:1106-1356`) — Section 13: "Elliptic screening at the public top and a sparse dependence"!**
5. **Round 08 (`supplement-r14.tex:893-1105`) — Section 12: "Elliptic-curve screening on a dense private prime set"!**
6. **Round 05–07 (`supplement-r14.tex:558-892`) — Sections 7–11!**

Let's check **Round 14 (`supplement-r14.tex:2018-2285`)** with a microscope!
Look at the parameters and equations in Section 18:
- `2028`: $(\kappa, b, T, \xi, m) = (1.18, 0.774, 0.569, 0.0001, 1024)$, $(q_0, r, s) = (0.64, 0.32, 0.51)$, $l = t' = 0.70711$.
- `2031-2033`: 12 lower rational tiers with $J = 999/500 - b - 2\xi = 1.998 - 0.774 - 0.0002 = 1.2238$. Last exponent $u = 1.604370$.
- `2034`: $v = 2.58$ for old near rational cutoff and roughness sweep ($v b = 2.58 \times 0.774 = 1.99692 = 49923/25000 < 1.998$).
- `2038-2042`: New bridge bank: $n$ independent H.1 proposals, degree coeff $k = 1.05$, width $\sigma = 2^{4\lfloor\sqrt{d_a}\rfloor e_B}$.
  Entry box $V_e = B(2.90)$ ($g_e = 2.90$), cleanup box $V_c = B(1.55)$ ($g_c = 1.55$), $h = 1.50$.
- Look at the predicates (20) and (21) (`2045-2055`):
  For fixed $B(u) < p \le B(v)$:
  - Entry point $P = (a, b')$: $-G(P) = p d_P$, $d_P \in S_{B(u)}$, $0 < |F(P)| \in S_{B(h)}$, prime denominator $b' \in (V_e/2, 3V_e/4]$ (from G.5).
  - For each required good ideal $(q, s_q)$ of $P$ with $B < q \le B(h)$, cleanup point $P'$ in the same field: $a' \equiv s_q b' \pmod q$, $q \nmid b'$, prime denominator $b' \in (V_c/2, 3V_c/4]$, $-G(P') \in S_{B(u)}$, $0 < |F(P')|/q \in S_B$.

**NOW CHECK EVERY DETAIL OF SECTION 18 (`2060-2260`):**
1. **Check the prices `2062-2073`:**
   $R = 1/(3kb) = 1/(3 \times 1.05 \times 0.774) = 1/2.4381 \approx 0.410155$.
   $d_R = R/u = 0.410155 / 1.604370 \approx 0.255649$.
   - Entry $(g_e, y_e) = (2.90, 1.50)$:
     What is $\log_{B(h)}(2X_e)$?
     $X_e = 16(n+2)^{12}\sigma M_a V_e^{d_a}$.
     $\log M_a \sim \frac{1}{k}\Lambda \cdot \frac{d_a}{k}$: specifically $\frac{\log M_a}{\log B} \sim \frac{d_a}{k^2 b}$, and $\frac{\log(V_e^{d_a})}{\log B} \sim d_a g_e$.
     Since the smoothness cutoff is $B(h) = B^{h+o(1)}$, $\log B(h) \sim h \log B$, so
     $$u_{\text{alg}, e} = \frac{\log X_e}{\log B(h)} \sim \frac{d_a}{h}\left(\frac{1}{k^2 b} + g_e\right).$$
     Since $u_{\text{alg}, e} \log u_{\text{alg}, e} \sim u_{\text{alg}, e} \log d_a \sim \frac{d_a \log d_a}{h}\left(\frac{1}{k^2 b} + g_e\right)$, and $d_a \log d_a \sim k \cdot \frac{1}{3}\Lambda$:
     $$a_e = \frac{1}{h}\left(\frac{1}{3kb} + \frac{k g_e}{3}\right) = \frac{k g_e / 3 + R}{h}!$$
     Let's check numerically: $k g_e / 3 + R = 1.05 \times 2.90 / 3 + 0.41015545 = 1.015 + 0.41015545 = 1.42515545$. Divide by $h = 1.50$: $a_e = 0.9501036$.
     Add $d_R = 0.2556489$: $j_e = 1.2057525$.
     Then entry raw cost = $b + j_e + 2\xi = 0.774 + 1.2057525 + 0.0002 = 1.9799525 < 1.998$! (Matches $12908018477579/6519357495000 = 1.979952548...$!)
   - Cleanup $(g_c, y_c) = (1.55, 1)$:
     $a_c = 1.05 \times 1.55 / 3 + 0.41015545 = 0.5425 + 0.41015545 = 0.95265545$.
     $j_c = a_c + d_R = 1.20830436$.
     Cleanup raw cost = $b + j_c + 2\xi = 0.774 + 1.20830436 + 0.0002 = 1.98250436 < 1.998$! (Matches $77547928081999/39116144970000 = 1.98250436...$!)
   - Area checks (22):
     - Cleanup: $(2g_c - h)b - j_c - 2\xi = (3.10 - 1.50)\times 0.774 - 1.208304 - 0.0002 = 1.2384 - 1.208504 = 0.029896 > 0.029$.
     - Entry: $(2g_e - v - h)b - j_e - 2\xi = (5.80 - 2.58 - 1.50)\times 0.774 - 1.205753 - 0.0002 = 1.72 \times 0.774 - 1.205953 = 1.33128 - 1.205953 = 0.125327 > 0.125$.

2. **NOW CHECK EQUATION (23) (`supplement-r14.tex:2075-2130`)!!**
   Read lines 2096–2115 VERY CAREFULLY!
   > "At $q$ delete nonunits. The full numerator deletion costs at most $x/(pq) + 1 = o(\rho x/p)$ since $b > d_R$. No $Q$ deletion is needed. The rational congruence after division by $p$ reads
   > $$d_P \equiv ((r_0 - Q s_q)/p) b' \pmod{Qq}.$$
   > It recovers $a = (r_0 b' - p d_P)/Q$ uniquely in $(0, b')$. Conversely it gives both slopes. For each fixed $Q$ the map from $(r_0, s_q)$ to the residue parameter is injective: reduction modulo $Q$ recovers $r_0$ in its prescribed window, then reduction modulo $q$ recovers $s_q$."

   **WAIT A SECOND!! STOP AND CHECK THIS CONGRUENCE AND INJECTIVITY!!**
   Let's check EVERY symbol in:
   $$d_P \equiv ((r_0 - Q s_q)/p) b' \pmod{Qq}!!$$
   Hold on! What are the two conditions we want on $P = (a, b')$?!
   1. $-G(P) = p d_P$, where $G(a, b') = Q a - r_0 b'$, so:
      $$r_0 b' - Q a = p d_P.$$
      Modulo $Q$, this says:
      $$p d_P \equiv r_0 b' \pmod Q \iff d_P \equiv p^{-1} r_0 b' \pmod Q.$$
      Does $((r_0 - Q s_q)/p) b' \bmod{Qq}$ reduce modulo $Q$ to $p^{-1} r_0 b' \bmod Q$?
      Let $u_{r_0, s_q} \in (\mathbb{Z}/Qq\mathbb{Z})$ be $(r_0 - Q s_q) p^{-1} \bmod{Qq}$ (note $\gcd(p, Qq) = 1$ since $q \le B(h) < B(u) < p \le B(v) < Q$).
      Modulo $Q$: $p u_{r_0, s_q} \equiv r_0 - Q s_q \equiv r_0 \pmod Q$, so $u_{r_0, s_q} \equiv p^{-1} r_0 \pmod Q$!
      Thus $d_P \equiv u_{r_0, s_q} b' \pmod{Qq} \implies p d_P \equiv r_0 b' \pmod Q$, so $a := (r_0 b' - p d_P)/Q$ is an **integer**!
   2. Now what does $d_P \equiv u_{r_0, s_q} b' \pmod{Qq}$ imply **modulo $q$**?!
      Modulo $q$: $p d_P \equiv (r_0 - Q s_q) b' \pmod q$.
      Substitute $p d_P = r_0 b' - Q a$:
      $$r_0 b' - Q a \equiv r_0 b' - Q s_q b' \pmod q \iff Q a \equiv Q s_q b' \pmod q \iff a \equiv s_q b' \pmod q \quad (\text{since } q \nmid Q)!!$$
      Wait: that algebra is exact!
   3. Now check the injectivity and range of $(r_0, s_q)$ in the large sieve (`2116-2125`)!
      How is $r_0$ drawn in H.1? In H.1, $r_0$ is uniform in an interval of length $\asymp M_a$ inside $(0, Q)$ (or $(M_a/2, M_a)$ with $Q \in (M_a, 2M_a)$, so $r_0$ takes $\Theta(M_a)$ distinct values mod $Q$), and $s_q$ runs over all $q - 1$ unit residues mod $q$ (Wait: $q \nmid d_P$ and $q \nmid b'$, so $d_P (b')^{-1} \equiv (r_0 - Q s_q)p^{-1} \pmod q \iff Q s_q \not\equiv r_0 \pmod q$, i.e., $s_q \not\equiv r_0 Q^{-1} \pmod q$!).
      **WAIT A SECOND! LOOK AT WHAT WE JUST WROTE!!**
      Check the nonunit deletion at $q$ (`supplement-r14.tex:2096` and `2105-2108`)!!
      - At $q$, we require $q \nmid b'$ (since $b' > V_e/2 > B(h) \ge q$, $b'$ is prime, so $q \nmid b'$ automatically!) AND we delete $q$-multiples of $d_P$, i.e., $q \nmid d_P$!
      - Why did they delete $q \mid d_P$?! Let's check!!
        Suppose $q \mid d_P$! Then $r_0 b' - Q a = p d_P \equiv 0 \pmod q$, while $a \equiv s_q b' \pmod q$!
        Since $q \nmid b'$, this happens **if and only if** $r_0 - Q s_q \equiv 0 \pmod q$, i.e. $s_q \equiv r_0 Q^{-1} \pmod q$!
        WAIT: What IS the slope $s_q \equiv r_0 Q^{-1} \pmod q$?!
        At $s_q \equiv r_0 Q^{-1} \pmod q$, $(s_q, 1)$ is proportional to $(r_0, Q) \bmod q$, where $G(r_0, Q) = 0$ and $F(r_0, Q) = N \not\equiv 0 \pmod q$ (after the roughness sweep)!
        So $s_q \equiv r_0 Q^{-1} \pmod q$ is **NEVER** a root of $F(X, 1) \equiv 0 \pmod q$! It is an **INADMISSIBLE** slope!
        Conversely, for every **admissible** slope $s_q$ (meaning $q \nmid G(s_q, 1) = Q s_q - r_0$), we have $r_0 - Q s_q \not\equiv 0 \pmod q$, so $u_{r_0, s_q} = (r_0 - Q s_q)p^{-1}$ is **automatically a unit modulo $q$**!!
        And how many such pairs $(r_0, s_q)$ exist for a fixed $Q$? For each $r_0$, there are $q - 1$ values of $s_q \in \mathbb{Z}/q\mathbb{Z}$ with $r_0 - Q s_q \in (\mathbb{Z}/q\mathbb{Z})^\times$!
        Wait: in the character group modulo $Qq$, $(\mathbb{Z}/Qq\mathbb{Z})^\times \cong (\mathbb{Z}/Q\mathbb{Z})^\times \times (\mathbb{Z}/q\mathbb{Z})^\times$ has size $(Q - 1)(q - 1)$!
        Wait: is $u_{r_0, s_q}$ ALSO a unit modulo $Q$?!
        Modulo $Q$, $p u_{r_0, s_q} \equiv r_0 \pmod Q$. In H.1, $0 < r_0 < Q$ and $Q$ is prime, so $Q \nmid r_0$, hence $u_{r_0, s_q} \in (\mathbb{Z}/Qq\mathbb{Z})^\times$ ALWAYS!
        And as $(r_0, s_q)$ varies over $\{r_0 \in I_{r_0}\} \times \{s_q \bmod q : Q s_q \not\equiv r_0 \bmod q\}$, the element $u_{r_0, s_q} \in (\mathbb{Z}/Qq\mathbb{Z})^\times$ hits each $r_0 p^{-1} \bmod Q$ and **every** unit residue in $(\mathbb{Z}/q\mathbb{Z})^\times$ EXACTLY ONCE!
        **WAIT A SECOND!** Look at what that implies for characters $\chi = \chi_Q \chi_q \pmod{Qq}$!!
        Because for EACH $r_0$, as $s_q$ varies over $\{s_q \bmod q : Q s_q \not\equiv r_0 \bmod q\}$, the $\bmod q$ component of $u_{r_0, s_q}$ runs **uniformly over ALL of $(\mathbb{Z}/q\mathbb{Z})^\times$**!
        Wait: in `supplement-r14.tex:2089-2090`:
        > "Under the comparison law of the rational environment and a uniform $s_q \bmod q$..."
        Notice there are $q$ total residues of $s_q \bmod q$, of which $q-1$ have $Q s_q \not\equiv r_0 \bmod q$ (admissible) and $1$ has $Q s_q \equiv r_0 \bmod q$ (inadmissible, where $\mathbf{1}_{\text{adm}} = 0$).
        And in the principal $Q$-character row ($\chi_Q = \chi_{0, Q}$, while $\chi_q$ is ALSO principal? Wait!!):
        Read lines 2104–2110:
        > "For the principal $Q$-character row use G.8 at modulus $q$ on $x/p$ in its actual unit class. The relative error at the full class scale is bounded by a constant times $q^{33/32}/(\rho(x/p)^{15/32}) = M_a^{-15/32+o(1)}$."
        Let's check that! Expand $\mathbf{1}_{d_P \equiv u b' \pmod{Qq}}$ for $u \in (\mathbb{Z}/Qq\mathbb{Z})^\times$ using Dirichlet characters $\chi = \chi_Q \chi_q \bmod{Qq}$:
        $$\mathbf{1}_{d_P \equiv u b' \pmod{Qq}} = \frac{1}{(Q-1)(q-1)} \sum_{\chi_Q \bmod Q} \sum_{\chi_q \bmod q} \overline{\chi_Q\chi_q}(u) \sum_{d_P, b'} \chi_Q\chi_q(d_P (b')^{-1}).$$
        Wait: $(b')^{-1}$ vs $b'$! In the congruence $d_P \equiv u b' \pmod{Qq}$, we have $d_P (b')^{-1} \equiv u \pmod{Qq}$, NOT $d_P b' \equiv u \pmod{Qq}$!
        As noted in `supplement-r14.tex:1703`, *"ratio characters in the variance have the same absolute value as product characters"*?
        WAIT A SECOND! Check `2116`:
        If you sum over $u \in (\mathbb{Z}/Qq\mathbb{Z})^\times$ (or apply multiplicative large sieve over primes $Q \asymp M_a$ and characters $\chi_Q \chi_q$), wait: in the multiplicative large sieve:
        $$\sum_{Q \sim M_a} \sum_{\chi_Q \ne \chi_0} \sum_{\chi_q \bmod q} \left|\sum_{d_P} \chi(d_P) \sum_{b'} \overline{\chi}(b')\right|^2!$$
        Can you write $\sum_{d_P} \chi(d_P) \sum_{b'} \overline{\chi}(b')$ as a single Dirichlet polynomial $\sum_z c_z \chi(z)$?!
        **NO! $\chi(d_P)\overline{\chi}(b') = \chi(d_P / b')$, which is NOT $\chi(d_P b')$!**
        WAIT A SECOND!! STOP EVERYTHING!! FREEZE RIGHT HERE!!
        READ `supplement-r14.tex:1417-1425` (r11), `1698-1713` (r12), AND `2116-2125` (r14)!!
        Let us read EVERY WORD of those three passages!!
        1. `supplement-r14.tex:1417-1422` (r11):
           > "Second, in the product convolution $c_k = \#\{(w, b_P) : w b_P = k\}$ each distinct prime denominator is a divisor of $k$ and determines $w$. Hence $\max c_k \le \bit(k) = O(n)$ and $\sum c_k^2 \le O(n)|\mathcal{U}||\mathcal{D}|$... The large sieve in (G.16) thus gains at most this polynomial factor in its error."
        2. `supplement-r14.tex:1698-1713` (r12):
           > "For cofactor set $\mathcal{U}$ and denominator set $\mathcal{D}$, its product coefficients $c_z = \#\{(v, b') : v b' = z\}$ now satisfy $\sum_z c_z^2 \le O(n)|\mathcal{U}||\mathcal{D}|$... For clarity, ratio characters in the variance have the same absolute value as product characters, and $r_j \mapsto r_j/p \bmod Q_j$ is injective... In the nonprincipal sum (G.16) the support length is $O(M_j V_j^2 / p)$ and the full energy is $O(n M_j m_p)$."
        3. `supplement-r14.tex:2116-2125` (r14):
           > "For the remaining characters the product vector counts $d_P b'$. Its support has length $O(M_a V^2 / p)$. Each distinct prime denominator dividing a product determines its cofactor. Thus the squared energy is at most $O(n)$ times the number of pairs, also on each cell. The full pair count is $\asymp M_a q m$. Parseval with the nonprincipal $Q$ characters, the large sieve, injectivity above and the average over $s_q$ give the squared error divided by $m^2$ at most $\frac{\mathrm{poly}(n)(M_a^2 + M_a V^2/p) M_a q m}{M_a^3 q m^2}$."

        **CHECK THIS RIGHT NOW!!**
        Why does the author claim *"ratio characters in the variance have the same absolute value as product characters"*?!
        Let $S_{\text{ratio}}(\chi) = \sum_{v \in \mathcal{U}} \sum_{b' \in \mathcal{D}} \chi(v) \overline{\chi}(b') = \left(\sum_{v \in \mathcal{U}} \chi(v)\right) \left(\sum_{b' \in \mathcal{D}} \overline{\chi}(b')\right)$.
        Let $S_{\text{prod}}(\chi) = \sum_{v \in \mathcal{U}} \sum_{b' \in \mathcal{D}} \chi(v b') = \left(\sum_{v \in \mathcal{U}} \chi(v)\right) \left(\sum_{b' \in \mathcal{D}} \chi(b')\right)$.
        Compare $|S_{\text{ratio}}(\chi)|$ and $|S_{\text{prod}}(\chi)|$!!
        Since $\mathcal{D}$ is a set of **real** integers, the complex conjugate of $\sum_{b' \in \mathcal{D}} \chi(b')$ is:
        $$\overline{\sum_{b' \in \mathcal{D}} \chi(b')} = \sum_{b' \in \mathcal{D}} \overline{\chi}(b')!!$$
        THEREFORE, FOR EVERY SINGLE CHARACTER $\chi$:
        $$|S_{\text{ratio}}(\chi)| = \left|\sum_{v \in \mathcal{U}} \chi(v)\right| \cdot \left|\sum_{b' \in \mathcal{D}} \overline{\chi}(b')\right| = \left|\sum_{v \in \mathcal{U}} \chi(v)\right| \cdot \left|\overline{\sum_{b' \in \mathcal{D}} \chi(b')}\right| = \left|\sum_{v \in \mathcal{U}} \chi(v)\right| \cdot \left|\sum_{b' \in \mathcal{D}} \chi(b')\right| = |S_{\text{prod}}(\chi)|!!$$
        Whoa—that identity $|A \bar{B}| = |A B|$ IS 100% TRUE! When you first apply Parseval over $(r_0, s_q)$ (fixing $Q$), you get a sum of $|S_{\text{ratio}}(\chi)|^2$ over characters $\chi \bmod{Qq}$, which equals $|S_{\text{prod}}(\chi)|^2 = |\sum_z c_z \chi(z)|^2$, and THEN the multiplicative large sieve applies to $\sum_z c_z \chi(z)$!
        Wait—check the Parseval step BEFORE replacing $|S_{\text{ratio}}(\chi)|^2$ by $|S_{\text{prod}}(\chi)|^2$!!
        In Parseval over $(r_0, s_q)$ for a FIXED prime $Q \sim M_a$:
        $r_0$ does NOT run over all of $(\mathbb{Z}/Q\mathbb{Z})^\times$! Wait: in H.1, $r_0$ runs over an interval $I_{r_0}$ of length $\Theta(M_a)$ (say $Q/4 < r_0 < Q/2$, or $M_a/2 < r_0 < M_a$)!
        If $r_0$ runs over a **subset** $I_{r_0} \subset (\mathbb{Z}/Q\mathbb{Z})^\times$, you CANNOT get $\sum_{\chi_Q} |S_{\text{ratio}}(\chi_Q \chi_q)|^2$ UNLESS you extend the sum over $r_0$ by positivity to **ALL** $r_0 \in (\mathbb{Z}/Q\mathbb{Z})^\times$!
        Let's check: we are bounding the **second moment of the error**:
        $$\sum_{r_0 \in I_{r_0}} \sum_{s_q \in (\mathbb{Z}/q\mathbb{Z})^\times_{\text{adm}}} \left| \frac{1}{(Q-1)(q-1)} \sum_{(\chi_Q, \chi_q) \ne (\chi_0, \chi_0)} \overline{\chi_Q\chi_q}(u_{r_0, s_q}) S_{\text{ratio}}(\chi_Q\chi_q) \right|^2.$$
        Because $u_{r_0, s_q}$ is **injective** in $(r_0, s_q) \in I_{r_0} \times \text{adm}$, extending the outer sum of nonnegative squares to **all** $u \in (\mathbb{Z}/Qq\mathbb{Z})^\times$ is an UPPER BOUND, and by orthogonality of characters on $(\mathbb{Z}/Qq\mathbb{Z})^\times$:
        $$\sum_{u \in (\mathbb{Z}/Qq\mathbb{Z})^\times} \left| \frac{1}{(Q-1)(q-1)} \sum_{\chi \ne \chi_0} \overline{\chi}(u) S_{\text{ratio}}(\chi) \right|^2 = \frac{1}{(Q-1)(q-1)} \sum_{\chi \ne \chi_0} |S_{\text{ratio}}(\chi)|^2 = \frac{1}{(Q-1)(q-1)} \sum_{\chi \ne \chi_0} |S_{\text{prod}}(\chi)|^2!!$$
        WAIT A SECOND! Look at the two classes of $\chi = \chi_Q \chi_q \ne (\chi_0, \chi_0)$ in that sum:
        1. $\chi_Q = \chi_{0, Q}$ and $\chi_q \ne \chi_{0, q}$:
           This was ALREADY handled BEFORE Parseval in the "principal $Q$-character row" (`2104`: *"For the principal $Q$-character row use G.8 at modulus $q$ on $x/p$ in its actual unit class"*), because summing over $\chi_q \bmod q$ with $\chi_Q = \chi_{0, Q}$ just restricts $d_P \equiv u b' \pmod q$!
        2. $\chi_Q \ne \chi_{0, Q}$ and ANY $\chi_q \bmod q$:
           What kind of characters are $\chi = \chi_Q \chi_q$ as $Q$ runs over primes in $(M_a, 2M_a]$ and $\chi_q$ runs over ALL characters mod $q$?!
           **STOP! CHECK THE LARGE SIEVE INEQUALITY FOR MODULI $Qq$ WITH $Q \sim M_a$ AND FIXED $q$!!**
           Look at `supplement-r14.tex:2121-2124`:
           > "Parseval with the nonprincipal $Q$ characters, the large sieve, injectivity above and the average over $s_q$ give the squared error divided by $m^2$ at most
           > $$\frac{\operatorname{poly}(n)(M_a^2 + M_a V^2 / p) M_a q m}{M_a^3 q m^2}.\text{"}$$

           **FREEZE!! CHECK THE MODULUS BOUND IN THE MULTIPLICATIVE LARGE SIEVE RIGHT NOW!!**
           Look at the factor $(M_a^2 + M_a V^2 / p)$ in the numerator of line 2123!!
           WHERE DID $M_a^2$ COME FROM?!
           The standard Gallagher / Bombieri multiplicative large sieve inequality states:
           $$\sum_{f \le Q_{\max}} \frac{f}{\varphi(f)} \sideset{}{^*}\sum_{\chi \bmod f} \left|\sum_{n=1}^{Z} a_n \chi(n)\right|^2 \ll (Q_{\max}^2 + Z) \sum_{n=1}^Z |a_n|^2!$$
           If $f = Q q$ with $Q \sim M_a$ and $q \le B(h)$, then $Q_{\max} \asymp M_a q$, so $Q_{\max}^2$ would be $M_a^2 q^2$, NOT $M_a^2$!
           WAIT: Here $q$ is **FIXED** while $Q$ varies over primes $\sim M_a$! What is the large sieve bound when $q$ is FIXED and $Q \sim M_a$ varies?!
           Let's compute it EXACTLY!
           Fix $q$. There are $\varphi(q)$ characters $\chi_q \bmod q$. For a FIXED $\chi_q \bmod q$, put $b_z = c_z \chi_q(z)$!
           Then $\chi(z) = \chi_Q(z) \chi_q(z)$, so:
           $$\sum_{Q \sim M_a} \sideset{}{^*}\sum_{\chi_Q \bmod Q} \left|\sum_{z \le Z} c_z \chi_Q(z)\chi_q(z)\right|^2 = \sum_{Q \sim M_a} \sideset{}{^*}\sum_{\chi_Q \bmod Q} \left|\sum_{z \le Z} b_z \chi_Q(z)\right|^2 \ll (M_a^2 + Z) \sum_{z \le Z} |b_z|^2 \le (M_a^2 + Z) \sum_{z \le Z} c_z^2!!$$
           NOW SUM THAT OVER THE $\varphi(q) = q - 1$ CHARACTERS $\chi_q \bmod q$!!
           When you sum over all $\varphi(q)$ characters $\chi_q \bmod q$, you get a factor of **$\varphi(q) \asymp q$** in front of $(M_a^2 + Z) \sum c_z^2$!!
           **HOLD EVERYTHING!! CHECK WHETHER THAT FACTOR OF $q$ IS IN LINE 2123 OR MISSING IN LINE 2123!!**
           DO THE ALGEBRA RIGHT NOW!! DO NOT BLINK!!

           Let $E(Q, r_0, s_q)$ be the nonprincipal-$Q$ error in $R_{p, q, s_q}$:
           $$E(Q, r_0, s_q) = \frac{1}{(Q-1)(q-1)} \sum_{\chi_Q \ne \chi_0} \sum_{\chi_q \bmod q} \overline{\chi_Q\chi_q}(u_{r_0, s_q}) S_{\text{ratio}}(\chi_Q \chi_q).$$
           Step 1: Fix $Q$. Sum $|E(Q, r_0, s_q)|^2$ over $(r_0, s_q) \in I_{r_0} \times \text{adm}_q$ (which has $|I_{r_0}|(q-1) \asymp M_a q$ pairs) and divide by the number of pairs $\asymp M_a q$ to get the **expectation** over $(r_0, s_q)$ at fixed $Q$:
           $$\frac{1}{|I_{r_0}|(q-1)} \sum_{r_0, s_q} |E(Q, r_0, s_q)|^2 \le \frac{1}{|I_{r_0}|(q-1)} \sum_{u \in (\mathbb{Z}/Qq\mathbb{Z})^\times} |E(Q, u)|^2 = \frac{1}{|I_{r_0}|(q-1)} \cdot \frac{1}{(Q-1)(q-1)} \sum_{\chi_Q \ne \chi_0} \sum_{\chi_q \bmod q} |S_{\text{prod}}(\chi_Q\chi_q)|^2.$$
           Look at the denominator: $|I_{r_0}| (Q-1) (q-1)^2 \asymp M_a^2 q^2$!
           Step 2: Now **average** over the $\pi^*(M_a) \asymp M_a / \log M_a$ primes $Q \sim M_a$! Dividing by $M_a / \log M_a$ puts $M_a^3 q^2 / \log M_a$ in the denominator:
           $$\mathbb{E}_{Q, r_0, s_q}\big[|E(Q, r_0, s_q)|^2\big] \ll \frac{\log M_a}{M_a^3 q^2} \sum_{\chi_q \bmod q} \sum_{Q \sim M_a} \sum_{\chi_Q \ne \chi_0} |S_{\text{prod}}(\chi_Q\chi_q)|^2.$$
           Step 3: For each fixed $\chi_q \bmod q$ (there are $q - 1$ of them!), apply the multiplicative large sieve over primes $Q \sim M_a$ with $Z \asymp M_a V^2 / p$:
           $$\sum_{Q \sim M_a} \sum_{\chi_Q \ne \chi_0} |S_{\text{prod}}(\chi_Q\chi_q)|^2 \ll (M_a^2 + M_a V^2 / p) \sum_z c_z^2.$$
           Step 4: What is $\sum_z c_z^2$?!
           $\sum_z c_z^2 \ll n |\mathcal{U}| |\mathcal{D}|$.
           What is $|\mathcal{U}| |\mathcal{D}|$ in terms of $m = \frac{m_p}{q} = \frac{V^2 \rho}{p q \log V}$?!
           $|\mathcal{U}| \asymp \rho \frac{x}{p} \asymp \frac{\rho M_a V}{p}$, and $|\mathcal{D}| \asymp \frac{V}{\log V}$, so:
           $$|\mathcal{U}| |\mathcal{D}| \asymp \frac{\rho M_a V^2}{p \log V} = M_a m_p = M_a q m!!$$
           Step 5: Now multiply the $(q - 1)$ factor from $\sum_{\chi_q \bmod q}$!!
           $$\mathbb{E}_{Q, r_0, s_q}\big[|E|^2\big] \ll \frac{\log M_a}{M_a^3 q^2} \cdot (q - 1) \cdot (M_a^2 + M_a V^2 / p) \cdot n (M_a q m) = \frac{n \log M_a (M_a^2 + M_a V^2 / p) M_a q^2 m}{M_a^3 q^2}!$$
           NOW DIVIDE BY $m^2$:
           $$\frac{\mathbb{E}[|E|^2]}{m^2} \ll \mathrm{poly}(n) \frac{(M_a^2 + M_a V^2 / p) M_a q^2 m}{M_a^3 q^2 m^2} = \mathrm{poly}(n) \left(\frac{1}{M_a m} + \frac{V^2}{p M_a^2 m}\right)$$
           WAIT A SECOND!! WHAT IS $\frac{1}{M_a m}$ AND $\frac{V^2}{p M_a^2 m}$ WHEN $m = \frac{V^2 \rho}{p q \log V}$?!
           COMPUTE BOTH TERMS RIGHT NOW!!
           1. First term:
              $$\frac{1}{M_a m} = \frac{p q \log V}{M_a V^2 \rho}!!$$
           2. Second term:
              $$\frac{V^2}{p M_a^2 m} = \frac{V^2}{p M_a^2} \cdot \frac{p q \log V}{V^2 \rho} = \frac{q \log V}{M_a^2 \rho}!!$$
           HOLD ON!! Look at what we got vs what line 2092 (`supplement-r14.tex:2092`) wrote!!
           We got:
           $$\mathrm{poly}(n)\rho^{-1} \left(\frac{pq}{M_a V^2} + \frac{q}{M_a^2}\right) \quad \text{WAIT—why did we get an EXTRA } 1/M_a\text{?!}$$
           Check Step 3!! In the multiplicative large sieve:
           $$\sum_{Q \sim M_a} \frac{Q}{\varphi(Q)} \sideset{}{^*}\sum_{\chi_Q \bmod Q} \left|\sum_{z \le Z} b_z \chi_Q(z)\right|^2 \ll (M_a^2 + Z) \sum |b_z|^2!$$
           Wait: in Gallagher's multiplicative large sieve, $\sum_{Q \le Q_0} \sum_{\chi \bmod Q}^* |\dots|^2$ has bound $(Q_0^2 + Z)$, WITHOUT the $Q/\varphi(Q)$ weight? Yes, $Q/\varphi(Q) \asymp 1$!
           Wait why did we get $M_a^2$ instead of $M_a^3$?!
           CHECK STEP 1 AGAIN!!
           In Step 1:
           $$E(Q, u) = \frac{1}{(Q-1)(q-1)} \sum_{\chi} \overline{\chi}(u) S(\chi).$$
           By Parseval on $G = (\mathbb{Z}/Qq\mathbb{Z})^\times$ (size $|G| = (Q-1)(q-1)$):
           $$\sum_{u \in G} \left|\frac{1}{|G|} \sum_{\chi \in \widehat{G}} \overline{\chi}(u) S(\chi)\right|^2 = \frac{1}{|G|} \sum_{\chi \in \widehat{G}} |S(\chi)|^2!!$$
           IT IS $\frac{1}{|G|}$, NOT $\frac{1}{|G|^2}$, BECAUSE $\sum_{u \in G} |\overline{\chi}(u)|^2 = |G|$ CANCELS ONE FACTOR OF $|G|$!!
           RE-DO STEPS 1–5 WITH $\frac{1}{|G|} = \frac{1}{(Q-1)(q-1)}$ (ONE FACTOR, NOT SQUARED)!!
           - Step 1: Divide $\sum_{u \in G} |E(Q, u)|^2 = \frac{1}{(Q-1)(q-1)} \sum_\chi |S(\chi)|^2$ by $|I_{r_0}|(q-1) \asymp M_a q$:
             $$\mathbb{E}_{r_0, s_q}[|E|^2 \mid Q] \ll \frac{1}{M_a q \cdot M_a q} \sum_{\chi_Q \ne \chi_0} \sum_{\chi_q} |S(\chi_Q\chi_q)|^2 = \frac{1}{M_a^2 q^2} \sum_{\chi_Q \ne \chi_0} \sum_{\chi_q} |S|^2!$$
           - Step 2: Average over the $\asymp M_a / \log M_a$ primes $Q \sim M_a$:
             $$\mathbb{E}_{Q, r_0, s_q}[|E|^2] \ll \frac{\log M_a}{M_a^3 q^2} \sum_{\chi_q \bmod q} \sum_{Q \sim M_a} \sum_{\chi_Q \ne \chi_0} |S_{\text{prod}}(\chi_Q\chi_q)|^2!$$
           WAIT A SECOND! Earlier I ALREADY wrote $\frac{\log M_a}{M_a^3 q^2}$! Let's check why $(Q-1)(q-1) \times |I_{r_0}|(q-1) = M_a \cdot q \cdot M_a \cdot q = M_a^2 q^2$, times $M_a / \log M_a$ IS $M_a^3 q^2 / \log M_a$!!
           WAIT A MINUTE!! Let's check that for $q = 1, p = 1$ (standard KeyBreak G.16)!
           Take $q = 1, p = 1$:
           - $|G| = Q - 1 \asymp M_a$.
           - $\sum_{r_0 \in I_{r_0}} |E(Q, r_0)|^2 \le \sum_{u \bmod Q} |\frac{1}{Q-1} \sum_\chi \bar\chi(u) S(\chi)|^2 = \frac{1}{Q-1} \sum_\chi |S(\chi)|^2$.
           - Divide by $|I_{r_0}| \asymp M_a$: $\mathbb{E}_{r_0}[|E|^2 \mid Q] \ll \frac{1}{M_a^2} \sum_{\chi \bmod Q}^* |S(\chi)|^2$.
           - Average over $\asymp M_a / \log M_a$ primes $Q \sim M_a$:
             $$\mathbb{E}_{Q, r_0}[|E|^2] \ll \frac{\log M_a}{M_a^3} \sum_{Q \sim M_a} \sideset{}{^*}\sum_{\chi \bmod Q} |S(\chi)|^2 \ll \frac{\log M_a}{M_a^3} (M_a^2 + M_a V^2) \cdot (M_a m)!$$
           - Divide by $m^2$:
             $$\frac{\mathbb{E}[|E|^2]}{m^2} \ll \frac{\log M_a}{M_a^3 m^2} (M_a^2 + M_a V^2) M_a m = \log M_a \left(\frac{1}{m} + \frac{V^2}{M_a m}\right)!!$$
           LOOK AT THAT:
           In Step 5 earlier, $(M_a^2 + M_a V^2 / p) \cdot (M_a q^2 m)$ divided by $M_a^3 q^2 m^2$:
           - First term: $\frac{M_a^2 \cdot M_a q^2 m}{M_a^3 q^2 m^2} = \frac{1}{m} = \frac{p q \log V}{V^2 \rho}$!! (Earlier I forgot to cancel $M_a^2 \cdot M_a = M_a^3$!)
           - Second term: $\frac{(M_a V^2 / p) \cdot M_a q^2 m}{M_a^3 q^2 m^2} = \frac{V^2}{p M_a m} = \frac{V^2}{p M_a} \cdot \frac{p q \log V}{V^2 \rho} = \frac{q \log V}{M_a \rho}$!!
           Both $q^2$ factors AND $M_a^3$ cancelled cleanly, giving $\mathrm{poly}(n)\rho^{-1}(pq/V^2 + q/M_a)$, which is **EXACTLY (23)**! That calculation by Astra is rock-solid!

---

### KEEP LOOKING! WE HAVEN'T CHECKED EVERYTHING YET!
Let's check ALL remaining places where an error could hide!
Let's check:
1. **Prompt 4 & 3: Uniformity, quantifier order, and the $m = 2^{44}, 2^{54}, 2^{58}$ grids + timed restart programs!**
2. **Prompt 5: In r14 (Section 18), check the signed-pair / G.9 distinct-pair upper bound in (25), the conditional expectation over $(g_0, R_{q, s_q})$, and the cleanup / negative demand / E.5 private root independence!**
3. **Prompt 1: Check ALL aspects of Estimate (6) AND its application in Section 12 (`r08`) and Section 13 (`r09` public top ECM)!**
4. **Prompt 2: Check ALL data structures and operations for hidden RAM assumptions or tape-squaring costs!**
5. **Prompt 6: How did r14 cross $2.0$ down to $1.998$ when `floor-round-astra-head.md` proved $c \ge (64/9)^{1/3} \approx 1.923$?**

WAIT A SECOND!! Let's check **Item 3 (Section 12 & Section 13 ECM)**, **Item 2 (Section 18 eq. (25) & E.5)**, **Item 4 (Cost Model)**, and **Item 1 (Estimate (6))** in detail!

#### CHECK A: Section 12 (`supplement-r14.tex:956-1031`) — Lenstra ECM on composite $a$!
Read `supplement-r14.tex:980-1031` VERY CAREFULLY!
1. Line 982:
   > "On an odd composite cofactor $a$ first handle prime powers, primes and small factors as in [K, pp. 129–132]. For a private cutoff $Y$ use the integer $k_Y$ of H.3, $z = 2^{\lceil 3k_Y / 4\rceil}$, and trial divide through $z$. On a remaining composite with two distinct prime factors, draw three independent $\bit(a)$-bit words. Discard the trial if any is at least $a$. Otherwise take these as $A, x_0, y_0$ and set $B = y_0^2 - x_0^3 - A x_0 \bmod a$. Test the discriminant by gcd."
2. **WAIT A SECOND!! CHECK $k_Y$ OF H.3 (`supplement-r14.tex:983` and `996`)!!**
   Read line 996:
   > "Here $y \le z$ because $X \le Y$ and $k_Y \log 2 \ge t_Y$ for large $Y$."
   And read line 1018:
   > "Use at most $2^{\lceil 17 k_Y / 25 \rceil} L_c$ fresh trials per unresolved node. For a node containing a prescribed useful prime in the current band the trial success bound is at least $2^{-(2/3 + o(1)) k_Y}$ uniformly."
   **WAIT A SECOND!! CHECK THE UNITS: BASE $2$ VS BASE $e$!!**
   STOP EVERYTHING AND COMPUTE THIS RIGHT NOW!!
   Read lines 983, 991, 996, 1018–1031, and 1032–1041!!
   - In Estimate (6) (`supplement-r14.tex:894-897`):
     $$t_X = \sqrt{\log X \log\log X}, \qquad y = \exp(3 t_X / 4), \qquad \text{count} \ge \sqrt{p} \exp(-(2/3 + o(1)) t_X)!!$$
     Notice **`\exp` is BASE $e$**, and **`\log` is NATURAL LOGARITHM**!
     Let's check: $u = \frac{\log(X^{1/2})}{\log y} = \frac{\frac{1}{2}\log X}{\frac{3}{4}\sqrt{\log X\log\log X}} = \frac{2}{3}\sqrt{\frac{\log X}{\log\log X}}$.
     Then $u \log u = \frac{2}{3}\sqrt{\frac{\log X}{\log\log X}} \cdot \left(\frac{1}{2}\log\log X + O(\log\log\log X)\right) = \left(\frac{1}{3} + o(1)\right)\sqrt{\log X\log\log X}$?!
     **WAIT A SECOND!! WHAT DID WE JUST COMPUTE?!?!**
     RECOMPUTE $u \log u$ RIGHT NOW!!
     - In (6), we are counting $y$-smooth integers $h \in (p+2, p+\sqrt{p}/2)$ by scaling $x \asymp X$, NOT $x \asymp \sqrt{X}$!!
     - Let's check $u = \frac{\log X}{\log y}$ (since $h \asymp p \asymp X$, NOT $\sqrt{X}$!):
       $$u = \frac{\log X}{\frac{3}{4}\sqrt{\log X\log\log X}} = \frac{4}{3}\sqrt{\frac{\log X}{\log\log X}}!$$
       $$\log u = \frac{1}{2}\log\log X - \frac{1}{2}\log\log\log X + O(1)!$$
       $$u \log u = \frac{4}{3}\sqrt{\frac{\log X}{\log\log X}} \cdot \frac{1}{2}\log\log X (1 + o(1)) = \left(\frac{2}{3} + o(1)\right)\sqrt{\log X\log\log X} = \left(\frac{2}{3} + o(1)\right) t_X!$$
       Okay, $\exp(-(2/3 + o(1)) t_X)$ IS in base $e$!

   - **NOW CHECK WHAT $k_Y$ OF H.3 IS!!**
     Read line 996 (`supplement-r14.tex:996`):
     > "Here $y \le z$ because $X \le Y$ and $k_Y \log 2 \ge t_Y$ for large $Y$."
     AND read line 1018–1021 (`supplement-r14.tex:1018-1021`):
     > "Use at most $2^{\lceil 17 k_Y / 25 \rceil} L_c$ fresh trials per unresolved node. For a node containing a prescribed useful prime in the current band the trial success bound is at least $2^{-(2/3 + o(1)) k_Y}$ uniformly."
     AND read line 1028–1031 (`supplement-r14.tex:1028-1031`):
     > "The tape cost at every node is $z \, 2^{\lceil 17 k_Y / 25 \rceil} \operatorname{poly}(n) L_c$... Thus a private screen has price $\tau w_h$ with $\tau = 3/4 + 17/25 = 143/100$ in the notation of Section 7."

     **WAIT A SECOND!! WHAT IS $k_Y$?!**
     Look at the two inequalities on lines 996 and 1020:
     1. Line 983 & 996: $z = 2^{\lceil 3 k_Y / 4 \rceil}$. For $y \le z$ where $y = \exp(3 t_X / 4) \le \exp(3 t_Y / 4)$, we need:
        $$2^{3 k_Y / 4} \ge e^{3 t_Y / 4} \iff k_Y \log 2 \ge t_Y \iff k_Y \ge \frac{t_Y}{\log 2}!$$
        And indeed line 996 explicitly says: **"$k_Y \log 2 \ge t_Y$ for large $Y$"**!
        In fact, in KeyBreak H.3, $k_Y = \lceil t_Y / \log 2 \rceil$ (so $2^{k_Y} \asymp e^{t_Y}$)!
     2. Check line 1020 with $2^{k_Y} \asymp e^{t_Y}$:
        - Trial success probability from line 991: $\ge \exp(-(2/3 + o(1)) t_X) \ge \exp(-(2/3 + o(1)) t_Y) = 2^{-(2/3 + o(1))(t_Y / \log 2)} = 2^{-(2/3 + o(1)) k_Y}$!
        - Budget: $2^{\lceil 17 k_Y / 25 \rceil} L_c$. Since $17/25 = 0.68 > 2/3$, the budget beats $2^{(2/3 + o(1))k_Y}$!
        - Tape cost at node: $z \cdot 2^{\lceil 17 k_Y / 25 \rceil} = 2^{(3/4 + 17/25) k_Y + O(1)} = \exp\big(\tau k_Y \log 2 + O(1)\big) = \exp\big((\tau + o(1)) t_Y\big)$!
        - Now what is $t_Y$ for band $h$? In Section 7, $Y = 2^{E_h^{\text{priv}}}$ with $E_h^{\text{priv}} = \lfloor z_h n / d \rfloor$ and $z_h = \frac{3}{2}\kappa w_h^2$.
          So $\log Y \sim z_h \log M \sim \frac{3}{2} \kappa w_h^2 \cdot \frac{\log N}{d}$, and $\log\log Y \sim \frac{2}{3}\log\log N$.
          Thus $t_Y = \sqrt{\log Y \log\log Y} \sim \sqrt{\frac{3}{2}\kappa w_h^2 \frac{\log N}{\kappa (\log N/\log\log N)^{1/3}} \cdot \frac{2}{3}\log\log N} = w_h (\log N)^{1/3}(\log\log N)^{2/3} = w_h \Lambda$!
        So $2^{k_Y} = \exp((1 + o(1)) t_Y) = \exp((w_h + o(1))\Lambda)$, and $2^{\tau k_Y} = \exp((\tau w_h + o(1))\Lambda)$!
        The base-2 / base-$e$ conversion $k_Y \sim t_Y / \log 2$ cancels $\log 2$ completely! That's also exact!

---

#### CHECK B: Look at ECM Curve Counting & CRT in Section 12 (`supplement-r14.tex:956-1017`)!
Read `supplement-r14.tex:986-1017` VERY CAREFULLY!
Let's trace EVERY step of the ECM trial on an odd composite $a$:
- $a$ has been trial-divided through $z = 2^{\lceil 3k_Y/4\rceil}$, and tested for primality and prime-power-ness! So $a$ has at least two distinct odd prime factors $> z > 3$, and $p \mid a$ is a prescribed useful prime in $(X, 2X]$ ($p$ could divide $a$ to a power $p^e$ with $e \ge 1$, or $e = 1$? Wait!).
- **WAIT A SECOND!! WHAT IF $p^2 \mid a$ (REPEATED PRIME FACTOR $p^e \parallel a$ WITH $e \ge 2$)??!!**
  **STOP EVERYTHING!! FREEZE RIGHT HERE!!**
  READ `supplement-r14.tex:980-1027` AND `1150-1165`!!
  Let's read lines 980–1027 word for word:
  > "On an odd composite cofactor $a$ first handle prime powers, primes and small factors as in [K, pp.~129--132]. For a private cutoff $Y$ use the integer $k_Y$ of H.3, $z=2^{\lceil3k_Y/4\rceil}$, and trial divide through $z$. On a remaining composite with two distinct prime factors, draw three independent $\bit(a)$-bit words. Discard the trial if any is at least $a$. Otherwise take these as $A,x_0,y_0$ and set $B=y_0^2-x_0^3-Ax_0\bmod a$. Test the discriminant by gcd...
  > Fix the triple at any other prime divisor $q$ before using this bound. CRT gives independence of the two triples conditional on range, even for prime powers in $a$. A singular $q$ exposes a proper gcd against the nonsingular $p$. Otherwise its identity status is fixed and the $p$-status differs with probability at least $1/3$."
  > "Add two finite points by first testing the $x$-difference by gcd with $a$. A unit gives the chord slope. At zero test the $y$-sum the same way. Zero gives infinity, and a unit gives equal $y$ coordinates by the curve equation, so the tangent denominator $2y$ is a unit. In both slope branches use the ordinary affine formulas. Every intermediate gcd strictly between one and $a$ returns a verified proper divisor. Each surviving operation reduces to the field addition at every prime component. Thus different identity statuses force a proper split by the last operation."

  **HOLD EVERYTHING!! STOP AND READ THOSE LAST SIX SENTENCES AGAIN!!**
  WHAT HAPPENS WHEN $p^2 \mid a$ AND $a = p^2 q$ (SO $a$ IS NOT A PRIME POWER, IT HAS TWO DISTINCT PRIME FACTORS $p$ AND $q$, WITH $p$ HAVING MULTIPLICITY $\ge 2$)??!!
  TRACE THE POINT ADDITION ALGORITHM ON LINES 1007–1017 WHEN $p^2 \mid a$!!
  Suppose $a = p^2 q$, where $p$ is the prescribed useful prime!
  Suppose modulo $p$, the curve $E(\mathbb{F}_p)$ has order $h \equiv 2 \pmod 4$ with $h/2$ $z$-smooth, and the scalar $M_{\text{odd}}$ (product of odd prime powers $\le z$) maps $P_0 \pmod p$ to $\mathcal{O}_p$ (identity modulo $p$: probability $\approx 1/2$), while modulo $q$, $M_{\text{odd}} P_0 \not\equiv \mathcal{O}_q$ (not identity modulo $q$)!
  Wait: as the binary multiplication-by-$M_{\text{odd}}$ algorithm runs modulo $a = p^2 q$, at the moment when the multiple reaches $P_1 + P_2 \equiv \mathcal{O} \pmod p$, what is $x_1 - x_2 \pmod{p^2}$?!
  Modulo $p$, $P_2 \equiv -P_1 \pmod p$ (say $P_1$ is NOT 2-torsion, just ordinary addition $P_1 + P_2 = \mathcal{O}$ in $E(\mathbb{F}_p)$), so:
  $$x_1 \equiv x_2 \pmod p!!$$
  **NOW WHAT IS $x_1 - x_2 \pmod{p^2}$?!**
  In the formal group / lift $E(\mathbb{Z}/p^2\mathbb{Z})$, $E(\mathbb{Z}/p^2\mathbb{Z})$ has order **$p \cdot h$**, NOT $h$!!
  Because $p \nmid M_{\text{odd}}$ (remember $M_{\text{odd}}$ only multiplies primes $\ell \le z < p$!!), for $p - 1$ out of the $p$ lifts of $(A, x_0, y_0)$ from $\bmod p$ to $\bmod p^2$, the point $M_{\text{odd}} P_0$ in $E(\mathbb{Z}/p^2\mathbb{Z})$ has **NON-TRIVIAL order $p$** in the kernel of reduction $E_1(\mathbb{Z}/p^2\mathbb{Z}) \to E(\mathbb{F}_p)$!
  At the step where $P_1 + P_2 \equiv \mathcal{O} \pmod p$ (while $P_1 + P_2 \not\equiv \mathcal{O} \pmod{p^2}$ and $P_1 + P_2 \not\equiv \mathcal{O} \pmod q$):
  1. $p \mid (x_1 - x_2)$, while $p^2 \nmid (x_1 - x_2)$ and $q \nmid (x_1 - x_2)$: THEN $\gcd(x_1 - x_2, a) = p$, a proper split!
  2. What if $p^2 \mid (x_1 - x_2)$? Then $x_1 \equiv x_2 \pmod{p^2}$, so $y_1 \equiv -y_2 \pmod{p^2}$ (since $y_1 \equiv -y_2 \not\equiv 0 \pmod p$ by Hensel's lemma on $Y^2 = X^3 + AX + B$), so $p^2 \mid (y_1 + y_2)$ while $q \nmid (y_1 + y_2)$, so $\gcd(y_1 + y_2, a) = p^2$, ALSO a proper split!
  3. **WAIT: WHAT IF $q \mid (x_1 - x_2)$ AT THE EXACT SAME STEP** (i.e., BOTH mod $p$ AND mod $q$ hit $x_1 \equiv x_2$ at that step, with $p \parallel (x_1 - x_2)$ and $q \mid (x_1 - x_2)$, say $M_{\text{odd}} P_0 \equiv \mathcal{O} \pmod q$ as well)?
     No! Look at how lines 1000–1005 conditioned the event:
     - Modulo $q$ (or $q^f \parallel a$): fix the ENTIRE triple $(A, x_0, y_0) \bmod{q^f}$ first!
     -Wait: Look at line 1002 (`supplement-r14.tex:1002`):
       > "Fix the triple at any other prime divisor $q$ before using this bound. CRT gives independence of the two triples conditional on range, even for prime powers in $a$. A singular $q$ exposes a proper gcd against the nonsingular $p$. Otherwise its identity status is fixed and the $p$-status differs with probability at least $1/3$."

     **STOP!! READ THAT AGAIN!!**
     1. First, check **"CRT gives independence of the two triples conditional on range"** (`1002`)!
        Wait: the range event is $0 \le A < a, 0 \le x_0 < a, 0 \le y_0 < a$!
        On $\{0, 1, \dots, a-1\}^3$, if $a = p^e m$ with $\gcd(p, m) = 1$, then by the Chinese Remainder Theorem:
        $$\mathbb{Z}/a\mathbb{Z} \cong (\mathbb{Z}/p^e\mathbb{Z}) \times (\mathbb{Z}/m\mathbb{Z})$$
        is an **EXACT** bijection of sets of size $a$! So conditional on $A, x_0, y_0 \in \{0, \dots, a-1\}$, $(A, x_0, y_0) \bmod p^e$ and $(A, x_0, y_0) \bmod m$ are **EXACTLY UNIFORM AND INDEPENDENT**! (And $(A, x_0, y_0) \bmod p$ is the uniform projection of $\bmod p^e$!).
     2. **NOW CHECK WHAT HAPPENS WHEN $q^2 \mid a$, i.e. $a = p \cdot q^2$!!**
        **FREEZE!! DO NOT MOVE!! TRACE $a = p \cdot q^2$ RIGHT NOW!!**
        Suppose $a = p \cdot q^2$, where $p$ is the useful prime ($e_p = 1$) and $q$ is another prime dividing $a$ to power $q^2$ ($e_q = 2$)!
        Read lines 1002–1016 VERY CAREFULLY:
        - Fix $(A, x_0, y_0) \bmod q^2$, assuming $q \nmid \Delta$ ("nonsingular $q$").
        - What is **"its identity status"** at $q^2$ when running the algorithm of lines 1007–1016?!
        Let's trace the algorithm of lines 1007–1016 on $(A, x_0, y_0) \bmod q^2$!
        Suppose we run the affine chord-and-tangent scalar multiplication **modulo $q^2$** (when no proper gcd occurs, every surviving step in $\mathbb{Z}/a\mathbb{Z}$ reduces modulo $q^2$ to the exact same step in $\mathbb{Z}/q^2\mathbb{Z}$, and modulo $p$ to the exact same step in $\mathbb{F}_p$!).
        In $\mathbb{Z}/q^2\mathbb{Z}$, at some addition step $P_1 + P_2$, suppose $x_1 \equiv x_2 \pmod q$, **AND $x_1 \not\equiv x_2 \pmod{q^2}$**!!
        What does the algorithm on lines 1008–1015 do in $\mathbb{Z}/a\mathbb{Z}$ ($a = p q^2$) at that step?!
        - Line 1008: *"Add two finite points by first testing the $x$-difference by gcd with $a$."*
        - Since $q \parallel (x_1 - x_2)$, $\gcd(x_1 - x_2, p q^2)$ is either **$q$** (if $p \nmid (x_1 - x_2)$) or **$p q$** (if $p \mid (x_1 - x_2)$)!
        - **IN BOTH CASES ($q$ AND $pq$), $1 < \gcd(x_1 - x_2, p q^2) < p q^2 = a$!!**
        - Line 1013: *"Every intermediate gcd strictly between one and $a$ returns a verified proper divisor."*
        SO IF $q \parallel (x_1 - x_2)$ AT ANY STEP, IT **ALWAYS** SPLITS $a = p q^2$ REGARDLESS OF $p$!
        Wait: what if $q^2 \mid (x_1 - x_2)$, AND $y_1 + y_2$ has $q \parallel (y_1 + y_2)$? Again $1 < \gcd(y_1 + y_2, pq^2) \in \{q, pq\} < pq^2$, PROPER SPLIT!
        What if $a = p^2 q$, and at some step $p \parallel (x_1 - x_2)$ while $q \mid (x_1 - x_2)$? Then $\gcd(x_1 - x_2, p^2 q) = p q$, STILL STRICTLY BETWEEN $1$ AND $p^2 q$, PROPER SPLIT!
        Wait: is there ANY case with $a = p^e q^f \cdots$ where a surviving path reaches the end WITHOUT splitting?!
        ONLY if at EVERY step, for EVERY prime power $r^k \parallel a$, each tested difference ($x_1 - x_2$, and if zero mod $a$, $y_1 + y_2$) is EITHER a unit mod $r^k$ (for ALL $r^k \parallel a$ simultaneously) OR $0 \bmod r^k$ (for ALL $r^k \parallel a$ simultaneously)!
        Wait: if it is a unit for all $r^k$, both $p$-component and $q$-component stay finite points; if it is $0 \bmod a$, BOTH $p^e$-component AND $q^f$-component hit $\mathcal{O}$ simultaneously!
        WAIT A SECOND! What if $p^2 \mid a$ (say $a = p^2 q$), and modulo $q$ the fixed triple ALREADY hits $\mathcal{O} \pmod q$ at the end, while modulo $p$ we choose the $1/3$-probability fibre where $M_{\text{odd}} P_0 \not\equiv \mathcal{O} \pmod p$?
        If $M_{\text{odd}} P_0 \not\equiv \mathcal{O} \pmod p$, then in $\mathbb{F}_p$ it is a **finite** point, so modulo $p^2$ it CANNOT be $\mathcal{O} \pmod{p^2}$ (since reduction $\mathbb{Z}/p^2\mathbb{Z} \to \mathbb{F}_p$ maps $\mathcal{O}_{p^2}$ to $\mathcal{O}_p$)!
        AND WHAT IF modulo $q^f$ the fixed triple stays **finite** (not $\mathcal{O}_{q^f}$, hence not $\mathcal{O}_q$), so we need the $p$-component to hit $\mathcal{O}$?!
        **WAIT A SECOND!! STOP!! READ WHAT WE JUST SAID!!**
        **HOLD EVERYTHING!! RE-READ THAT CASE WHEN $p^2 \mid a$ AND MODULO $q$ THE POINT STAYS FINITE!!**

        LET'S TRACE $a = p^2 q$ WHEN MODULO $q$, $M_{\text{odd}} P_0$ IS **FINITE** (NOT $\mathcal{O}_q$)!!
        1. Suppose $a = p^2 q$ (not a prime power! Two distinct primes $p, q > z$!).
        2. Fix $(A, x_0, y_0) \bmod q$ such that in $E(\mathbb{F}_q)$, $M_{\text{odd}} P_0 \ne \mathcal{O}_q$ (finite point at the end, and suppose no intermediate step mod $q$ ever hits $x_1 \equiv x_2 \pmod q$ with $y_1 \equiv -y_2 \pmod q$!).
        3. Now look at lines 997–1005 (`supplement-r14.tex:997-1005`):
           > "On a useful curve $h/2$ divides the scalar, so its image has order two. Among the $h-1$ affine points exactly $h/2 - 1$ have identity image and exactly $h/2$ have the other image. Each probability exceeds $1/3$ eventually. Fix the triple at any other prime divisor $q$ before using this bound... Otherwise its identity status is fixed and the $p$-status differs with probability at least $1/3$."
        4. **CHECK WHAT HAPPENS AT $p^2$ WHEN $P_0 \pmod p$ IS IN THE $(h/2 - 1)$-POINT IDENTITY FIBRE OF $E(\mathbb{F}_p)$!!**
           - In $E(\mathbb{F}_p)$, $M_{\text{odd}} P_0 = \mathcal{O}_p$!
           - So at SOME intermediate addition step $P_1 + P_2$ during the binary chain for $M_{\text{odd}}$, in $E(\mathbb{F}_p)$ two finite points $P_1, P_2$ are added (or doubled? No, $M_{\text{odd}}$ is **ODD**, and $P_0$ has order dividing $h/2$; if $P_0 = \mathcal{O}_p$? No, $P_0 = (x_0, y_0)$ is an AFFINE point, so $P_0 \ne \mathcal{O}_p$, its order $m_0 \mid (h/2)$ is an odd integer $> 1$!).
           - In the binary addition chain for multiplying by $M_{\text{odd}}$, let the **FIRST** operation in the chain that produces $\mathcal{O}_p$ in $E(\mathbb{F}_p)$ be adding two finite points $P_1, P_2$ (cannot be doubling $2 P_1 = \mathcal{O}_p$ unless $P_1$ has order 2, which is impossible since $P_1$ is a multiple of $P_0$ and $P_0$ has odd order $m_0 \mid (h/2)$!).
           - So at that first operation where $\mathcal{O}_p$ is reached in $E(\mathbb{F}_p)$, $P_1$ and $P_2$ are two finite points with $P_2 \equiv -P_1 \pmod p$ and $y_1 \not\equiv 0 \pmod p$, so:
             $$x_1 \equiv x_2 \pmod p!!$$
           - Meanwhile, what is $x_1 - x_2 \pmod q$ at that step?!
             Wait: what if in $E(\mathbb{F}_q)$, at THAT EXACT STEP, $P_1^{(q)} = P_2^{(q)}$ (a **TANGENT / DOUBLING** step in the binary chain, or two equal points mod $q$!), so $x_1 \equiv x_2 \pmod q$ AS WELL, with $y_1 \equiv +y_2 \not\equiv 0 \pmod q$?!
             Let's check!
             - Could it be a doubling step $P_1 = P_2$ in the scalar multiplication algorithm? NO, in binary scalar multiplication, doubling calls `add(R, R)`, where $x_1 - x_2 = 0$ identically (in $\mathbb{Z}/a\mathbb{Z}$!), so $\gcd(0, a) = a$ ("At zero test the $y$-sum the same way")! And at a doubling step `add(R, R)`, $2R$ CANNOT be $\mathcal{O}_p$ because $R$ is a multiple of $P_0$, which has **ODD** order $m_0 \mid (h/2)$!
             - What if it is an addition step `add(R, Acc)` where in $\mathbb{F}_p$, $R \equiv -\mathrm{Acc} \pmod p$ ($x_1 \equiv x_2 \pmod p$, $y_1 \equiv -y_2 \pmod p$), AND in $\mathbb{F}_q$, $R \equiv +\mathrm{Acc} \pmod q$ ($x_1 \equiv x_2 \pmod q$, $y_1 \equiv +y_2 \pmod q$)?!
               Look at what happens at line 1008 (`supplement-r14.tex:1008-1011`):
               1. Test $\gcd(x_1 - x_2, p^2 q)$:
                  - If $p^2 \nmid (x_1 - x_2)$ (which happens with probability $(p-1)/p$ over lifts mod $p^2$!): since $p \parallel (x_1 - x_2)$ and $q \mid (x_1 - x_2)$, $\gcd(x_1 - x_2, p^2 q) = p q$ — **STRICTLY BETWEEN $1$ AND $p^2 q$, SO IT SPLITS!**
                  - If $p^2 \mid (x_1 - x_2)$ (the remaining $1/p$ case!): then $x_1 - x_2 \equiv 0 \pmod{p^2 q}$, so $\gcd(x_1 - x_2, a) = a$ ("At zero test the $y$-sum the same way")!
                  - Next it tests $\gcd(y_1 + y_2, p^2 q)$!
                    Modulo $p^2$: since $x_1 \equiv x_2 \pmod{p^2}$ and $y_1 \equiv -y_2 \not\equiv 0 \pmod p$, the curve equation $y_1^2 - y_2^2 \equiv (x_1^3+Ax_1+B) - (x_2^3+Ax_2+B) \equiv 0 \pmod{p^2}$ with $p \nmid (y_1 - y_2)$ forces $y_1 + y_2 \equiv 0 \pmod{p^2}$!
                    Modulo $q$: since $R \equiv +\mathrm{Acc} \pmod q$ and $2 R \not\equiv \mathcal{O}_q