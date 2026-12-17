# Referee Report

**Manuscript:** *Factoring every integer $N \ge 2$ in expected randomized bit time $L_N[1/3,\,C_m+o(1)]=L_N[1/3,\,1.901883612\dots]$ assuming RH and Dirichlet GRH*
**Authors:** Diana Sulmone / Jarvis (Gemini 4 Carbon)
**Artifacts audited:** `paper/paper.tex` (602 lines, read in full to `\end{document}`), nine Lean 4.35 modules (3 956 lines), `scripts/run_corank_free_experiments.py` (912 lines), `results/corank_free_experiments.json` (613 lines).
**Reviewer:** Claude Fable 5.2 (Anthropic), High effort — independent seat, no prior involvement in authoring or consults.

---

## 0. Executive summary

This is an unusually well-engineered package. The variational core — Coppersmith's constants and balance identities, the depressed-cubic constant $C_{\triangle}$, the global rescaling lower bound $C_m \le \max(2B_{\mathrm{col}},2e_{\mathrm{bulk}})$, the 12-step and 25-step rational certificates, the non-maximal $U$-switch, and the upper-triangular $\mathbb{F}_2$ pigeonhole — is genuinely machine-checked, and I independently reproduced essentially every exact rational and 15-digit decimal constant in Sections 1, 2, 4 and Tables 1 and 3. The *structural* argument of Section 3 (lazy minimum-$\lpf$ interleaved ordering, the ideal-valuation-vs-norm-valuation question raised in the brief, the $H \le L[B+o(1)]$ cascade) is, as far as I can verify, **correct** — this is the strongest part of the paper and I say so in detail in §5 below.

However, the manuscript cannot be accepted in its present form. Three issues block:

1. **The central analytic input of Theorem 1.1 (Section 6.2, Link 1, item 1) is false as stated and its stated derivation is invalid.** The claimed smooth-number character-sum bound $|\sum_{n\le x,\,n\in S_y}\chi(n)|\ll_\varepsilon x^{1/2+\varepsilon}m^\varepsilon$ fails outright for principal $\chi$, cannot be obtained by the described Perron shift to $\Re s=\tfrac12+\varepsilon$ (the finite Euler product is of size $\exp(\Theta(\sqrt y/\log y))\ggg x$ there), and invokes RH/GRH for an object — a finite Euler product over $p\le y$ — whose analytic behaviour is entirely independent of $L(s,\chi)$ zeros.
2. **Section 6.2 as a whole is a compressed sketch, not a proof**, of what the paper itself calls "the heart of Theorem 1.1". Several of its quantitative steps are asserted without derivation, and none of it is formalized.
3. **The explicit construction in Proposition 5.1(b) is internally inconsistent for row weight $w\ge 3$.**

In addition, the headline **Table 2 "min slack" column disagrees with the shipped JSON in all 12 rows** and is not reproducible from any artifact, and the **machine-checked/paper-proved boundary stated in Sections 7.2 and 8 is overstated** in two specific places.

**Overall verdict: MAJOR REVISIONS.**

---

## 1. BLOCKING findings

### [F1] BLOCKING — Link 1, item 1: the smooth-number character-sum bound is false as stated and unprovable by the stated method
**Location:** `paper.tex` line 458 (and the bad-address conclusion that depends on it, same line).

The text asserts:

> "For any Dirichlet character $\chi \pmod m$ ($m \le q Q_{3,m}$), Perron's formula over the $y$-smooth Euler product $\zeta_y(s,\chi) = \prod_{p \le y}(1 - \chi(p)p^{-s})^{-1}$ shifted to $\Re s = \frac12+\varepsilon$ under RH and primitive Dirichlet GRH yields $|\sum_{n\le x,\,n\in S_y}\chi(n)| \ll_\varepsilon x^{1/2+\varepsilon}m^\varepsilon$ (for $\log y \ge (\log\log x)^2$)."

Three independent defects:

**(a) False for principal $\chi$.** Taking $\chi=\chi_0 \bmod m$ gives $\sum_{n\le x,\,n\in S_y}\chi_0(n) = \#\{n\le x: P^+(n)\le y,\ (n,m)=1\}$. In the operative regime $x = M_3V = \exp\!\big((1/\kappa+o(1))(\log N)^{2/3}(\log\log N)^{1/3}\big)$, $y = L[P_{j-1}]$, this is $\asymp x\,L[-1/(3\kappa P_{j-1})] = x\cdot e^{-\Theta(\ell(N))} \ggg x^{1/2+\varepsilon}$. The quantifier "for any Dirichlet character" is simply wrong.

**(b) The stated derivation is invalid.** $\zeta_y(s,\chi)$ is a *finite* Euler product. On $\Re s=\tfrac12$ its modulus can be as large as $\prod_{p\le y}(1-p^{-1/2})^{-1}=\exp\!\big((2+o(1))\sqrt y/\log y\big)$. With $y=L[P_{j-1}]$ this is $\exp(e^{\Theta(\ell(N))})$, astronomically larger than $x$ itself. A Perron contour shifted to $\Re s = \tfrac12+\varepsilon$ therefore yields a vacuous bound, not $x^{1/2+\varepsilon}$.

**(c) RH/GRH are irrelevant here.** The zeros of $\zeta(s)$ and $L(s,\chi)$ do not enter the analytic continuation of a finite Euler product at all. Invoking the paper's only two hypotheses to prove this statement is a non-sequitur, and it is precisely the statement that the paper's hypothesis-minimality claim (abstract line 43, Table 1 line 89–90) rests on at this point.

**(d) Even restricted to non-principal $\chi$ the claim is beyond current technology.** Here $u = \log x/\log y \asymp (\log x)^{1/2}(\log\log x)^{1/2}$, the classical NFS regime. Individual square-root-in-$x$ cancellation for $\sum_{n\le x,\ P^+(n)\le y}\chi(n)$ in this range is not a known consequence of GRH; the state of the art (Soundararajan; Harper) gives equidistribution-on-average statements in substantially restricted ranges, not pointwise $x^{1/2+\varepsilon}$.

Because the bad-address bound $\nu_q(\mathcal{A}_{\mathrm{bad},q}) \ll L[-(2B-P_j-\tfrac{1}{3\kappa P_{j-1}})+o(1)]$ — and hence the existence of a rational-address-good sub-pool for *every* prime $q \le L[R_{\mathrm{aux}}]$, which Stage 3B Step 1 (line 252) requires unconditionally — is derived from this claim, Theorem 1.1 is not established.

**Drop-in fix.** The second sentence of Link 1 item 1 (the Fejér/Riesz + large-sieve variance statement) is the ingredient that is actually used and is plausible; item 1's first sentence should be deleted and replaced by a self-contained second-moment statement. Suggested replacement for line 458:

> "1. Let $\mathcal{N}_y(q;Q,r) := \#\{(a,b) \in \mathcal{S}(q;Q,r) : P^+(v_q)\le y\}$ with $y = L[P_{j-1}]$. Averaging over the prime modulus $Q_{3,m}$ and offset $r_{3,m}$ and expanding in Dirichlet characters modulo $Q_{3,m}$, the diagonal term reproduces the full-period count; by complete positivity of the Fejér/Riesz short-interval kernel the off-diagonal contribution is bounded by the multiplicative large sieve, giving $\operatorname{Var}_{(Q,r)}\mathcal{N}_y \le (4+o(1))\,\mathbb{E}_{(Q,r)}\mathcal{N}_y\cdot\sup\dots$ Chebyshev then gives bad-address probability $\nu_q(\mathcal{A}_{\mathrm{bad},q}) \ll L[-\varrho_j + o(1)]$ with $\varrho_j := 2B - P_j - \tfrac{1}{3\kappa P_{j-1}} > 0$ (Lemma 6.x), uniformly over $q \le L[R_{\mathrm{aux}}]$."

This then needs **a full proof of the large-sieve/variance step written out**, including the uniformity in $q$ and the treatment of the smooth-number indicator (the usual obstruction: the large sieve controls $\sum_{\chi \ne \chi_0}$, but the "full-period variance" comparison for a *smooth-number* counting function in a progression to a prime modulus $Q_{3,m}$ with $Q_{3,m} \approx M_3 \ggg y$ is exactly the hard case and needs an argument, not a one-line appeal to positivity).

---

### [F2] BLOCKING — Section 6.2 does not constitute a proof of Theorem 1.1
**Location:** `paper.tex` lines 451–491 (Links 1–4), and the dependency declared at line 453.

The paper states at line 453 that the four Links establish "the heart of Theorem 1.1". In roughly 36 lines of dense text they must deliver: (i) uniform smooth-number equidistribution in progressions to large prime moduli; (ii) conditional smoothness statistics for values of *random shifted polynomials of growing degree* at correlated lattice points, under conditioning; (iii) a two-point sublattice determinant computation and a Banaszczyk–Poisson equidistribution rate; (iv) a second-moment estimate with an explicit $O((\log N)^{-21})$ saving. Each of these is a research-paper-length task. The following specific assertions are stated without derivation and I could not reconstruct any of them:

* **Line 472:** "$(H(P_1),H(P_2))\in\ZZ^2$ given $H(P^*)=h^*$ ranges over a $2$-dimensional sublattice coset $\mathcal{L}_{12}\subset\ZZ^2$ of determinant $|\Delta_{1,*,2}| = |\Delta_{1,*}\Delta_{2,*}\Delta_{1,2}|$." The index of the image lattice of $\ZZ^{d_3}\to\ZZ^3$, $Z\mapsto(\langle Z,v(P^*)\rangle,\langle Z,v(P_1)\rangle,\langle Z,v(P_2)\rangle)$, is a gcd of $3\times3$ minors of the $3\times d_3$ Vandermonde-type matrix, not the product of three $2\times2$ determinants. The claimed identity needs proof (and is not obviously true for $d_3>3$, where the index is typically *much smaller*).
* **Line 472:** the Banaszczyk–Poisson relative error $24 d_3\exp(-\pi\sigma_Z^2/(Q_z^2 L[O(1)]))$ requires $\sigma_Z \gg Q_z L[O(1)]^{1/2}$. But $\sigma_Z = \lceil M_3^{-1}\exp(\kappa^{-1}(\log N)^{2/3}(\log\log N)^{1/3})\rceil$ (line 213) is controlled only up to the *fractional part* of $\kappa(\log N/\log\log N)^{1/3}$: one checks $\log\sigma_Z \in \big(0,\ \log N/(\kappa u(\kappa u+1))\big]$ with $u=(\log N/\log\log N)^{1/3}$, so $\sigma_Z$ oscillates between $O(1)$ and $L[1/\kappa^2]\approx L[0.509]$ as $N$ varies. For infinitely many $N$ one has $\sigma_Z = O(1)$, and then $\sigma_Z \ll Q_z = e^{(1+o(1))(\log N)^3}$ and the stated equidistribution error is $\exp(-o(1))$, i.e. vacuous. **This is a genuine failure mode, not a presentational issue**, and must be fixed by defining $\sigma_Z$ as a clean power of $\log N$ (e.g. $\sigma_Z := \lceil (\log N)^{\mu/\kappa + 1}\rceil$, which still gives $(2n_b\sigma_Z+1)^{d_3} = L[\kappa+o(1)] \gg K=L[\mu]$ available shifts and still contributes only $L[o(1)]$ to $|F_{m,k}(a,b)|$).
* **Line 479:** the $O((\log N)^{-21})$ second-moment saving is stated with no derivation; the exponent $21$ is unmotivated (presumably $z^{-7}$ with $z=(\log N)^3$, but that must be shown).
* **Line 471:** the "scale ratio $(V_*/V_{\mathrm{bulk}})^{d_3-1}$ cancels identically" argument is correct in substance (I verified: conditional mean shift $\le |h^*|\,\|v(P_1)\|/\|v(P^*)\| \le \Lambda_0\sigma_Z\|v(P_1)\|$), but as written the sentence is garbled — $\|v(P^*)\|$ cancels between $|h^*|$ and the denominator, no ratio of the stated form appears.

I do **not** regard Links 2–4's *architecture* as wrong — the ordering (untruncated-Gaussian TV replacement *before* conditioning; $r=1$ conditioning only, enabled by $M=1$; conditional Paley–Zygmund across i.i.d. shifts with a non-adaptive upfront union bound; conditional independence of $W_{\mathrm{clean},k}$ across $k$ given the shared strip) is exactly right and is the paper's genuine insight. But the manuscript must either (i) expand Section 6.2 into a full appendix with complete proofs, or (ii) state Links 1–3 as explicit **hypotheses** and correspondingly weaken the abstract and Table 1 row 6 from "RH + Dirichlet GRH" to "RH + Dirichlet GRH + (A1)–(A3)". Option (ii) would still leave an interesting paper, but the current framing — "zero unproved … hypothesis" (abstract line 43) — is not supportable.

---

### [F3] BLOCKING for Proposition 5.1 as stated — the explicit zero-export construction is internally inconsistent for $w\ge 3$
**Location:** `paper.tex` line 426 (statement) and line 431 (proof); echoed at line 107.

Proposition 5.1(b) asserts the simultaneous existence, for *every* row weight $w\ge2$, of $w$-sparse $[R_k\mid A_k]$ with

* $\operatorname{rank}_{\FF_2}(A_k) = M - \Theta(M/w)$ (i.e. $\Theta(M/w)$ independent left-kernel vectors),
* every active column of $A_k$ of weight $\ge 2$,
* any two rows overlapping in $\le 1$ private coordinate,
* Tanner girth $\ge 2(w+1)$,

and the proof realizes the kernel vectors as indicators $1_{C_b}$ of $(w+1)$-element blocks.

These are mutually inconsistent for $w\ge3$. If $u=1_{C}$ with $|C|=w+1$ lies in $\ker A_k^\top$, then every column met by $C$ has even degree within $C$; with overlap $\le1$ each such degree is exactly $2$, so incidences give $w(w+1)=2\cdot\#\text{cols}$, and the columns define a graph on the $w+1$ rows in which every row has degree $w$ — i.e. $C$ induces exactly $K_{w+1}$. The Tanner graph of $K_{w+1}$ has a $6$-cycle (rows $u,v,w$ with edge-columns $e_{uv},e_{vw},e_{wu}$), so its **girth is exactly $6$**, contradicting "girth $\ge 2(w+1) \ge 8$" as soon as $w\ge3$. Conversely, imposing girth $\ge 2(w+1)$ forces minimum stopping-set size growing super-polynomially in $w$, which is incompatible with kernel vectors of weight $w+1$ (and strains the $\operatorname{rank} = M-\Theta(M/w)$ claim).

The intro (line 107, "girth $\ge w+1$") and the proposition (line 426, "girth $\ge 2(w+1)$") also use two different conventions; neither rescues the construction for $w\ge6$ resp. $w\ge3$.

Proposition 5.1 is motivational only (it is not used in Theorems 1.1–1.3), so this does not invalidate the main results — but as an explicitly claimed theorem with an explicit construction it must be corrected.

**Drop-in fix (line 426, and correspondingly line 107 and line 431):** replace "and the bipartite Tanner graph of $A_k$ has girth $\ge 2(w+1)$" by "and the bipartite Tanner graph of $A_k$ has girth $6$ (the maximum compatible with weight-$(w+1)$ even covers of overlap $\le1$)", or state the clause as a dichotomy:

> "(b$'$) … (i) for $w = 2$ one may additionally require girth $\ge 2(w+1)=6$; (ii) for every $w \ge 3$ and every target girth $g$, one may instead take $C_b$ to be a minimum even cover of size $s(w,g) = \Theta_w(1)$, obtaining $\operatorname{rank}_{\FF_2}(A_k) = M - \Theta(M/s(w,g))$ with $W_k=\{0\}$; the zero-export conclusion $\mathcal{A}_K = \FF_2^{B_R}$ is unchanged."

Note that §8 line 542 attributes this construction to an external GPT-6.3 Astra consult; it evidently was not re-derived before incorporation.

---

## 2. MAJOR findings

### [F4] MAJOR — Table 2's "min slack" column contradicts the shipped JSON in all twelve rows
**Location:** `paper.tex` lines 308–313 (columns 5 and 10 of Table 2).

I recomputed every slack in exact rational arithmetic from `peelingSteps19019` and `(\kappa_{\mathrm{peel}},\mu_{\mathrm{peel}},B_{\mathrm{peel}})`, and cross-checked against `results/corank_free_experiments.json` lines 18–115. The published column matches neither:

| $j$ | paper "min slack" | JSON $\min(\text{bulk},\text{src})$ |
|---|---|---|
| 1 | $1.00\times10^{-6}$ | $1.9071\times10^{-6}$ |
| 2 | $1.23\times10^{-6}$ | $1.2052\times10^{-6}$ |
| 3 | $1.04\times10^{-6}$ | $1.8481\times10^{-6}$ |
| 4 | $1.21\times10^{-6}$ | $1.4294\times10^{-6}$ |
| 5 | $1.62\times10^{-6}$ | $1.3087\times10^{-6}$ |
| 6 | $1.04\times10^{-6}$ | $1.0344\times10^{-6}$ |
| 7 | $1.39\times10^{-6}$ | $1.5912\times10^{-6}$ |
| 8 | $1.63\times10^{-6}$ | $1.1389\times10^{-6}$ |
| 9 | $1.10\times10^{-6}$ | $1.0351\times10^{-6}$ |
| 10 | $1.18\times10^{-6}$ | $1.2466\times10^{-6}$ |
| 11 | $1.50\times10^{-6}$ | $1.7827\times10^{-6}$ |
| 12 | $1.59\times10^{-6}$ | $1.8786\times10^{-6}$ |

The two columns are not even a permutation of one another, and the published values are not the slack of any other constraint in `PeelingStepValidAt` (I checked all twelve conjuncts; e.g. the $a_1-a_0$ slack at $j=1$ is $1.2\times10^{-5}$, the work-cap slack is $2.5\times10^{-2}$, the coupling slack is $3.0\times10^{-1}$, the progression-room slack is $6.65$). Twelve published numbers in a headline table are therefore unsupported by any shipped artifact.

The *caption's* claim ("both … $\ge 10^{-6}$ at every step") **is** correct and **is** what `stage3_peeling_feasible_at_19019` certifies, so the mathematics is unaffected. But the table must be regenerated.

**Drop-in fix.** Replace the single "min slack" column by the two columns actually produced by the script, e.g.
`$j$ & $P_{j-1}$ & $P_j$ & $a_{1,j}$ & bulk slack & src slack`, populated verbatim from `coppersmith_one_pass_peeling_19019.peeling_steps_19019[*].{bulk_peeling_slack, source_hit_slack}`, and add to the caption "(values reproduced verbatim from `results/corank_free_experiments.json`)".

---

### [F5] MAJOR — the machine-checked / paper-proved boundary is overstated in two places
**Location:** `paper.tex` line 521; line 530; line 524; line 145.

(a) **Line 521:** "All algebraic, variational, rational-schedule, optimality-audit, non-maximal quadratic-order switch, and **upper-triangular linear-algebraic theorems in this paper** are machine-checked in Lean 4.35 … without `sorry`." **Proposition 5.1 is an $\FF_2$ linear-algebraic theorem and is not formalized anywhere.** I grepped all nine modules for `codim`, `girth`, `export`, `dictionary`, `Tanner`, `annihilator`, `Omega_k`: zero hits. The nine modules contain 52 `#print axioms` (I counted them: 7/8/6/7/3/5/7/4/5 = 52 ✓, matching line 521 and 544), no `sorry`, no `admit`, no `native_decide`, no custom `axiom` — those claims check out — but the *scope* sentence does not.

(b) **Line 530:** "`CorankFreeOptimalityAudit.lean` (7 checks): … and all five structural optimality theorems of Theorem 1.3(b) **and Section 5**." Section 5 contains §5.2/Proposition 5.1, which has no Lean content.

(c) **Line 524 / line 145:** `CoppersmithUnaryPeeling.lean` is credited with "global Coppersmith lower bound $C_m \le \max(2B_{\mathrm{col}},2e_{\mathrm{bulk}})$ (**Theorem 1.2(c)**)". The Lean statement `global_polynomial_sieve_coppersmith_lower_bound` proves **only the inequality**; Theorem 1.2(c)'s second clause — "with equality uniquely at $(b_{\mathrm{copp}},b_{\mathrm{copp}},\kappa_u,a_{\mathrm{copp}})$" — appears only as a Lean *docstring comment* (line 102 of that file), not in any theorem statement. (The uniqueness claim is in fact true — it follows by tracing equality through `hsym` and `bulk_margin_eq_zero_iff` — but it is not machine-checked.)

**Drop-in fixes.**
* Line 521, replace "All algebraic, variational, rational-schedule, optimality-audit, …" by "The algebraic, variational, rational-schedule, five-way optimality-audit, non-maximal quadratic-order switch, and upper-triangular pigeonhole theorems listed below are machine-checked …; Proposition 5.1 and the $o(1)$-bookkeeping of Section 3 are paper proofs."
* Line 530, replace "and Section~\ref{sec:obstructions}" by "and Section~\ref{sec:obstructions}\,§5.1 (Proposition~\ref{prop:f2-obs} is a paper proof)".
* Line 524, replace "(Theorem~\ref{thm:peeling}(c))" by "(the inequality of Theorem~\ref{thm:peeling}(c); the uniqueness clause is a paper proof)".

---

### [F6] MAJOR — Theorem 1.3(b)'s second clause is not proved; three of the five "optimality" Lean theorems are arithmetic kernels of unformalized modelling identities
**Location:** `paper.tex` line 161 (statement), lines 409–412 (proof), and `CorankFreeOptimalityAudit.lean` lines 836–885.

Theorem 1.3(b) asserts that "higher-degree sieve elements ($r\ge3$), skewed sublattices, … and unconfined pools … **cannot reduce the unpeeled exponent below $C_{\triangle}$**." The corresponding Lean theorems are:

* `linear_sieve_elements_optimal` : `1/2 < (r-1)/r` for `3 ≤ r` — a two-line `linarith`. The actual mathematical content (that degree-$(r-1)$ elements scale terminal loss by $\sqrt{(r-1)/r}$) is a *hypothesis* in the docstring.
* `skewed_box_monomial_invariance` : a `ring` identity on five reals.
* `oversized_pool_column_deficit` : `nlinarith` on four integers.
* `minkowski_wrapper_mass_lower_bound` (`TenScreenSchedule.lean`) : `1/2 ≤ (k-1)/2` for `k ≥ 2` — likewise a tautology once the exponent $(k-1)/2$ is *assumed*.
* `continuous_screen_limit_lt_b_copp` : the inequality $(2/3)^{1/3} < b_{\mathrm{copp}}$, with no content about the $K\to\infty$ screening limit.

Only `asymmetric_budget_global_lower_bound` (item (i)) is a substantive theorem, and it is a good one. The paper should not present the other four as establishing architectural optimality.

**Drop-in fix.** At line 161 replace "cannot reduce the unpeeled exponent below $C_{\triangle}$" with "cannot reduce the unpeeled exponent below $C_{\triangle}$, once the standard loss accountings (ii)–(v) of Section~\ref{sec:obstructions} are granted"; and at lines 409–412 prefix items (ii), (iii), (v) with "granting the loss model …, the resulting inequality (formalized as \texttt{…}) is".

---

### [F7] MAJOR — bad-prime ideal columns: specification and complexity gap
**Location:** `paper.tex` line 213 (final sentence) and line 216.

The manuscript says: "we factor the integers $a_{F_{m,k}}$ and $\operatorname{disc}(F_{m,k})$ to extract their prime factors $\le L[a_{1,L}]$ via the all-input genus-two extractor in $L[o(1)]$ time per field and place those $O(d_3 n_b)$ prime-ideal/valuation columns directly into the base dictionary $\mathcal{D}_0$."

Two things are conflated. Extracting the *rational* prime factors $q'\le L[a_{1,L}]$ of $\operatorname{disc}(F)$ is plausible. But "prime-ideal/valuation columns" requires, for each such $q'$, (i) the decomposition of $q'\mathcal{O}_{K_{m,k}}$ (or of a $q'$-maximal order), and (ii) an algorithm computing $v_{\mathfrak{p}}(a-b\alpha)$ for an arbitrary relation at every $\mathfrak{p}\mid q'$. For $q'$ dividing the index $[\mathcal{O}_K : \ZZ[\alpha]]$ these valuations are **not** determined by $v_{q'}(F(a,b))$, which is exactly the classical "bad prime" obstruction. $K_{m,k}$ has degree $d_3 \asymp 1.4(\log N/\log\log N)^{1/3}$ and discriminant $N^{\Theta(d_3)}$. Neither the $q'$-maximal-order computation nor its cost is specified; everything is delegated to \cite[Appendix E.1–E.3]{Bro26}. The $O(d_3 n_b)$ column count is fine ($n_bK\cdot O(d_3n_b) = L[\mu+o(1)] \ll L[B]$, line 216 — I verified this), but correctness of Stage 4's square depends on getting these valuations right.

**Drop-in fix.** Replace the final sentence of line 213 with an explicit statement: "…, compute a $q'$-maximal order $\mathcal{O}^{(q')} \supseteq \ZZ[\alpha_{m,k}]$ by the Round-2/Pohst–Zassenhaus algorithm for each such $q'$ (cost $\operatorname{poly}(d_3,\log N)$ per prime given the factorization of $q'$), and place the resulting $O(d_3 n_b)$ prime-ideal valuation columns, together with the $\ZZ[\alpha]$-to-$\mathcal{O}^{(q')}$ index corrections, into $\mathcal{D}_0$; see \cite[Appendix E.1]{Bro26}." Add a sentence confirming the total cost is $L[\mu+o(1)]$.

---

## 3. MINOR findings

### [F8] MINOR — line 513: the published slope excess $0.5015$ contradicts the script and JSON
`paper.tex` line 513 states "the universal $M=1$ slope excess $\frac{12a_{\mathrm{copp}}\eta_{\mathrm{copp}}}{1.03}-\frac{\kappa_u}{2} = 0.5015 > 0.50$."
`results/corank_free_experiments.json` line 12 records `"universal_M1_slope_excess_at_103": 0.5022174167427462`, and my independent 15-digit computation gives $12(0.8259092118)(0.1250325942)/1.03 - 1.4017532353/2 = 1.2030940 - 0.7008766 = \mathbf{0.5022174}$. The assertion in the script (line 640) is only `> Decimal("0.50")`, so nothing breaks — but the printed decimal is wrong in the third place.
**Fix:** line 513, `0.5015` $\to$ `0.5022`.

### [F9] MINOR — line 196: $\frac{12a_{\mathrm{copp}}\eta_{\mathrm{copp}}}{1.03} \approx 1.202$ should be $\approx 1.203$
Exact value $1.2030940$. (Line 342's "$> 1.20$" is correct.)
**Fix:** line 196, `\approx 1.202` $\to$ `\approx 1.203`.

### [F10] MINOR — line 458: the bad-address exponent bound "$\le L[-0.69+o(1)]$" fails in the upper bands
$2B - P_j - \tfrac{1}{3\kappa P_{j-1}}$ is monotone decreasing along the ladder. At Table 2's band $j=1$ it is $1.9019-0.951031-0.2500636 = 0.70081 \ge 0.69$ ✓, but at band $j=12$ it is $1.9019-1.0173-0.235526 = \mathbf{0.64877} < 0.69$ ✗ (and $\approx 0.6509$ in the $\varepsilon$-schedule of Theorem 1.2(b)). The conclusion is unaffected — the subsequent union bound $\pi(L[R_{\mathrm{aux}}])\cdot L[-c]^{n_b} \ll N^{-\omega(1)}$ needs only $c>0$ — but the stated constant is wrong.
**Fix:** line 458, replace "$\le L[-0.69+o(1)]$" by "$\le L[-\tfrac{3}{5}+o(1)]$ (since $2B-P_j-\tfrac{1}{3\kappa P_{j-1}} \ge 2B - R_{\mathrm{aux}} - 2\eta_{\mathrm{copp}} > 0.62$ throughout $[B,R_{\mathrm{aux}}]$)".

### [F11] MINOR — Proposition 4.1(b), line 292: "or any fixed cap $c \ge 2 \ge \alpha/a_1$" is false
In the operative regime $\alpha/a_1 \to 3a_{\mathrm{copp}} = 2.4777\dots$ (at $\delta\downarrow0$, $P_j\downarrow b_{\mathrm{copp}}$), and $\alpha/a_{1,12} = 2.0929/0.840467 = 2.4902$ for Table 2's top band. So $\alpha/a_1 \approx 2.48$–$2.49 > 2$ always, and the parenthetical is wrong. The first alternative ("$c = \alpha/a_0 > \alpha/a_1$") is correct and sufficient.
**Fix:** line 292, delete ", or any fixed cap $c \ge 2 \ge \alpha/a_1$".
(I independently re-derived $E_{\mathrm{cap}}$ and confirm formula (5) is **correct**: the shell entropy $\tfrac{1}{j!}(\sum_{y_0<p\le y_1}p^{-1})^j = L[-c/3]$ combines with $\Psi(X/n_1,y_0)$ to give loss $\tfrac{\alpha-a_1c}{3a_0}+\tfrac{c}{3} = \tfrac{\alpha-(a_1-a_0)c}{3a_0}$, and the two branches agree exactly at $c=\alpha/a_1$. `E_cap_nonbinding_iff` and `E_cap_strictly_improves_unpeeled` faithfully formalize part (b).)

### [F12] MINOR — inconsistent $L[\cdot]$ convention for norm sizes
`paper.tex` line 282 writes "a source norm $|F_{m,k}(a,b)| \le L[\alpha]$", and line 471 writes "keeping $|F_{m,k}(P_1)|$ at exact bulk scale $L[\frac1\kappa+\kappa B+o(1)]$". But $L[c] = \exp(c(\log N)^{1/3}(\log\log N)^{2/3})$, whereas Proposition 4.1 (line 285) correctly sets $X = \exp(\alpha(\log N)^{2/3}(\log\log N)^{1/3})$ — a different scale. The $\alpha$-scale objects are *norms*; the $L[\cdot]$-scale objects are *counts, cutoffs and probabilities*. Using one symbol for both is confusing at best.
**Fix:** introduce $\Lambda[\alpha] := \exp(\alpha(\log N)^{2/3}(\log\log N)^{1/3})$ at line 66 and use it at lines 282 and 471.

### [F13] MINOR — line 375: "the quadratic $Q_z(t)$ … is strictly positive" is false at the extremal point
`Q_fun_at_G_eq` gives $Q_z(G(z_*)) = (G(z_*)+1)\cdot\tfrac89 z^2(G(z_*)-G(z))$, which vanishes at $z=z_*$; and Lean's `Q_fun_nonneg_above_G` correctly proves only $0 \le Q_{\mathrm{fun}}$. Non-negativity is all that the conclusion $2B \ge C_{\triangle}$ requires.
**Fix:** line 375, "is strictly positive across $z\in[1/4,73/100]$ … and across $(0,1/4]\cup[73/100,6)$" $\to$ "is non-negative across $z \in (0,6)$ (strictly positive except at $(z,t)=(z_*,G(z_*))$)".

### [F14] MINOR — Proposition 5.1(a): "row space" should be "column space / image"
`paper.tex` lines 421 and 423 write $\operatorname{row}_{\FF_2}(A_k)$ and $\operatorname{row}_{\FF_2}(Q)$. With $A_k \in \FF_2^{\Omega_k\times N_k}$ and $u \in \FF_2^{\Omega_k}$, one has $(\ker A_k^\top)^\perp = \operatorname{Im}(A_k) = \operatorname{col}(A_k) \subseteq \FF_2^{\Omega_k}$; the row space lives in $\FF_2^{N_k}$ and $f|_{\Omega_k}\in\operatorname{row}(A_k)$ does not type-check. Identically for $Q$. (Formula (11) itself is **correct** with this reading — I verified the rank–nullity derivation and the per-block bound $\dim W_k \ge (\operatorname{rank}R_k - \operatorname{rank}A_k)_+$.)
**Fix:** lines 421, 423, 431: `\operatorname{row}_{\FF_2}` $\to$ `\operatorname{col}_{\FF_2}` throughout Proposition 5.1(a).

### [F15] MINOR — line 516: the subcritical diagnostic contradicts its own description and does not illustrate Proposition 5.1
Line 516 claims the subcritical panel exhibits "individual fields with fewer relations than algebraic columns export zero vectors ($\ker_{\FF_2}A_k=\{0\}$)". In `results/corank_free_experiments.json`, `subcritical_per_field_coppersmith_panel`:
* $K=6$: 8 relations, 9 algebraic columns, `exported_ker_Ak_vecs = 1` ✗
* $K=8$: 6 relations, 8 columns, `exported_ker_Ak_vecs = 2` ✗
* $K=10$: 12 relations, 15 columns, `exported_ker_Ak_vecs = 1` ✗

Moreover the panel's `active_rational_corank` reaches $0$ at $K=8$ — i.e. the subcritical pool *does* export a full-rank shared space, the opposite of an obstruction. The diagnostic therefore does not "illustrate Proposition 5.1".
**Fix:** line 516, replace with "…against subcritical-per-field blocks where several fields with fewer relations than algebraic columns export no vectors ($\ker_{\FF_2}A_k=\{0\}$ at $K\in\{1,2,3,5,9,12\}$), showing that per-field subcriticality is necessary but not sufficient for zero export; the adversarial constructions of Proposition~\ref{prop:f2-obs} are not realized by these random small-$N$ pools."

### [F16] MINOR — $\mathcal{Q}_{2,\mathrm{alg}}$ is undefined
It appears exactly once, in the interleaved ordering (10) at line 268, with no definition anywhere in the manuscript.
**Fix:** define it in the Stage-2 paragraph (line 230): "…, and write $\mathcal{Q}_{2,\mathrm{alg}}$ for the set of algebraic special-$\mathfrak{q}$ ideals of norm $> L[B]$ in the auxiliary fields $f_{\mathrm{aux},m}$ that occur as internal tree nodes."

### [F17] MINOR — line 230: "whose emitted rational primes satisfy $q \le L[R_{\mathrm{aux}}] < p$" is false for internal rows
The Stage-2 recursion reaches the terminal rational cutoff $L[R_{\mathrm{aux}}]$ only at the *leaves*; the descent from $T_1 < 55$ converges geometrically at rate $<2/5$ (certified by `stage2_feasible_at_19019` and `stage2_contraction_step`), so internal rows at level $r$ emit primes up to $L[T_r]$ with $T_r \gg R_{\mathrm{aux}}$. Upper-triangularity needs only $q < p$, which the descent does guarantee.
**Fix:** line 230, replace by "…recording each internal tree edge and root step as an upper-triangular valuation-$1$ pivot row whose emitted rational primes are strictly smaller than its own special-$\mathfrak{q}$, with every leaf row emitting only $q \le L[R_{\mathrm{aux}}]$."

### [F18] MINOR — Table 1 row 7 attributes modern analytic hypotheses to \cite{Cop93,LV18}
`paper.tex` line 91 lists the dense multi-field bank as requiring "RH + Dirichlet GRH" plus a corank hypothesis. Coppersmith's 1993 analysis is heuristic throughout (smoothness heuristics, no $L$-function input); Lee–Venkatesan's rigorous analysis is for a differently-structured randomized NFS and under its own hypothesis set. The row as printed is an anachronistic retrofit.
**Fix:** line 91, change the Analytic Hypotheses cell to "heuristic smoothness (\cite{Cop93}); see \cite{LV18}" and add a caption clause.

### [F19] MINOR — bibliography entry \cite{LV18} title appears incorrect
`paper.tex` lines 580–583 give "Rigorous analysis of the number field sieve for factoring integers". The Lee–Venkatesan paper at `arXiv:1805.08873` is, to my knowledge, titled *"Rigorous analysis of a randomised number field sieve"* (J. Number Theory 187 (2018), 92–159). Please verify and correct.

### [F20] MINOR — `TenScreenSchedule.lean` is not auditable against the manuscript
`paper.tex` line 169 describes the 10-screen filter only as "$t_j = j/10$, $z_j = j^2/385$ … $\delta_{10}=409/500$, $\theta_{\mathrm{hi}}=61/50$, $\theta_{\mathrm{lo}}=69/20$" and then cites `TenScreenSchedule.lean`. But the Lean file defines
`screen10_window j = (11-j)·(x_10·100/(3·385)) + (j/10)·(√2/√(3·x_10))`, plus `A_10`, `eta0_10`, `sI_10`, `sT_10`, `hi_alg_10`, `hi_raw_10`, `lo_max_10`, `u_box`, `w_box`, `alpha_box`, `v_box` — **none of which appears anywhere in `paper.tex`**. There is no way for a referee to check that the Lean inequalities are the ones the paper's Stage 1 needs. (I did verify the Lean numerics: $\max_j \texttt{screen10\_window}(j) = 0.93091$ at $j=10$; $\texttt{hi\_alg\_10} = 0.87765$; $\texttt{lo\_max\_10} = 0.944775$ — the binding one; hence $A_{10}+\max = 1.895716 < 1.896$ ✓, and $B_{\mathrm{peel}}+\max < 1.89595 < 1.896$ ✓.)
**Fix:** add a short appendix giving the definitions of $A_{10}$, $\eta_{0,10}$, $s_I$, $s_T$, $\mathrm{hi}_{\mathrm{alg}}$, $\mathrm{hi}_{\mathrm{raw}}$, $\mathrm{lo}_{\max}$, and $\mathrm{screen}_{10}(j)$ and their derivation from \cite[§3.3, §6, App. A.1]{Bro26}.

### [F21] MINOR — reproducibility: no build configuration, and the referenced `review/` archive is absent
`paper.tex` line 544 claims compilation "twice from clean states inside an air-gapped Bubblewrap sandbox against pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, producing bit-identical `.olean` SHA-256 digests". The artifact bundle contains **no `lakefile.lean`/`lakefile.toml`, no `lean-toolchain`, no `lake-manifest.json`, and no digest file**, so neither the Mathlib pin nor the replay can be audited. Likewise line 545 states that "all reports and point-by-point dispositions are archived in `review/`"; there is no `review/` directory.

Separately, a handful of Lean lemma names should be re-checked against the pinned commit, since several have been renamed/deprecated in recent Mathlib: `nonneg_of_mul_nonneg_left` (`CoppersmithConstants.lean:403`), `nonneg_of_mul_nonneg_right` (`CorankFreeConstant.lean:303`), `pos_of_mul_pos_right` (`MultiFieldRationalLadder.lean:220,332`), `div_lt_div_iff_of_pos_right` (`CoppersmithUnaryPeeling.lean:91`), `div_le_div_of_nonneg_right` / `div_le_div_of_nonneg_left` (`CoppersmithUnaryPeeling.lean:453,513,519`), `Finset.card_filter_add_card_filter_not`, `Prod.fst_sum`/`Prod.snd_sum`, `Real.sq_sqrt`.
**Fix:** ship `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` and the `.olean` digest manifest; ship or remove the `review/` reference.

### [F22] MINOR — unrefereed-preprint dependency disclosure is incomplete
`paper.tex` line 550 discloses only \cite{CT26} as "an unrefereed preprint". But \cite{Bro26} (hexagon:2612.02791v1) and \cite{Sul26} (hexagon:2611.01427v1) are also preprints, and \cite{Bro26} carries an enormous load: Stage-1 $\Pic$ sampling under Dirichlet GRH (line 227), the Cureton–Thorner probe-table construction (line 206), the all-input LPP genus-two extractor (line 449), the Adleman quadratic-character / sign-unit / leading-coefficient / discriminant-prime columns (line 216), the Couveignes–Montgomery Hensel square roots (line 505), and AKS primality (line 446). If \cite{Bro26} is withdrawn or corrected, Theorem 1.1 goes with it.
**Fix:** line 550, append "; the single-field framework \cite{Bro26} and its predecessor \cite{Sul26}, on which Stages 1, 2 and 4, Appendices C and E.1–E.3, and all probe-table and Hensel-root complexity estimates rest, are likewise unrefereed preprints."

### [F23] MINOR — Proposition 5.1(c), final sentence, is asserted without proof
`paper.tex` line 427: "Moreover, for polynomial shifts $F_k = F_0 + G\cdot H_k$, if $F_0$ and $G$ share a common factor (or reducible specializations align parity on $\Omega_k$), $\codim_{\FF_2}(W) = \Omega(V)$ occurs deterministically." No argument is given, and the proof (line 431) covers only (a), (b), (c)'s first half.
**Fix:** either prove it or demote it to a remark with "we expect".

### [F24] MINOR — the abstract's "matching global polynomial-sieve lower bound" over-reads Theorem 1.2(c)
`paper.tex` line 61. Theorem 1.2(c) is a lower bound for the feasibility inequality (9), not an algorithmic lower bound on factoring. The theorem statement (line 141) is appropriately hedged ("governing both dense multi-field sieving and arbitrary $M$-pass bulk peeling"); the abstract is not.
**Fix:** line 61, "a matching global polynomial-sieve lower bound" $\to$ "a matching lower bound $C_m \le \max(2B_{\mathrm{col}},2e_{\mathrm{bulk}})$ for the terminal bulk fixed-point balance (9) governing arbitrary multi-pass bulk-peeling schedules".

### [F25] MINOR — the Stage-3A anchor-table size is never stated
The table is indexed by $(m,k,q',s')$ and has up to $n_b K \pi(L[a_{1,L}]) = L[\mu + a_{1,L}+o(1)]$ entries; with $\mu_{\mathrm{peel}}+a_{1,12} = 0.125033+0.840467 = 0.9655 > B_{\mathrm{peel}} = 0.95095$, this *exceeds* the matrix dimension $L[B+o(1)]$. It is harmlessly within the $L[2B]$ budget, but a reader checking the ledger (line 505) will not find it.
**Fix:** add to Stage 3A (after line 243): "The Stage-3A table has $\le n_bK\pi(L[a_{1,L}]) = L[\mu+a_{1,L}+o(1)] \le L[2B-\tfrac{1}{10}+o(1)]$ entries and is stored outside the matrix; only lazily instantiated anchors contribute columns."

---

## 4. NITS

* **[F26]** `scripts/run_corank_free_experiments.py` line 206: `rng = random.Random(20261217)` is created and never used. The suite is fully deterministic, which is good, but the advertised "(seed `20261217`)" at `paper.tex` line 511 is vacuous. Either remove the dead variable or drop the seed mention.
* **[F27]** `paper.tex` line 105, eq. (3): the map $T_k$ is never defined. (It is presumably $R_k^\top$, matching $W_k$ in Proposition 5.1.)
* **[F28]** `paper.tex` line 135: "uniform positive slack $\ge 10^{-6}$" at *every* constraint — in `PeelingStepValidAt` the `margin` attaches only to conjuncts 4, 9 and 10; the work cap, progression room and coupling are margin-free (their actual slacks are $\ge 2.5\times10^{-2}$, $6.65$ and $0.70$ respectively). Say so.
* **[F29]** `paper.tex` lines 107 vs 426: "girth $\ge w+1$" vs "girth $\ge 2(w+1)$" — two conventions for the same object (see [F3]).
* **[F30]** `scripts/run_corank_free_experiments.py` lines 281–283, 330–331, 381–382 contain stream-of-consciousness comments ("`# Wait: test BOTH ...`", "`# Wait: over Z[sqrt(-3N)] (NOT just mod N!) ...`", "`# Wait: in F_2^R, a coordinate i is nonzero ...`") with "!!" markers. For an artifact archived alongside a complexity-theory manuscript these should be rewritten as declarative comments.
* **[F31]** `paper.tex` line 192: the identity is written with $P_{j-1}$ in the denominator, then line 194 bounds it "$\ge +0.50 s$" using $P_{j-1}\le1.03$; make the substitution explicit to avoid the reader checking it at $P_{j-1}=b_{\mathrm{copp}}$ (where the constant is $1.2391/0.9509 - 0.7009 = 0.602$, also fine).

---

## 5. Summary of components I independently verified (and found correct)

I state these positively and explicitly, since they constitute the bulk of the submission.

**Exact constants and balance identities (checklist item 1).** To 15 significant digits I confirmed $x_c = 0.868517091821330$, $C_m = 1.901883611864839$, $b_{\mathrm{copp}} = 0.950941805932420$, $a_{\mathrm{copp}} = 0.825909211779749$, $\eta_{\mathrm{copp}} = 0.125032594152671$, $\kappa_u = 1.401753235254155$ — all matching `results/corank_free_experiments.json` lines 6–11 and the paper's eq. (1)–(2). I verified both balance identities numerically: $1/(3\kappa_u b_{\mathrm{copp}}) = 0.2500651830 = 2\eta_{\mathrm{copp}}$ ✓ and $1/\kappa_u + \kappa_u b_{\mathrm{copp}} = 2.0463781 = 3a_{\mathrm{copp}}^2$ ✓. The Lean proofs (`rational_loss_eq_two_eta`, `algebraic_loss_eq_a`) are genuine algebraic derivations from $3x_c^2+2x_c-4=0$ and $9b^3x_c^2(2-x_c)^2 = 4(1+x_c)$ — no `norm_num` fudging. The universal $M=1$ slope excess is $0.5022174 > 0.50$ ✓ (modulo [F8]). `bulk_margin_nonpos` and `bulk_margin_eq_zero_iff` are correct and complete: the AM–GM step and the polynomial step `poly_loss_step` (via `variational_poly_identity`) are both proved with exact equality characterizations.

**$C_{\triangle}$ and the depressed cubic.** $z_* = 0.762305065095157$ (residual $<10^{-9}$ in my check), $G(z_*) = 1.063004299$, $B_{\triangle}^3 = 0.86254665$, $B_{\triangle} = 0.951906293$, $C_{\triangle} = 1.903812586$, $R_{\triangle} = 1.011880482$ — all matching JSON lines 127–131 and the manuscript. Uniqueness of $z_*$ in $[-3,3]$ is correct (the other roots are $\approx -6.33$ and $\approx 5.57$) and the Lean proof `z_star_unique_on_Icc` is sound ($w^2+wz_*+z_*^2 \le 13 < 36$). The double-root identity (6) is exactly `double_root_G_identity`, and $27-2z_*^2z > 0$ on $(0,6)$ ✓.

**Gap-closure arithmetic of Table 1.** $(c_0-c)/(c_0-C_m)$ with $c_0 = 1.9229994271$, $C_m = 1.9018836119$: $1.9040 \to 89.98\%$ ✓, $C_{\triangle}\to 90.8648\%$ ✓ (JSON: `90.86478850956476`), $1.9019 \to 99.92\%$ ✓, $C_m \to 100.00\%$ ✓, row 1 "—" ✓. $10(C_{\triangle}-C_m) = 0.0192897 < 0.0211158$ ✓ (`separation_hierarchy`).

**Table 2 (12 steps).** All 36 rational entries $(P_{j-1},P_j,a_{1,j})$ match `peelingSteps19019` in `CoppersmithUnaryPeeling.lean:291–304` and `peeling_steps_19019` in the Python script, character for character. All twelve `PeelingStepValidAt` conjuncts hold with the stated slacks (I recomputed bulk and source slacks for $j=1$ and $j=12$ in exact arithmetic: $1.92\times10^{-6}/3.00\times10^{-6}$ and $1.88\times10^{-6}/1.04\times10^{-2}$, matching JSON). Only the printed "min slack" column is wrong ([F4]). The work-cap binding constraint is indeed at $j=L$: $\mu+\tfrac1{10} = 0.225033 \le 0.235526 = 1/(3\kappa_{\mathrm{peel}}P_{11})$ ✓.

**Table 3 (25 steps).** All 100 entries $(P_{j-1},P_j,a_j,\kappa_j)$ match `ladderStepsR` in `MultiFieldRationalLadder.lean:365–391` exactly; JSON's sampled steps 1, 13, 25 agree; $\mu_j = B_{\mathrm{sched}}-a_j$ ✓; `stage3_min_hit_margin = 2.0009e-5 ≥ 2\times10^{-5}` ✓.

**Theorem 1.2(b) algebra.** I re-derived every step of the proof at lines 323–347: $\tfrac94B_1^2-1/B_1 = 0.983066 \in (0.98,0.99)$, $R_{\mathrm{aux}} = 1.017225 \in (1.01,1.03)$ ✓; the Stage-2 slack $(B^2-B_1^2)/(2B)\ge\delta/10$ ✓; $\mathrm{rhs} = a_{\mathrm{copp}}+\delta+2\eta_{\mathrm{copp}}(\delta+s)/P$ ✓; $a_1 = \mathrm{rhs}+\delta/2+(3a_{\mathrm{copp}}-\kappa_u)\delta/(3a_0)$ with $3a_{\mathrm{copp}}-\kappa_u = 1.07597>0$ ✓; $3(\mathrm{rhs}+\tfrac\delta2)(\mathrm{rhs}-\tfrac{\delta}{10}) \ge 3\,\mathrm{rhs}^2+\tfrac{11}{10}\mathrm{rhs}\,\delta$ iff $\mathrm{rhs}\ge\tfrac32\delta$ ✓; $\tfrac1{\kappa_u}+\tfrac{\kappa_u(P+\Delta P+B)}2 = 3a_{\mathrm{copp}}^2+\kappa_u\delta+\tfrac{\kappa_u}2(s+\Delta P)$ ✓; and the three comparisons $\kappa_u<6a_{\mathrm{copp}}$, $\tfrac{\kappa_u}2 < \tfrac{12a_{\mathrm{copp}}\eta_{\mathrm{copp}}}{1.03}$, $\tfrac{\kappa_u}2\Delta P \le \tfrac{11}{10}\mathrm{rhs}\,\delta$ ✓. The Lean `universal_peeling_step_valid` is a faithful and complete formalization (it uses `linarith only` throughout, which is good hygiene). Progression room $19-13 > \tfrac12$ ✓ and slope coupling $B-4\eta_{\mathrm{copp}} = 0.45082 > 0.45 > \tfrac25$ ✓.

**Theorem 1.2(c).** The homogeneous rescaling identity $2b_{\mathrm{copp}}-a'-\tfrac1{3\kappa'b_{\mathrm{copp}}}-\tfrac{1/\kappa'+\kappa'b_{\mathrm{copp}}}{3a'} = \mu_s^2(2B-a)-\mu_s^{-1}L_{\mathrm{loss}}$ is correct under $(\kappa',a',b_{\mathrm{copp}}) = (\kappa/\mu_s,\ \mu_s^2a,\ \mu_s^2B)$ ✓, as is $\kappa<6a$ and the monotone raise of $(B_{\mathrm{col}},e_{\mathrm{bulk}})$ to $B=\max$. `global_polynomial_sieve_coppersmith_lower_bound` is correct and complete (for the inequality — see [F5c]).

**Lemma 4.2.** (a) matches `relaxed_stage2_lower_bound` + `relaxed_stage2_optimal_delta` ✓ (I re-derived the completed square $9(B+R)+BR(3\delta_u-\tfrac92B)^2 \le \tfrac{81}4B^3R$). (b) is formalized — it is `stage2_slack_at_G` in `CorankFreeOptimalityAudit.lean:119` — and I verified it by hand: $\mathcal{L}_2 = \tfrac{2}{9B^2}(1+1/G)+\tfrac B2$ and $(1+1/G) = \tfrac94B_{\triangle}^3$ give $B-\mathcal{L}_2 = (B^3-B_{\triangle}^3)/(2B^2)$ ✓.

**Theorem 1.3(b) lower bound.** `corank_free_global_lower_bound` matches the paper's hypothesis list verbatim; I verified the reduction to $t+1 \le B^3(A(z)t-2z^2t^2)$, the derivation $t = G(z) = (A(z)-\tfrac94)/(2z^2) = \tfrac z{12}-1+\tfrac3z-\tfrac9{8z^2}$, and $G'(z) = (z^3-36z+27)/(12z^3)$ ✓. The three-regime proof (Taylor-at-$G(z_*)$ for $z\le\tfrac14$ and $z\ge\tfrac{73}{100}$, negative discriminant on $[\tfrac14,\tfrac{73}{100}]$) is faithfully formalized.

**Section 3 structure (checklist item 2) — I confirm this is correct.** Specifically, on the sharpest questions in the brief:
* $j(\mathfrak{p})$ **is** well-defined in $\{1,\dots,L\}$: every stored Stage-3A witness has $L[P_{L-1}]$-smooth $v$, hence $\lpf_{\min}(\mathfrak{p}) \le L[P_{L-1}]$, so the minimum is over a nonempty set. ✓
* The work bound **does** hold: $2B-\tfrac{1}{3\kappa P_{L-1}}+\mu \le 2B-\tfrac1{10}$ is exactly conjunct 5 of `PeelingStepValidAt` at the top band, verified both in Lean and numerically ($0.225033 \le 0.235526$). ✓
* **Ideal-level vs norm-level (the key question).** For a primitive $(a^*,b^*)$ with $q'\nmid a_F\operatorname{disc}(F)b^*$: a degree-$\ge2$ prime $\mathfrak{p}\mid q'$ with residue field $\FF_{q'}[X]/(g)$, $\deg g\ge2$, has $a^*-b^*\bar X \equiv 0$ only if $q'\mid a^*$ and $q'\mid b^*$, excluded. Among degree-$1$ primes $(q',\alpha-s)$, divisibility forces $s \equiv a^*(b^*)^{-1}$, which is unique since $q'\nmid b^*$. Hence **exactly one** prime ideal above $q'$ divides $(a^*-b^*\alpha)$, and its valuation equals $v_{q'}(F(a^*,b^*))$. Therefore when $v_{q'} = e$ is even no column is touched and the ideal valuation is already even at every $\mathfrak{p}\mid q'$; when $e$ is odd, cancelling against the valuation-$1$ anchor row $(a_{\min},b_{\min})$ (whose exactness is forced by $q'>L[a_0]$ and $S$ being $L[a_0]$-smooth, line 243) makes $v_{\mathfrak{p}}$ even at $\mathfrak{p}$ and leaves it $0$ at the other primes above $q'$. **The ideal-level claim holds**, and the parenthetical at line 262 is correct. The complement $q' \mid a_F\operatorname{disc}(F)$ is routed to $\mathcal{D}_0$ by line 213 ✓ (modulo [F7]); $q'\mid b^*$ is excluded by $b^*$ prime $> \tfrac12V_j > L[a_{1,j}] \ge q'$ ✓.
* **The pivot block is $100\%$ strictly upper-triangular with unit diagonal.** Anchor rows in $\mathcal{A}_{1,j_0}^{\mathrm{act}}$ carry exactly one algebraic prime $>L[a_0]$ (their own diagonal), hence $0$ on all other anchor columns, and rational entries $\le \lpf_{\min} \le L[P_{j_0-1}]$ lying in $\mathcal{D}_0\cup\bigcup_{j'<j_0}\mathcal{Q}_{3,j'}$, all strictly left of $\mathcal{A}_{1,j_0}$ under (10) ✓. Band-$j$ rational pivots have $1$ at $q$, anchor entries only at $j_0\le j$ (enforced by $j(\mathfrak{p})\le j$ in Stage 3B step 3), and rational entries in $\mathcal{Q}_{3,j'}$, $j'<j$ ✓. The top-down $j=L,\dots,1$ processing order makes the induced emission DAG terminate ✓.
* **$H \le L[B+o(1)]$.** Branching is $(1+d_3n_b)$ anchors $\times\,n_b$ emitted primes per band; $(2d_3n_b^2)^L = \exp(O(L\log\log N)) = L[o(1)]$ iff $L = o((\log N/\log\log N)^{1/3})$, which the dovetailing truncation $2^k\le(\log N/\log\log N)^{1/6}$ at line 505 guarantees ($L_k = O(2^k)$). ✓ I also checked $d_{\mathrm{col}} = L[B+o(1)]$ (line 219) hinges on $\mu+a_0=B$ exactly, which holds. ✓
* **Link 1, item 2's slope-coupling bound** $3B-2a_{1,j}-\tfrac{2}{3\kappa P_{j-1}}\ge\tfrac25$ is exactly conjunct 12 of `PeelingStepValidAt`, certified in Lean and in the script (line 692); numerically $0.7009$ at $j=1$ and $0.7009$ at $j=12$ ✓.

**Lean modules.** All 52 `#print axioms` lines are present and distributed 7/8/6/7/3/5/7/4/5 across the nine files, matching Section 7.2's per-module counts exactly. Zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom` declarations (grep-verified). Every Lean declaration named in `paper.tex` (all 21 of them, extracted by `grep -o '\\texttt{...}'`) exists in the corresponding module with the stated content. `NonMaximalSwitch.switchIdeal_sq_eq_span_alpha` is a genuine ideal-theoretic proof in `Zsqrtd(-3uv)` via colon ideals and a Bézout certificate; `quadNorm_alpha` gives $(u-3v)^2+12uv = (u+3v)^2$ ✓; `crt_switch_ratio_nontrivial_gcd` correctly derives the sign-flip from the ratio congruence; `multi_slot_coin_parity_card` is an exact flip-bijection argument. `UpperTriangularPigeonhole` proves spanning (downward elimination), independence (via `max'`), the pigeonhole, the $|\mathrm{Bad}|\le d_{\mathrm{col}}+1$ bound, and the combined half-coin split — all faithfully matching Propositions 6.1 and 6.2 (uniqueness in Prop. 6.1 follows from `upper_triangular_lin_indep` via symmetric difference, a one-line addition worth making explicit).

**Diagnostics (checklist items 4–5).** The two-tier finite trial reproduces exactly: 61 available pass-1 anchors in $(23,97]$, 18 Stage-3B pivots in $(29,113]$, 16 lazily instantiated, $34\times34$ strictly upper-triangular of rank $34/34$ — matching `paper.tex` line 514 and JSON lines 116–124 ✓. The four $U$-switch trials match line 515 exactly: $R_{\min}=d_{\mathrm{col}}+2 \in\{11,12,8,10\}$, split fraction $0.500$ in all four exhaustive coin enumerations, feasible-mark fraction $1.000 \ge 7/8$ at $R = 8(d_{\mathrm{col}}+1) \in \{80,88,56,72\}$, `bad_marks = 0 ≤ d_col+1` ✓. The supercritical panel's covered corank progression $5\to4\to1\to0$ by $K=4$ matches line 516 exactly ✓ (the subcritical description does not — see [F15]).

**Dedekind GRH audit (checklist item 3, final clause).** I found **no** unstated Dedekind GRH assumption. Prime-splitting probe tables are routed through the unconditional Cureton–Thorner region $\Re s>31/32$ (lines 206, 449), smoothness extraction through LPP under primitive Dirichlet GRH (line 449), and class-group sampling through Dirichlet GRH (line 227). Line 73's framing of the obstacle and line 550's disclosure are consistent. The $d_3! = L[\kappa/3+o(1)] \le L[0.49]$ setup bound checks out ($\log d_3! \approx \tfrac\kappa3\ell(N)$, $\kappa/3 = 0.467$), as does $(1+n_b)L[B]+n_bL[\mu](L[0.49]+L[a_0]) = L[B+o(1)]$ given $\mu+a_0=B$.

**Attribution and disclosure (checklist item 6).** Section 8 is unusually candid: it identifies Gemini 4 Carbon as the author of all mathematics, Lean, code and text; discloses nine context-isolated GPT-6.3 Astra consults and exactly which three parts of the paper they fed (Prop. 5.1, Prop. 4.1 + Thm 1.2(c), and the four Section 6.2 links); states the vendor-overlap caveat for the Gemini 4 Neon and GPT-6.3 Astra review seats and explicitly flags "reduced model-family independence on Section 6"; and states that no human referee has checked the paper-only arguments. I regard this as a model disclosure, subject to [F21] (missing `review/`) and [F22] (incomplete preprint flagging). The title-page footnote correctly assigns responsibility to the human author.

---

## 6. Recommendation

**MAJOR REVISIONS.**

The $M=1$ lazy-anchor architecture of Section 3 is, in my judgement, a real and correct structural idea, and the Lean suite is of high quality and does what Section 7.2 *almost* says it does. If the authors (i) repair or honestly hypothesize Link 1 ([F1]), (ii) either expand Section 6.2 into a complete appendix or restate Links 1–3 as explicit named hypotheses and correspondingly amend the abstract, Table 1 and the title's unqualified "assuming RH and Dirichlet GRH" ([F2]), (iii) correct Proposition 5.1(b) ([F3]), (iv) regenerate Table 2 from the JSON ([F4]), and (v) tighten the machine-checked boundary ([F5], [F6]), the paper would in my view become a strong and publishable contribution — albeit one whose headline should then read "assuming RH, Dirichlet GRH, and explicit smooth-number equidistribution hypotheses (A1)–(A3)" unless and until Link 1 is genuinely proved.

I want to be clear about the asymmetry here: the *optimization-theoretic* content (that $C_m$ is attainable corank-free, that $C_{\triangle}$ is the exact $M=0$ infimum, that one peeling pass suffices for every $\varepsilon$, and that the pivot block stays $100\%$ upper-triangular at dimension $L[B+o(1)]$) is, as far as I can check, correct and now largely machine-checked. The *analytic* content required to turn that into a theorem about Turing machines is not yet in place.
