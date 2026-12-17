# Independent Referee Report (DeepSeek-V4.1-Flash-1214, High Effort)

## Overall Verdict: **MAJOR REVISIONS**

The algebraic core is largely sound: I independently checked the cubic/constant identities, the Stage-2 completing-square barrier, the double-root identity, the global two-case lower bound, the $25$-step ladder entries, and the numerical constants against `CorankFreeConstant.lean`, `TenScreenSchedule.lean`, `MultiFieldRationalLadder.lean`, and the JSON diagnostic output. The Lean statements for Proposition 2.1 and the upper-triangular pigeonhole match the paper closely. However, the manuscript does not yet establish an executable algorithm for every $N\ge2$: the Stage-1 switch ideal is defined using an unknown factorization, the general-input reduction is missing, and the Stage-3/4 implementation has unresolved specification and obstruction gaps.

## Findings

### BLOCKING

**[F1] Stage-1 switch ideal is circular and the required mod-$4$/mod-$8$ normalization is missing.**  
Lines 224 and 460–464 (`paper.tex`); `NonMaximalSwitch.lean` lines 8–20, 43–50, 87–156.

Proposition 6.3 defines
\[
U=(u+\theta,\,-3v+\theta),\qquad \theta^2=-3N,\qquad N=uv,
\]
where $u,v$ are a nontrivial factorization of $N$. Stage 1, however, requires sampling
\[
T_i=[I_i\cdot U^{c_i}]
\]
before any factorization of $N$ is known. The ideal $U$ is therefore not computable from $N$ alone, so the algorithm is circular as written. The text also calls $U$ “explicit” (line 70) without ever giving an $N$-only definition.

Moreover, the explicit alternative suggested by the brief, $U=(2,1+\sqrt{-3N'})$, is not uniformly a $2$-torsion ideal: in $\mathbb Z[\theta]$ with $\theta^2=-3N'$, one has
\[
(1+\theta)^2=1-3N'+2\theta.
\]
For $N'\equiv3\pmod4$, $1+3N'\equiv2\pmod4$ and one gets $(2,1+\theta)^2=(2)$; for $N'\equiv1\pmod4$, $1+3N'\equiv0\pmod4$ and the square is not principal in the same way (one must instead pass to the maximal order element $(1+\theta)/2$ or use a different normalization). The manuscript states no normalization $N'\equiv1\pmod4$ or $N'\equiv3\pmod4$, and no small multiplier $N'=cN$.

**Drop-in fix.** Add an explicit preprocessing step: choose a small known multiplier $c$ (coprime to $N$, or with $\gcd(c,N)$ giving an immediate split) so that $N'=cN$ satisfies the required congruence; define a computable ideal $U$ in $\mathbb Z[\sqrt{-3N'}]$ (or in the maximal order) by an explicit two-generator formula; prove $\mathcal N(U)=2$ and $U^2$ principal; and explain how a factorization of $N'=cN$ yields a factor of $N$ by gcd. Alternatively, restrict Proposition 6.3/Theorem 1.1 to the normalized class and reduce arbitrary admissible $N$ to it. Add a corresponding Lean lemma for the explicit $U$; the current `NonMaximalSwitch.lean` only treats the parameterized $U=(u+\theta,-3v+\theta)$.

---

**[F2] The reduction from arbitrary $N\ge2$ to “admissible” $N$ is asserted but not proved.**  
Lines 41, 120, 193, 411–421.

Theorem 1.1 claims a Turing machine for every integer $N\ge2$, but line 193 begins by fixing an $N$ that is composite, odd, coprime to $6$, not a perfect power, and rough past $Y_0=L[c_0]$. Section 6 (“ledger”) never proves the reduction for even $N$, multiples of $3$, prime powers, perfect powers, small-prime factors, or prime inputs, nor does it define $c_0$ or justify the claimed rate $<1.37$. It also does not mention a primality test for prime inputs.

**Drop-in fix.** Add a short “Input preprocessing” proposition with explicit algorithms and bit bounds:
1. trial-divide by primes $\le L[c_0]$;
2. strip powers of $2$ and $3$;
3. run deterministic perfect-power detection;
4. run a deterministic/randomized primality test;
5. for admissible composite $N$, choose the auxiliary multiplier $c$ from [F1] and handle any gcd split.

State the exact total rate of these steps and cite the primality/root-testing algorithms used. If the intended statement is only for admissible composites, weaken Theorems 1.1–1.2 accordingly and add the preprocessing proposition separately.

---

### MAJOR

**[F3] Stage-3 shifted polynomials have no specified coefficient height, Gaussian width, irreducibility, or coprimality bounds.**  
Lines 201–210, 238–239, 425–442.

The construction
\[
F_{m,k}=F_{0,m}+2G_{3,m}\sum_{i=0}^{d_3-1}Z_{m,k,i}X^iY^{d_3-1-i}
\]
introduces “discrete Gaussian integer shifts” $Z_{m,k,i}$ but gives no variance/width, no height bound in terms of $L[a]$ and $d_3$, no proof that $F_{m,k}$ is binary-irreducible with the required probability, and no statement that $\gcd(\operatorname{lead}(F_{m,k}),N)=1$ or that a nontrivial gcd of the discriminant/leading coefficient with $N$ gives an early split. These are needed for the smoothness estimates and for the algebraic norm bound in lines 322–329 and 420. The Paley–Zygmund argument at lines 435–442 also silently assumes the required pair-surjectivity and nearly-parallel estimates with these unspecified heights.

**Drop-in fix.** Specify the Gaussian width (e.g. $\sigma=L[c_\sigma+o(1)]$ with explicit $c_\sigma$), state and prove height bounds for the coefficients of $F_{m,k}$, add a lemma that random shifts give binary irreducibility and probe admissibility with probability $1-o(1)$, and explicitly handle $\gcd(\operatorname{lead}(F_{m,k}),N)>1$ or $\gcd(\operatorname{disc}(F_{m,k}),N)>1$ by immediate splitting. Cite the exact Brown appendix lemmas used for the pair-surjectivity estimate.

---

**[F4] Stage-4 obstruction/character columns, denominator clearing, and square-root extraction are omitted from $d_{\mathrm{col}}$ and the algorithm.**  
Lines 213–218, 243, 447–468; brief item 5.

Line 213 mentions a “combined terminal valuation-parity and character/obstruction space”, but equation (18) for $d_{\mathrm{col}}$ includes only rational primes and per-field algebraic factor bases. It does not include:
- per-field Adleman/quadratic character columns of size $O(d_k\log N)$;
- denominator-clearing columns for $[ \mathcal O_{K_k}:\mathbb Z[\alpha_k] ]$ and $f_k'(\alpha_k)^2$;
- unit/class-group obstruction columns needed to ensure that even ideal valuations produce an actual square in the relevant order.

As noted in the brief, these are asymptotically absorbable:
\[
K\cdot O(d\log N)=L[\mu+o(1)]\le L[B+o(1)]
\]
because $\mu\approx0.121<B$. But they must still be present in the definition of $W_{\mathrm{low}}$ and in the column count, and the $2$-adic Hensel step at lines 243 and 468 must explain how noninvertibility of $f_k'(\alpha_k)$ modulo $N$ is handled (typically by an early gcd split).

**Drop-in fix.** Replace (18) with an explicit sum including $K\cdot O(d\log N)$ character/obstruction columns and $O(1)$-per-field denominator-clearing columns, show the sum is $L[B+o(1)]$, define the character maps, and add a lemma stating that either the Hensel step succeeds or $\gcd(f_k'(\alpha_k),N)$ gives a nontrivial factor.

---

**[F5] The analytic probe-table step invokes Cureton–Thorner without checking uniformity for growing degree/discriminant.**  
Lines 70, 199–201, 411–421.

Line 418 asserts that Cureton–Thorner’s unconditional zero-free region $\Re s>31/32$ builds a prime-splitting probe table and terminal factor base in
\[
d_f!\operatorname{poly}(n_b)+L[a_f+o(1)]
\]
bit operations, citing `[CT25]` and `[Bro26, Appendix B.3]`. A qualitative zero-free region is not by itself enough: one needs a uniform effective Chebotarev/prime-splitting theorem with explicit dependence on $d_f$ and $|D_f|$, and a verification that the required prime range and error term are strong enough for $d_f\asymp(\log N/\log\log N)^{1/3}$ and $|D_f|=N^{\Theta(d_f)}$. The manuscript states neither the exact CT25 theorem nor the uniformity range. This is precisely where an implicit non-abelian Dedekind-zeta input could enter if CT25 does not cover these growing fields uniformly.

**Drop-in fix.** State the exact CT25 theorem with its uniformity in degree and discriminant, verify its hypotheses for $d_f\le1.43(\log N/\log\log N)^{1/3}$ and $|D_f|\le N^{O(d_f)}$, and show the resulting prime-splitting bound yields the claimed $d_f!\operatorname{poly}(n_b)$ cost. If the uniformity is only available through Brown’s Appendix B.3, cite that theorem directly and state explicitly that this is a dependency on `[Bro26]` rather than on CT25 alone.

---

**[F6] Stage-1 rate numbers are inconsistent across the paper and Lean crosswalk.**  
Lines 157, 331, 486; `TenScreenSchedule.lean` lines 5–12, 115–126.

- Line 157 says the total time is $L[B+0.945]<L[1.896]$. At the actual $B_{\mathrm{sched}}=119/125=0.952$, $B+0.945=1.897$, not $<1.896$. At $B_\triangle\approx0.951906$, it is $1.896906$, also not $<1.896$.
- Line 331 correctly says “Stage-1 rate $<1.897$”.
- Line 486 says Lean formalizes “$<1.896<C_m$”.
- `TenScreenSchedule.lean` proves $A_{10}+\max(\cdots)<1.896$ at $A_{10}=0.950941$, not at $B_{\mathrm{sched}}$ or $B_\triangle$.

**Drop-in fix.** Replace line 157 by $L[B+0.945]\le L[1.898]<L[C_\triangle]$ (or state the sharper $1.896906$ bound at $B_\triangle$), and change line 486 to “$A_{10}+\text{main-descent rate}<1.896<C_m$, hence total Stage-1 rate $<1.898$ at $B_{\mathrm{sched}}$.” Make clear which parameter the Lean theorem uses.

---

**[F7] “Five-way” optimality in Theorem 1.3/Section 5 is not matched one-for-one by the Lean summary.**  
Lines 148, 390–409, 491.

Theorem 1.3 claims five extensions (i)–(v) cannot beat $C_\triangle$, and Section 5 lists five audit items. Line 491 says `CorankFreeOptimalityAudit.lean` contains “four structural optimality theorems”. If Lean only proves four declarations, the fifth extension is not formally crosswalked. The paper must identify exactly which declaration proves each of (i)–(v), especially the asymmetric-budget item (i) and the hybrid-recursion item (iv).

**Drop-in fix.** Either add the missing fifth Lean theorem or rewrite line 491 and Theorem 1.3 to state precisely which four items are machine-checked and which fifth item is proved only in the manuscript. Provide a theorem-by-theorem table mapping (i)–(v) to Lean declaration names.

---

### MINOR

**[F8] Incorrect decimal digits for $z_*$, $C_m$, and $R_\triangle$.**  
Lines 46, 108; line 62; `CorankFreeConstant.lean` line 16.

- Line 46 and line 108 print
  \[
  z_*=0.7623050650951565\dots
  \]
  The high-precision root in the JSON is
  \[
  z_*=0.762305065095157236389\dots
  \]
  The printed digits `...1565` are the Python initial guess, not the converged root. Replace both occurrences by `0.7623050650951572\dots`.
- Line 62 prints
  \[
  C_m=1.901883611941\dots
  \]
  The JSON value is
  \[
  C_m=1.901883611864839416\dots
  \]
  Replace by `1.901883611865\dots` (the 10-digit `1.9018836119` in lines 53 and 92 is correct).
- `CorankFreeConstant.lean` line 16 comments
  \[
  R_\triangle\approx1.011880477
  \]
  while the JSON gives `1.011880481949...`. Correct the comment to `1.011880482` (this is comment-only; no Lean theorem is affected).

---

**[F9] Bibliography entries are incomplete or internally inconsistent.**  
Lines 497–535; line 420.

- `Alp26` gives only “Lean formalization announcement, 2026” with no venue, repository, or identifier; this is not a verifiable citation.
- `CT25` gives only “2025” with no arXiv number, journal, or preprint identifier; the manuscript relies on it for a key analytic step.
- `LPP95` is cited in line 420 but the bibitem gives two papers dated 1993 and 2002, and the key year `95` does not match either date. Split into `LPP93` and `LPP02` or correct the key and in-text citation.
- Verify the HexagonMath IDs `2612.02791v1` and `2611.01427v1` and the author/venue metadata for `Bro26` and `Sul26`.

**Drop-in fix.** Add complete bibliographic data (authors, title, arXiv/HexagonMath ID, version, date) for `Alp26` and `CT25`; split/correct `LPP95`; verify `Bro26` and `Sul26` identifiers.

---

**[F10] Proposition 6.3 proof-to-Lean crosswalk is slightly overstated.**  
Lines 463–464; `NonMaximalSwitch.lean` lines 206–219 and 160–164.

Line 464 cites `crt_switch_nontrivial_gcd` as proving the switched root
\[
X'\equiv\frac{u+3v}{u-3v}X\pmod N.
\]
In Lean, `crt_switch_nontrivial_gcd` takes the sign-flip hypothesis `hflip` as an input; it does not construct $X'$ from the ratio. The ratio congruence is separately `switch_multiplier_mod_u_and_v`. The paper should cite both: the multiplier congruence proves `hflip`, and `crt_switch_nontrivial_gcd` then gives the split.

**Drop-in fix.** Add one sentence in the proof of Proposition 6.3: “The congruences $(u+3v)\equiv-(u-3v)\pmod u$ and $(u+3v)\equiv(u-3v)\pmod v$ (`switch_multiplier_mod_u_and_v`) verify the hypothesis `hflip` of `crt_switch_nontrivial_gcd`.” Or add a Lean wrapper lemma that instantiates `hflip` with the ratio.

---

**[F11] Theorem 1.2(b) slack is not $\Omega(\varepsilon)$ for all $\varepsilon$ because of the cap $B\le1.01B_\triangle$.**  
Lines 127, 135, 320.

For large $\varepsilon$, $B$ is capped at $1.01B_\triangle$, so the slack is bounded below by a positive constant but not by $c\varepsilon$. State the bound as $\Omega(\min(\varepsilon,0.01B_\triangle))$ or restrict to $0<\varepsilon\le0.04B_\triangle$.

---

### NIT

**[F12] Minor wording/notation issues.**
- Line 331 says “Stage-1 rate $<1.897$” while line 486 says “$<1.896$”; align after [F6].
- Line 126 writes $119/125=0.9520$; harmless, but $0.952$ is exact.
- Line 418 says “Across all $n_bK$ Stage-3 fields” and omits the $n_b$ Stage-2 auxiliary fields; they are asymptotically smaller, but mention them for completeness.
- Table 1 row “Single-field optimal gap closed $0.00\%$” is fine, but the “Gap Closed” column for `Sul26` is `---`; add a footnote that the reference point is the single-field GNFS constant.

## Checks That Passed

- $z_*^3-36z_*+27=0$, $G(z_*)=(2-z_*)(6-z_*)/(8z_*)$, $B_\triangle^3=\frac49(1+1/G(z_*))$, $C_\triangle=2B_\triangle$, and the double-root identity are algebraically correct.
- The Stage-2 barrier $1/B+1/R_{\mathrm{aux}}\le\frac94B^2$ and the exact slack $(B^3-B_\triangle^3)/(2B^2)$ are correct.
- The global lower-bound algebra in lines 362–388 is correct.
- The $25$ entries of Table 2 are internally consistent as a strictly increasing ladder from $119/125$ to $1013/1000$, and the JSON hit margins are positive.
- `CorankFreeConstant.lean`, `TenScreenSchedule.lean`, and the upper-triangular pigeonhole module match the corresponding paper statements up to the minor issues noted above.

---

## Final Crosswalk & Bibliography Verification Addendum

I checked the remaining Lean crosswalk and bibliography details; no clarification needed. Two refinements to the report:

- **[F6] is confirmed exactly.** `TenScreenSchedule.lean:117-126` proves `A_10 + max(...) < 1.896` at `A_10 = 950941/1000000`, not at `B_sched = 119/125` or `B_tri`. Thus `paper.tex:157` (`B+0.945 < 1.896`) is false at the actual schedule parameters, while `paper.tex:331` correctly says `< 1.897`. `paper.tex:486` should explicitly say “`A_10` schedule `<1.896`” rather than implying the `B_sched` Stage-1 rate is `<1.896`.

- **[F7] is definite, not conditional.** `CorankFreeOptimalityAudit.lean:27-45` proves exactly four structural theorems: linear sieve elements (item ii), skewed boxes (item iii), internal subcutoff recursion (item iv), and oversized pools (item v). There is **no Lean theorem for item (i), asymmetric budgets `(B_col, W_piv)`**, although `paper.tex:148` includes it in Theorem 1.3 and `paper.tex:396` supports it only by “joint numerical and analytic optimization confirms.” Either add a Lean theorem/complete analytic proof for item (i), or state explicitly that item (i) is prose-only and not machine-checked. This is the precise five-way versus four-theorem mismatch at `paper.tex:148,390-409,491`.

Additional minor correction: `paper.tex:474` cites `anc/run_corank_free_experiments.py`, but the actual file is `scripts/run_corank_free_experiments.py`.
