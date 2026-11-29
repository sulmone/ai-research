# T3 short probes and the Cureton–Thorner premise

**USE IS SOUND for r05–r07.** T3 needs a bound on how close a real zero of a Dedekind zeta function can get to one. Cureton and Thorner prove the same bound, \(31/32\), for every number field. Lagarias and Odlyzko give a prime count with absolute constants and an explicit threshold. T3 clears that threshold even at the lower end of its sampling interval. Growing field degree introduces no missing hypothesis. [T3, §7](unpublished:supplement.tex) · [Cureton–Thorner, Theorem 1.1, p. 3](https://hexagonmath.org/pdf/2610.00200v2#page=3) · [Lagarias–Odlyzko, Theorem 1.3, pp. 4–5 of the retypeset paper](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=4)

The Lean replay covers this all-field Dedekind theorem. The conversion from its strip to a supply of short probes is a paper deduction. The short-probe branch adds **no Dedekind GRH assumption** to the stated factoring hypotheses. One citation needs correction in the job brief. **Hexagon 2610.00200v2** is the Cureton–Thorner report, as the supplement correctly says. The same arXiv identifier belongs to Alexander Lytchak’s metric geometry paper. [Pinned Lean solution](https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/Solution/DedekindZetaSolution.lean) · [Hexagon record](https://hexagonmath.org/2610.00200v2) · [arXiv record](https://arxiv.org/abs/2610.00200v2)

## What the probe uses

Let \(d=[K:\mathbb Q]\), and let \(H_{D_f}\) be the group of square classes in \(K^\times/K^{\times2}\) with even valuations away from \(D_f\). For each nonidentity class, \(L'=K(\sqrt\gamma)\) is quadratic Galois over \(K\), with absolute degree \(2d\). KeyBreak E.2 gives \(|\Delta_{L'}|\le\Delta=|\operatorname{disc}(g)|^2 8^d|D_f|^d\), independent of the representative’s height. Locally a square multiple reduces each valuation to zero or one. The quadratic order discriminant bounds ramification at \(2D_f\), and the tower formula gives the displayed bound. This includes rational \(\gamma\) that are nonsquares in \(K\). [KeyBreak, E.2, pp. 87–88](https://crypto.sjtu.edu.cn/factoring.pdf#page=87)

* **Required statement.** For \(F=L'\), and for \(F=K\) in the total-supply argument, any real exceptional zero \(\beta_0\) occurring in LO77 Theorem 1.3 satisfies \(\beta_0\le31/32\). T3 needs this uniformly for all admitted fields and classes. Any fixed absolute gap below one would give the same asymptotic deduction.
* **Proved statement.** For every number field \(F\) and complex \(s\), if \(\Re s>31/32\) and \(s\ne1\), then \(\zeta_F(s)\ne0\). Equality at the boundary is allowed. The theorem is unconditional. Its boundary is independent of degree, discriminant, signature, normality and imaginary height. Auxiliary estimates inside the proof can have field-dependent constants because only the common boundary is used. Containment of \(\mu_{12}\) enters the proof strategy in §2.1. Theorem 1.1 quantifies over all fields. Corollary 1.2 separately treats finite-order Hecke characters and is unnecessary here. [CT, §§1.2–2.1](https://hexagonmath.org/pdf/2610.00200v2#page=3)
* **Hypothesis bookkeeping.** RH and Dirichlet GRH apply to \(\mathbb Q\) and Dirichlet characters. Relative quadraticity over \(K\) does not make \(L'/\mathbb Q\) abelian or give a factorization into Dirichlet \(L\)-functions. Those standing hypotheses supply no direct instance for arbitrary \(K,L'\). If “Extended GRH” means that every Dedekind zeta has all nontrivial zeros on \(\Re s=1/2\), it would more than suffice. The compact §Main interface at `72fead10` exports RH and Dirichlet statements. Its character binder ranges over characters modulo a positive integer. T3 obtains the all-field input independently from CT. [Compact statements](unpublished:Statements.lean) · [Exported theorems](unpublished:Main.lean)

## Why the count stays uniform

For a finite Galois extension \(L/K\), let \(\pi_C(z)\) count unramified prime ideals of \(K\) with absolute norm at most \(z\) and Frobenius class \(C\). Write \(n_L=[L:\mathbb Q]\), \(D_L=|\Delta_L|\) and \(a=|C|/|\operatorname{Gal}(L/K)|\). LO77 Theorem 1.3 is unconditional. For \(z\ge\exp(10n_L(\log D_L)^2)\) it gives
\[
 |\pi_C(z)-a\operatorname{Li}(z)|
 \le a\operatorname{Li}(z^{\beta_0})+
       c_3 z\exp[-c_4\sqrt{\log z/n_L}].
\]
The positive constants \(c_3,c_4\) are absolute and effective. For \(n_L>1\), the first term occurs only for the possible simple real zero in \(1-(4\log D_L)^{-1}\le\Re s\le1,\ |\Im s|\le(4\log D_L)^{-1}\). For \(L=\mathbb Q\) there is no exceptional term. Relative normality is sufficient. LO77 uses the top field’s own absolute degree and discriminant. The Galois closure over \(\mathbb Q\) never enters. Theorem 1.1 of **LO77** is the separate GRH version. [LO77, §1, (1.5)–(1.7)](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5)

1. Write \(T=T^*\), \(S=128T^3\), \(X=2^S\), and take \(z=X/2,X\). H.22 and the ceilings before F.3 give \(T\ge n,d,\log\Delta\), where \(n\) is the input bit length. Already \(\log(X/2)=(128T^3-1)\log 2>20T^3\) for \(T\ge1\). Thus \(\log z\ge10(2d)(\log D_{L'})^2\). The same bound covers \(K/K\) using \(n_K=d\) and \(D_K\le|\operatorname{disc}(g)|\). [KeyBreak, F.3](https://crypto.sjtu.edu.cn/factoring.pdf#page=98)
2. Divide the LO error by \(z/\log z\). Monotonicity of \(\operatorname{Li}\) and CT bound the exceptional contribution by \(O((\log z)z^{-1/32})\). Since \(n_L\le2T\), \(\sqrt{\log z/n_L}\ge\sqrt{10}\,T\). The second error is \(O(T^3e^{-cT})\) with absolute \(c>0\). Both bounds vanish uniformly as \(T\ge n\to\infty\), including for \(d\sim\kappa(\log N/\log\log N)^{1/3}\).
3. The nonidentity class of the quadratic group has \(a=1/2\). The integral from \(X/2\) to \(X\) is \((1/2+o(1))X/\log X\). Subtracting endpoint estimates gives \((1/4+o(1))X/\log X\) inert ideals. Removing ideals of absolute residue degree at least two costs at most \(d\pi(\sqrt X)\le d\sqrt X=o(X/\log X)\). The remaining ideals have rational prime norm exceeding \(2,|D_f|,N_*\) by E.12. At those primes simple roots label the ideals and allowed atoms are units.
4. For large \(T\), at least \(X/(10\log X)\) eligible ideals detect the class. There are at most \(d\pi(X)\le2dX/\log X\) in total. Their ratio is at least \(1/(20d)\). The trivial extension \(K/K\), with \(a=1\), gives a total supply of order \(X/\log X\) even when the square-class group is trivial. Equal proposal mass \(2/(dX)\) per root–prime pair gives acceptance \(\gg1/(dS)\) and uniform conditional samples. The miss probability for \(t^*\) independent accepted samples is at most \(\exp[-t^*/(20d)]\) per nonidentity class. H.23 takes the union over the whole group before any later row selection. [Reviewer’s original proposition and proof](unpublished:probe-note.tex) · [KeyBreak, H.22–H.25](https://crypto.sjtu.edu.cn/factoring.pdf#page=136)
5. At the T3 field heights \(d,\log C_F,\log V(H)\) are polynomial in \(n\). KeyBreak F.3 takes bit lengths of its field and atom bounds. Even its \((2d)!\) *inside* those bounds contributes only \(O(d\log d)\) bits. Thus \(T^*,h^*,t^*\) are polynomial. Replacing \((2d)!(T^*)^4\) in the bit-length bound by \(128(T^*)^3\) yields polynomial construction work under the H.24 caps. Each accepted odd prime has \(S\) bits. The setup coefficient is zero and evaluation on stored atoms costs coefficient \(b\), the retained-occurrence exponent. [Field bounds and cost, T3 §§2, 5, 7](unpublished:supplement.tex) · [KeyBreak, F.3](https://crypto.sjtu.edu.cn/factoring.pdf#page=98)

## Where the strip enters T3

The complete “Short probes” paragraph has the same SHA-256 in the frozen r05, r06 and r07 sources and the inspected working supplement. Lines below use the working copy that includes r08. [Frozen r05](../../frozen/supplement-c2.2532.tex) · [Frozen r06](../../frozen/supplement-c2.24836.tex) · [Frozen r07](../../frozen/supplement-c2.248355.tex)

| Location | Use |
|---|---|
| Opening claims, lines 25–46. §5, 612–620. §7, 837–861 and 927. | Identify the short-probe branch, price signs on stored atoms and give its parameters and margins. The longer-probe column retains the earlier construction. |
| §7, 1021–1069 | Sole analytic application. CT bounds the exceptional zero for \(L'\) and for \(K\). LO77 converts that into the dyadic counts. Sampling, caps and cost follow. The r05 fixed witness quotes \(c=2.25318319\). |
| §§8–10, 1078–1086, 1248–1251, 1293–1302 and the limiting witnesses | Allow short probes in the cost model. The r06 program explicitly reuses §7 for construction and signs. Its quoted fixed coefficient is \(2.2483550201\). |
| §11, 1446–1449, 1540–1545, 1591–1611 | Reuse those costs for the r07 finite grids, including the fixed witness \(2.248355020065373\). |
| Later working text, §12, 1671–1682 and 1879–1884. References, 1915–1920. | r08 carries forward both probe charges. The zero-free rectangle in the smooth-number argument is attributed to RH and Younis. The population strips at 351 and 1209 are geometric. [P] and [CT] give the probe deduction and its analytic source. |

## Exactly what the replay covers

At AxiomMath commit `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, `DedekindZetaZeroFree.main` takes a field \(K\) with a `NumberField` instance. It constructs \(f:\mathbb C\to\mathbb C\), holomorphic off one, agreeing with `NumberField.dedekindZeta K` on \(\Re s>1\). It proves \(f(s)\ne0\) for \(\Re s>31/32,\ s\ne1\). The usual continuation and \(f\) agree on an open subset of the connected punctured plane. Uniqueness identifies them everywhere needed by LO77. The separate `heckeCorollary` gives the ray-character statement. The Xu cyclotomic Hecke replay in the same second-machine folder concerns a different endpoint. [Actual solution](unpublished:DedekindZetaSolution.lean) · [Continuation uniqueness](unpublished:ContinuationUniqueness.lean) · [Two replay projects](unpublished:RESULT.md)

I inspected the solution, the axiom and type-comparison logs, and both machines’ records. Both solution types matched the challenge. Both depend on `propext`, `Classical.choice` and `Quot.sound`. The `sorryAx` entries belong to the separate challenge declarations. Lean 4.36.0 built 5,510 project and vendored modules. Stock `leanchecker` accepted the solution and 5,507 modules total on the first machine. Two more passed on the second. Across both machines, **5,509 of 5,510** have a stock pass. The compiler-visibility driver accepted all original declarations in the three initial exceptions with the same default kernel. The remaining stock exception, `CompletedChangedStandardFrobenius`, has one such declaration. The later second-machine record reports memory termination at an effective 219 GiB cap. The run reused external dependency caches. [Axioms and declarations](unpublished:endpoints.log) · [Repeated comparison](unpublished:release-comparison.log) · [Driver receipts](unpublished:visible-replay.log) · [Final second-machine addenda](unpublished:RESULT.md)

**Evidence and open scope.** The strip is a replayed theorem. I checked its match to the application and the uniform prime-count deduction on paper. I counted receipt rows and compared source hashes. No numerical sampling or new Lean run underlies this verdict. A stock pass for the one module and an end-to-end Lean proof of the LO77-to-probe deduction are outside the recorded checks. This audit settles the flagged analytic premise. The factoring coefficients above are the respective submissions’ claims under their other estimates.

## Prior work and reproduction

The reviewer’s short-probe note already gives the substitution and degree-one argument. The rb-probe and rb-hyp audits already identify the required field family and separate it from Dirichlet GRH. The r05–r07 round reviews carry that argument into their cost ledgers. The final replay records supersede the early audits’ partial counts. All search results, including unrelated returns, are recorded in SEARCH.md. [Reviewer’s note](unpublished:probe-note.tex) · [Probe audit](../rb-probe/RESULT.md) · [Hypothesis audit](unpublished:RESULT.md) · [Earlier strip review](unpublished:RESULT.md) · [r07 ledger audit](../rb-pair-audit-r07/RESULT.md) · [First-machine replay](unpublished:RESULT.md) · [Search log](unpublished:SEARCH.md)

From this job folder, these read-only checks reproduce the source and receipt comparisons. Compare printed CT p. 3 and LO77 equations (1.5)–(1.7) with steps 1–4 above.

~~~bash
export OMP_NUM_THREADS=1
taskset -c 70 bash <<'SH'
for f in ../rb-pair-audit-r0{5,6,7}/snapshot/work/T3/supplement.tex ../../pair-factoring/work/T3/supplement.tex; do
  sha256sum "$f"
  sed -n '/^\\paragraph{Short probes.}/,/^\\paragraph{Fixed-input cost.}/p' "$f" | sha256sum
done
pdftotext -layout -f 3 -l 3 ../frontier-read/papers/cureton-thorner/2610.00200v2.pdf -
cat ../replay-dzzf/work/src/Solution/DedekindZetaSolution.lean
r=unpublished:dedekind
awk -F '\t' '$1=="check" && $5==0 {ok[$2]=1} END {print length(ok)}' "$r/timings.tsv"
cat "$r/second-machine.tsv" "$r/visible-replay.log"
SH
~~~

The paragraph hash, including the following heading, is `a71e5e9edceea0e9aad1255ed59ebd1f487b25e207f42a318c0817d951d3be23`. The working supplement hash was `7de6f1b7c37744e9191f336563d812f57b910cf1f50601c2be20fac1684f515e`. The local CT PDF hash is `46cc2c2ac941a7c702b61641ff30f6a3fa9e88d273559aa014c278b08ab1d126`.

## Library notes

| Primary source and finding | Quote-checked note ID |
|---|---|
| CT Theorem 1.1 and all-field uniformity | `1663c09c92ba7c1afc0f18c3342b02e2ba9d3a1536cb67d32e0867d98cf9d054` |
| LO77 Theorem 1.3 at both dyadic endpoints | `914ccb610c213be1396438afc506ec524a8edc5e2c7f1457c3f3699b62620eb1` |
| Lean solution and uniqueness of continuation | `c3a5a52b234a13ab577bc8a802c547c2e7d8f0ae62f89e81c8f9180fb7055400` |
| arXiv identifier collision | `777b16f3ddb610bf7a900a4747a542a81db1b83c4927de9bc6f669ddd985b149` |
| Compact GRH theorem scope | `3942010fece1364b63f3a130c0160f2b1f2b81a9406186a9566c1b36ecf304dc` |
