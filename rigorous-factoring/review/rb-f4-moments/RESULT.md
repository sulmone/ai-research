# F4 verdict

**PROVED under the stated RH, Dirichlet GRH and corrected KeyBreak estimates.** Equations (23)–(25) hold for each rational prime \(p\) fixed before the field draw. Prescribing both primes costs a factor \(pq\) in the entry population. Even at the smallest allowed population, the mean is large enough to control bad children in the same field. This closes the F4 objection to the conditional \(1.998\) bound. [Drop-in lemma and proof](proof-ready.tex)

The entry margin after both allowances is **0.1253274529156…**. The cleanup margin is **0.0298956366106…**. Both round as reported. Use \(>0.029\), as in (22), for a strict cleanup inequality. The rounded number \(0.0299\) exceeds the exact margin.

## The three estimates

Fix \(B(u)<p\le B(v)\). For each \(B<q\le B(h)\), let \(g_0=(Q,r_0)\) have the rational comparison law and let \(s\) be uniform modulo \(q\). Use the raw, finite polynomial law before initialization. The references \(m_p=V_e^2\rho/(p\log V_e)\), \(m=m_p/q\), and \(\bar\tau_p=m_pc_e(1)\) are fixed before either draw.

| Display | Law and conclusion | Why it transfers |
|---|---|---|
| (23) | Under \((g_0,s)\), admissible rational failure has probability \(\epsilon_{p,q}\ll K^4n\log M\log V_e\,\rho^{-1}(pq/V_e^2+q/M)\). The full second moment of the admissible count divided by \(m\) is \(O(1+\epsilon_{p,q})\). | The residue parameter is \((r_0-Qs)p^{-1}\bmod Qq\). Injectivity leaves the factor \(1/q\) from the slope average. The divided numerator times its prime denominator has support \(O(MV_e^2/p)\). Masking multiples of \(q\) in the principal row works also when \(q\) lies below the rational smoothness cutoff. |
| (24) | The bad-cleanup mass in the measure \(W_q{\bf1}_{R_{q,s}}\,d\Pr(g_0,F)/W\), summed over \(q,s\), is \(O(D^{-3A}+e^{-\Omega(\Lambda)})\). | Root mass is \(O(1/q)\) at each admissible slope. It converts cleanup rational failures to their slope average. On rational success, the ordinary concentration bound holds in the actual root-conditioned law. |
| (25) | Given \(g_0,R_{q,s}\), on incoming rational success, \(\mathbb E[(H_q(s)/W_q)^2]\ll D^{24}(R'/m)^2+(R'/m)/(m c_e(q))\ll D^{24}\). | The square has \(R'\) Boolean diagonal terms and \(R'(R'-1)\) ordered distinct terms. Fixing \(p\) selects the rational points. Only \(q\) conditions the polynomial. The same-box saddle ratio gives \(\bar\tau_p W_q\asymp m c_e(q)\). |

The proof derives (23) from (B.19), (G.8) and (G.11)–(G.18). For (24) it rechecks the budgets for (G.32) and (G.38), counts thin pairs on the divided mesh, and retains the common gcd on nonthin pairs. Both own means even exceed the original G.10 floor \(\exp(\Lambda_d/50)\), since \(k/50=0.021\). For (25) it bounds the ordinary two-point test on every supported phase. [Primary, pp. 104–125](https://crypto.sjtu.edu.cn/factoring.pdf#page=104) · [Derivation](proof-ready.tex)

## Constants and uniformity

| Quantity | Sufficient value | Source of the value |
|---|---:|---|
| Exponent in \(W\le D^{C_W}\) | \(C_W=2\) | Test \(\beta_*=1-\log D/\log B(h)\) in the saddle equation. Primes in the upper half of the cutoff give a sum \(\gg D\), whereas the target \(\log(2X_e)=o(D)\). Thus \(B(h)^\gamma\le D\). The harmonic sum costs at most \(1+\log B(h)\le D\). |
| Exponent in the pair term of (25) | \(C=24\) | In (G.35) use least retained radius \(Y^{-4}\), with \(Y\) the algebraic cutoff. The deleted mass \(O(Y^{-8})\) is negligible relative to the product of point densities. On every supported phase \(\delta\vartheta\le V^2\le Y^4\). The dilation costs at most \(D^{10}\), the logarithm at most \(D\), and the totient ratio at most \(D\). The two coordinate bounds multiply on each phase. |
| Exponent in the last bound of (25) | \(C'=24\) | On rational success \(R'/m=O(1)\). The diagonal denominator \(m c_e(q)\) grows exponentially in \(\Lambda\), even after charging \(p\) and \(q\). A common \(C=C'=24\) also covers the profile bound if the two occurrences use the same symbol. |
| Concentration parameter | \(A=(j_{\rm old}+10)^3\) | This uses the schedule of (G.2) with the maximum old path depth. The initial excess on a longest path is of order \(d_{\rm old}^2m_b\) and iterates \(E\mapsto\lfloor0.32E\rfloor\). Thus \(j_{\rm old}=\Theta(\log D)\) and \(A\log D=o(\log K)=o(\Lambda)\). The twelve lower rational tiers do not determine \(A\). |

These choices work uniformly over the numerical primes, admissible slopes, environments and the two new boxes in this fixed program. The rational failure probability in (23) is averaged over slopes. Equations (24)–(25) occur at the added same-field step. The twelve fixed lower tiers emit only rational children. One may take the maximum of their finite set of inherited thresholds. An arbitrary family with growing rational tier count would require its own uniformity argument.

For incoming rational failure, the first moment and (23) bound the loss by \(O(W\max_q\sqrt{\epsilon_{p,q}(1+\epsilon_{p,q})})=o(1)\). For incoming rational success, Cauchy–Schwarz in the joint root measure gives
\[
 O\!\left(D^{14}\sqrt{D^{-3A}+e^{-\Omega(\Lambda)}}\right)=o(1).
\]
Here \(14=2+24/2\) accounts for the total profile weight and the square root of the incidence second moment. The polynomial part is \(O(D^{14-3A/2})\). Both random variables use the same field.

## Exact arithmetic

The recurrence (14), rounded to its \(10^{-6}\) mesh for twelve steps, gives \(u=1.604370\). With \(d_R=1/(3kbu)\), the point price is \(a=(kg/3+1/(3kb))/y\) and the joint price is \(j=a+d_R\). The mean margins subtract \(j+2\xi\), with \(\xi=10^{-4}\). The G.38 surpluses are in \(d_a^2m_b\) bits.

| Box | Prime charge | Exact mean margin in units of \(\Lambda\) | Exact G.38 surplus |
|---|---:|---:|---:|
| Incoming entry | \(v+h=4.08\) | \(4085272347473/32596787475000\) | \(849781/1646400\) |
| Cleanup | \(h=1.50\) | \(1169402055629/39116144970000\) | \(163559/3292800\) |

The fractions follow from integer and rational arithmetic. The probability bounds are asymptotic deductions. A first valid numerical \(N\) and independent verification of the other premises of the complete factoring result are outside this audit. [Arithmetic check](check.py) · [Audited supplement, §§9 and 18](../../frozen/supplement-r14.tex)

## Prior work

- KeyBreak gives the individual-parent rational calculation in (G.18), the root law in (G.20), the point and pair estimates in Lemmas G.6 and G.9, and the complete-band propagation in (G.53)–(G.55). The last calculation sums over rational parents. The smaller fixed-parent population needs its own diagonal and variance budget. [Primary manuscript](https://crypto.sjtu.edu.cn/factoring.pdf#page=107)
- Design B wrote out the masked projection and the phase argument. The staged paper gave the conditional square and its diagonal for a complete parent cell. The reviewer described the finite CRT projection, the common-content calculation, and the signed thin-pair and weighted-variance arguments. [Design B](unpublished:supplement-v2.tex) · [Staged calculation](unpublished:paper.tex) · [Finite variance provenance](unpublished:PROVENANCE.md) · [Common content](unpublished:ASTRA-FACTOR.md) · [Thin pairs](unpublished:G10-THIN-REVIEW.md) · [Weighted variance](unpublished:FOLLOW-G10.md)
- The G.10 audits give the bounded full-gcd conditional-mean argument for (G.37), the relative finite-pattern comparison, and the diagonal bound. The reviewer’s asymmetric-shape paper also uses band-averaged top propagation. [G.10 audit](unpublished:RESULT.md) · [Input audit](unpublished:RESULT.md) · [Reviewer’s band calculation](unpublished:paper.tex)
- The earlier r14 audit derived the fixed-parent error and the form of (25). F4 asked whether its final \(o(1)\) follows with the prescribed conditioning. The present calculation supplies numerical exponents for that step. It uses the corrected one-point progression mass \(2|G(P)|/T_P\). [Earlier r14 audit](../rb-pair-audit-r14/RESULT.md) · [F4](../redteam-t3/opus/REPORT.md) · [KeyBreak errata](../committee-keybreak/VERDICT.md) · [Search log and other hits](unpublished:SEARCH.md)

## Library notes

The folder-only instruction restricts writes to this job. The following local records use KeyBreak page ID eb0cfba39f09d5218bbdaa59c0b114cd27d39cb59cad6d053be7ee00e41f91db. Both anchors passed exact quote checking. No shared note IDs were created.

| Kind | Primary anchor | Local record |
|---|---|---|
| Prior work | “There is no coefficient-root condition at p.” (p. 108) | rb-f4-moments uses the rational parent of (G.18) and the child-root law from (G.20). The propagation in (G.54)–(G.55) averages a complete parent band. |
| Finding | “The bound is uniform in the angle between the points.” (p. 114) | rb-f4-moments establishes (23)–(25) for the fixed parent under the stated premises. At the two new boxes, \(C_W=2\), \(C=C'=24\) suffice, giving polynomial loss \(D^{14-3A/2}\). |

## Reproduce

Run in this folder. The lemma can replace lines 3335–3475 of the frozen supplement, directly after (22).

~~~sh
export OMP_NUM_THREADS=1
taskset -c 66-67 python3 -IB check.py
taskset -c 66-67 sha256sum ../../factoring/F3/src-manuscript/sjtu.pdf \
  ../../redteam-t3-1128/packet/supplement-r14.tex
taskset -c 66-67 pdflatex -no-shell-escape -halt-on-error -jobname=f4 \
  '\documentclass[11pt]{article}\usepackage[margin=1in]{geometry}\usepackage{amsmath,amssymb,booktabs}\newcommand{\bit}{\operatorname{bit}}\begin{document}\input{proof-ready.tex}\end{document}'
~~~

The checked SHA-256 values in that order are 2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9 and 544f42c9812522aec2fdda464ce1bd9ca7578794834d36064c14947893154b55. For the primary formulas, use printed pp. 38–39, 45–46, 68–69 and 104–125.
