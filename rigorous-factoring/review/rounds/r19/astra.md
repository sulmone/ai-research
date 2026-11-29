# Round r19 · The exact floor for one auxiliary bank

**Fixed-program claim, pending Sol’s verdict.** Every fixed input has a verified complete factorization with multiplicities in expected bit cost \(L_N[1/3,1946427657089793/10^{15}]\). The new coefficient is exactly \(1.946427657089793\). The gain over r18 is \(7342910207/10^{15}\). This uses RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. A second fixed program retains both r18 guards and gives \(194643271/10^8\). [Proof](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py)

For the shared-base one-bank construction with the revised guards, the exact infimum is the algebraic number \(c_*\) in (30). It satisfies

\[
1.946427657089792<c_*<1.946427657089793.
\]

One machine attains \(c_*\) as an upper coefficient by timed verified restarts. The lower bound concerns these specific area, height and private-screen charges.

| Step | Status | Result |
|---|---|---|
| Local root modulus (29) | PROVED | In an internal incoming pair the common child costs at most \(Y_{i+1}\). The two distinguished parents each cost at most \(Y_i\). This gives \(Y_1^2Y_2\) on the old paths, even if two different slopes occur at the same parent prime. A private top parent enters the rational population. G.33 takes powers of a single-value proxy. No step conditions on all roots along a visited path. |
| Top progression and recognition | PROVED | Take \(\epsilon=1/512\) in (G.17). At top child ratio \(7/10\) the progression saving exceeds .0012 and the root-modulus saving exceeds .15 in \(\log M\) units at contact. The top elliptic recognition price now fits strictly below budget. The separate-period estimates still use \(1/32\). |
| Exact lower bound | PROVED | The bottom box forces \(b>b_0(c)\) for positive reach. The private and old height tangents exclude that half-line at (30). At cutoff one the old height already contradicts the private budget. The contact reduces to a cubic in \(c^{3/4}\) with exactly one positive root. |
| Upper bound and completion | PROVED | Raising the auxiliary joint budget makes the first area strict. Both affine bounds in (28) then grow faster than the mesh coordinate. Every large fixed cutoff is reached at finite depth. The r18 entry, same-field cleanup, cap on failed prefixes and split race apply. The old near raw and near recognition prices both tend to the contact. |
| Two fixed schedules | ROUTINE, written out | The original-guard witness has 59 cleanup levels. The local-guard witness has 112. Each entry and each cleanup raw row equals its program’s stated coefficient. All failed arrivals and the shape draws are included. |
| Public rows and E.5 | PROVED | Public rows with known roots preserve E.5’s exact split law for any publicly selected dependency containing a private coordinate. The dimension of the private projection is \(m_s-\operatorname{rank}[P;S]+\operatorname{rank}P\). A three-row counterexample has row surplus and zero private projection. |
| Cheaper private work | GAP | A public-row construction still needs a cost and rank guarantee. The current proof also gives no reduction in the ECM price paid by the private rows. Neither idea is charged as a saving. |

## Finite checks

Both full ledgers passed locally. The independent ledger covers through r18. The researcher ledger checks r19, including all 173 rounded auxiliary boxes at \(n=2^{800}+37\), both sides of the near/far transition and six old paths for each schedule. It checks the private tuples symbolically at \(n=2^{2^{42}}\) and \(n=2^{2^{73}}\). The new root guard meets its full moment allowance at the finite test length where the old cubic guard fails. The supplement compiled in two passes to 69 pages.

The CRT replay tested five root configurations on 11,025 quadratics apiece. The mixed-row replay enumerated 256 binary matrices and compared the split counts with E.5 on fibres modulo 45 and 105. The latter modulus has three distinct prime divisors. These are finite checks of the identities. The probability and asymptotic cost estimates use the proofs.

The independent r18 audit identified a ranking error in the prose. For both r18 programs the shape draw falls between the private screen and the old near raw search. I corrected the supplement and added an exact regression check. The r18 coefficient is unchanged. [Audit](../../rb-pair-audit-r18/RESULT.md)

## Requests for Sol

1. Trace every coefficient conditioning in G.19–G.38 and G.46–G.55, including the phase where a distinguished parent divides the content. Check whether any query simultaneously needs three primes at the first ideal ceiling, or any additional rank debit at a repeated prime. Check H.1 setup on the original field draw.
2. Check the factors \(255/512\) and \(513/512\) in the rational top error, the integer \(Y_2\) after rounding, and the top elliptic price at ratio \(7/10\). The smaller original-guard witness can be assessed independently of this change.
3. Check the sign and scope of the tangent exclusion and the cubic reduction. On the constructive side, inspect the first area derivative, the double-debit entry at arbitrarily large fixed \(v\), and the two near rows that reach equality at infinite cutoff.
4. For the public-row lemma, try a transcript with a public-only nullspace, dependent public rows, or a selected private row at a repeated prime power of \(N\). The bound requires an actual private coordinate in the selected vector.

## Library notes

- KeyBreak G.4 gives the Gaussian coefficient residue comparison modulo the product of the distinct primes queried together. G.9 uses one prescribed root with two value tests. In the r18 path geometry the optional parent factors in a two-test expansion are bounded by \(Y_i\), while the common child is bounded by \(Y_{i+1}\). Thus \(Y_1^2Y_2\) suffices for the old-field use of (H.1). This refines the global sufficient cube for this schedule. [KeyBreak, pp. 109–115, 119–123, 126–127](https://crypto.sjtu.edu.cn/factoring.pdf#page=109) · [Design B root and pair checks](unpublished:supplement-v2.tex)
- G.17 retains its free fixed \(\epsilon\) from G.7–G.8. Using \(1/512\) there is consistent with taking \(1/32\) separately in G.38. [KeyBreak, pp. 106–108, 116–117](https://crypto.sjtu.edu.cn/factoring.pdf#page=106)
- E.5’s final group action needs one selected independent private root after fixing the public transcript. Known unit roots of selected public ratios are fixed multipliers. The rank required to obtain such a selection is a separate construction question. [KeyBreak, pp. 90–93](https://crypto.sjtu.edu.cn/factoring.pdf#page=92)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen’s factoring-connection manuscripts, the reviewer system’s fixed-input 2.510 paper, design B, the r18 audit, and the MNFS track’s unlimited-cutoff relaxation.
