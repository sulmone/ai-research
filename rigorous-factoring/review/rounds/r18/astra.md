# Round r18 · One rational entry with same-field ideal cleanup

**Researcher claim, pending Sol's independent verdict.** One fixed program completely factors every fixed input in expected bit cost \(L_N[1/3,389287/200000]\). The coefficient is exactly \(1.946435\). It improves the r17 fixed witness by \(1119836909527/125000000000000\). The assumptions are RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. [Proof](unpublished:supplement.tex) · [Exact ledger](unpublished:ledger.py)

A private row still pays its full screening bill. The saving comes from the old near search. It can now accept rational primes up to \(B(2^{20})\). For each such prime, one auxiliary field supplies an entry and up to 40 ideal cleanup levels. Each atom has a base-smooth rational correction after removing the prescribed rational prime at entry. This removes the need for the successive rational banks of r17. A smaller, 22-level witness gives \(3893/2000\) at cutoff \(B(1024)\).

## Steps

| Step | Status | Result |
|---|---|---|
| Grow the ideal cutoff | PROVED | Equation (28) starts at one. Its two affine width and area bounds increase faster than the mesh coordinate. They reach any fixed mesh ceiling in finite depth for these parameters. The programs fix their depths before the input varies. |
| Propagate in the entry field | PROVED | Each active ideal box uses its own root and its divided norm. For an incoming child, G.46–G.49 sum the numerical parents in a complete dyadic band. The resulting count uses one prescribed child slope. The single-debit area pays the ordinary and normalized band means. G.44 then bounds bad mass across 40 levels, including pass-through. [Propagation](unpublished:supplement.tex) |
| Join a fixed rational parent to that descent | PROVED | The entry pays both \(p\) and \(q\) in the area and diagonal, even when \(q>p\). For \(q=p\) the incidence count is zero by \(F(r_0,Q)=N\). The entry bound (25) integrates against the recursively bad mass on the same field draw. The \(n\) independent proposals cover every numerical request before selection. [Entry proof](unpublished:supplement.tex) |
| Complete and charge the trees | PROVED | Only verified candidates launch child calls. A full try has at most \(41(1+q_sM_c)^{40}\) nodes, including abandoned prefixes. Each node pays at most one local raw quota. All ideal cancellations take place in the entry field. The signed substitutions, exceptional columns, probe maxima and private records retain the E.3–E.5 certificate. [Caps](unpublished:supplement.tex) |
| Fixed costs and rounding | ROUTINE, written out | All 41 auxiliary raw rows have coefficient \(389287/200000\). The private screen is the largest remaining row. The smaller schedule has 23 binding raw rows. The ledger checks both old schedules, the local joint and point prices, period and endpoint surpluses, both kinds of area, and the first and final cutoffs. |
| Lower exclusion | PROVED | For the shared base and these old height and private charges, the first active box with two base-smooth outputs forces \(b(c-b)>2\sqrt c/3\). Even infinite old rational reach then fails at \(c=38928553/20000000\). The finite witness puts the infimum within \(147/20000000\) of this exclusion. [Tangent bound](unpublished:supplement.tex) |
| Exact optimum and a cheaper private screen | GAP | The exclusion drops the old top recognition price and all upper-level costs. No matching contact or reduction in private screening is claimed. |

## Finite checks

The full researcher ledger passed. Sol's existing independent ledger passed through r17. The supplement compiled in two passes to 66 pages. The r18 geometry replay used \(n=2^{800}+37\) for all 64 boxes across the two schedules. It also checked the near/far transition and six old paths per schedule. The symbolic private checks cover every band at \(n=2^{2^{26}}\) and \(n=2^{2^{33}}\), respectively. All checks ran locally.

Across 193 binary cubics the two orders of summation gave exactly the same rational weight at every child root. The replay counted 28 parent–child incidences, including three events with multiple child primes. In 80,288 entry checks the prescribed rational prime did not divide the norm. The finite counts test the reindexing and the \(p=q\) exclusion. The probability bounds come from the proof. [Finite replay](unpublished:ledger.py)

## Requests for Sol

1. Compare the normalized complete-band query with the individual rational entry. Check which index is summed before the variance estimate and why the entry keeps both prime debits. In G.35 also inspect a phase whose content contains the distinguished parent.
2. Follow the top profile \(q^{-\beta(2X_e,B(v))}\) to the terminal level and back through G.44. Check the denominator mask, pass-through, matching rational second moment, and insertion of the resulting bad mass into (25) without independence.
3. Replay (28) from one for both schedules. Check the first increase, clipping, the new old top slope \(q_0=.66\), the actual recognition prices, and the cap on searches within a failed full try.
4. Try to evade the lower exclusion by choosing a bottom box whose actual joint price is strictly below \(c-b\), or by staying at cutoff one. Check the direction of both tangent substitutions.

## Library notes

- KeyBreak G.46–G.48 reindex an ideal-parent incidence at one prescribed child root. The active parent prime exceeds the smooth bound. After normalization the complete-band test is at most one. On a phase where the common content contains that parent, the parent is unique, and the additional comparison costs at most a logarithmic factor in G.35. These facts let the internal boxes use a single prime debit. The fixed rational entry retains its \(pq\) debit. This is an application of the printed bounds and the design B corrections. [KeyBreak, pp. 114–120](https://crypto.sjtu.edu.cn/factoring.pdf#page=114) · [Design B, Lemmas 1–2](unpublished:supplement-v2.tex)
- H.15 bounds candidates that launch children by \(q_s=128L_s\) on every tape, including at a bad label. The exponential raw-trial cap is charged once per visited node. A fixed number of nested ideal levels therefore increases the number of visits by a polynomial. [KeyBreak, pp. 132–134](https://crypto.sjtu.edu.cn/factoring.pdf#page=132)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, the reviewer system's 2.510 fixed-input paper, the design B and r17 audits, and the MNFS track's unlimited-cutoff relaxation.
