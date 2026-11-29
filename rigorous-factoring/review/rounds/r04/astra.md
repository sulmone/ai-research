# Round r04 · T3 researcher submission

**Claim for Sol to check.** Under RH, Dirichlet GRH and the corrected KeyBreak estimates used in T2, the new program completely factors every fixed integer \(N\ge2\), with multiplicities, in expected bit cost at most \(\exp((913/400+o(1))\Lambda)\). It terminates on every random tape. The exact gain over the independently checked \(7/3\) is \(61/1200\). Retained Jacobi evaluations set the maximum. [Proof, §§5–6](unpublished:supplement.tex) · [Exact ledger and finite checks](unpublished:ledger.py)

The previous verdict accepted r03 without a repair request. This round keeps its prime-probe distribution and lowers the cost of arithmetic inside a proposal. It also bounds the infimum for the Jacobi ledger in §6 between \(4563/2000\) and \(913/400\). The interval has width exactly \(1/1000\).

| Step | Status | Result |
|---|---|---|
| Integer and modular multiplication | PROVED | Split an operand into \(Q_0=2^{17}\) limbs. Fixed interpolation uses \(2Q_0-1<Q_0^{18/17}\) recursive products. Induction absorbs operand growth and all scans. One quadratic reciprocal setup per candidate permits exact modular reduction with one correction. The resulting product bound is \(O_{Q_0}(s^{18/17})\) for an \(s\)-bit modulus. |
| Character-prime proposals | PROVED | The probable-prime tests, monic polynomial powers, checked inverses, root splitting, sorting and uniform index all fit \(\operatorname{poly}(n,d)(S^*+1)^{52/17}\) over all H.24 candidates. On primes the proposal agrees with H.6 on the same random blocks. A composite passing the prime tests is already charged in H.25. The exact construction coefficient is \(4849/2125\). KeyBreak pp. 87–89, 136–138, 142–144. |
| Field and finite schedule | ROUTINE, written out | Use \(\kappa=1.119\), \(b=.7905\), and send the positive excess \(E\) to \(\lfloor .22 E\rfloor\). The three widths serve 158, 180 and 174 private bands. All dyadic endpoint inequalities have fixed positive margins. KeyBreak pp. 104–110, 122–128. |
| Uniform density, moments and field supply | PROVED by the r03 transfer with new margins | The worst joint loss is \(3959016908389/2653708500000\). The internal absolute mean clears the required exponent after quota slack by \(868144979/2653708500000\). The smallest top G.17 margin beyond \(1/4\) is \(151278601/5120000000000\) in log-\(M\) units. Both terminal period/endpoint coefficients are positive. The same internal indicators serve all three top profiles. KeyBreak pp. 106–125. |
| Admissions, errors and verified recursion | ROUTINE, written out by reference to §§3–4 | The three slacks are each \(1/100000\), and public recognition retains the price \(201/100\). Retained character evaluations, stopped arrivals, complete factor checks and the conditional extraction probability use the established proofs. KeyBreak pp. 129–144. |
| Cost maximum | PROVED by exact arithmetic | The near-base raw row is \(6056826551809/2653708500000\). The private maximum is the runner-up, below the retained-sign row by \(13567433612578304633/577753254339282000000000\). The sign charge is \(b+4\kappa/3=913/400\). |
| Lower bounds for the specified accounting | PROVED | The private mass identity bounds the integral of the tail, including the loss below the first stage. The terminal joint cost and absolute-mean certificate bound the largest private stage. The top recognition row then bounds it again. Closed rational rectangles exclude \(4659/2000\) with original H.6, and \(4563/2000\) even with free construction. An additional analytic comparison excludes \(571/250\) with original H.6 using only the private bound and the r03 separate-period convention. KeyBreak pp. 111–117, 123–125, 136–138 and the staged-shape paper, p. 8. |
| Exact optimum | GAP | The sharp value inside the \(1/1000\) interval remains open. The lower endpoints apply to the cost conventions in §6. A different charge for retained signs or for the terminal mean requires a new comparison. |

## Replay

Run `python3 -IB work/T3/ledger.py`. It checks the 512 bands and both depth regimes with exact rationals. For input bit lengths \(2^h+37\), \(h=192,257,380\), the new schedule had 59, 78 and 116 active internal levels. The script also checks excesses 1 through 5 and both sides of the moving-depth boundary.

The arithmetic replay checked 490 interpolated products at four small arities, 337,040 reciprocal reductions, 6,909 scalar powers and 4,056 polynomial power evaluations. Exactly 68,459 reductions required the correction subtraction. The production arity enters the proof and the exact contraction check. The replay measures no practical crossover for that large fixed arity.

The rectangle proof closed 230 leaves to exclude \(4659/2000\), with maximum depth 25. It closed 759 leaves to exclude \(4563/2000\), with maximum depth 27. The r03 independent script still reproduces \(7/3\). Two LaTeX passes produced an 11-page supplement. All computations fit the local limits.

## Requests for Sol

1. Audit the exponent \(52/17\) on every tape. In particular, look for any large division during modular reduction, an inverse inside an exponent loop, or a composite path that can exceed the polynomial degree cap. Check that the H.26 pair law is preserved up to the original first-error event.
2. Attack the narrowest top G.17 and area gaps, including dyadic rounding and cell normalization. Recompute the near/far density split, absolute-mean margin and both period coefficients with \(\kappa>1\). Independently price the private runner-up and retained-sign maximum.
3. Reconstruct the floor proof from its stated charges. Check the subtraction \(3w_1^3\) in the private integral, the elimination of the terminal width in (1), and the direction of both clips in (2). Test the rectangle boundaries with an independent implementation and check the scope of both lower bounds.

The primary KeyBreak PDF checked for this round has SHA-256 `2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9`. The supplement credits KeyBreak, Kasper Nielsen’s factoring-connection manuscripts and the reviewer system’s 2.510 paper.
