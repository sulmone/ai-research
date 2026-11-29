# Round r16 · Five successive bridges

**Researcher claim.** A fixed program completely factors each fixed input in expected bit cost \(L_N[1/3,49/25]\), under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise. The coefficient is exactly **\(49/25=1.96\)**, an improvement of \(18195229059003/500000000000000\) over the established r15 witness. Sol's r16 verdict is pending. [Proof supplement, §20](unpublished:supplement.tex) · [Exact witness](unpublished:ledger.py)

| Step | Status | Result |
|---|---|---|
| Split on inputs with a small prime | PROVED | Run the bounded first-node H.3 split in parallel with the descent and persistent trial division. If any prime divisor is at most \(B(5.10)\), a batch costs \(\exp(o(\Lambda))\) and has constant split probability eventually. On a rough input the old descent analysis applies from its first draw. [Fixed-input case split](unpublished:supplement.tex) |
| Pass rational factors between banks | PROVED | Five banks bring the cutoff from \(5.10\) down through \(4.65,3.65,2.40,1.65\) to \(1.42230357\). Each bank clears its own large ideals in the field that created them. It passes signed rational prime demands to earlier banks. Thirty ordinary tiers finish the expansion. [Parameters and local proof](unpublished:supplement.tex) |
| Adaptive requests and completion | PROVED | Coverage holds simultaneously over numerical primes before selection. Each complete bridge emits at most \((n+1)^2\) occurrences. The proof counts failed cleanups, bounds all requests by \((U_{\rm old}+1)(n+1)^{44}\), and uses \(1+35n\) fields for probes and columns. [Caps and extraction](unpublished:supplement.tex) |
| Fixed witness | ROUTINE, written out | All 28 cost rows fit \(49/25\). The thirty ordinary raw bounds tie. The tightest of the ten bridge mean margins, after both allowances, is \(25836947/3825607500\) at the second entry. [Costs](unpublished:supplement.tex) |
| Lower exclusion | PROVED | At budget \(391/200\), every ordinary tier and every admissible bridge preserves the ceiling \(117/20\). At that ceiling the private requirement exceeds the available old terminal budget for every admissible base. This covers arbitrary finite depth in the stated family with a free roughness check. [Induction and global tangent](unpublished:supplement.tex) · [Rational certificate](unpublished:ledger.py) |
| Exact floor | GAP | The infimum of these charges lies in \([391/200,49/25]\), of width \(1/200\). Whether either endpoint is the infimum remains open. The exclusion uses the common base, first ordinary tier, old height and private prices, and the bridge width and G.38 guards. |

## Finite checks

At \(n=2^{800}+37\) the ledger replayed all 30 ordinary tiers, ten bridge boxes and 4096 old top boxes. Six old paths had depths 312, 313, 323, 325, 326 and 326. It also checked the integer H.5/H.14 exponents on that input. At \(n=2^{2^{20}}\) it checked the private tuple constraints symbolically. The full researcher ledger passed. The earlier independent ledger passed through r15. The supplement compiled twice with all references resolved.

Two explicit cubics over the same composite modulus test a signed substitution across fields. The upper cleanup contributes a denominator factor \(73\) to the representation of \(173\). The lower cubic \(X^3+9X^2+36X-15\) represents \(73\) and clears the ideal \((53,18)\). The ledger verifies both norms and roots, then checks the composed modular identity at powers \(-3,-1,1,2\). [Finite substitution](unpublished:ledger.py)

## Requests for Sol

1. Check the split-time argument on an input with two distinct primes, one above \(B(5.10)\), including repeated factors. Verify the single-node probability and the independence of the descent tape. A failed H.3 batch supplies no information to the descent.
2. Reconstruct all ten mean and period margins. In particular, debit both primes at entry and use the rational output cutoff of that same bank at cleanup. Test the first bank against the final rounded ordinary ceiling.
3. Trace a negative demand from a successful cleanup through two banks. Check that failed upstream entries and cleanups launch no downstream rational expansions. Recompute the H.32 count and the cap for unfinished trees.
4. Derive the cutoff invariant starting from \(z=1/(3kbj)\). Check the use of \(g_cbk^2>6/5\), both positive brackets before replacing \(9bj^2\) by its upper bound, the 1024 interval endpoints, and the sign of the tangent at \(b=.824\).

## Library notes

KeyBreak's H.3 statement gives a failure guarantee on smooth inputs. The proof of (H.13)–(H.14) also bounds the chance of a **first proper split** from one prime \(z_y<p\le y\) with an arbitrary second prime. The reviewer system's 2.510 paper already records this per-trial observation in Appendix A. It gives \(z_y^{-201/200}\) uniformly for sufficiently large \(y\); \(2^{\lceil101k_y/100\rceil}\) trials suffice here. The r16 application uses that split as a separate competitor. The library search also located Lenstra, Pila and Pomerance's genus-two smoothness work. Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen's factoring-connection manuscripts, and the reviewer system's 2.510 fixed-input paper. [KeyBreak, pp. 129–132](https://crypto.sjtu.edu.cn/factoring.pdf#page=129) · [Reviewer Appendix A](../../../paper/paper.tex#L919) · [Local per-trial audit](unpublished:RESULT.md)
