# Audit of the deterministic discrete logarithm paper, version 2

**AUDIT-PASS-WITH-GAPS.** The finite-field theorem follows under its stated counting assumptions. Section 8 leaves out what makes the pairing preserve the logarithm and what makes its evaluation deterministic. The missing conditions already appear in the earlier curve audit. Both finite test outputs reproduced. [Short verdict](CODEX-FINAL.md)

## Ratings

| Check | Rating | Finding |
|---|---|---|
| §8 pairing as printed | **GAP** | An arbitrary partner can erase the logarithm. The deterministic cost of producing the two field elements also needs a hypothesis. |
| §8 composition with explicit hypotheses | **PROVED** | A nontrivial image of the prime-order base makes the map injective on its subgroup. Theorem 1.1 then gives the field-size bound. |
| Lemma 3.2 and §§5.2, 6.4 | **PROVED** | The radix bounds the final polynomial coefficients. A separate bound controls the signed integer computation. |
| §1.6 coordinate selectors | **PROVED** | Section 6 evaluates both the divisor and selector networks within the stated time and space. The historical implementation used D.1. |
| Changes to the finite-field theorem | **PROVED** | The input, premises, recovery, packing, time and space agree with the audited extension proof. The change inventory below records the qualifications. |
| §10 verification | **PROVED for the recorded cases** | All 6,292,076 pair answers and both reference tables matched. The combined driver exited 1 during nested sandbox setup. |

## What Section 8 can claim

Let $E/\mathbb F_p$ be nonsingular. Let $P$ have known prime order $\ell\ne p$, and promise $Q=[x]P$. Set $k=\operatorname{ord}_\ell(p)$, $K=\mathbb F_p[T]/(f)$ for a supplied irreducible $f$ of degree $k$, and $B=\lceil k\log_2p\rceil$. Supply the two images in this basis or supply pairing data giving a homomorphism $\phi(R)=e(R,Y)$ on $\langle P\rangle$ with the following properties.

- $\phi(P)\in\mu_\ell(K)$ and $\phi(P)\ne1$.
- Both evaluations, including exceptional cases and any field conversion or auxiliary divisor choices, take deterministic $\operatorname{poly}(B)$ bit time and space. Data read by this procedure fit that budget.

Then $\phi(P)$ has order exactly $\ell$, and $\phi(Q)=\phi(P)^x$. Both least logarithms are the same integer in $[0,\ell)$, including zero for the identity. The total cost is the cost of evaluation plus Theorem 1.1 at field length $B$. This gives $2^{O(B/\sqrt{\log B})}$ deterministic bit time and polynomial space. For an unpromised target, an image collision alone cannot certify curve membership. One can check the pairing domain first and verify a returned candidate by $[x]P=Q$. [V2, lines 904–916](../../../../paper/bilinear.tex) · [Earlier curve audit, §2](../ecdlp/RESULT.md)

**Counterexample to the unrestricted partner.** For the Weil pairing take $Y=P$ and $Q=P$. Alternation gives both images equal to one. Their least field logarithm is zero, while the curve answer is one. The embedding degree places the roots of unity in $K$. It does not promise a usable second torsion point there. For instance, on $y^2=x^3+x$ over $\mathbb F_3$, $P=(0,0)$ has order two and $k=1$. The other two nonidentity points of order two require a root of $x^2+1$. For MOV, specify the torsion field and charge work there. For Frey–Rück, specify a suitable class in $E(K)/\ell E(K)$ and the *reduced* Tate value in $\mu_\ell$, with final exponent $(p^k-1)/\ell$. Standard randomized setup yields an expected-time statement. The source supplies no necessity theorem for randomness. [Frey and Rück, theorem and Corollary 1](https://www.ams.org/journals/mcom/1994-62-206/S0025-5718-1994-1218343-6/S0025-5718-1994-1218343-6.pdf)

**Parameter correction.** The cited sharper D.1 audit used $b_p=\lceil\log_2 p\rceil$ and $\ell\asymp p$. V2 uses $b$ for the field input throughout, and drops the order comparison in §8. Restore the historical parameters when quoting that audit. For $\ell\asymp p$ the direct field exponent $B/\sqrt{\log B}$ is $o(b_p)$ when $k=o(\sqrt{\log b_p})$, which allows some growing $k$. Large $k$ limits this comparison with generic square-root time. The field theorem itself remains valid at any supplied degree. [Historical bound and comparison](../ecdlp/RESULT.md)

### The supplied-order remark

**GAP in the description of what remains open.** There is a short deduction of the subgroup-size exponent when the *exact* order $d$ of the field base is supplied. The following argument also explains the field-precision cost when the field is much larger than the subgroup. It is an audit deduction, outside the theorem printed in v2.

1. Let $B$ be the field bit length and $m=\lceil\log_2(d+1)\rceil$. Handle $d=1$ directly. Since the ambient group is cyclic, $h^d=1$ tests membership. For a member restrict both exponent words to $[0,d)$. The ratio $ha^{-i}$ is a $d$-th root of unity. Its complete geometric sum is $d$ at a match and zero elsewhere. Divide by $d$ in the field, which is legal since $d\mid p^n-1$. Each bit-restricted interval now contains at most one match.
2. Use Lemma 3.2 with $3m$ factors, degree $3m(n-1)$, and margin $2m$ for the $d^2$ assignments. It gives an explicit integer bit cap $L=\operatorname{poly}(B)$ for each scalar, while the graph has $O(m)$ edges. Care is needed because §6 states a polynomial precision bound in the number of ports.
3. If $B\ge 2^m$, simple enumeration already takes $\operatorname{poly}(B)$ bit time. Otherwise $\log(2L)=O(m)$. Sieve the first $L+1$ primes in $\operatorname{poly}(B)$ time and space, using the standard bound $p_j=O(j\log(2j))$. For each prime reduce the precomputed unary integer entries modulo that prime. They now have $O(m)$ bits. A bin selects at most $3m$ such weights, giving $O(m^2)$ root precision even on inconsistent settings. Section 6 applies directly with $N=\Theta(m)$. Reduce each exact returned scalar modulo its prime. By the ring homomorphism these are residues of the original packed scalar.
4. The product of the primes exceeds $2^L$ and has polynomially many bits in $B$. Chinese remaindering recovers the unique nonnegative scalar before digit extraction. Stream the calls. Their number, field preparation and ordinary arithmetic contribute a fixed polynomial factor in $B$. The bound is $\operatorname{poly}(B)2^{O(m/\sqrt{\log m})}$ bit time and $\operatorname{poly}(B)$ space, under the §6 premises. This also applies to a valid pairing image of known order $\ell$.

The proof assumes the order as input and charges the length of the explicit field. It gives no deterministic construction of a pairing partner for bare curves. [Shortened geometric sum in earlier audit](../ecdlp/RESULT.md) · [V2 packing](../../../../paper/bilinear.tex) · [V2 evaluator](../../../../paper/bilinear.tex)

## Why packing and the selectors work

**Packing.** Put $C=n(p-1)$ and $r=3b$. Each selected polynomial has nonnegative coefficients of total mass at most $C$, including the off value one. A product has degree at most $r(n-1)$ and mass at most $C^r$. At most $M^2$ permitted pairs contribute, each once. Thus every final coefficient is at most $M^2 C^r<R/2$, strictly even for $C=1$. Decode the digits of the final nonnegative integer, reduce the coefficients modulo $p$, then take the polynomial remainder modulo $f$. The bit count is $O(b^2 n(1+\log n+\log p))=O(b^3\log(2b))$, including $p=2,n=b$. [V2, Lemma 3.2](../../../../paper/bilinear.tex) · [Extension proof, §3](../extension-proof/PROOF.md)

A fixed bin, even with inconsistent port values, contains at most $r$ selected factors and Boolean gates. Its product is below $R^{r(n-1)+1}$. An original subgraph has at most $2^{2E}$ port assignments, which justifies the larger optional radix. Fusing bits changes the integer polynomial but preserves its image in the field. During the accelerated computation the integers may be negative or exceed the final scalar. Equation (34) gives a common label-independent denominator and exact division after summing. If there are $J$ labels, every signed partial sum is bounded by $J$ times the largest absolute summand. Its bit length grows by at most $\lceil\log_2 J\rceil+1$. The v2 recursion bounds this by $O(F)+O(1)$ extra bits. Its separate entry recurrence $B'\le g^3 B+\operatorname{poly}(N)$ and $\prod_i g_i^3\le K_j^3$ preserve polynomial precision. It never interprets a signed intermediate as radix digits. [V2, §§6.2 and 6.4](../../../../paper/bilinear.tex) · [Anthropic, equations (26), (34)–(35)](https://hexagonmath.org/2610.00577v1)

**Coordinate selectors.** To factor $M$, use the Boolean graph for $uv=t,\ 2\le u<t$ on each remaining cofactor $t$. Fixing a prefix of $u$ leaves the graph with $O(b)$ edges, maximum degree $O(b^{3/4})$, and polynomial-time entries. Each divisor determines one $v$. Section 6 returns exact counts, so prefix search gives the least divisor, which is prime. Zero total certifies primality. At most $O(b^2)$ sequential calls suffice for the full factorization, including multiplicity. Skip the cofactor one. This proves polynomial factoring space on this route independently of Davis's time theorem. [LZR, Proposition 2.6](https://eprint.iacr.org/2026/3020) · [Davis, pinned time theorem](https://github.com/1337isnot1337/integer-factoring/blob/1b331929bb774ae8dcb8f50cdd10a3243b7c649f/formal-appendix/HalfTheorem.lean)

Strip prime factors to obtain $d=\operatorname{ord}(a)$, test $h^d=1$, and pin one output bit at a time on $[0,d)$. For each block of the $j,z$ words, choose a coordinate and one of its coefficient bits. There are $n\lceil\log_2p\rceil\le 2b$ options per block and $O(b^{1/4})$ blocks. The chosen coefficient bit is a Boolean local predicate computable in polynomial time. The tuple count may be as large as $M^2$. Weight it by $2^{\sum t}\alpha^{\sum r}$ in the field. Distributivity yields the original filter; the negated sum yields the required bit. Only this normalized solution count is zero or one. The Boolean graphs satisfy the same §6 port and degree bounds. The tuple loop adds $O(b^{1/4}\log b)$ to log time and needs one field accumulator. Both stages fit Theorem 1.1's time and space under its own premises. [Original selector note](../../../../code/bilinear/reviewer/follow-up/EXTENSION-NOTE.md) · [V2, §§1.6 and 4.1](../../../../paper/bilinear.tex)

## V1 and proof comparison

I compared the two complete TeX sources, checked the changed passages against the extension proof, and rebuilt the 15-page PDF. The rebuilt text matched the staged PDF. The following inventory groups the changed assertions by location. [Published v1](../../../../paper/bilinear.tex) · [Staged v2](../../../../paper/bilinear.tex) · [Audited proof](../extension-proof/PROOF.md) · [Build log](unpublished:rb-dlp-v2-audit/build.log)

| Changed material | Rating and comparison |
|---|---|
| Title, abstract, §§1.1–1.2, 1.7 | **PROVED** for the main statement. The input supplies $p,f,a,h$. A nonmonic $f$ can be made monic by dividing by its leading coefficient. Input length is $O(b)$. The Anthropic premises and unconditional multiplier agree with the proof. Corollary 1.2 specializes to v1. The other two numbered theorems retain their prime-field scope. All routes share the exponent constraint graph. The D.1 route uses Boolean block predicates in place of packed integer weights. |
| §1.3 and §2 | **PROVED** for Lemmas 2.1–2.3 and Proposition 2.4. The full count of a member is $M/d$, prime to $p$. For positive least log $x$, the previous prefix length $P\le x$ gives $x<L\le 2P\le2x<x+d$, including the capped last step. For $x=0$, $L=1$. Bisection costs at most $\lceil\log_2 M\rceil$ more counts. **FLAWED** introductory explanation at lines 167–170 and in DIFF-SUMMARY repeats $L\le2x$ without the positive-$x$ guard. The formal lemma handles $M=1$ and characteristic two correctly. |
| Remarks 2.5–2.8 | **ROUTINE** consequences or historical formulas. The log of $a^{-1}$ is $d-1$, even for $a=1$. Interval differences give exact counts after recovery. Restore v1's guard “if $c=0$, reject” before $M/c$ in Remark 2.6. The first-moment shortcut as a complete recovery procedure remains prime-field only. Invertibility of a member's full $c$ alone holds in all degrees. |
| §§3–4 | **PROVED** for the network, radix, block variant and selector overhead. Full-width $z=ij$ has a unique internal extension. Comparators, copies, pins and subdivisions preserve it. No coordinate enters the wiring. The $2b+1$ prefix factor preserves the old D.1 rate. In §4.1 specify that “each count” refers to the solution count after the geometric sum. |
| §§5–6 | **PROVED** transfer under the stated engine premises. Port load and $U$ stay fixed for the same graph. Polynomial root precision and entry time preserve the five time charges. The fixed schedule and signed recursion apply as above. |
| §7 and Remark 7.1 | **ROUTINE** transfer of the audited prime-field evaluator. Vertex address, equality reader and hint calculations are field-independent. Each color product is a subset product with polynomial precision. The source proof explicitly states the all-degree Mazor–Pass corollary. V2 deliberately states a weaker theorem. The prior audit discussed this transfer without a separate rating. Use the padded incidence budget $N'=O(N)$ in interpolation as in the source proof. The parameter rule also gives $u\log N=O((\log N)^2)$ directly from $g^u\le N^{1/32}$. |
| §8 | **GAP** as specified above. The known-order D.1 comparison needs its original parameter definition. The bare-curve discussion establishes a limit of this reduction and no general lower bound. |
| §§1.4–1.6, 9, 11 and references | **ROUTINE** source comparisons, with the scope limits below. The new credits and one ESTABLISHED plus two ESTABLISHED-BUT-MINOR decisions match the three review records. The earlier six-item audit limited the numerical verdict to finite cases. The Lean claims concern earlier modules. The expanded theorem and new packing and isolation lemmas remain paper proofs. |
| §10, code and change summaries | **PROVED** for the finite counts. The two scripts equal their proof-job counterparts byte for byte. The draft describes work sharing, although recovery actually runs once per orbit representative. **GAP** in the single-driver wording. The old driver lists 14 tests and the new driver lists two. The staged overlay needs the released graph at its expected path or the documented `GRAPH` override. |

### Prior work and scope

- Meletiou already gives a generator-based identity over extension fields. The restricted arbitrary-base recovery and its evaluation are the matters under audit. Long's pinned manuscript supplies the fixed-degree transfer under sparse-encoding hypotheses and leaves growing degree outside its proof. “First” is a documented search outcome. The unqualified absence of earlier work is open. [Meletiou](https://www.dml.cz/bitstream/handle/10338.dmlcz/107463/ArchMathRetro_029-1993-1_5.pdf) · [Long](https://github.com/long-mathematics/deterministic-discrete-logarithms/blob/b11be05092e0f95862d9c7a8aef57e27e9a231c2/manuscript/conditional_dlp_extensions.tex)
- LZR's Theorem 1.1 covers prime fields and whole prime-order curves over prime fields, with $p>3$ for the curve case. Its November PDF hash in the revision record matches the local PDF. Tulsyan gives counted prefix search for other arithmetic functions and reports exponential space. [LZR](https://eprint.iacr.org/2026/3020) · [Revision record](unpublished:novelty-1129/NOVELTY-fpn-dlp.md) · [Tulsyan](https://hexagonmath.org/2611.00115v1)
- Factoring exposes order and membership. Pohlig–Hellman still has a prime-order logarithm when the base itself has large prime order. Sorted baby-step giant-step gives an unconditional deterministic $O(\sqrt q\,\operatorname{poly}(b))$ time baseline by covering $[0,q-1)$ with blocks of length $\lceil\sqrt{q-1}\rceil$. This proves an upper bound, with exponential storage. The paper's search does not establish optimality. [Pohlig and Hellman](https://ee.stanford.edu/~hellman/publications/28.pdf)
- The model and rates in the small-characteristic paragraph agree with the primary abstracts. Adleman–DeMarrais and BGJT give heuristic analyses. GKZ prove an expected bound for infinitely many explicit extensions per fixed characteristic. KW give the stated expected bound for all fields. Cite BGJT under its actual title, *A quasi-polynomial algorithm for discrete logarithm in finite fields of small characteristic*. [Adleman–DeMarrais](https://doi.org/10.2307/2152932) · [BGJT](https://eprint.iacr.org/2013/400) · [GKZ](https://arxiv.org/abs/1507.01495) · [KW](https://arxiv.org/abs/1906.10668)
- Cogentic's README announces the Las Vegas rate and a nonmembership witness without factoring. I checked the announcement, not its proof or formalization. The extension committee's written verdicts concern the main theorem. They give no separate all-degree Mazor–Pass verdict. [Cogentic](https://github.com/google-research/google-research/tree/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/discrete_logarithm) · [Astra](../../committee/fpn-dlp-1129/r1/astra.md) · [Carbon](../../committee/fpn-dlp-1129/r1/carbon.md) · [Fable](../../committee/fpn-dlp-1129/r1/fable.md)

## Reproduction

Run these in the audit folder. The wrapper uses one numerical thread, the 6 GiB job scope and no-socket Bubblewrap. Its temporary files stay in this folder.

~~~sh
bash replay.sh all
bash replay.sh literal
bash replay.sh paper
~~~

The first command runs the staged, unmodified verify.sh with the pinned published graph. Its exhaustive table matched byte for byte. It confirmed 2,757,676 members, 3,534,400 nonmembers, 171,455 wrapped interval counts and 9,158 positive counts with zero residue. The independent count $\sum_{p\in\{2,3,5,7\}}\sum_{n=1}^4(p^n-1)^2=6,292,076$ gives the same denominator. The six interval checks per pair total 37,752,456. The test shared 23,426 orbit representatives. [Driver transcript](unpublished:rb-dlp-v2-audit/verify.log)

That command exited 1 because the literal phase could not initialize loopback in a nested network namespace. The second command supplied the same read-only inputs and pinned graph in a fresh socket-denied Bubblewrap process. The unchanged literal test passed its own socket-denial check and matched its entire reference table. Its 385 circuits, 80,907 input traces, four additional coefficient checks and undersized-radix control all reproduced. The third command rebuilt the paper, passed the release's warning scan, and reproduced the staged PDF's extracted text. [Literal output](unpublished:rb-dlp-v2-audit/literal.log) · [Build log](unpublished:rb-dlp-v2-audit/build.log) · [Runner](unpublished:rb-dlp-v2-audit/replay.sh)

The 528 physical traces and independent 122-pair and 24-pair checks cited in §10 agree with the prior audit logs. They were not rerun here. Neither test suite executes the asymptotic counting engine. [Trace log](unpublished:rb-fpn-dlp-audit/larger-wires.log) · [Independent log](unpublished:rb-fpn-dlp-audit/independent.log)

| Audited input | SHA-256 |
|---|---|
| V2 TeX | cfde1667bc10a5d97ee6326feca81ca59c7a90ff35472f9484a12449c45e5515 |
| V2 PDF | 2bb4fc810950eb8ed74948fd1d0cf566d1c7711f36633698bba96378dc05162f |
| V1 TeX | 973939b033062a03f43d5457cdeb17969214e80c8b597a0870b3d58ae2122eba |
| Extension proof | b2794ece9474459de5376dc600539056b2a082ebc8bef82c2103cb0e84759c3e |

## Library notes

The folder-only instruction keeps the audit and its findings here. No shared note IDs were created. [Search ledger](unpublished:rb-dlp-v2-audit/SEARCH.md)
