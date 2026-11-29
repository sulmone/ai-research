# The whole-pool rank condition suffices

**SUFFICES.** Variant B has conditional expected complete-factorization coefficient **382107/200000 = 1.910535** at either proposed cutoff. A favourable pool need only leave fewer private directions uncovered than there are private rows, after allowing for the coordinates removed in the proof. The arithmetic question remains open. Every sufficiently large rough input must produce a favourable setup or an early factor with probability bounded below uniformly.

| Question | Verdict |
|---|---|
| Does (71) imply (71′)? | **PROVED.** Every functional vanishing on the whole projected pool must lie in the witness space of (71). The converse fails for abstract pool laws even with (73). |
| Does (71′) suffice for the full solve and verified split? | **PROVED**, under the inherited premises. The relaxed threshold is also sufficient. |
| Does (73) persist at the variant cutoffs? | **PROVED** from the frozen one-point estimate (50), including both terms, for A, B at .935, and B at .940. |
| Is this the standard NFS rank assumption? | The attribution is **unsupported**. The cited papers concern different maps, experiments and success events. Neither supplies the required rank estimate. |

## Conditional theorem

Write \(n=\operatorname{bit}(N)\), \(\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}\) and \(L[x]=\exp(x\Lambda)\). Use the supplement's integer \(L^*(x)\), whose logarithm is \((x+o(1))\Lambda\). Use the A/B parameters from the frozen charge audit, with \(J_o=n\) private slots, \(h=L^*(.757)\) private rows and \(m_0=L^*(s)\) public indices. B takes \((r_a,s)=(.935,.940)\) or \((.940,.945)\). A takes \((.92797,.940)\). Only the auxiliary **ordinary** scan uses \(r_a\). The auxiliary entry base is still \(b_a=.84432\). The extra family keeps \(r_f=.92797\).

Assume RH, Dirichlet GRH, the corrected KeyBreak estimates used by the r30 construction, and the r09 short-probe premise for simultaneous square-class certification with the stated costs. Fix the chosen sampler. There must be constants \(\eta,\rho>0\) such that on every sufficiently large fixed rough composite remaining after preprocessing (least prime factor exceeding \(B_a^v\), \(v=2^{20}\)), the following union has probability at least \(\eta\) over setup and capped scans.

1. Setup or a scan returns a verified proper factor.
2. The program continues. A fresh capped private attempt on this setup returns a row or proper factor with probability at least \(\rho\). If a row has positive probability, the **same** setup satisfies (71′) below. A setup supplying only factors at rate at least \(\rho\) qualifies.

Condition here on the complete nonsecret setup and its realised verified lists, before drawing public indices or private records. Let \(Q\) be its actual two-family law, including the zero record for an empty choice. Let \(S\) be the completed private row law conditional on a row, with its actual slot weights. In the full binary parity registry let
\[
 V_1=\langle\operatorname{supp}Q,\operatorname{supp}S\rangle,
 \qquad W_*=\langle\operatorname{supp}Q\rangle .
\]
Let \(W\) span the sampled public rows. Bars denote images under the quotient by the old-coordinate space \(O\) of (70), including its designated shared labels. Use \(c_{\rm rank}=\dim(\bar V/\bar W_*)\), where \(\bar V=\overline{V_1}\). Condition (71′) is \(c_{\rm rank}<h/2\). The theorem also holds if this is replaced by \(c_{\rm rank}<h-\dim O\).

Then a fixed program for the chosen B variant terminates on every tape, gives the complete prime factorization of each fixed input, and uses at most
\[
 \exp\big((382107/200000+o(1))\Lambda\big)
\]
expected bit operations. The coefficient is an upper bound. With its own hypothesis A has coefficient at most 351011741814178371376001462469/183650807312087486476600000000 (about 1.911299748428). Original r30 retains its advertised 48/25 under its own (71′), with \(h=L^*(.760),m_0=L^*(.940)\). The bounds use \(\dim O\le L[.750+o(1)]\) for polynomial slots and \(L[.753+o(1)]\) for original r30. Both are \(o(h)\). The standing coefficient without a new rank premise remains 1.94571 under the inherited analytic premises. [Frozen (70)–(73)](unpublished:supplement.tex) · [A/B definitions and charges](../rb-r30-charges/RESULT.md) · [Standing audit](../rb-pair-audit-r23/RESULT.md)

## (71) and strict weakening

Fix a pool. Its annihilator \(C=(\bar W_*)^\perp\subseteq\bar V^*\) has dimension \(c_{\rm rank}\). If \(\lambda\in C\setminus H\), then \(p_\lambda=0\), so its summand in (71) equals one. The whole sum is at most 1/4. Thus \(C\subseteq H\) and \(c_{\rm rank}\le\dim H<h/2\). This implication is pointwise and needs no sampling estimate.

The helper's inequality also holds. Let \(A=(\bar W)^\perp\) for the iid public sample. By linearity, the sum in (71) equals \(\mathbb E|A\setminus H|\). Always \(C\subseteq A\). On \(A\not\subseteq H\), the proper subspace \(A\cap H\) contains at most half of \(A\), so \(|A\setminus H|\ge 2^{c_{\rm rank}-1}\). If \(C\not\subseteq H\), this event is certain and at least one summand equals one.

Here is a strict nonconverse even when all public records are sampled with overwhelming probability. In an abstract binary experiment use \(O=0\) and \(M=\lfloor L[.84]\rfloor\) independent public unit rows. Give a uniform choice among them total mass 1/2 and give zero the remaining half. Give the private law support on \(c=\lfloor(h-1)/2\rfloor\) additional unit rows. Then \(c_{\rm rank}=c<h/2\). The chance to miss any public unit row is at most \(M\exp(-m_0/(2M))\), much less than the (73) allowance. Any witness \(H\) must contain \(C\), hence equal \(C\) by dimension. The \(2^c\) extensions of the functional picking the first public coordinate all lie outside \(C\). They alone contribute
\[
 2^c(1-1/(2M))^{m_0}.
\]
Its logarithm is \(c\log 2-(1+o(1))m_0/(2M)\), which tends to positive infinity at each listed parameter pair. Thus (71) fails. The example separates hypotheses on row laws. It makes no assertion about which laws an arithmetic input realises. The helper's toy outputs measure finite sampled private support and cannot bound the full support on fixed inputs. [Helper model](../h71-status/toy.py) · [Earlier whole-pool observation after (50)](unpublished:supplement.tex)

## Why (73) holds at both B cutoffs and at A

Use (50) on all raw low-Gaussian proposals before selecting banks or truncating lists. Each retained record has a corresponding candidate on these proposals. First moments add even when fields share a rational environment. For degree coefficient \(k\), algebraic cutoff \(b\), rational cutoff \(r\), box width \(e\) and field-count exponent \(\delta\), put \(R=1/(3kr)\). For prime denominators up to \(2L[.54]\) there are at most \(L[1.08+o(1)]\) candidate points per field. Rational acceptance pays \(R\). In a larger dyadic interval with exponent \(t\), the conditional one-point algebraic estimate pays \((1/k+kt)/(3b)\) in addition to \(R\), against \(2t\) for the number of points. Consequently
\[
 \mathbb E Z\le L\!\left[\delta+\max\{1.08-R,\ 2e-R-(1/k+ke)/(3b)\}+o(1)\right].
\]
Here \(Z\) counts candidate records. In (50), the small-\(|G|\) exception costs \(o(1)\) after summing the fields. The low-width Gaussian dominates every fixed \(L[C]\) times the polynomial and degree factors needed for the kernel and centre estimates. These distributions stay fixed. The normalized progression-error saving \((99/200)(1+.54k^2)-201/200>.02\) holds for both degrees. The dyadic exponent has positive slope \(2-k/(3b)\), so its maximum occurs at the upper endpoint. The changed \(r\)'s enter the rational smoothness price. The widths stay between .54 and .958. The roughness, progression and Gaussian conditions used in (50) still apply. [Derivation of (50)](unpublished:supplement.tex)

For A/B, use \(k_a=4/(3b_a\cdot1.10138998)\), \(\delta_a=0\), and the **actual** width
\[
 e_a=\frac{b_a+1/(3k_a r_a)+1/(3k_a b_a)}
               {2-k_a/(3b_a)}+.0001.
\]
The large-denominator term therefore equals \(b_a+.0001(2-k_a/(3b_a))\) in all three designs. The extra family always has \((k,b,e,r,\delta)=(1.4135,.82767,.955265,.92797,.10030)\). The table includes \(\delta\) in both upper exponents. Values are rounded for display only.

| Family | Rational cutoff | Width | Small-denominator term | Large-denominator term | Count threshold |
|---|---:|---:|---:|---:|---:|
| Original r30 auxiliary | .92797 | .958000000 | .832473154 | .850840504 | .860 |
| A auxiliary | .92797 | .955644874 | .829473154 | .844463394 | .860 |
| B auxiliary | .935 | .954331263 | .831356795 | .844463394 | .860 |
| B auxiliary | .940 | .953408930 | .832679365 | .844463394 | .860 |
| Extra, all variants | .92797 | .955265000 | .926174061 | .927979723 | .932 |

Markov's inequality at \(L^*(.86)\) and \(L^*(.932)\) costs at most \(L[-.004+o(1)]\) in total. The extra family's margin is about .00402027747. These are **absolute** exceptional probabilities over setup and scans. On the good counts, a retained auxiliary index has mass at least \(1/(2J_onL^*(.86))\). There are at most \(n\) nonempty lists in its slot. Each extra index has mass at least \(1/(2L^*(.932))\). Both exceed \(L[-.933]\) eventually, including with original \(J_o=L^*(.003)\). Empty choices contribute zero and duplicate indices may be covered individually. For independent draws with replacement, the conditional probability of missing any retained index is at most
\[
 (L^*(.86)+L^*(.932))\exp(-m_0 L[-.933]).
\]
Both \(s=.940\) and \(s=.945\) exceed .933. The capped exact index sampler contributes at most \(O(m_0 2^{-n^2})\) by coupling. This proves \(\Pr(\mathrm{continue},W\ne W_*)\le L[-.004+o(1)]\) for each variant. No lower smoothness count or rank estimate enters this bound. [Frozen sampling law](unpublished:supplement.tex) · [Exact checks](check.out)

## Private dependency, verification and probability

On a continuing favourable setup with positive row probability and \(W=W_*\), projection gives the short exact sequence
\[
 0\longrightarrow (V_1\cap O)/(W_*\cap O)
 \longrightarrow V_1/W_*
 \longrightarrow \bar V/\bar W_*\longrightarrow 0.
\]
Indeed a class in the last kernel has a representative in \(W_*+O\). Subtract its public component to obtain a representative in \(V_1\cap O\). Write \(d_*=\dim(V_1\cap O)-\dim(W_*\cap O)\). The full quotient has dimension exactly \(c_{\rm rank}+d_*\). Thus \(c_{\rm rank}<h/2\) suffices eventually, and \(c_{\rm rank}<h-\dim O\) suffices directly since \(d_*\le\dim O\). The precise sufficient test is \(c_{\rm rank}+d_*<h\). At equality, \(h\) rows could be a basis, so dimension alone no longer forces a dependency for every draw.

Any \(h\) completed private rows now have a nonzero binary combination in \(W_* = W\). Some sampled public rows realize that sum. This gives a dependency with nonzero private index vector \(z\) in the **full** matrix. It works even with repeated rows and requires no estimate on the individual private row masses. The program never computes \(O,c_{\rm rank}\) or \(W_*^\perp\).

Let \(D\) denote the setup/scan factor event and \(G\) the favourable continuation. Then
\[
 \Pr(D)+\Pr(G, W=W_*)\ge \eta-L[-.004+o(1)] .
\]
For zero row probability one can disregard the sampled span altogether. This subtraction avoids any independence assumption about favourable lists and their sizes. Simultaneous certification and finite search errors from the frozen proof cost \(o(1)\) in absolute probability. On \(G\), with \(n^2\) fresh attempts per private record, total exhaustion probability is at most \(h(1-\rho)^{n^2}=o(1)\). Presample each attempt's outcome type and, independently given that type and setup, its conditional record. A factor stops successfully. Otherwise the collected rows have the required support, even when the row probability alone is very small.

The fresh fair binary selector on the private indices has dot product one with a fixed nonzero \(z\) with probability 1/2. On that event the augmented system is consistent. Its verified sparse solve succeeds with a uniform positive probability (at least \(1-3D'/q\) for augmented row count \(D'\) and extension size \(q\ge16(D'+1)\) in the frozen solver). Verification enforces the selector equation and every parity coordinate. The simultaneous probe certificate then applies to this chosen solution. The capped product and square-root computations check the square and units on the public transcript. A successful public square contains at least one selected private index, with its own padded hidden root. The known public roots have ratio one. Fixing all but one selected private root, multiplication by any square root of unity preserves that transcript. By E.5 the proper-gcd probability is exactly \(1-2^{1-\omega(N)}\ge1/2\) on the remaining odd composites, including repeated prime factors. Thus with solver success at least 13/16, epoch success is at least \((13/64)(\eta-o(1))\), counting direct factors at their full probability if they occur. [Selector and hidden roots](unpublished:supplement.tex) · [KeyBreak, E.5, pp. 92–93](https://crypto.sjtu.edu.cn/factoring.pdf#page=92)

The proof changes no part of the charged sampler. For B the scan cap is 1.910535, private collection is about 1.910109369, solve is \(2s\), and verified reconstruction is \(129s/64\). At the higher cutoff the latter two are 1.890 and 1.904765625. The extra-family scan sets the maximum for both B choices. Independent epochs give constant expected restarts on rough composites. The inherited small-divisor race pays \(L[o(1)]\) expected work for a split on nonrough composites. Persistent trial division ensures all-tape termination. Exact prime and perfect-power handling and verified recursion give only polynomially many nodes. [Frozen charge audit](../rb-r30-charges/RESULT.md) · [Small-divisor race](unpublished:supplement.tex)

## Comparison with the published NFS assumptions

**Lee–Venkatesan.** Their Theorem 2.1 gives a square congruence for each input to their randomised NFS, at expected coefficient \((64/9)^{1/3}\). For a semiprime with both distinct primes 3 modulo 4, their Theorem 2.3 assumes Conjecture 7.1 to obtain a *nontrivial* congruence at the same coefficient. The conjecture says their root-comparison character on the smooth products is outside the span of their auxiliary characters and valuation parity tests. Its restriction to the relation kernel then takes the fruitful value on half the kernel. This concerns one distinguished character of their own relations. Equation (71′) bounds the dimension gained from the support of a second row law in a different experiment. The E.5 root symmetry handles fruitfulness here once a private index occurs. [Lee–Venkatesan, §§2 and 7](https://arxiv.org/pdf/1805.08873#page=39)

**Buhler–Lenstra–Pomerance.** In §11 the authors model smoothness of their sieved values by smoothness of comparably sized random integers. Their estimate provides enough rows to exceed the column count and allow repeated dependency searches. Row surplus then forces an ordinary dependency by linear algebra. They also argue heuristically that one of the resulting congruences yields a proper factor. Section 8 does use a random spanning model. Its objects are *quadratic-character probes* on the dual of the algebraic square-class obstruction space; Lemma 8.2 is the finite random vector lemma used there. This model concerns certification that a product is a square. It gives no bound on the rank added by completed private records over the realised ordinary records. [BLP, §8](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/1993_Book_TheDevelopmentOfTheNumberField.pdf#page=76) · [BLP, §11, especially printed pp. 82–84](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/1993_Book_TheDevelopmentOfTheNumberField.pdf#page=90)

**Comparison of strength.** No weaker/equal/stronger implication between (71′) and either paper's stated assumptions follows in their native settings. Full public rank in the same effective space would of course imply (71′), which allows missing directions. Neither source assumes that for these capped pools. At the linear-algebra level, keeping public and private spans fixed leaves a putative root character free to be trivial or nontrivial on a kernel. Conversely, appending independent private support directions can increase the quotient dimension arbitrarily while preserving an ordinary kernel and its fruitful character. A large number of ordinary records can also lie in a proper subspace. These observations explain the missing implications without purporting to produce arithmetic counterexamples to either paper. A precise description is **a relative rank hypothesis for this public pool and completed private law**.

## Scope and reproduction

The Opus helper proposed (71′) and the relaxed threshold. The earlier supplement already gave the whole-pool zero-hit observation after (50), a related private-mass theorem (51), and the full-space lift under (71). The builder's codimension lemma gives the private-coordinate dependency once the full quotient is small. The independent reviewer gives a separate sufficient condition from repeated private cosets. The charge audit had already checked the numerical slack for (73). This job proves the implication and its strict logical separation, gives the variant (73) probability bound, and checks the interpretation against the primary literature. The arithmetic frequency of the required same-setup event is open for each sampler. No toy observation contributes to the theorem. [Builder, codimension lemma](../../frozen/coverage-proof.tex#L49) · [Reviewer, repeat criterion](../reviewer-projected-repeats/REVIEW.md) · [Search log](unpublished:SEARCH.md)

From this job folder run the following. The expected SHA-256 is 82dc16ccbb876069bb260558fb810750028de2beb5c3eae272a33c359460cf77. The script uses exact rational arithmetic for the two count terms, guard margins, Markov thresholds, sampling exponents and four charge maxima. It uses the audited private per-attempt price. The linear-algebra, probability and literature arguments are given above.

~~~sh
taskset -c 76,77 sha256sum ../rb-r30-charges/snapshot/work/T3/supplement.tex
OMP_NUM_THREADS=2 taskset -c 76,77 python3 -IB check.py | diff -u check.out -
~~~

## Library notes

The library accepted every quoted passage against the primary text.

| Source | Finding | Note ID |
|---|---|---|
| Lee–Venkatesan | Square congruences and the separate character conjecture | 8b16e0784e3535081b3870ffce59584419ccb59f139b1fb9d3fadbfd1d11badd |
| BLP §8 | What the random character spanning model covers | 125dc3c6218b433e39fb8826ef0d87a530bb7882baec5079d8eaefec5448dccf |
| BLP §11 | Smooth-pair count, row surplus and fruitful dependencies | 0e34ab0bb74e10abd7520308a4abc2c9087f35db97c97705901292e0fa0a572e |
| KeyBreak E.5 | Exact proper-gcd law after a verified private dependency | c8ac52932f2444153f517211985f3df9fbe05b9209005280efba32c00cab6bb6 |
