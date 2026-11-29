# An alternative coverage test for the round-30 factoring repair

The current builder's four charged coefficients are 1.91901, 11149106455082534761/5827741286400000000, 1.88 and 6063/3200. The largest leaves 0.00099 to 1.92000. Its projected-away coordinates have dimension at most L[.753+o(1)], while the private record count is k=L[.76+o(1)]. Here L[x]=exp(xΛ). Equation (71) is an unproved sufficient condition. This note gives another sufficient condition for the same sampling and final full-space solve. It does not establish a new factoring constant.

Condition on the complete setup and sampled public span W. Let O be the subspace of old-field coordinates the builder removes and d=dim O. Draw k independent private rows from their completed law under the paper's supply and independence assumptions. For each class c in V/(W+O), write p_c for its private probability. Define R as k minus the number of distinct classes observed.

**Lifting.** Within each occupied class choose its earliest private row. Pair every later row in that class with the earliest one. The resulting R binary combinations are independent in private index space (each later index is unique). Their images in V/W land in (W+O)/W, of dimension ≤d. Consequently the private projection of the full relation kernel has dimension ≥R−d. On R>d the existing solve therefore has a private-coordinate dependency and the source's fair selection and verified split analysis applies. This rank implication uses every original coordinate. There is no projected solve in the algorithm.

**A computable target for arithmetic analysis.** E R = Σ_c [kp_c−1+(1−p_c)^k] (zero-mass summands vanish). Replacing one sample changes R by at most one, so the lower-tail probability at d<E R is at most exp(−2(E R−d)^2/k) by bounded differences. This is a conditional probability over private rows at the fixed public experiment. The arithmetic question is how frequently such a favourable setup and public span occur, uniformly in the hard input.

If a family of at most M classes carries mass θ, then for k≥2,

    E R ≥ (kθ)² / [4(M+kθ)].

For a class of mass p its repeat contribution is Σ_{i=0}^{k−1}p[1−(1−p)^i] ≥ Σ_i ip²/(1+ip) ≥ k(k−1)p²/[2(1+kp)]. Apply Cauchy–Schwarz to these terms over the family. In particular, if θ≥L[−τ+o(1)] and M≤L[μ+o(1)], the strict bounds

    τ < .007       and       μ < .767−2τ

give E R≫d and E R≫√k, with power margins in L. No independence of the ideal labels within a private row is required. For example, retaining mass L[−.003+o(1)] on L[.755+o(1)] classes meets the inequalities. These numbers illustrate the target and are not measurements. Class count is about cosets of W+O, not raw ideal norms, row counts, or dimension in bits. A subspace of dimension L[.755] can have vastly too many classes for this test. Repeats need not be common under (71); high-dimensional linear dependencies can occur among entirely distinct classes.

**What would decide it.** Bound the number of projected classes reached by a specified positive-mass family of completed private trees after the same public sample. Alternatively bound the expected repeat statistic directly. Merely showing that the old-field exceptions fit the budget earns none of this mass. A pilot could record projected coset multiplicities on small instances, with separate public and private coins, but only a uniform arithmetic estimate could establish the target. The additional criterion makes no changes to the builder's charged program and its other standing premises.

Source inspected: round-30 work/T3/supplement.tex, equations (70)–(71) and the subsequent four charges, with round-29 sol-final.md for the preceding verifier verdict. This was an in-progress builder draft at review time.
