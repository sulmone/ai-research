# `grh-lean-consequences` — Palomar Registry Submission

This standalone branch packages the Mathlib-only core Lean 4.35.0 library of
**grh-lean-consequences: conditional reductions toward consequences of GRH, and
self-contained algebraic and combinatorial steps of IACR ePrint 2026/3020, in Lean 4**
(Diana Sulmone, with autonomous research, formalization, and review support from Jarvis;
[`sulmone/ai-research`](https://github.com/sulmone/ai-research/tree/main/grh-lean-consequences))
for mechanical verification and registration on the Palomar Registry.

## Scope & Honest Disclosure

- **What is packaged here:** The self-contained Mathlib-only core library `GrhConsequences`
  (23 modules plus `GrhConsequences.Challenge` and `GrhConsequences.Solution`), built on
  Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All proofs compile
  with `-DautoImplicit=false -DwarningAsError=true` and depend strictly on the standard Lean
  axioms `[propext, Classical.choice, Quot.sound]` (0 `sorry` outside `Challenge.lean`,
  0 custom `axiom` declarations, 0 `admit`, 0 `native_decide`, 0 GPL dependencies).
- **Explicit conditional hypotheses (no theorem here is yet a consequence of GRH alone):**
  Every GRH-based theorem takes `DirichletLNonvanishingRightOfHalf` (verbatim copy of
  `grh-lean`'s statement) **and** an explicit open analytic hypothesis (`BachLemma21`,
  `BachFromGRH`, `SmoothedPsiBound`, or the two-step skeleton `GRHtoLogDerivBound` +
  `LogDerivToSmoothed`) as explicit `Prop` theorem hypotheses — never as custom axioms.
  Similarly, Rudich–Rousseau's factoring bound enters `RR_factorize_cost_bits` as the explicit
  `Prop` hypothesis `RRTheorem1`.
- **Optional external bridge excluded from this branch:** In `sulmone/ai-research`, the
  separate optional subproject `grh-lean-consequences/code/bridge/` imports `lsernau/grh-lean`
  (~76,000 LOC) and `IsaacRudich/SubexponentialDeterministicFactoring` to discharge the `GRH`
  and `RRTheorem1` hypotheses (leaving the analytic implication open). That optional wrapper
  is excluded here so this Palomar package stays self-contained above Mathlib.
- **No claim of new mathematics or full ePrint 2026/3020 verification:** We claim no new
  theorem of mathematics. The `Miller` section is weaker than prior Lean work (`senamakel/lls-grh`,
  `senamakel/conjectures-lean`). The `Eprint3020` section proves standalone algebraic and
  combinatorial steps under explicit hypotheses; it does not formalize the main theorem or
  full algorithm of IACR ePrint 2026/3020 and does not verify OpenAI's Appendix D contraction
  theorem.

## Plain-Language Mathematical Account of All 20 Comparator Theorems

[`GrhConsequences/Challenge.lean`](GrhConsequences/Challenge.lean) imports only `Mathlib`
and states 20 theorems, all proved in [`GrhConsequences/Solution.lean`](GrhConsequences/Solution.lean)
and checked by [`comparator.json`](comparator.json):

### Part 1 — Deterministic Primitive Roots (`PrimRoot`)

1. **`GrhConsequences.Challenge.orderOf_prod_witnesses_of_factorization`** *(unconditional)*:
   Let $G$ be any finite commutative group of order $n = |G|$, and let $n = \prod_{\ell \in F} \ell^{e(\ell)}$
   be a prime-power factorization with distinct primes $\ell \in F$ and exponents $e(\ell) \ge 1$.
   Given for each $\ell \in F$ an element $a(\ell) \in G$ satisfying $a(\ell)^{n/\ell} \neq 1$,
   the projected product $\prod_{\ell \in F} a(\ell)^{n / \ell^{e(\ell)}}$ has exact order $|G|$ in $G$.
2. **`GrhConsequences.Challenge.primRoot_orderOf`** *(unconditional)*:
   For any prime $p$, any smallest-prime-factor oracle $\mathrm{spf} : \mathbb{N} \to \mathbb{N}$
   agreeing with $\mathrm{Nat.minFac}$ on $[2, p-1]$, and any integer scan bound $B$, assume that
   for every prime $\ell \mid (p - 1)$ there exists an integer $a$ with $2 \le a < B$, $p \nmid a$,
   and $a^{(p-1)/\ell} \not\equiv 1 \pmod p$. Then the executable function `primRoot spf p B`
   (which factors $p - 1$ via $\mathrm{spf}$, scans $a \in [2, B)$ per prime $\ell$, and multiplies
   the projected powers modulo $p$) returns a residue of exact multiplicative order $p - 1$ in
   $\mathbb{Z}/p\mathbb{Z}$. Uniform in $p$, $\mathrm{spf}$, and $B$.
3. **`GrhConsequences.Challenge.primRoot_orderOf_full`** *(unconditional)*:
   Setting $B = p$ in Theorem 2 unconditionally guarantees a witness for every prime $\ell \mid (p-1)$
   (since $(\mathbb{Z}/p\mathbb{Z})^\times$ is cyclic), so for every prime $p$ and every valid
   oracle $\mathrm{spf}$ on $[2, p-1]$, `primRoot spf p p` has multiplicative order $p - 1$ in $\mathbb{Z}/p\mathbb{Z}$.
4. **`GrhConsequences.Challenge.RR_factorize_cost_bits`** *(conditional on `RRTheorem1`)*:
   Assuming the explicit hypothesis `RRTheorem1` (existence of a finite-alphabet Mathlib TM2
   machine $M$ computing $\mathrm{Nat.minFac}$ in time $M.\mathrm{time}(n) \le C_k \cdot 2^{\lfloor n/k \rfloor}$
   for every $k \ge 1$ and all bit-lengths $n$), there exists such a machine $M$ such that for
   every $k \ge 1$ there is $C \in \mathbb{N}$ (depending only on $k$ and $M$) with: uniformly
   for all $N \in \mathbb{N}$, the total machine steps summed over the query list
   `oracleCalls Nat.minFac (Nat.log 2 N) N` is at most $\lfloor \log_2 N \rfloor \cdot C \cdot 2^{\lfloor \mathrm{size}(N)/k \rfloor}$.
   This is oracle-query accounting only; division, modular exponentiation, and witness scanning
   are not costed, and no end-to-end Turing machine for `primRoot` is constructed.
5. **`GrhConsequences.Challenge.deterministic_primRoot_bach`** *(conditional on GRH + Bach 1997 Lemma 2.1)*:
   Assuming `DirichletLNonvanishingRightOfHalf` and the open analytic implication
   `DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, BachLemma21 A` (where `BachLemma21 A` states
   Bach 1997 Lemma 2.1 for prime moduli $p$ and all real $x \ge 1$), there exists $A \in \mathbb{R}$
   such that uniformly for every prime $p$ and every oracle $\mathrm{spf}$ agreeing with
   $\mathrm{Nat.minFac}$ on $[2, p-1]$: (a) `primRoot spf p (⌊4 A² (1 + log p)² + 1⌋ + 1)` has
   order $p - 1$ in $\mathbb{Z}/p\mathbb{Z}$; (b) the number of distinct primes scanned is at most
   $\lfloor \log_2(p - 1) \rfloor$; and (c) the number of oracle calls is at most $\lfloor \log_2(p - 1) \rfloor$.
6. **`GrhConsequences.Challenge.deterministic_primRoot_subgroup`** *(conditional on GRH + `BachFromGRH C`)*:
   For any real constant $C \in \mathbb{R}$, assuming `DirichletLNonvanishingRightOfHalf` and the
   open implication `BachFromGRH C` (GRH implies `BachSubgroupBound C`), uniformly for every prime
   $p$ and valid oracle $\mathrm{spf}$ on $[2, p-1]$, `primRoot spf p (⌊C (log p)²⌋ + 1)` has
   order $p - 1$ in $\mathbb{Z}/p\mathbb{Z}$, with at most $\lfloor \log_2(p - 1) \rfloor$ distinct
   prime scans and at most $\lfloor \log_2(p - 1) \rfloor$ oracle calls.
7. **`GrhConsequences.Challenge.deterministic_primRoot_of_skeleton`** *(conditional on GRH + Steps A, B/C)*:
   Assuming `DirichletLNonvanishingRightOfHalf`, Step A (`GRHtoLogDerivBound`: GRH implies
   $\|(L'/L)(s,\chi)\| \le (C/\varepsilon^2)\log(N(\|s\|+2))$ on $\tfrac12+\varepsilon \le \mathrm{Re}(s) \le 2$),
   and Steps B/C (`LogDerivToSmoothed`: `LogDerivBound` implies `SmoothedPsiBoundWeak`), there
   exists $C \in \mathbb{R}$ such that uniformly for every prime $p$ and valid oracle $\mathrm{spf}$
   on $[2, p-1]$, `primRoot spf p (⌊(324 C log p)⁴ + 1⌋ + 1)` has order $p - 1$ in $\mathbb{Z}/p\mathbb{Z}$.

### Part 2 — Small Miller Witnesses (`Miller`)

8. **`GrhConsequences.Challenge.strongLiars_le_proper_subgroup`** *(unconditional)*:
   For every odd composite integer $n > 1$ and decomposition $n - 1 = 2^s d$ with $d$ odd, there
   exists a proper subgroup $H \subsetneq (\mathbb{Z}/n\mathbb{Z})^\times$ containing every unit
   $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ that is a strong liar for $(n, s, d)$ (i.e. $a^d = 1$
   or $a^{2^i d} = -1$ for some $i < s$).
9. **`GrhConsequences.Challenge.bachSubgroupBound_of_unit`** *(unconditional)*:
   For every real constant $C \in \mathbb{R}$, the unit form `UnitSubgroupBound C` (every proper
   subgroup $H \subsetneq (\mathbb{Z}/n\mathbb{Z})^\times$ for $n \neq 0$ omits a unit with least
   nonnegative residue $\le C (\log n)^2$) implies the Bach 1990 Theorem 2 form `BachSubgroupBound C`
   (every proper subgroup for $n > 1$ omits a positive integer $a \le C (\log n)^2$, counting
   non-units as omitted) with the exact same constant $C$.
10. **`GrhConsequences.Challenge.miller_witness_of_grh`** *(conditional on GRH + `BachFromGRH 2`)*:
    Assuming `DirichletLNonvanishingRightOfHalf` and `BachFromGRH 2`, for every odd composite
    $n > 1$ there exists a positive integer $a \le 2 (\log n)^2$ which is a Miller witness modulo
    $n$ (not a strong liar for the unique decomposition $n - 1 = 2^s d$ with $d$ odd).
11. **`GrhConsequences.Challenge.miller_witness_of_grh_smoothed`** *(conditional on GRH + `SmoothedPsiBound`)*:
    Assuming `DirichletLNonvanishingRightOfHalf` and the open implication
    `DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBound C` (for all moduli $N \ge 2$
    and all real $x \ge 1$), there exists $C \in \mathbb{R}$ such that for every odd composite
    $n > 1$ there exists a positive integer $a \le 16 C^2 (\log n)^2 + 1$ which is a Miller
    witness modulo $n$.

### Part 3 — Standalone Steps of IACR ePrint 2026/3020 (`Eprint3020`)

12. **`GrhConsequences.Challenge.coset_update_lemma_4_4_a`** *(unconditional algebraic core of Lemma 4.4(a))*:
    For any modulus $M \neq 0$, dimension $N$, finite family of lattice generators
    $b : \iota \to \mathbb{Z}^N$, base vector $x_0 \in \mathbb{Z}^N$, linear form $a \in \mathbb{Z}^N$,
    and target $c_0 \in \mathbb{Z}/M\mathbb{Z}$, let $A = (x_0 + \Lambda) \bmod M$ and
    $A' = \{x \in A \mid a^\top x \equiv c_0 \pmod M\}$. Whenever $A'$ is nonempty,
    $|A'| \cdot M = |A| \cdot g^*$ where $g^* = \gcd(a^\top b_1, \dots, a^\top b_k, M)$.
    (HNF representation and bit complexity are not formalized.)
13. **`GrhConsequences.Challenge.coset_update_lemma_4_4_b`** *(unconditional algebraic core of Lemma 4.4(b))*:
    Under the hypotheses of Theorem 12, if additionally $a^\top x_0 \not\equiv c_0 \pmod M$, then
    $g^* < M$ and $2 |A'| \le |A|$ (halving on violation).
14. **`GrhConsequences.Challenge.fixed_shift_prop_4_1`** *(conditional on `hcover`; Proposition 4.1)*:
    In any cyclic additive commutative group $G = \langle P \rangle$ of finite order $M \neq 0$,
    given elements $A : \mathrm{Fin}\, N \to G$ with $A(j_P) = P$, a tuple space $T$ with maps
    $\mathrm{val} : T \to G$, $\mathrm{cnt} : T \to \mathrm{Fin}\, N \to \mathbb{N}$, canonical
    representatives $U(j) \in T$ with $\mathrm{val}(U(j)) = A(j)$, the explicit full-coverage
    hypothesis $\forall g \in G,\, \exists X \in T,\, \mathrm{val}(X) = g$, and a label vector
    $y : \mathrm{Fin}\, N \to \mathbb{Z}/M\mathbb{Z}$ satisfying $y(j_P) = 1$,
    $y(j) = \sum_i \mathrm{cnt}(U(j))_i y_i$, and $\Lambda_y(Y) - \Lambda_y(X) = 1$ whenever
    $\mathrm{val}(Y) = \mathrm{val}(X) + P$, every $y(j)$ is the unique discrete logarithm of
    $A(j)$ base $P$ modulo $M$.
15. **`GrhConsequences.Challenge.coverage_lemma_3_2`** *(conditional on `HashHyp` + parameter inequalities; Lemma 3.2)*:
    For any finite additive commutative group $G$, nonempty $\Omega \subseteq G$, finite nonempty
    block seed space $B$, $m \in \mathbb{N}$, $\theta > 0$, and block family
    $F : \mathrm{Fin}\, m \to B \to \mathrm{Finset}\, G$ satisfying `HashHyp Ω F θ` (subsets of
    $\Omega$, marginal inclusion probability $\theta$, pairwise off-diagonal inclusion $\le \theta^2$),
    under the parameter regime $4096 m \le |\Omega|\theta$, $16 |G| \le (|\Omega|\theta)^m$, and
    $|G|/|\Omega| \le 64/63$: the uniform average of the collision potential $\Phi$ over product
    seeds $s : \mathrm{Fin}\, m \to B$ is at most $373/336 < 64/57$, and there exists a seed $s$
    with $\Phi(s) \le 373/336$ whose $m$-fold sumset has cardinality $> (7/8)|G|$ and such that
    every $X \in G$ can be written as a sum of $2m$ elements (two from each $F_i(s_i)$).
    (Existence by averaging only; no concrete affine hash family or deterministic seed search.)
16. **`GrhConsequences.Challenge.bezout_combine`** *(unconditional)*:
    In any additive commutative group $G$ annihilated by $M \in \mathbb{N}$, given two integer
    relations $U_1 \cdot P + V_1 \cdot Q = 0$ and $U_2 \cdot P + V_2 \cdot Q = 0$ with
    $\gcd(V_1, V_2, M) = 1$, the explicit Bézout combination $d = -a U_1 - c U_2$ satisfies
    $d \cdot P = Q$.
17. **`GrhConsequences.Challenge.primitive_form_fiber_card`** *(unconditional)*:
    For any modulus $M \neq 0$, dimension $n \in \mathbb{N}$, primitive integer vector
    $w : \mathrm{Fin}\, n \to \mathbb{Z}$ with $\gcd(w) = 1$, and any $t \in \mathbb{Z}/M\mathbb{Z}$,
    the fibre $\{v \in (\mathbb{Z}/M\mathbb{Z})^n \mid w^\top v = t\}$ has cardinality satisfying
    $|\mathrm{fibre}| \cdot M = M^n$.
18. **`GrhConsequences.Challenge.parity_descent_mem`** *(unconditional)*:
    For any $n \in \mathbb{N}$ and any finite set $S \subseteq \{0,1\}^n$ of odd cardinality,
    greedy coordinate-by-coordinate parity descent (`parityDescend S n`) ends at an element of $S$.
19. **`GrhConsequences.Challenge.second_moment_main_A`** *(unconditional finite second-moment bound)*:
    For any finite additive commutative group $G$, finite nonempty seed space $S$, $m \ge 1$,
    $\Omega \subseteq G$ with $|\Omega| \ge 1$, $\theta \ge 0$, and slot family
    $F : \mathrm{Fin}\, m \to S \to \mathrm{Finset}\, G$ with $F_i(s) \subseteq \Omega$, exact
    marginal inclusion probability $\theta$ (`H1`), and pairwise off-diagonal upper bound $\theta^2$
    (`H2`), uniformly for every target $R \in G$, the uniform probability over product seeds
    $s : \mathrm{Fin}\, m \to S$ of a unique ordered decomposition $X_R(s) = 1$ satisfies
    $\Pr[X_R = 1] \ge \mathrm{sol}(\Omega, m, R)\,\theta^m - (|\Omega|\theta)^m((|\Omega|\theta + 1)^m - 1)/|\Omega|^2$.
20. **`GrhConsequences.Challenge.recombination_lemma51_ii`** *(conditional ring identity; Lemma 5.1(ii) core)*:
    For any commutative ring $R$, ideals $J, I \subseteq R$ with $J^p \le I$, finite group index
    $G$, finite port/row/mode types, mode weights $\mathrm{wt} : Z \to \mathbb{N}$, mode
    coefficients in $J^{\mathrm{wt}(z)}$, and true row forms `rf` agreeing modulo $I$ with their
    mode expansions (`hrf`, formalizing Appendix D equation (D.12) as an explicit hypothesis),
    pointwise for every boundary assignment $\eta$ the full node contraction `Fnode` agrees
    modulo $I$ with $\sum_{\beta : \mathrm{wtot}(\beta) < p} \prod_{g \in G} \mathrm{child}(g, \beta, \eta_g)$,
    where each group factor reads only its own boundary bits $\eta_g$. (Conditional identity only;
    no nonzero instance of (D.12) is constructed here.)

## Building & Verifying Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

## Licensing & Attribution

Released under the **Apache License, Version 2.0** (see [`LICENSE`](../LICENSE) and [`NOTICE`](../NOTICE)).
Metadata is recorded in [`formalization.yaml`](formalization.yaml).
