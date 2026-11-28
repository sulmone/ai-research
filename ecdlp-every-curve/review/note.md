# Discrete logarithms on every elliptic curve over F_p, conditional on counting-engine hypotheses: parity counts, every cofactor, and a deterministic anchored reduction

**Author:** Diana Sulmone

> Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her self-hosted home AI system, and reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2). See "Provenance and AI disclosure" (Section 13).

Version 1.2, 27 November 2026 (revised after two pre-publication review rounds; see DEFENSE-R1.md and DEFENSE-R2.md). License: Apache 2.0.

**Status in one paragraph.** The main running-time bounds (Theorems 3.1 and 7.1) are *conditional*. Each one assumes an unrefereed counting engine: OpenAI's Theorem D.1 (Appendix D of [OAI]), a parity form of it, or Anthropic's engine statements (E) [ANT]. The deterministic part also assumes the correctness of ePrint 2026/3020 [LZR], which itself rests on Appendix D. The finite group-theoretic statements (the identities of Lemmas 4.4–4.7, Propositions 7.2–7.3, Theorem 7.5 and Corollary 7.6) need no engine; they carry their own stated hypotheses. The bounds of Section 8 rest on different hypotheses (GRH for Dirichlet L-functions, and for one remark D.1), stated there. The proofs in this note are paper proofs. Some finite algebraic steps also have Lean proofs in the companion Lean repository (Section 11). No human referee has checked the paper-only parts. The results are asymptotic, with enormous and inexplicit constants. They demonstrate no concrete speed-up at any specified key size.

---

## 0. Results and what is new

Let p > 3 be prime, b = ⌈log₂ p⌉, E/F_p a nonsingular curve, G = E(F_p), M = |G|, P ∈ G and r = ord(P).

**Part I (randomized, Theorem 3.1).** For every E, every P and every Q ∈ ⟨P⟩, a Las Vegas algorithm returns d with dP = Q. Its expected time and its space are 2^{O(b/(log b)^{1/4})}. It needs only the **parity** of tensor-network counts (hypothesis (H-par), Section 2). Each of these engine statements is enough on its own:

- (a) (H-par), which OpenAI's D.1 implies (Lemma 2.1);
- (b) Anthropic's (E) with its Theorem B rate (ρ = 1/√2); this route uses neither Kaarelson's network nor his hypothesis (N);
- (c) the full D.1, with one exact count per attempted target; counts modulo 2^k suffice, k = b + O(m).

The algorithm needs |E(F_p)| (Schoof). It does not need a factorization of M, ord(P), a generator of G, or a subgroup-membership gadget.

**Part II (deterministic, Theorem 7.1).** We modify Stage II of ePrint 2026/3020 [LZR] in a few local places: the label modulus becomes M, an *anchor* c = M/r replaces the right-hand side 1, the filter is shifted accordingly, and the termination test reads only the coordinate of Q. The modified algorithm is deterministic and keeps the paper's worst-case time bound 2^{O(b/√log log b)}. It works for every curve, cyclic or not, every P and every Q ∈ G, and it also decides whether Q ∈ ⟨P⟩. We also prove (Theorem 7.5, which needs no engine) that the paper's *unmodified* Stage II system (modulus r, right-hand side 1) is feasible **exactly when ⟨P⟩ is a direct summand** of G. So some change to that system is needed exactly when ⟨P⟩ does not split off. The anchor is one change that always works; it is not the only one. A prime shared by r and the cofactor c = M/r is **not** the criterion for splitting (Corollary 7.6; C₂ × C₂ is a counterexample).

**Exponents.** No exponent improves. Part I matches Bochum's rate [BOC], and Part II matches [LZR]'s rate.

**What is new, and what is not** (details in NOVELTY.md).

- *Already known, randomized, every curve.* Kaarelson's Theorem 1 [KAA, v2] already gives, for every fixed m, a Las Vegas algorithm for every curve, of any group order and structure, in expected time p^{2/m+o(1)}; it uses his Lean-proved decomposition oracle and does not assume (E). His Theorem 7 lets m grow: for every curve, every P and every Q ∈ ⟨P⟩, expected time 2^{O(b(log b)^{−α′/2})}, the same rate as ours at α′ = 1/2. Theorem 7 assumes (E) and (N); (N) is a network proposition that Kaarelson proves on paper. In the randomized setting, then, "every curve and every cofactor" is **not new** on Anthropic's engine, and the growing-m rate is where (E) enters. Our case (b) is a different proof of the same statement. It is not a gain in formal status (Section 5.3).
- *Already known, randomized, fixed cofactor.* Bochum [BOC, v0.2, Section 3] proves prime order on D.1. It sketches a *fixed* cofactor c, with P generating the subgroup of prime order r > c. Their sketch certifies factor-base points as [c]S inside the network, and the cost of that grows with c.
- *New in Part I (to our knowledge).* (i) The every-curve, every-P, unbounded-cofactor statement **on OpenAI's D.1**, with Bochum's network, with no factorization of M. (ii) Parity counts suffice. This is the weaker hypothesis (H-par). D.1 implies it, and we claim no separation and no faster parity engine. (iii) One exact call per target, with counts modulo 2^k. The ingredients are standard: pairwise-independent hashing and isolation in the style of Valiant–Vazirani [VV], search from parity, an integer kernel vector, and Bézout. We claim only their combination here.
- *New in Part II (to our knowledge).* The deterministic every-curve, every-P, every-cofactor extension of [LZR], with the membership decision, and the characterization of when the paper's unmodified system is feasible (exactly for direct summands). Our searches found no other treatment of composite-order curves in the deterministic setting (NOVELTY.md).


**Labels.** Every statement carries one label.

- **[P]** proved in this note (a paper proof) from the cited statements.
- **[C]** cited from a source, with its location. We did not re-prove it.
- **[A]** assumed: an engine statement.
- **[L]** also proved in Lean 4 in the companion Lean repository (Section 11). The label says which part.
- **[X]** computed: a finite check under `scripts/` (Section 10).
- **[O]** open.

---

## 1. Setting and notation

- p > 3 is prime and b = ⌈log₂ p⌉. E: y² = x³ + a_E x + b_E over F_p, with 4a_E³ + 27b_E² ≠ 0.
- G = E(F_p) is written additively, with identity O. M = |G| and n = M − 1. By Hasse, |M − p − 1| ≤ 2√p. As an abstract group, G ≅ Z/n₁ × Z/n₂ with n₁ | n₂.
- P ∈ G and r = ord(P). In Part I, Q ∈ ⟨P⟩, and d₀ is any integer with Q = d₀P; the algorithm does not know it.
- Points are words (ι, x, y). For O, ι = 1 and x = y = 0. Otherwise ι = 0 and (x, y) is affine, with canonical 0 ≤ x, y < p [BOC, §3.1].
- Logarithms are base 2 unless written ln. In Part I, m ≥ 2 throughout.
- In Part I, s is the hash prime of Section 3.1 [BOC]. The size of a tensor network is its number of edges, written e.
- A Boolean tensor network (BTN) is as in [BOC, Definition 1]: a multigraph with one bit per edge and a 0/1 predicate per vertex. Contract(BTN) is its number of satisfying assignments. "Encodes", "interface edges" and "parsimonious" are as in [BOC, Definition 2].

## 2. The engine hypotheses

**(H-par)** [A] *Parity engine.* There is a deterministic algorithm with this property. Its input is a BTN with e ≥ 2 edges, maximum degree O(e^{9/10}), poly(e) vertices and description length, and predicates computable uniformly in poly(e) time. Its output is Contract(BTN) mod 2. Its running time is 2^{O(e/√log e)}.

**(H-D.1)** [A] OpenAI's Theorem D.1 [OAI, Appendix D, p. 53], in Bochum's simplified form [BOC, Theorem 2]: the same as (H-par), but the output is Contract(BTN) exactly.

**(H-E)** [A] Anthropic's engine statement (E), as Kaarelson states it [KAA, v2, §2 and §7]: the Engine Lemma and parts (a) and (b) of the Engine Theorem, together with Anthropic's Theorem B (Appendix B of [ANT]), which gives pieces with ρ = 1/√2 and so α′ = 1/2. Bare (E) promises only some ρ < 1. Kaarelson notes that α′ = log₂(12/11) is the only value fully proved in the main text of [ANT] [KAA, v2, §7]. With a smaller α′, every bound below holds with (log b)^{α′/2} in place of (log b)^{1/4}. Section 5 states what (E) needs from a network.

**Lemma 2.1** [P from C]. (H-D.1) implies (H-par).
*Proof.* D.1 (whose size parameter s is our e) allows entries in B_{P₀,ℓ} = (Z/2^{P₀}Z)[V]/(V^ℓ) with 1 ≤ P₀, ℓ ≤ Cs, and the text says "In particular, ℓ = 1 is permitted" [OAI, Theorem D.1]. Take P₀ = ℓ = 1, so that the ring is Z/2. Make the network bipartite by subdividing every edge with an equality vertex [BOC, Remark 1]. This doubles the edges, keeps the degree below max{2, deg}, and keeps the count. The contraction over Z/2 is Contract(BTN) mod 2. ∎

We claim no separation between (H-par) and (H-D.1). (H-par) is a natural target for a future engine that controls only parity. The published proof of D.1 does not become shorter at P₀ = 1, because its Lemma D.5 still lifts the precisions of the children. Whether a faster parity engine exists is open (Section 12).

**Rate parameter.** Suppose an engine has rate 2^{O(e/(log e)^α)}. Then every bound in Part I holds with (log b)^{α/2} in place of (log b)^{1/4}, and with m = ⌈(log b)^{α/2}⌉ (the balance of [BOC, Remark 2]).

---

# Part I. The randomized algorithm

## 3. The main theorem

**Theorem 3.1** [P, conditional on the stated engine]. There is a randomized algorithm with the following properties. Its input is a prime p > 3, a nonsingular E/F_p, a point P ∈ E(F_p) and a point Q ∈ ⟨P⟩. It outputs an integer d with dP = Q, and it never outputs a wrong value. Its expected running time, over its own coins and for the worst input, is 2^{O(b/(log b)^{1/4})}. Its space is 2^{O(b/(log b)^{1/4})} in the worst case, charging each engine call its time bound as space. This holds in each of three cases:

- (a) under (H-par), with O(mb) parity calls per attempted target;
- (b) under (H-E) alone (Section 5), with no use of Kaarelson's (N);
- (c) under (H-D.1), with one exact call per attempted target (Section 6).

The algorithm returns one integer d in [0, M) with dP = Q. When r < M, several residues modulo M have this property. The canonical one, d mod r, needs r. One sufficient way to get r is to factor M: randomized in 2^{O(√(b log b))} [LP], or deterministically and unconditionally in p^{o(1)} by [RR] (whose smallest-prime-factor theorem is proved in Lean; complete factorization by repeated division is a paper corollary). We do not claim that this cost is necessary.

**Trivial inputs.** If Q = O, return 0. If P = O, then Q = O. Below a fixed constant b₀, use exhaustive search.

### 3.1 The algorithm (case (a))

**Parameters.** m = ⌈(log b)^{1/4}⌉. (Any 2 ≤ m ≤ ⌈(log b)^{1/4}⌉ works for the network bounds.) L* = (n/2)^{1/m}.

0. **Once.** Compute M with Schoof's algorithm, deterministically in poly(b) [SCH] [C]. Choose a prime s with 2p ≤ s ≤ 4p, by random candidates and a primality test, in expected poly(b) [BOC, Lemma 13] [C]. Put τ = ⌊s·L*/n⌋. Compute it exactly as the largest integer t with 2t^m n^{m−1} ≤ s^m.
1. **Trial.** Sample a seed S = (α_i, β_i)_{i=1..m} ∈ (F_s^* × F_s)^m uniformly. It defines the hashes H_i(z) = α_i z + β_i mod s and the factor bases F_i = {A ∈ G∖{O} : H_i(enc(A)) < τ}, where enc(x, y) = 2x + (y mod 2) [BOC, §3.2]. The F_i range over **all** of G∖{O}, not over a subgroup.
   Enumerate the F_i by inverse hashing [BOC, Lemma 13]. For each t < τ, put z = α_i^{-1}(t − β_i) mod s and keep z only if z < 2p. Put x = ⌊z/2⌋. Then take the square root of x³ + a_E x + b_E whose parity is z mod 2, if one exists. This step takes one modular square root per hash value. Index the N = Σ|F_i| ≤ mτ columns by pairs (i, A).
2. **Attempts.** Repeat at most T = 40(N + 1) times, and stop once N + 1 rows are accepted. In each attempt:
   - draw u and v uniformly modulo M, independently, and put R = uP + vQ;
   - build the network 𝒩(S, R) of Lemma 4.3 and ask (H-par) for the parity of its root count;
   - if the parity is even, discard the attempt (one call); if it is odd, run the odd descent of Lemma 4.4 (k further calls);
   - if the descent returns a tuple (A_1, …, A_m), check directly that A_i ∈ F_i and ΣA_i = R. If the check passes, accept the row (the 0/1 incidence vector of the tuple) and store (u, v).

   If fewer than N + 1 rows are accepted, the trial fails.
3. **Integer dependency.** Let A be the (N+1) × N matrix of accepted incidence rows. Compute a primitive integer vector w ≠ 0 with wᵀA = 0 (Lemma 4.5). Put U = wᵀu mod M and V = wᵀv mod M, and store the pair (U, V). Then UP + VQ = O.
4. **Combine.** Keep a running value g₀, which starts at M, and a list of pairs. Add a new pair (U, V) to the list only if gcd(g₀, V) < g₀, and then set g₀ = gcd(g₀, V). Each kept pair at least halves g₀, so the list never has more than ⌈log₂ M⌉ pairs. When g₀ = 1, compute integers c_j and e with Σ c_j V_j + eM = 1 over the kept pairs (extended Euclid, pair by pair). Put d = −Σ c_j U_j mod M, check that dP = Q, and return d. Otherwise go back to step 1 with a fresh seed.

The acceptance decision, the stopping rule and w are functions of S and of the targets R only. In particular, w and its sign are fixed before V is looked at. Choosing the sign after inspecting V would break Lemma 4.6. The descent also sees only S and R. Lemma 4.6 uses exactly this property.

## 4. Proofs for Part I

### 4.1 Hashed factor bases on the whole group

**Lemma 4.1** [C, Bochum Lemma 9; the proof does not use prime order]. Let ρ = τ/s. For every i and every A ∈ G∖{O}, Pr[A ∈ F_i] = ρ. For distinct A, B ∈ G∖{O}, Pr[A, B ∈ F_i] = τ(τ−1)/(s(s−1)) ≤ ρ². Also |F_i| ≤ τ, and the F_i are independent.
*Scope check* [P]. Bochum's proof uses only two facts: enc is injective with values below 2p ≤ s, and (α_i, β_i) is uniform in F_s^* × F_s. Both hold for every curve point. enc is injective because the two ordinates for one x are y and p − y, which have opposite parity, and y = 0 occurs once [BOC, §3.2]. [X] check g confirms injectivity on all 3,190 curves with 5 ≤ p ≤ 31.

### 4.2 Pointwise isolation

For a target R ∈ G and a seed S, let X_R be the number of ordered tuples (A_1, …, A_m) ∈ F_1 × ⋯ × F_m with ΣA_i = R. Put L = nτ/s, so L = nρ.

**Lemma 4.2** [P; the two moment bounds are inside the proof of Bochum Lemma 10; finite form [L]]. Let m ≥ 2. For every R ∈ G,

  μ := E[X_R] satisfies (1 − 1/n) L^m/n ≤ μ ≤ L^m/n, and E[X_R(X_R − 1)] ≤ μ·((L+1)^m − 1)/n.

Consequently Pr[X_R = 1] ≥ μ(1 − (L+1)^m/n). With the threshold τ of step 0, if L* ≥ 10m + 1 and n ≥ 99, then **Pr_S[X_R = 1] ≥ 1/5 for every R ∈ G**. If m = m(b) is chosen with m/L* → 0 (for example m = ⌈(log b)^{1/4}⌉, for which L* = (n/2)^{1/m} grows much faster than m), this lower bound tends to 1/4 as b → ∞, so the lim inf of min_R Pr_S[X_R = 1] is at least 1/4. (This is a bound on the lim inf, not the limit of the probability; the hypothesis m ≥ 2 alone does not give it.)

*Proof.*
1. *Tuples.* Let 𝒯_R be the set of m-tuples of nonidentity points with sum R. Choose A_1, …, A_{m−2} freely (n^{m−2} ways). Of the n choices of A_{m−1}, at most one makes A_m = O. So n^{m−2}(n−1) ≤ |𝒯_R| ≤ n^{m−1}. This uses only that G is a group of order n + 1.
2. *First moment.* By Lemma 4.1 each tuple survives with probability ρ^m, because the slots are independent. So μ = |𝒯_R|ρ^m, which gives both bounds on μ.
3. *Second factorial moment.* E[X(X−1)] is the sum, over ordered pairs (T, T′) of distinct tuples in 𝒯_R, of the probability that both survive. Fix T and the set J of slots where T′ agrees with T, with |J| = j < m. Then T′ has at most n^{m−j−1} choices: choose all but one of the m − j other entries, and the sum forces the last. In a slot in J both tuples need one point, with probability ρ. In a slot outside J they need two distinct points, with probability ≤ ρ² (Lemma 4.1). The slots are independent. So the pair survives with probability ≤ ρ^m·ρ^{m−j}. Summing over T gives the factor μ, and summing over J gives
   E[X(X−1)] ≤ μ Σ_{j=0}^{m−1} C(m, j) n^{m−j−1} ρ^{m−j} = μ((nρ + 1)^m − 1)/n = μ((L+1)^m − 1)/n.
4. *Isolation.* For every nonnegative integer x, 1[x = 1] ≥ x − x(x−1). (Equality holds at x = 0 and x = 1. For x ≥ 2 the right side is −x(x−2) ≤ 0.) Taking expectations gives Pr[X = 1] ≥ μ − E[X(X−1)] ≥ μ(1 − (L+1)^m/n).
5. *Constants.* n/s < 1, because n ≤ p + 2√p < 2p ≤ s for p > 4. Since τ > sL*/n − 1, we get L = nτ/s > L* − n/s > L* − 1, so L* − 1 < L ≤ L*. Put θ = L^m/n ≤ 1/2. Then θ ≥ (1/2)(1 − 1/L*)^m ≥ (1/2)(1 − m/L*) ≥ 0.45 when L* ≥ 10m + 1. Also (L+1)^m/n = θ(1 + 1/L)^m ≤ θ·e^{m/L} ≤ θ·e^{0.1}, since L > L* − 1 ≥ 10m. So Pr[X = 1] ≥ (1 − 1/n)·θ·(1 − θ·e^{0.1}). This is concave in θ and increasing in n, so on θ ∈ [0.45, 0.5] and n ≥ 99 its minimum is at n = 99 and an endpoint: 0.2239 at θ = 0.45 and 0.2214 at θ = 0.5, both > 1/5. If m/L* → 0, then θ → 1/2, so the lower bound tends to (1/2)(1/2) = 1/4. ∎

These constants are checked by hand and by exact rational arithmetic ([X] `constants_check.py`); they are not formalized.

*Lean.* The companion repository proves, for every target R, the finite inequality Pr[X_R = 1] ≥ (1 − 1/n)(L^m/n) − (L^m/n)((L+1)^m/n) (`Eprint3020.SecondMoment.main_B`). Its hypotheses are product seeds, Ω = G∖{0}, m ≥ 2, and the inclusion bounds of Lemma 4.1 (`main_A`, `sol_ge_nonzero`). This is **weaker** than step 4's bound μ(1 − (L+1)^m/n): at μ = L^m/n, which occurs (for example m = 2 and R = O), step 4 gives more by (L^m/n)/n. So the Lean theorem does not imply step 4; step 4 is a paper step. The Lean inequality does suffice for the constant 1/5 on its own: with (L+1)^m/n ≤ θe^{0.1} it gives Pr[X = 1] ≥ (1 − 1/n)θ − θ²e^{0.1}, which is again concave in θ, and is 0.2217 at θ = 0.45 and 0.2187 at θ = 0.5 for n = 99 ([X] `constants_check.py`). The constants, the bound (1 + 1/L)^m ≤ e^{0.1} and the concrete affine hash are not in Lean.

*m ≥ 2 is needed.* At m = 1, X_O = 0 for every seed, because F_1 excludes O.

*Small inputs are outside the lemma.* Take y² = x³ − x over F_5 (n = 7), with m = 2, s = 11 and τ = 2. Over all 12,100 seed pairs, a given nonidentity target is isolated 2,280 times (0.188 < 1/5), and O is isolated 2,632 times (a reviewer's computation). The hypotheses n ≥ 99 and L* ≥ 10m + 1 are therefore needed. The algorithm handles b < b₀ by exhaustive search.

*Remarks.* (i) The bound holds **for each fixed R**. So any average over R is valid, including an average over a small subgroup ⟨P⟩. No "blinding" of the target by random ambient points is needed: each slot compares at most two points, one from each tuple, so pairwise independence within a slot suffices. (ii) The value 3/16 that appears in earlier discussions corresponds to θ = 1/4. The choice θ = 1/2 maximizes θ(1 − θ) and gives 1/4.
 (iii) Bochum's published conclusion, Pr[X > 0] ≥ 2/5, uses a larger threshold and does not give isolation. We use only the two moment bounds from its proof.

### 4.3 The parsimonious decomposition network

**Lemma 4.3** [P from C: Bochum Lemma 2, Lemma 8, Corollaries 1–2, Lemma 11]. Fix S and R. There is a BTN 𝒩(S, R) with the following properties. It has O(mb) edges and maximum degree O(b^{3/4}). It can be constructed in poly(mb) time. Its interface edges carry the words (x_i, y_i), i = 1..m. It encodes **parsimoniously** the language of tuples (A_1, …, A_m) with A_i ∈ F_i and ΣA_i = R. In particular Contract(𝒩(S, R)) = X_R. The implied constants do not depend on m, S, R or E.

*Proof.* Build the chain S_1 = A_1, S_j = S_{j−1} + A_j, S_m = R with the point-addition gadget of [BOC, Corollary 2] (parsimonious, O(b) edges, degree O(b^{3/4})). For each A_i, pin ι_i = 0 and impose the curve equation (the example after Corollary 1). Pin the target word R as a public constant. For each slot, copy the bits of enc(A_i), that is the bit y_i mod 2 and the bits of x_i. Compute H_i(enc(A_i)) mod s with Lemma 8 (parsimonious, with α_i and β_i hard-coded), and check that it is < τ with Lemma 2 (parsimonious). Compose the pieces by shared words ([BOC], "Composing gadgets").

Every auxiliary word is an intermediate result determined by the interface words: the partial sums S_j, the selector bits and inverses of Corollary 2, the quotients of Lemma 8, and the carries of Lemma 2. Corollary 2's proof evaluates the switched expressions unconditionally and forces λ = 0 in the inactive cases, so these words are determined too. Hence each valid tuple has exactly one satisfying extension, and an invalid tuple has none. Bochum's Lemma 11 states the size and degree bounds for the same network. It says there that "uniqueness of auxiliary values is not needed", because it only searches; we need uniqueness, and the components supply it. The full group needs no extra check: Lemma 11 relies on prime order only to skip subgroup checks, and here every factor-base point lies in G by definition. ∎

**Named gap: no wire-level test** [O]. Lemma 4.3 is a paper composition of paper gadgets. Two reviewers traced the zero tests, selectors and quotients and found it sound. But nobody has enumerated the actual gadget network on a small curve and checked Contract(𝒩(S, R)) = X_R for every seed and target. The finite checks in Section 10 test the hash and counting layer (the interface modelled as hash-code bits), not the wires. This is the main untested paper step of Part I.

### 4.4 Witness recovery from parity

**Lemma 4.4** [P; the combinatorial core is [L]]. Let 𝒩 be any BTN with interface edges e_1, …, e_k. Let C(u) be the count with the first |u| interface bits pinned to u [BOC, Lemma 1]. If C(ε) is odd, the following procedure finds an interface word w with C(w) odd, using k parity calls. For i = 1..k, with current prefix u, compute C(u0) mod 2; move to u0 if it is odd, and to u1 otherwise. Any such w is in the encoded language.
*Proof.* The pinned satisfying assignments of u split by the next bit, so C(u) = C(u0) + C(u1) [BOC, (2)]. If C(u) is odd, exactly one child is odd, and the rule picks it: if C(u0) is even, then C(u1) ≡ C(u) − C(u0) ≡ 1. By induction C(w) is odd for the final w. So C(w) ≥ 1, w extends to a satisfying assignment, and w is in the language. Pinning changes one predicate per bit and keeps the edges and the degree [BOC, Lemma 1]. ∎

*Lean.* `Eprint3020.ParityDescent.descend_mem` proves the core: a greedy descent that queries only child parities ends inside any finite set of bit-vectors of odd size. Gadget parsimony and engine cost are not in Lean.

Parsimony is not needed for the descent itself. It is needed only to make the root count equal to X_R, so that X_R = 1 gives an odd root. With Lemma 4.3, the descent succeeds on every target with X_R odd, and in particular on every target with X_R = 1. Free auxiliary bits would break this: one free bit doubles every count and makes every root even.

The pinned networks have e = Θ(mb) edges. The 2mb coordinate interface edges give the lower bound, which the degree condition O(e^{9/10}) needs. Their degree is O(b^{3/4}) = O(e^{9/10}). So each (H-par) call costs 2^{O(mb/√log b)}, since log(mb) = Θ(log b) for m ≤ ⌈(log b)^{1/4}⌉. An attempt uses 1 call when the root is even and k + 1 calls when it is odd, with k = 2mb coordinate bits. That is O(mb) calls.

### 4.5 Integer dependency: ambient points cancel exactly

**Lemma 4.5** [P; the cancellation identity is [L]]. Let A be an (N+1) × N matrix with entries in {0, 1} and exactly m ones per row. There is a nonzero integer vector w with wᵀA = 0 and gcd of entries 1, whose entries have O(N log m) bits. It can be computed in poly(N, b) bit operations. For the accepted rows of step 2, Σ_j w_j R_j = O, and hence UP + VQ = O with U = Σ w_j u_j and V = Σ w_j v_j.
*Proof.* The rows are N + 1 vectors in Q^N, so they are linearly dependent. Choose a minimal dependent set of k rows; its rank is k − 1. A kernel vector of the transpose of that k-row submatrix is given by signed (k−1)-minors (Cramer). Each row has Euclidean norm √m, so by Hadamard's inequality each minor has absolute value ≤ m^{(k−1)/2}. Divide by the gcd of the entries. Fraction-free elimination [BAR] finds such a vector with O(N³) arithmetic operations on integers of O(N log m) bits. That is N^{O(1)} bit operations even with schoolbook arithmetic.
For the cancellation: R_j = Σ_i A_{j,i}·(column point i) in G, so Σ_j w_j R_j = Σ_{(i,B)} (wᵀA)_{(i,B)}·B = O. This is a sum over factor-base columns whose integer coefficients are all zero. Also Σ_j w_j R_j = Σ_j w_j(u_j P + v_j Q) = UP + VQ. Reducing U and V modulo M is harmless, because MG = O. ∎

*Lean.* `Eprint3020.Bezout.dependency_cancels` proves the cancellation in any additive commutative group. The factor-base points need not lie in ⟨P⟩.

*Why integers.* A dependency computed over F_r for r = ord(P), as in [BOC, §3.4], cancels only the ⟨P⟩-component of each column. Factor-base points outside ⟨P⟩ can then leave a residue. This is the "ambient cancellation" issue of [KAA, v2, §6.1]. An exact integer dependency cancels every column in G. A dependency modulo M would also cancel, since MB = O for every B; the integer route avoids linear algebra over the unfactored ring Z/M. Small example: in Z/12 × Z/2 with P = (2, 0) and Q = 5P, four rows with summands outside ⟨P⟩ give the dependency (1, −1, −1, 1), then (U, V) = (2, 2) and (3, 3), and finally d ≡ 5 mod 6 [X, check e].

*Cost.* N^{O(1)} poly(b) = 2^{O(b/m) + O(log b)}. Sparse or modular methods reduce the constant; the rate does not need them.

### 4.6 The coefficient V is uniform

**Lemma 4.6** [P; the last step is [L]]. Condition on the seed and on the full sequence of targets R_1, R_2, … of a trial. Then the scalars v_j are independent and uniform modulo M. On a successful trial, V = wᵀv mod M is uniform modulo M.
*Proof.* For one attempt, R = uP + vQ = (u + d₀v)P. Fix v₀ and k. Then the number of u mod M with u + d₀v₀ ≡ k (mod r) is M/r. So Pr[R = kP, v = v₀] = (1/r)(1/M), which means that R and v are independent and v is uniform. Attempts are independent. The acceptance decisions, the stopping time, the accepted index set and w are functions of S and of the targets only (Section 3.1). So, conditional on these, the accepted v_j are still independent and uniform. The map (Z/M)^{N+1} → Z/M, v ↦ wᵀv, is a surjective homomorphism, because gcd(w_1, …, w_{N+1}, M) = 1 (w is primitive). The image of the uniform distribution under a surjective homomorphism is uniform. ∎

*Lean.* `Eprint3020.Bezout.primitive_form_surjective` and `primitive_form_fiber_card` prove the last step: for primitive w, v ↦ wᵀv is onto Z/M and all fibres have size M^n/M. The conditional independence after row acceptance is paper-only.

This replaces Bochum's Lemma 12, which proves V ≠ 0 with probability 1 − 1/r over F_r.

### 4.7 Bézout combination

**Lemma 4.7** [P; the combination identity is [L]]. Let V_1 and V_2 be independent and uniform modulo M. Then Pr[gcd(V_1, V_2, M) = 1] = ∏_{ℓ | M prime}(1 − ℓ^{−2}) ≥ ∏_ℓ (1 − ℓ^{−2}) = 6/π². If Σ c_j V_j + eM = 1 and U_j P + V_j Q = O for each j, then d = −Σ c_j U_j satisfies dP = Q.
*Proof.* By the Chinese remainder theorem, the residues of (V_1, V_2) modulo the prime powers ℓ^{v_ℓ(M)} are independent and uniform. For each prime ℓ | M, ℓ divides both V_1 and V_2 with probability ℓ^{−2}, independently across ℓ. This gives the product, and ∏_{all ℓ}(1 − ℓ^{−2}) = 1/ζ(2) = 6/π². For the second part: Σ c_j(U_j P + V_j Q) = O, and (Σ c_j V_j)Q = (1 − eM)Q = Q, since MQ = O. So (Σ c_j U_j)P + Q = O. ∎

*Lean.* `Eprint3020.Bezout.bezout_combine` proves the two-relation form with explicit Bézout coefficients. The probability 6/π² is paper-only.

*Number of successful trials.* Successful trials give independent uniform V_j (Lemma 4.6, with fresh coins per trial). Let t₀ be the number of successful trials until gcd(V_1, …, V_t, M) = 1. For t ≥ 2, Pr[t₀ > t] ≤ Σ_{ℓ | M} ℓ^{−t} ≤ 2^{−(t−2)} Σ_ℓ ℓ^{−2} < 0.4523·2^{−(t−2)}, using the prime zeta value Σ_ℓ ℓ^{−2} = 0.45224…. So E[t₀] ≤ 2 + 2(0.4523) < 3.

### 4.8 Cost and success probability

**Lemma 4.8** [P]. Let b ≥ b₀ and fix the prime s of step 0 (any prime in [2p, 4p]). Then, conditional on s:
- (i) a trial succeeds with probability ≥ 3/40;
- (ii) in the worst case over its coins, a trial makes at most T = 40(N + 1) attempts and at most T(2mb + 1) engine calls, with N ≤ mτ = 2^{b/m + O(log b)};
- (iii) the *expected* number of bit operations of a trial, excluding engine calls, is 2^{O(b/m) + O(log b)} (the integer elimination of Lemma 4.5 dominates), and each engine call costs 2^{O(mb/√log b)}.

The bounds in (ii) and (iii) do not depend on s. Bit operations are bounded only in expectation, because the modular square roots and the rejection samplers can repeat any number of times.
*Proof.*
- *Good seeds.* For a fixed seed, let f be the fraction of R ∈ ⟨P⟩ with X_R = 1. Lemma 4.2 holds for every R, so E_S[f] ≥ γ := 1/5. Call the seed good if f ≥ γ/2. Since f ≤ 1, γ ≤ γ/2 + Pr[good], so Pr[good] ≥ γ/2 = 1/10.
- *Targets.* R is uniform in ⟨P⟩ (proof of Lemma 4.6). For a good seed, each attempt is accepted with probability ≥ 1/10: every R with X_R = 1 is accepted by Lemma 4.4, and the direct check passes on a valid tuple. The expected number of attempts for N + 1 acceptances is ≤ 10(N + 1). By Markov's inequality, T = 40(N + 1) attempts suffice with probability ≥ 3/4.
- *Trial success.* Pr[the trial yields a pair (U, V)] ≥ (1/10)(3/4) = 3/40. A pair always exists once N + 1 rows are accepted (Lemma 4.5), so there is no further loss.
- *Uniformity in s.* The bounds above use only s ≥ 2p (so L ≤ L* and n/s < 1, Lemma 4.2) and s ≤ 4p (so N ≤ mτ ≤ m(s/n)L* + m ≤ m(4p/n)L* + m = 2^{b/m + O(log b)}). Both hold for every admissible s.
- *Cost of a trial.* The number of attempts is at most T and the number of engine calls at most T(2mb + 1), surely. Enumeration takes mτ modular square roots, each in expected poly(b) bit operations (deterministic under GRH; Section 8.1). Each attempt draws u and v by rejection sampling (expected O(1) draws) and costs expected poly(b) plus at most 2mb + 1 engine calls of cost 2^{O(mb/√log b)} each. The dependency costs 2^{O(b/m) + O(log b)} bit operations, surely.
- *Total.* Condition on s. Given s, the trials are independent and identically distributed, and whether trial i + 1 runs is decided by trials 1..i only. So Wald's identity gives E[total trial cost | s] = E[number of trials | s]·E[cost of one trial | s], even though a trial's cost and its V may be correlated. The expected number of trials given s is ≤ (40/3)·E[t₀] < 40 (Lemma 4.7, with the success bound (i)). Since the per-trial bounds are uniform in s, averaging over s gives the same bound. The one-time cost (Schoof, and the prime s by rejection sampling) is expected poly(b). So the expected time is 2^{O(b/m + mb/√log b + log b)}, which is 2^{O(b/(log b)^{1/4})} at m = ⌈(log b)^{1/4}⌉. There is no worst-case bound on the number of trials or on the total bit operations: the algorithm is Las Vegas.
- *Space.* The matrix has N + 1 rows with m nonzeros each, w has N + 1 entries of O(N log m) bits, and step 4 keeps at most ⌈log₂ M⌉ pairs: 2^{O(b/m)} bits in all, reused across trials. (H-par) promises time only, so we charge each engine call its time bound as a space bound, 2^{O(mb/√log b)}. Both are 2^{O(b/(log b)^{1/4})}, in the worst case. ∎


*Proof of Theorem 3.1(a).* Step 4 checks dP = Q before returning, so a returned d is always correct. Lemmas 4.2–4.8 give termination within the stated expected time. ∎

## 5. Anthropic's engine alone (Theorem 3.1(b))

### 5.1 What (E) asks of a network

*Notation.* In this section P̂ is Anthropic's capacity parameter (written P in [ANT]), not a curve point, and τ is Anthropic's evaluation cost, not the hash threshold of Section 3.1.

[C] Anthropic [ANT], Definition 2: a *network on J with parameters P̂, B, τ* has three parts. Each node a has a set S_a of settings, encoded as bit strings of one length P̂_a ≤ P̂, and a weight W_a : S_a → Z. Each pair {a, b} has a function Ψ_{a,b} that factors through c_{a,b} bits. These must satisfy: (i) Σ_b c_{a,b} ≤ P̂ for every a; (ii) all values are below 2^B in absolute value; (iii) every value can be computed in τ operations. The value of the network is Z = Σ_z ∏_a W_a(z_a) ∏_{a,b} Ψ_{a,b}(z_a, z_b), and its total is U = 2Σ c_{a,b}. An equality test of c-bit strings factors through c bits (Definition 1, Observation (b)).

[C] Kaarelson [KAA, v2] calls Anthropic's Lemma 8 the *Engine Lemma* and its Theorem A (a), (b) the *Engine Theorem*. His Hypothesis (E) reads: "The Engine Lemma and parts (a) and (b) of the Engine Theorem hold as stated, and pieces with some fixed parameters (ρ, c), ρ < 1, exist". The engine returns the value Z as an exact integer.

[C] Kaarelson's Proposition 7.2 turns (E) into a cost for one count. From (N), its proof uses only this: for every g ≥ 1 with g⁴ ≤ L, a network on [g] whose value is the wanted count, with U ≤ c₁mL, gP̂ ≤ c₂mL, B = 1 and log₂ τ ≤ L^{1−δ}, all output in time 2^{L^{1−δ}}, with constants independent of m. It takes K = K_ℓ, the largest Engine-Theorem level with K_ℓ ≤ (L/81)^{1/32}, and g = 3K⁸ (Lemma 8, case (i)). It concludes log₂ T_eng ≤ (a⋆ + ε) mL (log₂ L)^{−α′}, uniformly for 2 ≤ m ≤ L. (Kaarelson's L is ⌈log₂ p⌉, our b.)

### 5.2 Compiling a BTN into (E)'s model

**Lemma 5.1** [P; the balancing rule is Kaarelson's Proposition 3.6]. Let 𝒩 be a BTN from a uniform family with polynomial description (as in Lemma 4.3), with e ≥ 1 edges, maximum degree Δ, poly(e) vertices, and 0/1 predicates computable in time t = poly(e). Evaluate the isolated vertices (scalar predicates) in preprocessing, at cost poly(e)·t: if one of them is 0, the count is 0; otherwise drop them. Then for every 1 ≤ g ≤ poly(e) there is a network on [g] (Anthropic's Definition 2) with value Contract(𝒩), U ≤ 2e, the integer P̂ = ⌊2e/g⌋ + Δ ≥ 1 (so gP̂ ≤ 2e + gΔ), B = 1 and τ = O(e·t + e). It can be constructed in poly(e) time.
*Proof.* Order the vertices of 𝒩. Give vertex v the weight deg(v), so the total weight is 2e. Put v in cluster min{⌊g·acc(v)/(2e)⌋, g − 1}, where acc(v) is the total weight of the vertices before v. (Empty clusters are allowed in [ANT].) Then each cluster has weight < 2e/g + Δ.
The settings of cluster a consist of one bit for each edge with both ends in a and one bit for each port of an edge that leaves a. So P̂_a ≤ weight(a). Put W_a(z_a) = the product of the predicates of the vertices in a, read from these bits. For a ≠ b, Ψ_{a,b} tests equality of the two copies of each edge between a and b. Definition 2 also asks for evaluators of the factor functions. Take f_{a,b}(z_a, θ) = [ports_{a,b}(z_a) = θ]: the indicator that the bits of z_a on the edges to b, in a fixed edge order shared by both ends, equal θ ∈ {0,1}^{c_{a,b}}. Then Ψ_{a,b}(z_a, z_b) = Σ_θ f_{a,b}(z_a, θ) f_{b,a}(z_b, θ). So Ψ_{a,b} factors through c_{a,b} bits, where c_{a,b} is the number of edges between a and b. (For c_{a,b} = 0, θ is the empty string and Ψ = 1.)
Then Σ_b c_{a,b} ≤ weight(a) ≤ P̂, and U = 2·(number of crossing edges) ≤ 2e. All values are 0 or 1, so B = 1. A setting is any bit string of length P̂_a, so membership is trivial. Each value needs at most e predicate evaluations. In the sum over settings, the Ψ's force the copies to be equal. So the settings that contribute correspond one-to-one to edge assignments of 𝒩, and the product of the W's is 1 exactly on satisfying assignments. Hence Z = Contract(𝒩). ∎

Pinning interface bits (Lemma 4.4) changes only predicates, so the pinned networks compile in the same way.

### 5.3 Theorem 3.1(b)

**Proposition 5.2** [P, given (H-E)]. Let 2 ≤ m ≤ ⌈(log b)^{1/4}⌉ and b ≥ b₀. Then the count Contract(𝒩(S, R)), pinned at any prefix, can be computed under (E) in time 2^{O(mb(log b)^{−α′})}, which is 2^{O(mb/√log b)} at α′ = 1/2. The constants do not depend on m, S, R or E.
*Proof.* 𝒩 has e = O(mb) edges and Δ = O(b^{3/4}) (Lemma 4.3), and its predicates are polynomial-time. Apply Lemma 5.1 with g = 3K⁸, where K is the largest level K_ℓ with K_ℓ ≤ (b/81)^{1/32}. Then g⁴ ≤ b, so gΔ = O(b^{1/4}·b^{3/4}) = O(b), and gP̂ ≤ 2e + gΔ = O(mb). Also U ≤ 2e = O(mb), B = 1 and log₂ τ = O(log b). These are the inputs that the proof of Kaarelson's Proposition 7.2 takes from (N), with mL replaced by mb and with other absolute constants. Anthropic's Lemma 8, case (i) (g = 3K⁸, ζ = 1/(2K)), has no pairwise restriction on c_{a,b}; that restriction belongs to case (ii), which we do not use. That proof then gives log₂ T ≤ (a + ε) mb (log₂ b)^{−α′} for an absolute a. The engine counts word operations on words of O(log T) bits (Anthropic's Conventions). Converting to bit operations costs a poly(mb) factor, which the bound absorbs. ∎

*Proof of Theorem 3.1(b).* Run the algorithm of Section 3.1. Answer each parity call with one (E) count reduced mod 2, or use the one-call decoder of Section 6, since (E) returns exact integers. Proposition 5.2 replaces the (H-par) cost in Lemma 4.8. Every other step is unchanged. ∎

**What "does not use (N)" means, and does not mean.** Kaarelson's (N) is his Proposition N with Lemma 7.1. He proves (N) on paper and lists it as a hypothesis of Theorem 7 to keep his paper proofs apart from his Lean proofs [KAA, v2, §7]. Route 5.3 does not use his network, so it does not use (N). In place of (N) it uses Bochum's gadget lemmas and Lemma 5.1, and these are paper proofs too. So route 5.3 is a different, self-contained network argument for the same statement. **It is not a gain in formal status.** Kaarelson's x-prefix network has Lean proofs of its value and size for each fixed m; Bochum's gadgets have none. Route 5.3 uses neither Kaarelson's coverage theorem (his Theorem 3) nor a factorization of M: coverage comes from Lemma 4.2, and extraction from Lemmas 4.5–4.7.

### 5.4 The Kaarelson route

One can instead keep Kaarelson's Theorem 7 and its random-isomorphic-model and relation-lattice wrapper, and discharge (N) by building his network from m series copies of a fixed addition tile. Three repairs are needed. [O] We record them; we have not written the tile out gate by gate.

1. **Count the right objects** [C: KAA v2, Definition 3.1]. Kaarelson's oracle counts *generic* decompositions G(R, π). In these, S₁ = A₁; every S_{k−1} is affine with x(S_{k−1}) ≠ x(A_k); the x-coordinates lie in [0, B_x) with B_x = ⌈p^{1/m}⌉; and the labels are σ = x₁s₁ ∥ ⋯ ∥ x_m s_m ∥ y₁ ∥ ⋯ ∥ y_m with sign bits s_i = [y_i > (p−1)/2]. A full addition gadget also counts other tuples (doublings, partial sums at O). So the tile must add the genericity, range and sign checks, each with O(b) edges of parsimonious arithmetic.
2. **Bound gP̂ by clustering** [P: Lemma 5.1]. With e = O(mb) and Δ = O(b^{3/4}), every g with g⁴ ≤ b gives gP̂ ≤ 2e + gΔ = O(mb), U ≤ 2e, B = 1 and log τ = O(log b).
3. **Use Proposition 7.2's parameters** [C]. Then Theorem 7's accounting applies as written.

*Why independent slot hashes matter for parity* [P]. Suppose all slots share one box. Swapping two summands then pairs up the ordered decompositions with distinct summands. For m = 2, every generic ordered decomposition has A₁ ≠ A₂, because genericity excludes doubling. So the unpinned count is always even, and a parity engine sees nothing. Bochum's independent slot hashes break this symmetry, which is why Lemma 4.2 can give an odd count.

## 6. Exact counts: one call per target (Theorem 3.1(c))

**Lemma 6.1** [P]. Let κ = ⌈log₂ τ⌉ and k = mκ. For a tuple in F_1 × ⋯ × F_m, let I be the integer whose i-th κ-bit field is t_i = H_i(enc(A_i)) < τ. The fields of I are the low κ bits of the existing hash words; the check t_i < τ forces their high bits to 0. Add to 𝒩(S, R) a free k-bit word z ∈ {0,1}^k and a parsimonious comparison z ≤ I, built on (k+1)-bit words as follows. Extend z and I by a top bit pinned to 0, giving (0, z) and (0, I). Compute I′ = (0, I) + 1 with the (k+1)-bit addition of [BOC, Lemma 2]; it cannot overflow, since I ≤ 2^k − 1 gives I′ ≤ 2^k. Check (0, z) < I′ with the comparison of [BOC, Lemma 2]. (Lemma 2 lists x < y and addition; O(k) edges, constant degree; both are parsimonious, so the carries are determined.) Call the result 𝒩⁺(S, R). Then Contract(𝒩⁺) = Σ_{T ∈ 𝒯_R ∩ ∏F_i} (I(T) + 1). In particular, if X_R = 1 with tuple T, then Contract(𝒩⁺) − 1 = I(T).
*Proof.* 𝒩 is parsimonious (Lemma 4.3). For a fixed tuple, the word z has exactly I(T) + 1 values with z ≤ I(T), and each has one comparison extension. ∎

**Decoding** [P]. Given C = Contract(𝒩⁺), or only C mod 2^k, put I = (C − 1) mod 2^k. Split I into fields t_i and check t_i < τ. Recover enc(A_i) = α_i^{-1}(t_i − β_i) mod s (H_i is injective on [0, 2p)) and check enc < 2p. Recover x and y, with one square root each. Check A_i ∈ E(F_p) and ΣA_i = R. Accept only if all checks pass. If X_R = 1, the checks pass. If X_R ≥ 2, the decoded word may be anything. It can even be a valid decomposition, which is then accepted: in the toy run of Section 10, 45,448 of the 361,552 multi-witness cases decode to a valid tuple. An accepted tuple is always a valid decomposition, so correctness is never at risk. Acceptance is a function of (S, R), so Lemmas 4.6–4.8 apply unchanged, and Lemma 4.2 still gives acceptance probability ≥ 1/10 on good seeds.

**Precision needed** [P]. When X_R = 1, C = I + 1 with 0 ≤ I < 2^k, so (C − 1) mod 2^k = I. The count **modulo 2^k** therefore suffices; for example, I = 2^k − 1 gives C ≡ 0 and still decodes. In D.1's terms this is root precision P₀ = k, well inside D.1's range P₀ ≤ Cs. The full exact count is not needed. Here k = mκ = m⌈log₂ τ⌉ = b + O(m) for the chosen τ.


**The trade-off** [P]. With answers modulo 2^j, ⌈k/j⌉ calls per target suffice. For the q-th call, replace z ≤ I by z ≤ ⌊I/2^{jq}⌋; the shifted word is a set of existing wires. Under isolation the count is ⌊I/2^{jq}⌋ + 1. Take it modulo 2^j and subtract 1 modulo 2^j: this is the q-th j-bit block of I. Assemble the blocks and verify as above. At j = 1 this is a non-adaptive parity decoder with k = Θ(b) calls per target. That is fewer than the Θ(mb) of Lemma 4.4, because the hash code has b + O(m) bits while the coordinate descent runs over 2mb coordinate bits.

**A query lower bound, in a stated model** [P]. In this model, the decoder fixes the networks it queries in advance (or adaptively from earlier answers), and its output tuple is a function of the answers alone, not of R or of other local computation. Summing Lemma 4.2 over all R ∈ G gives E_S[#{R : X_R = 1}] ≥ M/5, so some seed isolates at least M/5 targets. Their tuples are distinct, because a tuple determines its sum. So a decoder in this model must distinguish at least M/5 outputs. With t answers of j bits it has at most 2^{tj} transcripts, so t ≥ log₂(M/5)/j = (b − O(1))/j. For a decoder that also uses R, the network, or unrestricted local computation, this remark proves nothing.

**Cost** [P]. The comparator adds O(k) = O(b + m) edges, so each call still costs 2^{O(mb/√log b)}. The number of calls per attempted target falls from O(mb) to 1. Enumeration and elimination are unchanged, so the exponent is unchanged. This saves engine calls. We do not claim a wall-clock speed-up of the single, larger contraction.

*Proof of Theorem 3.1(c).* Use the decoder in place of Lemma 4.4. The rest is Section 4. ∎

---

# Part II. A deterministic reduction for every curve and every cofactor

## 7. The anchored extension of ePrint 2026/3020

ePrint 2026/3020 [LZR] proves, assuming the Cauchy–Hermite contraction construction of [OAI, Appendix D], a deterministic algorithm with worst-case time 2^{O(b/√log log b)} for two problems: discrete logarithms on prime-order curves with a generator P, and discrete logarithms in F_p^*. Its Stage I (Theorem 3.1 of [LZR]) builds deterministic factor bases F_1, …, F_m with |F_1 + ⋯ + F_m| ≥ (7/8)|G|, and it finds a 2m-term decomposition of any target. Its Stage II (Section 4 of [LZR]) solves for labels y ∈ (Z/M_lab)^N of the factor-base elements by fixed-shift congruences, a nonnegative filter polynomial, counted violations, and lattice-coset cuts. We describe only what changes.

**Notation from [LZR, §4].** The list A_1, …, A_N (N = N₀ + 2) concatenates F_1, …, F_m as disjoint coordinate blocks (N₀ coordinates), followed by coordinate N₀+1 holding P and N₀+2 holding Q. A *tuple* X = (X_{1,1}, X_{1,2}, …, X_{m,1}, X_{m,2}) ∈ ∏_i (F_i × F_i) has the multiplicity vector cnt(X) ∈ Z^N_{≥0} (support in the first N₀ coordinates, ‖cnt(X)‖₁ = w = 2m) and the value val(X) = Σ_i (X_{i,1} + X_{i,2}) ∈ G. For labels y, each y_j is lifted to {0, …, M_lab − 1}, and Λ_y(X) = Σ_j cnt(X)_j y_j ∈ Z. U(j) is a fixed tuple with value A_j. For a filter polynomial Q with Q ≥ 0 on the range of Λ_y(Y) − Λ_y(X), the *violation count* is Z_Q = Σ Q(Λ_y(Y) − Λ_y(X)) over all pairs (X, Y) with val(Y) = val(X) + P.

**Stage I on the ambient group** [C + P]. Section 3 of [LZR] is stated for "G … either E(F_p) … or F_p^*", with g_ord from Schoof, and its Proposition 3.3 already applies it to a group of composite order. We checked that no step of Lemma 3.2 or of the 7/8 coverage uses prime order or cyclicity. Parity-class injectivity holds for every curve, (3.4) uses only the group law, and the coverage step is a pigeonhole argument valid in any finite abelian group. The only prime-order statement in Section 3 is Remark 3.4, which the paper calls optional. So Stage I, run on G = E(F_p), gives D = F_1 + ⋯ + F_m with |D| ≥ (7/8)|G|, hence D + D = G, and writes every point as the value of a tuple. [L] for the finite core: `Eprint3020.Coverage.coverage_tuples` and `lemma_3_2` prove the 373/336 moment bound, strict 7/8 coverage and the 2m-term decomposition, from the hash hypotheses. The concrete affine hash and the deterministic seed search (which uses the engine) are not in Lean.

**What breaks in Stage II when ⟨P⟩ ≠ G** [P]. The paper sets G = ⟨P⟩ with M_lab = r and seeks λ with [λ_j]P = A_j. If ⟨P⟩ ≠ E(F_p), then λ_j does not exist for A_j ∉ ⟨P⟩. The paper's termination test ([x_{0,j}]P = A_j for **all** j) can then never pass, and its argument "x₀ ≠ λ, so Z_Q > 0" (p. 18) loses its basis. Two naive choices fail. M_lab = M with right-hand side 1 is infeasible whenever r < M, since a solution would give f([r]P) = f(O) + r ≢ f(O). M_lab = r with right-hand side 1 needs a homomorphism ψ: G → Z/r with ψ(P) = 1, which exists exactly when ⟨P⟩ is a direct summand (Theorem 7.5).

### 7.1 The modified algorithm

The input is a prime p > 3, a curve in short Weierstrass form (as in Section 1; [LZR, proof of Theorem 1.1] converts general Weierstrass input), P and Q.

0. **Small inputs.** If b < b₀ (the constant of Remark 7.8, below which [LZR]'s own proof sums the original network directly), solve the instance by exhaustive deterministic search. This costs a constant depending only on b₀. That constant is astronomically large (b₀ itself is beyond any physical scale; see Remark 7.8), so step 0 is a valid O-constant and not a practical algorithm for small b.
1. **Order and anchor.** Compute M = |E(F_p)| by Schoof [SCH]. Factor M deterministically by Proposition 2.6 of [LZR] (from D.1), in 2^{O(b/√log b)}. (Rudich–Rousseau [RR] give an unconditional alternative, but only with the qualitative bound p^{o(1)}, which does not keep the stated time bound.) Compute r = ord(P) from the factorization and set c = M/r. (We call c the cofactor of ⟨P⟩.)
2. **Stage I** unchanged, on the ambient group G = E(F_p).
3. **Stage II** with these changes:
   - **Modulus:** M_lab = M.
   - **(4.1′):** y_{N₀+1} ≡ c, and y_j ≡ Λ_y(U(j)) for 1 ≤ j ≤ N. Together these pin Λ_y(U(N₀+1)) ≡ c, so P never needs to be a factor-base element.
   - **(4.2′):** Λ_y(Y) − Λ_y(X) ≡ c (mod M) for all tuples X, Y with val(Y) = val(X) + P.
   - **Filter:** Q_c(X) = ∏_{j=−w}^{w}(X − c − jM)² with w = 2m, of degree d_filt = 4w + 2 = 8m + 2 as in the paper, with its Newton coefficients recomputed (Lemma 7.4).
   - Lemma 4.4 of [LZR] (the coset update) is unchanged. It already allows any right-hand side and composite moduli; the paper uses it with M_lab = p − 1.
4. **Loop.** For the current representative y, let ȳ = y_{N₀+2} mod M ∈ {0, …, M − 1}. If c | ȳ and [ȳ/c]P = Q, return ȳ/c mod r. Otherwise, if Z_{Q_c} = 0, output "Q ∉ ⟨P⟩". Otherwise, extract a violated pair (X*, Y*) by pinning coordinate bits with [LZR, Theorem 4.3], and cut with the congruence (cnt(Y*) − cnt(X*))ᵀy ≡ c (mod M) by [LZR, Lemma 4.4(b)]. The termination test reads **only** the coordinate of Q.

With c = 1 and M = r, and with the paper's all-coordinate termination test, this is exactly the paper's algorithm.

**Theorem 7.1** [P, conditional on the premise of [LZR, Theorem 1.1] and on the correctness of [LZR]'s own proofs]. For every prime p > 3, every nonsingular E/F_p, every P ∈ E(F_p) and every Q ∈ E(F_p), the modified algorithm decides deterministically whether Q ∈ ⟨P⟩. If Q ∈ ⟨P⟩, it outputs the unique x ∈ {0, …, r − 1} with xP = Q. It uses no random bits, and its worst-case time is 2^{O(b/√log log b)}, as in [LZR]. The bound is asymptotic: the implied constant is inexplicit and enormous, and for b < b₀ it covers the constant cost of step 0 (Remark 7.8).

The proof is Propositions 7.2–7.3 and Lemma 7.4 below, plus the cost accounting: the loop takes at most ⌈N log₂ M⌉ = O(Nb) rounds, as on p. 18 of [LZR], and Lemma 7.4 shows that each round meets the hypotheses of [LZR, Theorem 4.3] with the same graph and the same parameters up to constants.

**Proposition 7.2** (a fixed solution always exists) [P; no engine]. For any finite abelian G and any P ∈ G there is y* that satisfies every (4.1′) and every (4.2′). Hence y* also satisfies every cut derived from a violated instance of (4.2′).
*Proof.* Extend the character P ↦ 1/r + Z of ⟨P⟩ to a character χ: G → Q/Z; the extension exists because Q/Z is divisible. Since MG = 0, χ takes values in (1/M)Z/Z. Set ψ(g) = k mod M when χ(g) = k/M + Z. Then ψ: G → Z/M is a homomorphism with ψ(P) = (M/r)·1 = c. Put y*_j = ψ(A_j). Then Λ_{y*}(X) ≡ ψ(val(X)) for every tuple X. So (4.1′) holds, because ψ(P) = c, and (4.2′) holds, because ψ(val(X) + P) − ψ(val(X)) = c. ∎

**Proposition 7.3** (every solution gives the logarithm) [P; no engine; the paper's cyclic form is [L]]. Assume every g ∈ G is the value of some tuple (true after Stage I). Let y satisfy all of (4.1′) and (4.2′). Then for every t, Λ_y of any tuple with value tP is ≡ tc (mod M). In particular, if Q = tP, then ȳ = y_{N₀+2} mod M satisfies ȳ ≡ tc (mod M), so c | ȳ and ȳ/c ≡ t (mod r).
*Proof.* If val(X) = val(X′) = g, choose a tuple Y with val(Y) = g + P. Then (4.2′) gives Λ_y(X) ≡ Λ_y(Y) − c ≡ Λ_y(X′) (mod M). So f(g) := Λ_y(X) mod M is well defined on G, and f(g + P) ≡ f(g) + c. Since U(N₀+1) has value P, (4.1′) gives f(P) ≡ c. As f(P) = f(O + P) ≡ f(O) + c, we get f(O) ≡ 0, and by induction f(tP) ≡ tc (mod M) for all t ≥ 0. These are r distinct residues, all multiples of c. Finally, (4.1′) gives y_{N₀+2} ≡ Λ_y(U(N₀+2)) = f(Q). Since c | M, c | ȳ exactly when ȳ ≡ 0 (mod c), and ȳ/c ≡ t (mod r). ∎

*Lean.* `Eprint3020.FixedShift.prop_4_1` and `abstract_soundness` prove the paper's cyclic form (G = ⟨P⟩, ord P = M, right-hand side 1, coverage as a hypothesis). The anchored form above, with M_lab = M and right-hand side c on an ambient group, is paper-only.

*Correctness of the loop.* By Proposition 7.2, y* survives every cut, so the candidate coset is never empty. By [LZR, Lemma 4.4(b)] every cut at least halves the coset, which starts with at most M^N elements, so the loop ends within ⌈N log₂ M⌉ cuts. If Q ∈ ⟨P⟩ and Z_{Q_c} = 0, the current representative satisfies all of (4.2′) (Lemma 7.4), and by Proposition 7.3 the verification passes. So a failed verification together with Z_{Q_c} = 0 certifies Q ∉ ⟨P⟩. *Lean* for the coset algebra: `Eprint3020.CosetUpdate.lemma_4_4_a`, `lemma_4_4_b` and `update_eq_coset` prove the cardinality formula, the halving and the kernel-coset form for any modulus M. The HNF computation and its bit cost are not in Lean.

**Lemma 7.4** (filter and precision) [P; X]. Let w = 2m and d_filt = 4w + 2.
- (a) *Roots.* Let d = Λ_y(Y) − Λ_y(X), so d ∈ [−w(M−1), w(M−1)]. Then Q_c(d) ≥ 0, and Q_c(d) = 0 exactly when d ≡ c (mod M).
- (b) *Precision.* Let k be the lookup-address width of [LZR, (4.6)] and put P₀′ = 2 + 4mk + ⌈d_filt·log₂((2w+1)M)⌉. Then 0 ≤ Z_{Q_c}(π) ≤ Z_{Q_c} ≤ 2^{P₀′ − 2} < 2^{P₀′} for every pinned prefix π, so Z_{Q_c} (and every prefix sum) is recovered exactly from its residue modulo 2^{P₀′}.
- (c) *Theorem 4.3 applies.* Run [LZR]'s separator network N_y with modulus M, labels y lifted to [0, M), ring B_{P₀′,ℓ} with ℓ = d_filt + 1 = 8m + 3, and the Newton coefficients of Q_c, c_j = Σ_{t=0}^{j} (−1)^{j−t} C(j, t) Q_c(t), in place of those of Q. The graph, the 4m lookup vertices and their arities, the boundary vertices and the core degree are those of [LZR, §4.2] unchanged. P₀′ = Θ(mb). Since [LZR, Theorem 4.3] *defines* its budget as S = e_net + P₀ + 4m(b + 1), taking P₀ = P₀′ gives P₀′ ≤ S exactly, and S = Θ(mb). The lookup entries (4.7) are binomial coefficients C(±y, j) with 0 ≤ y < M and j ≤ d_filt, and the c_j are integers of poly(mb) bits, so primitive entries evaluate in poly(S + 𝓛) time and space. The filter Σ_j c_j Z_j mod 2^{P₀′} is evaluated after the contraction, in poly(S) bit operations. So each contraction meets the hypotheses of [LZR, Theorem 4.3], and [LZR, Lemma 4.2]'s argument gives Σ_j c_j Z_j mod 2^{P₀′} = Z_{Q_c} (or Z_{Q_c}(π)).

*Proof.* (a) Q_c is a product of squares, so Q_c ≥ 0. Suppose d ≡ c, so d = c + jM with 1 ≤ c ≤ M. From below, jM ≥ −w(M−1) − c ≥ −(w+1)M + w > −(w+1)M, so j ≥ −w. From above, jM ≤ w(M−1) − c < wM, so j ≤ w. So d is a root, and roots are ≡ c by construction.
(b) Each |F_i| ≤ 2^k, so there are at most 2^{4mk} pairs (X, Y). Each of the d_filt linear factors satisfies |d − c − jM| ≤ w(M − 1) + c + wM ≤ (2w + 1)M. So each term is at most ((2w+1)M)^{d_filt}, and Z_{Q_c} ≤ 2^{4mk}·((2w+1)M)^{d_filt} ≤ 2^{P₀′ − 2}. Prefix sums are sub-sums of nonnegative terms.
(c) The Newton expansion Q_c(X) = Σ_j c_j C(X, j) holds identically in Q[X], hence at all integers, exactly as [LZR, (4.4)]. [LZR, Lemma 4.2]'s proof uses only parsimony of the core, the product of the 4m lookup series (1 + z)^{±y} = Σ_j C(±y, j) z^j modulo (2^{P₀′}, z^ℓ), the Newton identity and the range bound of (b). None of these depends on the modulus being prime or on the right-hand side being 1. The size claims follow from 4mk = Θ(b) and d_filt log₂((2w+1)M) = (8m + 2)(b + O(log m)). ∎

The extra precision over the paper's (4.6) is at most ⌈d_filt·log₂((2w+1)/(2w))⌉ + 1 = O(1) bits at the same modulus. [X] `filter_check.py` checks (a) for m = 2, 3, 4, every M ≤ 60 and every c | M: 780 cases, 0 failures, with every factor ≤ (2w+1)M.

### 7.2 When is the paper's system feasible unchanged?

**Theorem 7.5** [P; no engine; proof due to a reviewer (GPT-6.2 Astra), checked step by step]. Let G be a finite abelian group, P ∈ G of order r, and F_1, …, F_m ⊆ G factor bases with D = F_1 + ⋯ + F_m of size |D| ≥ (7/8)|G| (Stage I of [LZR] provides such bases for G = E(F_p)). Form the paper's Stage II system on these bases with M_lab = r and right-hand side 1, that is (4.1) and (4.2) of [LZR]. Then this system is feasible **if and only if** ⟨P⟩ is a direct summand of G.
*Proof.* *If.* Let π: G → ⟨P⟩ ≅ Z/r be the projection, normalized by π(P) = 1. Then y*_j = π(A_j) is a solution, as in Proposition 7.2.
*Only if.* Let y be a solution. Since |D| > |G|/2, D + D = G, so every element is the value of a tuple. Each tuple consists of m blockwise pairs (X_{i,1}, X_{i,2}) ∈ F_i × F_i. Split it into two half-tuples, (X_{1,1}, …, X_{m,1}) and (X_{1,2}, …, X_{m,2}), each with one element per block. Λ_y is additive over the two halves. As in Proposition 7.3, f(g) := Λ_y(X) mod r is well defined on G and satisfies f(g + P) = f(g) + 1.
- Fix a half-tuple H₀. If two half-tuples H, H′ have the same sum a, then the full tuples (H, H₀) and (H′, H₀) have the same value, hence the same Λ_y mod r. So h(a) := Λ_y(H) mod r is well defined on D, and f(a + b) = h(a) + h(b) for a, b ∈ D.
- For t ∈ G, set δ(t) = h(a + t) − h(a) for any a with a, a + t ∈ D. Such an a exists, because |D ∩ (D − t)| ≥ (3/4)|G|.
- δ does not depend on a: if a, a + t, a′, a′ + t ∈ D, then h(a + t) + h(a′) = f(a + t + a′) = h(a) + h(a′ + t).
- δ is additive: three translates of a set of density ≥ 7/8 intersect, so some a has a, a + s, a + s + t ∈ D. Then δ(s + t) = [h(a+s+t) − h(a+s)] + [h(a+s) − h(a)] = δ(t) + δ(s).
- δ(P) = 1: choose a ∈ D ∩ (D − P), which is nonempty by the density bound, and any b ∈ D. Then h(a + P) + h(b) = f(a + b + P) = f(a + b) + 1 = h(a) + h(b) + 1, so δ(P) = h(a + P) − h(a) = 1.

So g ↦ [δ(g)]P is a homomorphism G → ⟨P⟩ that fixes P, that is, a retraction. Hence ⟨P⟩ is a direct summand. The argument does not need O to be a factor-base element; in the general regime it is not one (Ω = E(F_p)∖{O}, [LZR, p. 12]). ∎

The theorem is about **feasibility of the congruences**. Even when ⟨P⟩ is a direct summand, the paper's all-coordinate termination test ([x_{0,j}]P = A_j for every j) can fail for factor-base points outside ⟨P⟩. In that case the paper's algorithm must also replace its termination test by the test on the coordinate of Q alone, as in step 4 of Section 7.1.

**Corollary 7.6** (when a change is needed) [P; no engine; X]. Write c = M/r for the cofactor of ⟨P⟩.
- Some change to the paper's congruences (modulus r, right-hand side 1) is needed **exactly** when ⟨P⟩ is not a direct summand of G (Theorem 7.5).
- The anchored change (M_lab = M, right-hand side c) always works (Propositions 7.2–7.3). It is sufficient, not the unique repair. For example, in Z/4 × Z/2 with P = (2, 0), projection to the first factor gives a solution with modulus 4 and right-hand side 2. More generally, the exponent e of G with right-hand side e/r works by the argument of Proposition 7.2.
- If gcd(c, r) = 1, then ⟨P⟩ is a direct summand: it is the Sylow part of G for the primes dividing r. So the paper's congruences are feasible, and only the termination test must change.
- The converse is **false**: a prime shared by c and r does **not** prevent splitting. In C₂ × C₂ every element P of order 2 has c = r = 2, and ⟨P⟩ still splits off. This occurs on curves: y² = x³ + x over F_5 has E(F_5) ≅ Z/2 × Z/2, and for P = (0, 0) we have c = r = 2 with ⟨P⟩ a direct summand. [X] `summand_criterion.py` finds 1,100 such (group, P) cases among all groups Z/n₁ × Z/n₂ (n₁ | n₂, order ≤ 72), and 9,805 such (curve, P) cases over F_p with 5 ≤ p ≤ 31. In every case it also confirms that gcd(c, r) = 1 implies a direct summand.
- A change is genuinely needed, for example, for G = Z/r² with P = r·(generator), where ⟨P⟩ does not split. [X] `toy_stage2.py` finds the unmodified congruences infeasible in exactly its 4 non-summand cases (Z/4 with P = 2, Z/8 with P = 4, Z/4 × Z/2 with P = (2, 0), Z/9 with P = 3). They are feasible, and every solution gives the right logarithm of Q, in its 4 summand cases. These include Z/2 × Z/2, Z/4 × Z/2 with P = (0, 1), and Z/3 × Z/3, which are summands although c and r share a prime. The anchored system is feasible in all 8 cases, every solution recovers t, and no solution passes verification for Q ∉ ⟨P⟩. The toy draws small random factor bases until D + D = G; that is weaker than Theorem 7.5's hypothesis |D| ≥ (7/8)|G| (in the Z/8 case two bases of size 2 give |D| ≤ 4), so the toy illustrates the theorem outside its stated hypothesis as well.

The anchored version needs no decision about splitting, no basis of G and no generator.

**Example: Ed25519** [X; one input taken as public]. For Curve25519 the Legendre symbol of A² − 4 is −1, so the curve has a single rational 2-torsion point. Also [ℓ](u = 9) = O for the prime ℓ = 2^{252} + 27742317777372353535851937790883648493, and gcd(8, ℓ) = 1 (`ed25519_check.py`). Taking #E = 8ℓ as a public fact (not recomputed by Schoof), G ≅ Z/8ℓ is cyclic, gcd(c, r) = 1 for the subgroup of order ℓ, and the paper's congruences apply with only the termination test changed. To use Theorem 7.1 on Ed25519 itself, first map the twisted Edwards form −x² + y² = 1 + dx²y² to short Weierstrass form. Here a = −1 is a square and d = −121665/121666 is a non-square mod p (checked by the same script), so the Edwards addition law is complete and the birational map Edwards → Montgomery → Weierstrass is a group isomorphism on rational points, computable in poly(b). This is an asymptotic statement only; it demonstrates no speed-up for Ed25519 at its real size.

**Remark 7.7** (Pohlig–Hellman). Reducing to prime-order subgroups does not by itself avoid the issue. A point of prime order ℓ need not generate a direct summand (Z/ℓ² with P = ℓ), and [LZR]'s Stage II with G = ⟨P⟩ would need factor bases inside a proper subgroup. Bochum's fixed-cofactor sketch handles this by certifying points as [c]S inside the network. Dividing points by a prime instead would need deterministic root finding over F_p, for which we know of no general deterministic p^{o(1)} method. The anchor avoids both.

**Remark 7.8** (the size threshold). Theorem 7.1, like [LZR, Theorem 1.1], is an asymptotic O-bound. [LZR] proves its Theorem 4.3 by summing the original network directly for b < b₀, a constant the paper does not give, and its scalar Lemma 5.2 has a separate direct-summation branch for small ρ (ρ < ρ₀). For b < b₀ the cost is therefore a constant, which the O-bound absorbs; step 0 of Section 7.1 makes this explicit. **We give no value for b₀.** (An earlier draft attributed a numerical scale to b₀; we withdraw it, because not all of [LZR]'s conditions for b₀ are bounded.) For orientation only, one ingredient: the displayed estimate u_d ≥ x^{4/5} that controls the recursive branch of Lemma 5.2 (x = ρ ≥ ρ₀) and the core expansion of Lemma 5.3 for b ≥ b₀ (x = λ = ⌈log₂ S⌉) must hold at every active depth d, where u_d = ⌊εx/2^d⌋ with ε = 2^{−17}, and d is active when 8^d < ⌊√x⌋. The set of x where it holds is **not** an interval, and the condition log₂ x ≥ 85 + 5d does not make it hold for all larger x. For example, at x = 2^{505} + 1, depth 84 is active (8^{84} = 2^{252} < ⌊√x⌋) and log₂ x > 85 + 5·84, but u_{84} = 2^{404} and u_{84}⁵ = 2^{2020} < x⁴. So this estimate alone already needs x beyond 2^{505}.

## 8. Two GRH remarks

"GRH" here means the statement proved in Lean by the grh-lean repository [GRH] (commit 72fead102f663d5c7a407964a13dc0cf9d977207, Lean v4.35.0): for every Dirichlet character χ, L(χ, s) ≠ 0 for Re s > 1/2, apart from the pole of the trivial character at s = 1. The machine checks are as reported by that repository's checkers. No human referee has read the proof, and we did not rebuild it for this note. The explicit bounds below are paper consequences of that statement; their derivation from the Lean statement is not formalized. GRH for the L-function of E, and for Hecke characters, is **not** covered.

### 8.1 Deterministic point recovery

**Remark 8.1** [C + P].
- [C] Under GRH for characters mod q, the least quadratic nonresidue mod a prime q ≥ 5 is below (ln q)² [LLS, Corollary 1.1]. Bach [BAC90, Theorem 2]: a proper subgroup of (Z/m)^* omits a number below 2 log² m; Theorem 3 gives 3 log² m for an omitted number that is also coprime to the modulus m (constants read from a text layer). Bach's ERH is stated for all Hecke L-functions, but his §6, which contains these two theorems, "deals with Dirichlet characters exclusively". The principal character mod q enters only through ζ, whose extra Euler factor has no zeros in Re s > 1/2.
- [C] Given a nonresidue, Tonelli–Shanks computes square roots mod p deterministically with O(log p) exponentiations. Adleman–Manders–Miller [AMM, Theorem I] state deterministic polynomial-time square roots mod p under ERH. Their ERH enters through Ankeny's nonresidue bound, so Dirichlet characters mod p suffice; this is our inference from the proof, not a sentence of [AMM]. The conclusion below uses [LLS] and Tonelli–Shanks, not [AMM], so it does not depend on that inference.

- [P] So, given GRH, the map (x, parity of y) ↦ point is computable deterministically in poly(b): find the least nonresidue by trial (at most (ln p)² candidates, one Euler test each), then run Tonelli–Shanks. One nonresidue serves the whole computation. For p ≡ 3 mod 4 no nonresidue is needed.

**Where it applies.** Bochum's inverse-hash enumeration (step 1 of Section 3.1) takes one square root per hash value: "Quadratic-residuosity testing and square-root extraction take expected polynomial time in b" [BOC, Lemma 13]. Under GRH this enumeration is deterministic given the seed. The membership tests inside the network need no square root; the column enumeration does. The decoder of Section 6 takes m square roots per target. Kaarelson's recovery of points from x-and-sign labels [KAA, v2, Remark 4.1] also becomes deterministic.

**What it does not change.** The seed, the prime s, the scalars u and v, and the trials stay random. The algorithm stays Las Vegas with the same exponent.

[X] Check g: on 3,190 curves with 5 ≤ p ≤ 31 (78,770 (curve, x) tests), Tonelli–Shanks with the least nonresidue reproduces direct enumeration, and the least nonresidue is below (ln p)² for all nine primes. This tests the procedure on small inputs, not GRH or any asymptotic bound.

### 8.2 Deterministic primitive roots mod p (for comparison with [LZR])

This remark concerns F_p^*, not the curve algorithm. It enters the comparison with [LZR, Proposition 3.3].

**Remark 8.2** [C + P].
- [C] Shoup [SHO, Theorem 3]: "Assuming the ERH, the least primitive root mod p is O(r^4 (log r + 1)^4 (log p)^2), where r = ω(p − 1)." Its proof (§6) uses Proposition 9, which concerns Dirichlet characters mod m. That only characters mod p are needed is our inference from §6, not a sentence of [SHO]; but grh-lean covers every Dirichlet character, so this conclusion does not depend on that inference. The product of the first r primes is at most the product of the r distinct primes dividing p − 1, hence at most p − 1 (it need not divide p − 1: for p = 11, 6 ∤ 10). So r(1 + log r) = O(log p), and the
 bound is O((log p)⁶). Shoup's Theorem 2 (GF(p²)) uses ray class characters and is **not** covered.
- [C] Bach [BAC97, Lemma 2.5]: if q | p − 1, the least q-th power nonresidue mod p is prime and ≤ 2(log p)². Bach 1997 defines ERH for Dirichlet L-functions.
- [C] Rudich–Rousseau [RR, Theorem 1, in Lean]: one deterministic machine outputs the smallest prime factor of N within C_k 2^{n/k} steps, for every k. Their complete factorization by repeated division is a paper corollary.
- [P] Algorithm: factor p − 1 by [RR] (at most b calls on inputs of at most b bits). Then either scan g = 2, 3, … and accept the first g with g^{(p−1)/q} ≠ 1 for every prime q | p − 1 (Shoup bounds the scan by O(b⁶) candidates), or, for each ℓ^e ∥ p − 1, find the least ℓ-th power nonresidue a_ℓ (Bach) and multiply the elements a_ℓ^{(p−1)/ℓ^e}. Each factor has order exactly ℓ^e and the orders are coprime, so the product has order p − 1. The time is deterministic p^{o(1)} with no explicit rate, or poly(b) given the factorization. With D.1 for the factoring step only, [LZR, Proposition 2.6] factors p − 1 in 2^{O(b/√log b)}, and the scan, which still uses GRH, adds poly(b). As a standalone bound this beats [LZR, Proposition 3.3]'s 2^{O(b/(log b)^{1/4})}. [LZR]'s own proof avoids zero-free regions, and that remains true.

---

## 9. What is proved, computed, and assumed

| Item | Status | Where |
|---|---|---|
| OpenAI's Theorem D.1 (and hence (H-par)) | [A] unrefereed; not in Lean | §2 |
| Cauchy–Hermite construction of [OAI, App. D] (premise of [LZR]) | [A] unrefereed; not in Lean | §7 |
| Anthropic's (E) with α′ = 1/2 (Theorem B) | [A] unrefereed. Main engine lemmas have Lean proofs in Anthropic's development (read, not rebuilt, by Kaarelson); Appendix B is a longer paper proof; α′ = log₂(12/11) is the value fully proved in the main text | §2, §5 |
| Correctness of [LZR] Stages I–II, Lemma 4.4, Theorem 4.3, Prop. 2.6 | [C] unrefereed preprint | §7 |
| Schoof, Hasse, Hadamard, Bareiss, Lenstra–Pomerance | [C] standard | — |
| (H-D.1) ⇒ (H-par); no separation claimed | [P] | Lemma 2.1 |
| Hash properties on all of G | [C] Bochum Lemma 9; scope check [P]; enc injective [X] | §4.1 |
| Pointwise isolation Pr[X_R = 1] ≥ 1/5 (lim inf ≥ 1/4 when m/L* → 0) | [P]; a slightly weaker finite inequality [L] (also enough for 1/5); constants checked by exact arithmetic [X], not formalized | §4.2 |
| Parsimonious decomposition network | [P] composition of [C] gadgets; **no wire-level test** [O] | §4.3 |
| Odd-descent witness recovery | [P]; combinatorial core [L]; gadget parsimony and cost paper-only | §4.4 |
| Integer dependency and exact ambient cancellation | [P]; cancellation [L]; [X] | §4.5 |
| V uniform modulo M | [P]; primitive-form step [L]; conditional independence paper-only | §4.6 |
| Bézout combination; ≥ 6/π² | [P]; combination identity [L]; probability paper-only; [X] | §4.7 |
| Cost (worst-case attempts and calls per trial; expected bit operations), success probability, space (engine time charged as space) | [P] | §4.8 |
| Compilation of a BTN into (E)'s model (uniform polynomial families, e ≥ 1, g ≤ poly(e)) | [P] | §5.2 |
| Reuse of the proof of Kaarelson's Prop. 7.2 with our network | [P from C] | §5.3 |
| "Does not use (N)" | [P]; **not** a gain in formal status | §5.3 |
| Kaarelson route with three repairs | repairs 1, 3 [C]; repair 2 [P]; tile not written gate by gate [O] | §5.4 |
| One-call decoding (zero-padded comparator); counts mod 2^k; j-bit trade-off; Θ(b) parity calls | [P]; decoding identity and the specified decoder [X] on one curve | §6 |
| Query lower bound (b − O(1))/j | [P] only in the answers-only decoder model | §6 |
| Stage I of [LZR] on the ambient group | [C + P] scope check; finite core [L] | §7 |
| Anchored Stage II: fixed solution, soundness, loop | [P], no engine; paper's cyclic form and coset algebra [L]; anchored form paper-only; [X] toy cases | §7.1 |
| Filter roots with anchor; precision P₀′; hypotheses of [LZR] Thm 4.3 met | [P] (Lemma 7.4); roots [X] 780 cases | Lemma 7.4 |
| Feasibility of the unmodified congruences ⇔ ⟨P⟩ a direct summand | [P], no engine (reviewer's proof); [X] toy cases | Thm 7.5 |
| A change is needed exactly for non-summands; the anchor is one sufficient change; a shared prime is not the criterion | [P], no engine; [X] | Cor. 7.6 |
| #E(Ed25519) = 8ℓ | [C] public fact, not recomputed | §7.2 |
| Size threshold b₀ of [LZR] | no value given; the O-bound absorbs b < b₀ | Rem. 7.8 |
| Dirichlet GRH | [C] Lean theorem (grh-lean), machine-checked as reported, not refereed, not rebuilt here | §8 |
| Least nonresidue, Tonelli–Shanks, Shoup Thm 3, Bach Lemma 2.5, AMM | [C] paper theorems | §8 |
| "Only characters mod p are needed" for Shoup Thm 3 and AMM | inference from the proofs; not needed for the conclusions, since grh-lean covers every Dirichlet character | §8 |
| Parity contraction faster than exact contraction | [O] | §12 |

## 10. Finite checks (computed; small groups only)

All scripts are under `scripts/`; `scripts/run_all.sh` runs them with pinned versions, fails if any check fails, and compares the outputs with `scripts/recorded/` (CHECKS.md). Tables of the scripts that existed before this release are byte-identical to the earlier records; the outputs of new or extended checks have no archive, and their key numbers are asserted inside the scripts. They test the finite counting and algebra. They do **not** test gadget wires, any engine, or any asymptotic cost.

| Note item | Script | Result |
|---|---|---|
| Lemma 4.2, Lemma 4.4 | `d_parity.py`: 50 rows (curve, m = 2 or 3, target class); cofactors 1, 4, 8; p ≤ 103; targets inside and outside ⟨P⟩; 30,000 seeds per row | The empirical Pr[X = 1] is at least the finite bound μ − E[X(X−1)] on all 50 rows (within 3 standard errors). The script uses L^m/n ≈ 1/4 (the older 3/16 regime); some m = 3 rows sit below 3/16, for example 0.160 at L^m/n = 0.205, but above the finite bound. Odd descent: 9,546,000 targets; every odd root gave a valid decomposition, including multi-witness roots; 0 violations of "exactly one child is odd". The interface is modelled as hash-code bits, not wires. |
| Lemmas 4.5–4.7 | `e_cofactor_bezout.py`: 23 (curve, P) rows, 5,000 trials and 10,000 relations each; random 12-point factor base, m = 3 | 0 relations with UP + VQ ≠ O; 0 wrong d. The success rate matches ∏_{ℓ|M}(1 − ℓ^{−2}) (about 1.00 for prime M, 0.75 for M = 4q or 8q), always ≥ 6/π². The empirical distribution of V mod M is consistent with uniformity (chi-square); Lemma 4.6 supplies the proof. Negative control: a dependency computed only modulo ord(P) left ambient points uncancelled in 33–37% of relations on every row where ⟨P⟩ ∩ ord(P)·G ≠ {O} (which implies that ⟨P⟩ is not a direct summand), and in none of the other rows. The Z/12 × Z/2 example of §4.5 is rebuilt. |
| Section 6 | `f_free_word.py`: all 1,774,224 ordered seed pairs on y² = x³ + 2x + 2 over F_17, m = 2, s = 37, τ = 4 | Unique-decomposition counts are 313,896 for target (5, 1) and 331,576 for O. C − 1 = I in all 5,988,904 unique cases over all 19 targets. **Specified decoder** ((C − 1) mod 16): it decodes all unique cases correctly; among the 361,552 multi-witness cases it accepts 45,448, all valid decompositions (a reviewer's independent enumeration gives the same count; worked example: seeds (1, 2), (1, 22), target (6, 14), two witnesses, C = 25, accepted (0, 6) + (7, 11)); it accepts nothing when X = 0; no invalid tuple is ever accepted. An earlier version of this check used a range-restricted variant (discard C − 1 ≥ 16), which accepts no multi-witness case; it is still reported, and an earlier draft wrongly described its result as that of the specified decoder. |
| §4.1, Remark 8.1 | `g_point_recovery.py`: 3,190 curves, p = 5..31, 78,770 (curve, x) tests | Tonelli–Shanks with the least nonresidue reproduces direct enumeration; 1 + #affine points equals PARI's `ellcard`; enc is injective; the least nonresidue is below (ln p)² for all nine primes. |
| Prop. 7.2–7.3, Thm 7.5 | `toy_stage2.py`: brute force over the full solution set of the Stage II congruences, m = 2, 8 (group, P) cases of order ≤ 9, every Q ∈ ⟨P⟩, one Q ∉ ⟨P⟩; factor bases drawn until D + D = G (weaker than |D| ≥ (7/8)|G|) | Unmodified congruences: infeasible in exactly the 4 non-summand cases; feasible, with every solution giving the right logarithm of Q, in the 4 summand cases. M_lab = M with right-hand side 1: infeasible in all 8. Anchored system: feasible in all 8, every solution recovers t, no false verification for Q ∉ ⟨P⟩. The script now asserts these outcomes and exits nonzero otherwise. |
| Lemma 7.4 | `filter_check.py`: m = 2, 3, 4; M ≤ 60; every c \| M | 780 cases, 0 failures; every factor ≤ (2w+1)M. |
| Cor. 7.6 | `summand_criterion.py`: all Z/n₁ × Z/n₂ (n₁ \| n₂, order ≤ 72), every P ≠ 0; all curves over F_p, 5 ≤ p ≤ 31, every P ≠ O | gcd(c, r) = 1 always gives a direct summand (0 exceptions). A shared prime with ⟨P⟩ a summand occurs in 1,100 abstract cases and 9,805 curve cases. Smallest curve example: y² = x³ + x over F_5, E ≅ Z/2 × Z/2, P = (0, 0). |
| §7.2 Ed25519 | `ed25519_check.py` | Legendre(A² − 4) = −1; [ℓ](u = 9) = O; gcd(8, ℓ) = 1; Legendre(d) = −1 and Legendre(−1) = 1 (complete Edwards law). |
| Lemma 4.2 step 5 | `constants_check.py` (exact rationals) | e^{0.1} < 1.10518; at n = 99 the paper form is 0.2239 (θ = 0.45) and 0.2214 (θ = 0.5), the Lean form 0.2217 and 0.2187; all > 1/5; by concavity in θ and monotonicity in n these endpoints are the minima. |


## 11. Lean proofs (companion repository)

The companion Lean proofs are in the sibling folder [`../grh-lean-consequences/`](../grh-lean-consequences/) of the same monorepo release as this note; the release commit pins both folders together.
 Its `GrhConsequences/Eprint3020/` modules prove the finite algebraic cores used here. They are checked with Lean v4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (some theorems use a subset). The files contain no `sorry`, `axiom`, `admit` or `native_decide`. See that repository's README and CHECKS for the build record.

| Note item | Lean declaration (namespace `Eprint3020`) | What is not in Lean |
|---|---|---|
| Lemma 4.2 (a finite inequality slightly weaker than step 4, still enough for 1/5) | `SecondMoment.main_A`, `sol_ge_nonzero`, `main_B`, `main_B_corollary` | step 4's sharper bound; the bound (1 + 1/L)^m ≤ e^{0.1}; the constants 1/5 and 1/4; the concrete affine hash |
| Lemma 4.4 (core) | `ParityDescent.descend_mem` | gadget parsimony; engine cost |
| Lemma 4.5 (cancellation) | `Bezout.dependency_cancels` | the kernel computation and its cost |
| Lemma 4.6 (primitive w) | `Bezout.primitive_form_surjective`, `primitive_form_fiber_card` | independence after row acceptance |
| Lemma 4.7 (combination) | `Bezout.bezout_combine` | the 6/π² probability |
| §7: [LZR] Lemma 4.4, any modulus | `CosetUpdate.lemma_4_4_a`, `lemma_4_4_a'`, `lemma_4_4_b`, `update_eq_coset` | the HNF update and its bit cost |
| §7: [LZR] Prop. 4.1 (cyclic form) | `FixedShift.prop_4_1`, `abstract_soundness` | the anchored, ambient form (Prop. 7.3) |
| §7: Stage I coverage | `Coverage.coverage_tuples`, `lemma_3_2` | the concrete hash; the deterministic seed search |

No Lean theorem uses an engine hypothesis. Where the paper takes a fact from an engine-based step (for example coverage), the Lean statement takes it as an explicit hypothesis.

## 12. Open points and named gaps

1. **No wire-level test of Lemma 4.3** [O]. Enumerating the actual gadget network on a small curve, and checking Contract = X_R for every seed and target, would test the composition of the gadgets. The checks of Section 10 do not.
2. **Faster parity contraction** [O]. Do these parsimonious decomposition networks admit a parity contraction faster than D.1, without D.1's lifted child precisions? A yes would improve the exponent. This note shows only that parity suffices for the reduction.
3. **Case (b) is not a gain in formal status.** It replaces Kaarelson's paper-proved (N) by Bochum's paper-proved gadgets and Lemma 5.1. It also reuses the proof steps of Kaarelson's Proposition 7.2, and Anthropic's Lemma 8 leaves unclear where its exponent constant sits (Kaarelson notes the same); the rate is not affected.
4. **Part II inherits [LZR].** It is only as sound as [LZR]'s Stages I–II, Lemma 4.2 and Theorem 4.3, which are unrefereed. Lemma 7.4 checks that the anchored filter meets Theorem 4.3's stated hypotheses; it does not re-check Theorem 4.3's proof. The anchored Propositions 7.2–7.3 are paper-only. The threshold b₀ has no known value (Remark 7.8).
5. **Constants.** The probabilities are explicit (1/5, 1/10, 3/40, 6/π²). The exponent constants are not, because the engine constants are not explicit.
6. **GRH remarks.** That Shoup's Theorem 3 and AMM need only characters mod p is an inference from their proofs; the conclusions here do not depend on it. Bach 1990's constants were read from a text layer, not from page images.
7. **Review coverage.** In the first committee round on Part I, one reviewer's reply was cut off before the GRH remarks and the labels. The pre-publication round (three reviewers) covered the whole note.

## 13. Provenance and AI disclosure

- **Author and responsibility.** Diana Sulmone directed this work, chose the questions, and decided to publish it. She takes responsibility for its release. She did not check every paper-only step line by line; those steps were checked by the process below, not by a human referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work: it assigned research jobs, ran the checks, kept the logs, and ran the review committee.
- **Who did what.**
    - Mathematics, code and text: Claude models by Anthropic (Claude Opus 5.5 as research lead; Claude Sonnet 5.5 and Claude Haiku 5.5 as readers and sub-agents), with a locally hosted open-weight model (GLM-5.3-Flash) for drafts and second opinions.
    - **Arguments originated by reviewers.** Some arguments were proposed by models that also served as reviewers, so they received **reduced independent review**. For each one, we list who else re-derived or checked it.
        - *Proposed by GPT-6.2 Astra* (improvement round of a committee review of [LZR]): the parity reduction (isolation plus odd descent, Lemmas 4.2 and 4.4 in this use), the integer dependency and Bézout route (Lemmas 4.5–4.7), and the one-call decoder (Section 6). Other checks: Gemini 4 Carbon re-derived the moment count and constants of Lemma 4.2 in the research round on Part I; Claude Fable 5.2 spot-verified Lemmas 4.4–4.7 in the first pre-publication round; the finite cores of Lemmas 4.2 and 4.4–4.7 are in Lean (Section 11). The decoder identity was computed by two implementations: our script and Astra's own re-enumeration. Astra's code is a second implementation, not an independent reviewer's check.
        - *Proposed by GPT-6.2 Astra:* the density argument for the "only if" direction of Theorem 7.5. Other checks: the Claude author side checked it step by step; Claude Fable 5.2 re-derived it independently in the second pre-publication round; Gemini 4 Carbon concurred in that round. It is not in Lean.
        - *Proposed by Gemini 4 Carbon* (same improvement round): the Anthropic-engine route of Section 5 (Kaarelson's Theorem 7 with (N) discharged). Astra checked it and supplied three repairs. No third reviewer re-derived it separately.
        - Claude agents wrote all these arguments out, added the proofs and constants, wrote the scripts and this text.
    - The Lean files of the companion repository were written by Claude agents and checked by the Lean kernel.
- **Machine checks.** The Lean statements of Section 11 are checked by the Lean v4.35.0 kernel with Mathlib commit 56a00585; `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. Everything else in this note is a paper proof. The scripts of Section 10 were re-run from a clean state for this release, with pinned versions, and compared with the earlier records (CHECKS.md); they are finite checks, not proofs.
- **Review committee.** Independent AI reviewers examined the work like a thesis defense: GPT-6.2 Astra (OpenAI, through Codex, with read-only access to the files), Gemini 4 Carbon (Google, text only) and Claude Fable 5.2 (Anthropic, text only). Each raised objections and additions. The author's side answered each in a defense table (accepted, accepted in part, or refuted with evidence) and revised. The Claude model that wrote the text never reviewed it; as stated above, Astra and Carbon reviewed arguments that they had themselves proposed.
    - *Research rounds.* Part I had one round (Astra, Carbon). Neither reviewer found a mathematical error in Theorem 3.1. Part II had two rounds (Astra, Carbon), ruled "holds with named gaps"; that ruling corrected the splitting criterion (a shared cofactor prime is not the criterion; C₂ × C₂) and the threshold wording.
    - *Pre-publication round on this package* (DEFENSE-R1.md). Astra: NOT READY. It found a missing precision argument for Theorem 7.1 (now Lemma 7.4(b)–(c)), an inverted implication in the Lean paragraph of Lemma 4.2, a worst-case cost claim that rejection sampling breaks (Lemma 4.8 restated), a false threshold sentence (Remark 7.8 rewritten, no value for b₀), two misquotations in Section 8, an overstated headline for Theorem 7.5 and Corollary 7.6, and a **wrong experimental report**: the decoder check had tested a range-restricted variant, and the specified decoder accepts 45,448 multi-witness cases (all valid), as Astra's independent enumeration showed. Carbon and Fable: READY AFTER REVISIONS (comparator bit-width, the b ≥ b₀ scope of Theorem 7.1, conditionality in the title, notation, disclosure). All accepted points were applied in version 1.1. In the second pre-publication round all three reviewers ruled READY AFTER MINOR FIXES, with no new blocking or major issue; those minor fixes are applied in this version 1.2 (DEFENSE-R2.md).

- **What is not established.** No human referee has checked the paper-only arguments. Every running-time result is conditional on unrefereed engine statements ([OAI] Appendix D, or [ANT]); Part II is also conditional on [LZR]. The named gaps are in Section 12.
- **Prior art.** See NOVELTY.md.

## References

Repository links are pinned to the last commit touching the cited file or folder as of 27 November 2026. We read copies of these versions; we did not byte-compare our copies with the pinned files.

- [ANT] Claude (Anthropic). *A 2^{o(n)} time algorithm for 3-SAT.* Preprint and Lean 4 formalization, https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth (folder `eth/`, with `paper.pdf`), 26 October 2026.
- [AMM] L. Adleman, K. Manders, G. Miller. On taking roots in finite fields. *18th FOCS* (1977), 175–178. doi:10.1109/SFCS.1977.18.
- [BAC90] E. Bach. Explicit bounds for primality testing and related problems. *Math. Comp.* 55 (1990), 355–380. doi:10.1090/S0025-5718-1990-1023756-8.
- [BAC97] E. Bach. Comments on search procedures for primitive roots. *Math. Comp.* 66 (1997), 1719–1727. doi:10.1090/S0025-5718-97-00890-9.
- [BAR] E. H. Bareiss. Sylvester's identity and multistep integer-preserving Gaussian elimination. *Math. Comp.* 22 (1968), 565–578. doi:10.1090/S0025-5718-1968-0226829-0.
- [BOC] Akshima, R. Bacho, Y.-H. Huang, E. Kiltz, A. Nishaburi, S. Nooripoor, N. Tittelbach, E. Wiedijk. *A subexponential time algorithm for elliptic curve discrete logarithm.* Preprint, version 0.2, 29 October 2026. https://github.com/bochum-crypto/subexponential-ecdl/blob/1ee44e562b1b9a50ea339f3b8f81112b5a24b96f/subexponential-ecdl.pdf
- [GRH] grh-lean: a Lean 4 proof of GRH for Dirichlet L-functions (third-party repository). https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
- [KAA] K. Kaarelson. *A fast algorithm for elliptic-curve discrete logarithms.* Preprint, version 2, 1 November 2026. https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf
- [LLS] Y. Lamzouri, X. Li, K. Soundararajan. Conditional bounds for the least quadratic non-residue and related problems. arXiv:1309.3595.
- [LP] H. W. Lenstra, Jr., C. Pomerance. A rigorous time bound for factoring integers. *J. Amer. Math. Soc.* 5 (1992), 483–516. doi:10.1090/S0894-0347-1992-1137100-0.
- [LZR] S. Liu, B. Zhang, K. Ren. *A deterministic subexponential-time algorithm for the discrete logarithm problem.* Cryptology ePrint Archive, Paper 2026/3020 (version of 23 November 2026). https://eprint.iacr.org/2026/3020
- [OAI] OpenAI. *The Exponential Time Hypothesis is false.* Preprint, 25 October 2026. https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026 (Appendix D, Theorem D.1).
- [RR] I. Rudich, L.-M. Rousseau. *Deterministic factoring in time N^{o(1)}.* Hexagon preprint hexagon:2610.00600v1, 29 October 2026; Lean development https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1 (Apache 2.0).
- [SCH] R. Schoof. Elliptic curves over finite fields and the computation of square roots mod p. *Math. Comp.* 44 (1985), 483–494. doi:10.1090/S0025-5718-1985-0777280-6.
- [SHO] V. Shoup. Searching for primitive roots in finite fields. *Math. Comp.* 58 (1992), 369–380. doi:10.1090/S0025-5718-1992-1106981-9.
- [VV] L. G. Valiant, V. V. Vazirani. NP is as easy as detecting unique solutions. *Theoret. Comput. Sci.* 47 (1986), 85–93. doi:10.1016/0304-3975(86)90135-0.

## Appendix: provenance of the parts

Part I grew out of an internal research job that wrote up the improvement round on [LZR] and had one committee round. Part II grew out of a second internal research job on [LZR]'s cofactor case, revised after two committee rounds. The finite checks come from an internal toy-check job and from that second job; `summand_criterion.py` and `constants_check.py` were written for this release, and `f_free_word.py` was extended during the pre-publication review. The Lean cores come from a separate internal formalization job and are published in the companion repository.
