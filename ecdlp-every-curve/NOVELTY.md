# NOVELTY: prior-art search and what is new

(Updated after the pre-publication review: Kaarelson's Theorem 1 added, repository versions pinned. The pinned commits are listed in the note's references.)

Search date: 27 November 2026. Method:
- a local research-library search first;
- then Exa (4 queries) and Perplexity (4 queries), with public, generic questions only;
- then we read the hits that matter in full: Bochum v0.2 §3, Kaarelson v2 §§1, 2, 6, 7, ePrint 2026/3020 §§1, 3, 4, and the Rudich–Rousseau and Shunia abstracts.

Perplexity's answers are model summaries. We use them only as leads, and we cite only the papers themselves.

## Queries

| Engine | Question | Relevant hits |
|---|---|---|
| library | elliptic curve discrete logarithm arbitrary cofactor subexponential counting | Bochum v0.2; Kaarelson v1, v2; ePrint 2026/3020; Rudich–Rousseau; Shunia (hexagon:2610.00711) |
| Exa | subexponential elliptic curve discrete logarithm every curve any cofactor counting engine 2026 | Kaarelson repository README; Bochum (cryptology.city entry) |
| Exa | deterministic subexponential discrete logarithm elliptic curve composite order direct summand | ePrint 2026/3020 only; classical Diem and Gaudry work (extension fields) |
| Exa | ePrint 2026/3020 deterministic subexponential discrete logarithm follow-up | the paper, news items and discussion threads; no technical follow-up |
| Exa | parity counting suffices elliptic curve discrete logarithm index calculus tensor network | Bochum; classical index calculus; nothing on parity |
| Perplexity | subexponential ECDLP for arbitrary cofactor or non-prime order using tensor contraction (2026) | "could not find a source that extends the algorithm to curves with arbitrary cofactor" (summary) |
| Perplexity | deterministic subexponential DL on composite-order curves, extension of 2026/3020 | "An extension to composite order is not established" (summary) |
| Perplexity | index calculus with a parity-only counting oracle, Valiant–Vazirani isolation | standard complexity theory (Valiant–Vazirani; search from ⊕P); "not aware of a published treatment of this exact setting" |
| Perplexity | discrete logarithm without Pohlig–Hellman via an integer kernel relation and Bézout modulo a composite order | generic folklore reconstruction; no specific source |

## Closest prior work

1. **Kaarelson, v2, Theorems 1 and 7** (github.com/kaarelkaarelson/fast-ecdlp, commit d1deb5a, 1 November 2026). Theorem 1: for every fixed m, a Las Vegas algorithm solves the discrete logarithm problem on every elliptic curve over F_p, of any group order, in expected time p^{2/m+o(1)}; it uses Kaarelson's Lean-proved decomposition oracle (his Theorem 2) and does **not** assume (E). Theorem 7: assume (E) and (N). Then a Las Vegas algorithm, for all sufficiently large p, takes any nonsingular curve "of any group order and structure", any P and any Q ∈ ⟨P⟩, and finds d with dP = Q in expected time 2^{O(L(log L)^{−α′/2})}. At α′ = 1/2 this is our rate; letting m grow is where (E) enters. (N) is a network proposition that Kaarelson proves on paper. It factors |E| with Lenstra–Pomerance.
   **Consequence: on Anthropic's engine, the randomized every-curve, every-cofactor result is already known.** Our Theorem 3.1(b) is a different proof (Bochum's gadgets plus a compilation lemma in place of (N)). It is not a new result, and it is not a gain in formal status.
2. **Bochum (Akshima et al.), v0.2** (github.com/bochum-crypto/subexponential-ecdl, 29 October 2026). This paper proves prime order on OpenAI's D.1, with expected time 2^{O(b/(log b)^{1/4})}. Its paragraph "Elliptic curves with fixed Cofactor" treats #E = cr, with r > c prime and P generating the subgroup of order r. It certifies each base point as A = [c]S inside the network, at O(log c) extra additions, and claims "the same bound as in Theorem 4 holds for fixed c". So a **fixed** cofactor, with ⟨P⟩ the prime-order subgroup, is already claimed in the randomized setting on D.1.
3. **Liu–Zhang–Ren, ePrint 2026/3020** (23 November 2026). This paper is deterministic, with worst-case time 2^{O(b/√log log b)}, conditional on OpenAI's Appendix D. It covers **prime-order** curves (with a generator) and F_p^*. Its Section 4 is written for a cyclic G = ⟨P⟩, with M_lab = r for curves and M_lab = p − 1 for F_p^*. It does not treat composite-order curves.
4. **Standard techniques.**
   - Isolation by pairwise-independent hashing and search from parity: Valiant–Vazirani (1986) and the self-reducibility of ⊕P.
   - Integer relations with an exact ambient cancellation, and combining relations by Bézout modulo the group order: folklore in rigorous index calculus.
   - Pohlig–Hellman.
   None of these is claimed as new.

## What is new here (to the best of our search)

- **Part I, on OpenAI's D.1.** A Las Vegas algorithm for every curve, every P (any order) and every Q ∈ ⟨P⟩, with an **unbounded** cofactor and a possibly non-cyclic group, at Bochum's rate. It needs no factorization of |E| and no subgroup-membership gadget. Bochum claims only a fixed cofactor with ⟨P⟩ of prime order. Kaarelson's every-curve theorem uses Anthropic's engine, not D.1.
- **Part I, parity suffices.** The reduction needs only Contract mod 2 (hypothesis (H-par), which D.1 implies), via pointwise isolation (Pr[X_R = 1] ≥ 1/5 for every target) and an odd-count descent. We claim no faster parity engine and no separation from D.1.
- **Part I, exact counts.** One exact count per attempted target, with counts modulo 2^k (k = b + O(m)) enough. This lowers the number of engine calls only; the exponent is unchanged.
- **Part II.** A deterministic extension of ePrint 2026/3020 to every curve, every P and every Q ∈ E(F_p), with the membership decision, keeping the paper's time bound. It uses the "anchor" c = |E|/ord(P) and the label modulus |E|, and it checks that the shifted filter meets the hypotheses of the paper's Theorem 4.3. We also prove (no engine needed) that, with dense factor bases (|F_1 + ⋯ + F_m| ≥ 7|G|/8), the paper's unmodified Stage II congruences are feasible **iff ⟨P⟩ is a direct summand**. So a change to the congruences is needed exactly when ⟨P⟩ does not split (the original termination test can need a change even when it splits); the anchor is one sufficient change, not the only one. (A cofactor prime shared with ord(P) is not the criterion.) We found no treatment of composite-order curves in the deterministic setting.

## What is not new

- The exponents. Part I equals Bochum's and Kaarelson's rate, and Part II equals ePrint 2026/3020's.
- The randomized every-curve statement: for fixed m without (E) (Kaarelson, Theorem 1), and at our growing-m rate on Anthropic's engine (Kaarelson, Theorem 7).
- The fixed-cofactor randomized statement on D.1 (Bochum, sketch).
- The component techniques listed above.
- The GRH remarks (§8) apply known theorems: Lamzouri–Li–Soundararajan, Bach, Tonelli–Shanks, Adleman–Manders–Miller, Shoup and Rudich–Rousseau. The primitive-root remark only combines known results. Cinna Davis’s pinned formal appendix (a hypothesis-free Lean statement; read, not rebuilt here) gives an explicit factoring bound, 2^{O(b/√log b)}, by composing Rudich–Rousseau’s reduction with Anthropic’s evaluator; Shunia’s paper proof of the same rate ([Hexagon 2610.00711](https://hexagonmath.org/2610.00711v1)) uses OpenAI’s D.1, like LZR’s Proposition 2.6; and Cogentic's preprint of 25 November 2026 claims a stronger, unconditional deterministic bound (not checked here). These affect the primitive-root preprocessing comparison. [Davis’s formal appendix](https://github.com/1337isnot1337/integer-factoring/blob/1b331929bb774ae8dcb8f50cdd10a3243b7c649f/formal-appendix/HalfTheorem.lean#L73) · [Cogentic Theorem 1.1](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/deterministic_factoring_l34/paper.pdf)

## Caveats

- All engine-based prior work cited is itself unrefereed and recent (October–November 2026); the classical works cited (for example Enge–Gaudry and Amadori–Pintore–Sala) are older and published. A parallel treatment could have appeared after our search, or outside the indexed sources.
- The searches used English queries and mostly indexed web and preprint sources.

## Classical relation methods

Enge–Gaudry gives a known-order index-calculus framework. Amadori–Pintore–Sala give a summation-polynomial variant, suited above all to prime fields, that needs only one relation among factor-base points (Finite Fields Appl. 51 (2018), 168–182). That is a relation count. Our one-count route instead counts engine calls: one exact D.1 count per attempted target. [Enge–Gaudry](https://www.impan.pl/shop/en/publication/transaction/download/product/83152) · [Amadori–Pintore–Sala](https://doi.org/10.1016/j.ffa.2018.01.009) ([preprint](https://eprint.iacr.org/2017/609))
