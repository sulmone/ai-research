REVIEWER RULES: you are a reviewer only. Your only output is your answer.

Follow-up to your referee report above. The authors revised the paper after your report, an outside read by another model, and two committee rounds. Changes:
- Theorem 1.1 now lists every equation of the cited preprint it uses: Lemma 8, Theorems A and B, Eq. (26) (merged-entry formula), Eqs. (34)–(35) (clique decomposition and pair-load relations) and Eqs. (53)–(55) (piece definitions of Appendix B); the abstract, Section 9 and the release texts match.
- §6.4: each fixed label tuple defines a separate child clique whose entries stay below 2^{B'}; summing returned child scalars in an outer accumulator adds O(F) bits only there, before exact division.
- Theorem 1.2: states that Mazor–Pass Remark 4 permits a product of colour-local integer factors, each unmarked colour factor multiplying its vertices' integer weights, total assignment weight below 2^{3b^2}.
- §3.1: bit 0 is least significant; borrows propagate upward.
- Abstract wording: "least nonnegative x with a^x ≡ h (mod p)"; the second route's premise stated; "These asymptotic bounds establish no speed-up at a concrete key size."
- A "Status of this work" paragraph opens the introduction; an AI-authorship note is in the page-1 footer.
- Your report is now included in the release's review folder, with a note that you are also a committee seat.
The full revised paper text follows.
Questions, under 300 words: (1) Do these changes address your findings (in particular 2–4)? (2) Is anything still inaccurate or overclaimed? (3) Verdict: OK-TO-PUBLISH or BLOCK (with exact reasons), for an openly labelled, AI-produced, unrefereed preprint.

===== REVISED PAPER
        Deterministic discrete
                         √
                                logarithms modulo a prime in time
                    2O(b/ log b) and polynomial space
      assuming the counting theorems of Anthropic’s refutation of the Exponential Time
                                        Hypothesis

                                     Anonymous authors (review copy)
                                               29 November 2026


                                                      Abstract
          For a prime p of b bits and units a, h, we give a uniform deterministic algorithm that√
                                                                                                decides whether
                                                                      x                     O(b/ log b)
      h ∈ ⟨a⟩ and, if so, returns the least nonnegative x with a ≡ h (mod p), in 2                      time and
      polynomial space. Its only premise is the correctness of the counting theorems in Anthropic’s refutation
      of the Exponential Time Hypothesis (Lemma 8, Theorems A and B, Eq. (26), Eqs.√(34)–(35) and the
                                                                                          2
      piece definitions of Appendix B); an elementary second route gives 2O(b(log log b) / log b) ; this second
      bound assumes the counting and retrieval results of Mazor and Pass. The key step is a classical bilinear
      identity of Wells and Meletiou: it turns each restricted count into one contraction of a network with
      O(b) wires√ and a single integer product, which these counting engines evaluate quickly. This improves
      the 2O(b/ log log b) of Liu, Zhang and Ren, who assume OpenAI’s Appendix D, and our own earlier
                  1/6
      2O(b/(log b) ) . Membership alone already follows from deterministic factoring, and elliptic curves are not
      covered. These asymptotic bounds establish no speed-up at a concrete key size.


1     Introduction
Status of this work. The results are paper proofs with finite checks. The time bound includes all
preparation for the input. Polynomial space and uniformity rest on two independent AI audits, whose key
inequalities are checked in Lean. The Mazor–Pass route is also uniform and runs in polynomial space.
Both routes use the parsimonious multiplier of Liu, Zhang and Ren, whose proof uses no unproved premise.
The new bound supersedes our earlier one-sixth bound. We obtain no D.1-free elliptic-curve bound. The
refutation of the Exponential Time Hypothesis has several independent proofs (OpenAI, Anthropic, Mazor–
Pass), none refereed. We know of no second-party check of the quantitative rate in Anthropic’s Theorems A
and B that we use.

1.1    Problem and model
The input is a prime p and two residues a, h ∈ {1, . . . , p − 1}, all in binary. Put n = p − 1 and b = ⌈log2 p⌉.
The output is either “h ∈ / ⟨a⟩” or the least integer x ≥ 0 with ax ≡ h (mod p). We count bit operations and
tape cells of a fixed deterministic multitape Turing machine. All preparation for the input is charged. The
algorithm gets no primitive root, no factorization of p − 1 and no advice that depends on p. All logarithms
have base two. We write [y]p for the least nonnegative residue of an integer y modulo p. Uniform means
that one fixed machine, which we can write down, serves every input length. In particular, its description
may not depend on a constant that a cited paper proves to exist but does not give.
    AI systems produced and checked this work. No human referee has reviewed it.




                                                          1
1.2    Results
Theorem 1.1 (Anthropic route). Assume that the following parts of Claude (Anthropic) [2] are correct as
printed: Lemma 8, Theorems A and B, the merged-entry formula (Eq. (26)), the clique decomposition and
pair-load relations (Eqs. (34)–(35)) and the explicit piece definitions of Appendix B (Eqs. (53)–(55)). Then
there is a uniform deterministic algorithm√that, given p, a, h, decides whether h ∈ ⟨a⟩ and, if so, returns the
least nonnegative logarithm. It uses 2O(b/ log b) bit operations and poly(b) space.
Theorem 1.2 (Mazor–Pass route). Assume that the robust information retrieval and counting results of
Mazor and Pass [6] (Theorems 6 and 8, Remark 4 and Sections 4–5)           √ are correct as printed. Then a uniform
                                                          O(b(log log b)2 / log b)
deterministic algorithm solves the same problem in 2                               bit operations and poly(b) space.
Here Remark 4 of [6] permits a weight that is a product of color-local integer factors. Each unmarked color
                                                                                                               2
factor multiplies the integer weights of its vertices, and the total weight of any assignment is below 23b .
Theorem 1.3 (D.1 route). Assume Theorem D.1 of OpenAI [10] as printed, which Liu, Zhang√and Ren
quote as their Theorem 2.2 [5]. Then the same problem has a deterministic algorithm with 2O(b/ log b) bit
operations and poly(b) space.
    All three theorems use the same reduction (Sections 2–3). Only the counting engine changes. Theorem 1.3
came first. A source audit then found that D.1 is proved only in OpenAI’s own paper, with no independent
check of its ring, time and space guarantees. The reduction needs only closed scalar counts of networks with
integer entries. Anthropic’s clique theorem and Mazor and Pass’s retrieval method both supply such counts.
Theorem 1.1 is the main result. Its time bound with a fixed, unspecified schedule constant follows directly
from the printed results (Section 5). Uniformity and polynomial space need a further argument (Section 6).
Anthropic’s Theorem B has an absolute constant c that the paper does not state. Our algorithm never
uses its value. The polynomial-space and uniformity argument of Section 6 comes from two independent AI
audits. The second was written afresh, and Lean checks its key inequalities.

1.3    Comparison with earlier bounds
Table 1 lists the deterministic bounds for this problem known to us. The exponents are upper bounds with
unspecified constants. The table gives no comparison at any concrete size.

  Source                             log2 of bit time                 Space             Premise
                                                                                  1/4
                                            p
  Liu, Zhang, Ren [5], Thm. 1.1(2)   O(b/ log log b)                  2O(b/(log b) )    OpenAI’s construction
                                     O(b/(log 1/6
  Our one-sixth paper [11]               p b) )                       poly(b)           OpenAI and Long; LZR; GRH or a strip
  Theorem 1.3                        O(b/ log b)                      poly(b)           OpenAI Theorem D.1
                                                         p
  Theorem 1.2                        O(b(log log b)2 /   log b)       poly(b)           Mazor–Pass
                                            p
  Theorem 1.1                        O(b/    log b)                   poly(b)           Anthropic, as listed in Theorem 1.1


Table 1: Deterministic bounds for least logarithms in F×
                                                       p for arbitrary bases, with nonmembership. All
include preparation for the input.

   The one-sixth paper and its one-eighth predecessor remain valid under their own hypotheses. Their time
bounds are now superseded. Theorem 1.1 also removes GRH, the zero-free strip, Long’s construction and
OpenAI’s construction from the hypotheses.

1.4    What is new and what is known
The bilinear identity is classical. Meletiou [7], Eqs. (7)–(10), uses it to write the logarithm to a primitive
root, and credits the prime-field polynomial formula to Wells [14]. Niederreiter [9] gives a short proof of
explicit formulas of this kind. We claim no priority for the identity. The new part is the evaluation of
restricted sums for an arbitrary base within the stated time and space.
    A priority search through 29 November 2026 found no public paper that recovers the least discrete
logarithm for every base in F×p in deterministic subexponential time without OpenAI’s Appendix D. It found


                                                                  2
none that combines this time bound with polynomial space. Liu, Zhang and Ren [5], Theorem 1.1, give the
same outputs, including
                    √       rejection outside the subgroup. They assume the Cauchy–Hermite construction.
                                                               1/4
Their time is 2 O(b/ log log b)
                                and their space is 2O(b/(log b) ) . The search did not inspect the full Wells article
or the revised 28 November ePrint PDF directly. It cannot exclude unindexed work.
    Subgroup membership
                     √            alone is not new at this time bound. Deterministic integer factoring
already runs in 2O(b/ log b) time without D.1. Davis [3] proves this for the smallest prime factor, as the pinned
Lean theorem sqrtLogLog_factoring in HalfTheorem.lean. Repeated division gives the full factorization.
Factor p − 1. Start with d = p − 1, and divide d by a prime q | d while ad/q = 1. At the end d = ord(a),
and h ∈ ⟨a⟩ exactly when hd = 1. Davis’s theorem states time only. Shunia [13] gives the factoring rate
with polynomial space using D.1. Our new part is the least logarithm, and polynomial space for the whole
computation.

1.5     Outline
Section 2 states the filter and the recovery of the least logarithm. Section 3 builds the counting network.
Section 4 proves Theorem 1.3. Section 5 transfers the time bound to Anthropic’s engine. Section 6 gives
the uniform polynomial-space algorithm and proves Theorem 1.1. Section 7 proves Theorem 1.2. Section 8
explains why we obtain no D.1-free elliptic-curve bound. Sections 9 and 10 list what is not established and
the finite checks.


2     The bilinear filter
For I ⊆ {0, . . . , n − 1} put
                                                  X n−1
                                                    X
                                         S(I) =             hj (a−1 )ij ∈ Fp .
                                                  i∈I j=0

Lemma 2.1. S(I) = n · #{i ∈ I : ai = h} in Fp . Hence the count is the least residue of −S(I).

Proof. Fix i and put q = ha−i . If q = 1, the inner sum is n. Otherwise q n = 1 and q ̸= 1, so j<n q j =
                                                                                                P
(q n − 1)/(q − 1) = 0. In Fp we have n = −1. The count is at most n < p, so its residue determines it.
   The lemma needs no generator and no knowledge of ord(a). It also holds for p = 2. The sign matters:
with aij in place of (a−1 )ij the filter counts i with a−i = h.

Lemma 2.2. Let c be the count on [0, n). If c = 0, then h ∈       / ⟨a⟩. Otherwise d = n/c equals ord(a),
and [0, d) contains exactly one solution x, the least logarithm. For each k < b, bit k of x is the count on
Ik = {i < d : bit k of i is 1}. At most b + 1 counts and one final check ax = h suffice.
Proof. The map i 7→ ai on Z/nZ has kernel dZ/nZ with d = ord(a). If h = ax , the solutions form the coset
x + dZ/nZ, which has n/d elements. So c = n/d, and [0, d) meets the coset once. A count over Ik is 0 or 1
and equals bit k of x.
                                                                                                Pn
Remark   2.3 (Relation to Meletiou). For a primitive root a and p odd, Meletiou’s identity reads i=1
                                                                                                   Pi 1ai =h =
                n
n−1 j<n hj i=1 i a−ij in Fp . Its weight i needs a generator. For a nongenerator the closed form j hj /(1−
     P        P

aj ) has zero denominators. The interval and bit restrictions above replace the weight by indicators. They
keep the complete sum over j and so remain valid for every base and for nonmembers.
Remark 2.4 (Packed first moment). The reviewer’s manuscript also packs the count c and the first moment
m1 , the sum of the matching exponents, into one scalar per contraction, at precision 5b + 1 in the D.1 route.
The least solution is the residue of c−1 (m1 − d c(c − 1)/2). This saves the b bit queries but is not needed for
the bounds.




                                                            3
3     The counting network
3.1    Words and constraints
The network has a b-bit word i, a b-bit word j and a 2b-bit word z. The two-layer Schönhage–Strassen
gadget of Liu, Zhang and Ren [5], Lemma 2.3, with d = b, enforces z = ij as integers. The lemma states
fewer than 1100(b + 1) edges, maximum degree below 136(b + 1)3/4 , poly(b) vertices and polynomial-time
local evaluation. It is parsimonious: each input pair has exactly one accepting internal assignment. Its proof
is elementary arithmetic modulo 2J + 1. It does not use D.1 or any other unproved statement. Liu, Zhang
and Ren present it following Akshima et al. [1].
    The constraints i < m (with m ≤ n public) and j < n are strict comparisons with constants. Bit k = 0 is
the least significant; borrows propagate from least to most significant bit. For x < C use borrow bits u0 = 0,
uk+1 = [ xk < Ck + uk ], and require ub = 1. By induction uk = [ x mod 2k < C mod 2k ], so every input has
one borrow string and is accepted exactly when x < C. An optional unary factor pins one bit of i to one.
These constraints add O(b) edges.

3.2    Wiring
A bit read by several gadgets is shared through a tree of equality tensors of degree at most three. Every edge
is then subdivided by a binary equality. This is Liu, Zhang and Ren’s compiled accounting, their Eq. (2.1).
The graph becomes bipartite. All copy and subdivision bits are forced, so the number of accepting extensions
of each input pair does not change.
Lemma 3.1. For each I of the form [0, m), possibly with one pinned bit, the network has E = Θ(b) bit edges,
maximum degree D = O(b3/4 ), poly(b) vertices, a description of poly(b) length and entries computable in
poly(b) time. Each pair (i, j) with i ∈ I and j < n has exactly one accepting assignment. Every other pair
has none.

3.3    Two weightings
                                                              t                                       t
Integer unary weights. Attach to bit jt the table (1, [h2 ]p ) and to bit zt the table (1, [(a−1 )2 ]p ). Repeated
squaring builds all 3b tables in poly(b) time. Write Z(I) for the exact integer sum, over all assignments, of
the product of all entries.
                                                                            2
Lemma 3.2. Z(I) = i∈I j<n W (i, j) with integers 0 ≤ W (i, j) < 23b and W (i, j) ≡ hj (a−1 )ij (mod p).
                       P P
                   2
Hence Z(I) < 23b +2b and Z(I) ≡ S(I) (mod p).
                                                                                                                2t j t
Proof. By Lemma 3.1 only permitted pairs contribute, once each. The product of the j-tables is              t [h ]p ≡
                                                                                                          Q

hj . Since z = ij as integers, the z-tables give (a−1 )ij . There are 3b factors below 2b .
   Boolean digit selections. D.1 counts Boolean assignments. Split j and z into blocks of width at most
w = ⌈b3/4 ⌉, so there are r = ⌈b/w⌉ + ⌈2b/w⌉ = O(b1/4 ) blocks. A block B at offset sB with local value v has
                     s                      s
weight WB (v) = [h2 B v ]p on j and [(a−1 )2 B v ]p on z. For a tuple t ∈ {0, . . . , b − 1}r , let the predicate at B
return bit tB of WB (v). The predicate evaluates one modular power. No table of size 2w is formed. Let Ct
count the accepting assignments. Distributing the binary expansions gives
                                  X P t
                           S(I) ≡     2 B B Ct (mod p),            0 ≤ Ct ≤ n2 < 22b .                              (1)
                                      t


4     The D.1 route: proof of Theorem 1.3
Theorem D.1 contracts a closed bipartite Boolean network with at most Cs edges, maximum degree at most
⌈s9/10 ⌉, at most sc0 vertices, entries in (Z/2P0 Z)[z]/(z ℓ ) with 1 ≤ P0 , ℓ√≤ Cs, and uniform entry evaluation
                      9/10
in time (s + L)c0 2As      and space (s + L)c0 . It uses (s + L)O(1) 2O(s/ log s) bit operations and (s + L)O(1)
space. Here L is the description length.


                                                          4
    Take the digit networks of Section 3.3 with s = 4096(b + 1) and C = 1. The compiled graph has at
most 2(1100(b + 1) + 8b) edges. Its degree is at most max(3, 136(b + 1)3/4 , w) ≤ ⌈s9/10 ⌉. Use P0 = 2b + 1
and Pℓ = 1. The returned residue modulo 22b+1 is then the integer Ct . Only after this lift do we weight it
by 2 tB mod p and    √ add modulo p. Lemma 2.2 needs at most (b + 1)b contractions. Their logarithm is
                                                                              r

O(b1/4 log b) = o(b/ log b). Stream the tuples and keep one accumulator. This gives Theorem 1.3. The call
is the ordinary initial closed call of D.1. It uses neither the stronger arbitrary-schedule Lean premise Closed
nor the open-boundary OneStep of the formalized form of Liu, Zhang and Ren’s premise.


5     Anthropic’s engine: the time bound
5.1    The interface
We use the following definitions of [2]. A network on a node set J with parameters P, B, τ (Definition 2) gives
each node a a set Sa of settings, encoded as bit strings of one length Pa ≤ P , and
                                                                                  P a weight Wa : Sa → Z.
Each pair {a, b} has a factor Ψa,b that factors through ca,b bits. It requires      b̸=a ca,b ≤ P , all values
below
   Q 2 Q
        B
           in absolute value, and τ operations   per value. Its value is the sum over all choices of settings
of a Wa {a,b} Ψa,b . Its total is U = 2 {a,b} ca,b . A (K, λ)-clique (Definition 3) has K nodes, one λ-bit
                                           P
string per edge and tables queried at unit cost.
    Lemma 8 of [2] (numbered as in that paper): let K, g ≥ 2 and 0 < ζ ≤ 1, and either (i) g = 3K 8 ,
ζ = 1/(2K), or (ii) K | g, ca,b ≤ P/g for all a ̸= b, and 2ζ 2 g ≥ K ln(2gK). Put L = ⌈(U + 2ζgP )/K 2 ⌉
                                                                                                    ′
and B ′ = ⌈2gP/K⌉ + g 2 B. If an algorithm evaluates every (K, L)-clique with tables below 2B within T
operations, then the network value is computed within K g + T · 22gP/K (τ g(P + B))C1 operations, by one
procedure.
    Theorem A of [2]: suppose there are pieces with parameters (ρ, c) (Definition 7) and let α′ = log(1/ρ).
Let x0 ≥ 18 be an integer with 2x0 ≥ c + 5 and, for ℓ ≥ 0,
       K0 = 2x0 ,   ζℓ = 2−ℓ−5 ,    gℓ = 23ℓ+x0 Kℓ ,    Kℓ+1 = gℓ2 ,    e0 = 21 ,   eℓ+1 = (ρ + 3ζℓ )eℓ + 3/Kℓ .   (2)
Then (a) log Kℓ = (3x0 + 6)2ℓ − 6ℓ − 2x0 − 6, Kℓ < Kℓ+1 ≤ Kℓ10 and 21 ρℓ ≤ eℓ ≤ 0.85ρℓ with ρℓ ≤ ((3x0 +
             ′                                                                                2                 2
6)/ log Kℓ )α ; and (b) one deterministic algorithm evaluates the√(Kℓ , λ)-clique within 2eℓ Kℓ λ (Kℓ (λ+B))C0 Kℓ
operations. Theorem B: there are pieces with parameters (1/ 2, c) for an absolute constant c. So α = 1/2.′



5.2    Packing the network into bins
Let N = 2E = Θ(b) be the number of port bits, one at each end of each edge. Assign whole vertices to g
bins. Process the vertices in a fixed order and put each into a bin of least current load, where load counts
ports. Before each insertion that bin has at most the average load, so every final load is at most N/g + D.
   A bin’s setting is the string of all its port bits. Its weight is the product of its vertex entries and of
the equalities between port bits inside the bin. Two bins share cst bits, the number of edges between them.
Their factor checks equality of the two endpoint strings in a fixed edge order. It factors through cst bits by
comparing each side with an intermediate string. Hence the network value is Z(I), t cst ≤ P := ⌈N/g + D⌉
                                                                                    P
and U ≤ N . Lemma 3.2 gives B = 3b2 +2. Every value takes τ = poly(b) operations. This meets Definition 2.

5.3    Cost with every term charged
Fix any admissible x0 . For large N , choose the largest ℓ with K = Kℓ ≤ N 1/40 , and g = 3K 8 . Since
Kℓ+1 ≤ Kℓ10 , we have K > N 1/400 . Then g = O(N 1/5 ) and gD = O(N 19/20 ), so gP = O(N ). Apply
Lemma 8(i) with ζ = 1/(2K). Then L = ⌈(U + gP/K)/K 2 ⌉, so K 2 L ≤ U + gP/K + K 2 = O(N ), and
B ′ = poly(b). Use Theorem A(b) for the clique with λ = L. The logarithm of the operation count is at most
            g log K + eℓ K 2 L + C0 K 2 log(K(L + B ′ )) + 2gP/K + C1 log(τ g(P + B)) +O(1).
            | {z } | {z } |                 {z         }   | {z }  |        {z      }
            groupings   recursion        input factor         entry settings        arithmetic

The first term is O(N 1/5 log √
                              N ). Theorem A(a), Theorem B and log K = Θ(log N ) give eℓ = O((log N )−1/2 ),
so the second term is O(N/ log N ). The third is O(N 1/20 log N ). The fourth is O(N/K) = O(N 1−1/400 ).


                                                          5
The last is O(log b). Lemma 8 charges the cost of computing each merged table entry multiplicatively, so
every clique query is paid for, including the multiplier’s entries inside it. Operations act on integers of poly(b)
bits, and a multitape
              √         simulation costs a polynomial factor. Lemma 2.2 makes at most b + 1 calls. The bit
time is 2 O(b/ log b)
                      .

5.4    The missing constant
This argument fixes some x0 with 2x0 ≥ c + 5. The paper does not give c. After Theorem A the authors
write: “If the constant c of the pieces is not known explicitly, the theorem only says that such algorithms
exist.” The proof of Theorem B ends with “if c is large enough”. So Section 5.3 proves that a machine with
the time bound exists, without naming it. The printed algorithm also lists partition tables of 2O(λ) cells,
which is not polynomial space. Section 6 removes both issues.


6     A uniform algorithm in polynomial space: proof of Theorem 1.1
6.1    A fixed schedule
                               √
Use (2) with x0 = 18 and ρ = 1/ 2, regardless of c. Then

                log Ki = 60 · 2i − 6i − 42,     gi = 23i+18 Ki ,     Ki+1 = gi2 ,     ζi = 2−i−5 .

Let s = N and choose the largest j with Kj100 ≤ s, by integer comparisons. If no level fits, use exhaustive
search. Then Kj > s1/1000 and j = O(log log s). Fix the chunk length t = ⌈log(s + 2)⌉ once, at the root.
At the root, pack whole vertices into 3Kj8 bins as in Section 5.2 and apply Lemma 8(i). The top volume is
Qtop = Kj2 w = O(s). The root grouping and entry evaluation cost O(Kj8 log Kj + s/Kj + log s) on the log
scale.
    The argument of this section is a paper proof from one AI audit. A second, independent AI audit replayed
it without the first audit’s code. Lean checks that the chunk error
                                                                 √ stays below half the contraction margin
for every N ≥ 21048576 , and that the accumulated error is o(N/ log N ) with an explicit threshold for each
tolerance. The network, the Appendix B identities and the Hoeffding step remain paper arguments. The
finite checks stay far below the asymptotic regime.
    We do not invoke Theorem A(b) with x0 = 18, since its hypothesis 2x0 ≥ c + 5 may fail. We rebuild its
recursion from Lemma 8(ii) and the explicit pieces of Appendix B, and we check every hypothesis directly.

6.2    Chunked pieces
At a recursion level the parent clique has g 2 nodes (g = gi ), string width w, volume Q = g 4 w and at most
        2
r = g2 ≤ g 4 /4 rectangles. For each rectangle, split all four strings at the same positions into m = ⌈w/t⌉
chunks of widths v ≤ t. Equality of whole strings is the product of chunk equalities. At each width v use
Appendix B’s explicit pieces (Eqs. (53)–(55) of [2]) and truncate each directional factorization at 2v bits,
as Definition 7 allows. For a fixed tuple of chunk labels, multiply the chunk factors and concatenate their
indices in each direction. The product of the chunk denominators, raised to the power r, does not depend
on the labels. Equation (34) of [2] therefore gives exact division after summing over all tuples. Choose one
orientation, row or column, for each entire tuple.
    Each directional width per rectangle is at most 2w. Definition 7(b) bounds the sum of the two directional
widths by 4ρw + cm log(2t). The log of the number of label tuples is at most crm log(2t). Put F =
(Q/t + g 4 ) log(2t). Both error terms are O(F ). The chunk tables have 2O(t) = poly(s) entries. Appendix B’s
finite loops build them in poly(s) time, and we run those loops to completion. Only widths up to t occur.

6.3    One level
                  √ 8(ii) applies at every level i, and the child volume satisfies Q ≤ (ρ+3ζi )Q+O(F +Ki ),
                                                                                    ′                  2
Lemma 6.1. Lemma
where ρ + 3ζi ≤ 1/ 2 + 3/32 = 0.80085 . . . < 1.



                                                        6
Proof. Equation (35) of [2] bounds each pair load by g 2 w = P/g with P = g 3 w. The cheaper orientation
has total at most the average of the two, hence at most Q/g + ρQ + O(F ). Next, Ki | gi and 1/g ≤ ζi . The
Hoeffding condition of Lemma 8(ii) holds because
                                 2ζi2 gi /Ki = 2i+9 > 120(ln 2) 2i ≥ ln(2gi Ki ).
The last step uses 2gi Ki ≤ Ki+1 and log Ki+1 = 60 · 2i+1 − 6(i + 1) − 42 ≤ 120 · 2i . This check does not
involve c. The child width is computed from the actual total U as max(1, ⌈(U + 2ζi Q)/Ki2 ⌉), which gives
the bound.
    The coefficient of Q also contains a term C log(2t)/t from the chunk errors. For large s it is below half of
the margin 1 − (ρ + 3ζi ). Also Ki2 ≤ gi4 = Ki+1
                                              2
                                                  ≤ s1/50 . Hence Q′ ≤ qQ + C ′ s1/50 log(2t) for a fixed q < 1
at every level, and summing the geometric series gives Q = O(s) along every branch. The threshold “large
s” appears only in this proof. The algorithm runs unchanged for every input.

6.4    Workspace
If Lemma 8 needs a numerical table bound B1 , let H ≥ 1 exceed the observed bit lengths of all values of the
chunk pieces and their factors, including the trivial factorizations. The algorithm sets
                            B1 = 1 + gB + g 2 mH,           B ′ = 1 + ⌈2Q/K⌉ + g 2 B1 .
A node weight uses at most g parent entries, and a pair  Q factor  uses at most g 2 m chunk values. So B ′ ≤
g B + poly(s) with a fixed polynomial. Along a branch i gi ≤ Kj3 , because the parent log sizes decrease at
  3                                                           3

least geometrically. Hence every B stays polynomial. A clique scalar has O(Q + g 2 B + 1) bits. Each fixed
                                                                        ′
label tuple defines a separate child clique whose entries stay below 2B ; summing the returned child scalars
in an outer accumulator adds O(F ) bits only to that accumulator, before exact division. The denominators
have O(rm maxv≤t log(2dv )) bits. The traversal is depth first. It keeps one main frame and at most one
nested entry-evaluation frame per level, and computes each entry by Eq. (26) of [2], streaming settings and
parent queries. Nothing is memoized. The space is poly(b).
    An alternative evaluator computes single entries of the unchunked partition matrices by finite differences
in 2O(λ) time and poly(λ) space. Two audits checked it. It works for a fixed admissible schedule. It still
depends on the unknown constant, so the chunked schedule is the one we use.

6.5    Time
With parent queries at unit cost, a child entry costs at most 22Q/K poly(s), and a tuple needs at most
K g poly(s) work to find its grouping. Put e0 = 1/2 and ei+1 = (ρ + 3ζi )ei + 3/Ki . Then ei Q′ + 2Q/Ki ≤
ei+1 Q + O(F + Ki2 ). By induction the log of the unit-query time is at most ej Qtop + O((j + 1)R) with
                                    R = (s/t + s1/50 ) log(2t) + s1/50 log s.
With Λ = log s,
                            (j + 1)R       (log Λ)2
                                                                       
                                √     =O      √     +s        Λ log Λ = o(1).
                                                        −49/50 3/2
                              s/ Λ              Λ
Divide the recurrence for ei by ρi+1 . The multiplicative corrections 1 + 3ζi /ρ have a bounded product and
the additive terms 3/(Ki ρi+1 ) are summable. So ej = O(ρj ) =    √ O((log Kj ) √ ) = O(Λ
                                                                                −1/2        −1/2
                                                                                                 ). Charging
the root oracle once per simulated query, the bit time is 2O(s/ log s) = 2O(b/ log b) . Every choice in the
algorithm uses published formulas, actual data or integer comparisons. This proves Theorem 1.1.

6.6    Finite checks of this section
A script compares 6,859 streamed matrix entries with Anthropic’s recurrence (O2) for partition weights 0
to 5. It checks 144 row and column pieces and 256 two-chunk numerators. It recomputes the first excluded
schedule level at, just below and just above eight boundaries up to j = 64. The first level is admitted at
s = 21800 , the first recursive
                            √ level at 2
                                        7200
                                             , and two recursive levels at 218600 . At the three first boundaries
the value of (j + 1)R/(s/ log s) with unit constants is 0.2783, 0.3256 and 0.3340. These figures illustrate
the formula. The proof uses the limit.


                                                        7
7     The Mazor–Pass route: proof of Theorem 1.2
Mazor and Pass [6] count bounded-occurrence 3-CNFs by geographic information retrieval (GIR). Variables
and predicates get addresses in [g]u . For each coordinate the address digit gives a color. A short public
hint lets each predicate recover remote inputs from nearby entries. Theorem 1 √    of [6] gives 2ϵN for each fixed
ϵ. Remark 9 states  √    that  letting δ and g depend on N , with δ = C log log N/   log N and g = ⌈1/δ⌉, gives
 O(N (log log N )2 / log N )
2                            .
   A direct call of their Theorem 6 on our network would violate its degree-three hypothesis. We use the
method on the same port network instead:

    1. Readers only for equalities. Use one variable per port and one binary equality reader per edge. Keep
       every vertex tensor, including the multiplier, as an unmarked integer weight. Remark 4 of [6] allows a
       weight that factors by color in every coordinate.
    2. Whole-vertex addresses. Pack whole vertices greedily into H = g u bins labelled by [g]u . Pad each bin
       to the common size M ≤ N/H + D + 1 with dummy bits pinned to zero. Then every coordinate has
       O(N/g) bits of each color, and each vertex weight lies in one color for every coordinate.
    3. Reader placement. A reader’s type is the unordered pair of its two port addresses. Within each type,
       assign readers to addresses cyclically. Each ordered pair of reader andport addresses then carries at
       most M/H + 2H + 2 incidences. Section 5.1 of [6] supplies LR = 2k     k   compatible slots per address
       pair in a block of H 2 RIR copies. Rounding to blocks gives total capacity O(N + HD + H 3 + H 2 LR ),
       which is O(N ) when H, LR ≤ N 1/32 . This re-bounds the rounding terms that are constant in Mazor
       and Pass’s fixed-parameter proof.
    4. An explicit parameter rule. Try dyadic δ = 2−d , d ≥ 2, and integers k ≥ 1 with g 2k ≤ P   N 1/32 , where
                                                                                                     k−q−1 2k
       g = 1/δ and u = 2k. From Theorem 8 compute q = ⌊δk/4⌋ and the hint length ℓ = v=0                     v .
       Accept if (2k+1)ℓ ≤ (δ/4)LR . Take the smallest accepted δ, then the least k. If none passes, enumerate.
       Theorem 8’s√Chernoff bound shows that some k = O(δ −2 log(1/δ)) passes for δ within a factor two of
       C log log N/ log N , for a large fixed C and large N .
    5. Marking and a low coordinate. Apply Section 4 of [6] to the equality readers with the multilinear
       polynomial 1 − x − y + 2xy. The marked polynomial has degree at most N in each coordinate and
       total degree at most δuN . So every monomial has degree at most κ = ⌊δN ⌋ in some coordinate. For
       each fixed hint, the hint-consistency indicator restricts the sum to the assignments consistent with that
       hint. With all marks equal to one, that hint contributes its hint-consistent subtotal. Summing these
       subtotals over all hints gives the exact integer Z(I).
    6. Streaming.  P Count each monomial at its first low coordinate. On earlier coordinates apply the functional
       T (f ) = d>κ [z d ]f , and evaluate later coordinates at one. With Av (z) = w̸=v (z − w) over the nodes
                                                                                    Q

       0, . . . , N , Lagrange interpolation gives N ! T (f ) =  v Wv f (v) with Wv = (−1)        v T (Av ). All
                                                                                             N −v N
                                                                P                                   

       terms share the denominator (N !)u , of O(uN log N ) bits. Stream the grid, the hints, the incidence
       subsets and the color assignments, and divide once at the end.

    The costs are 2O(δN ) for the two hints, 2O(δN log(e/δ)) for the incidence subsets, g 2O(N/g) for the color
assignments and (N +1)O(u) poly(N ) for the grid. With u = O(δ −2 log(1/δ)) the grid exponent is O((log N )2 ).
The total log time is

                      O δN log(e/δ) + N/g + u log N = O N (log log N )2 / log N .
                                                                             p       


All weights, decoder coefficients, products and partial sums have poly(N
                                                                   √     ) bits, so the space is polynomial.
With Lemma 2.2 this proves Theorem 1.2. The rate divided by b/ log log b tends to zero. A finite script
checks 481 univariate moments, 42 first-low coordinate sums and the parameter inequalities at log log N ∈
{40, 64, 100, 160}.




                                                        8
8     Elliptic curves
We obtain no D.1-free elliptic-curve bound.
    What the field proof uses. In F×p the identity map is a faithful character with values in a field we can
compute in. The weights h and (a−1 )ij are fixed-base powers. The blocks multiply as integers, and one
                             j

integer product ij links the two unknown words. On a curve E(Fp ), splitting a scalar gives a sum of points.
Coordinate bits of the summands do not multiply to an equality test for the sum. There is no single bilinear
exponent identity of the same kind.
    Pairings. Let P have prime order n ̸= p and embedding degree k = ordn (p). Given the field Fpk and
a pairing partner, the MOV or Frey–Rück map sends the problem into µn ⊂ F×        pk
                                                                                     . There the filter works
                                                                     √
with normalization by n. Under D.1, an audit derives (kb)       2
                                                           O(1) O(b/ log b)
                                                                            time and poly(kb) space for this
subgroup, deterministically given the pairing data. Bare curve inputs need randomized setup. Pairing-
friendly curves of small embedding degree are therefore covered only given D.1. We have not checked the
extension-field step with Anthropic’s or Mazor and Pass’s engines. Generic curves have large k, and the
pairing route then gives nothing.
    Obstacles for coordinates. A chain of Θ(b) point additions passes whole point records and needs Θ(b2 )
edges. A polynomial in the affine coordinates that agrees with one bit of the logarithm on ⟨P ⟩ has degree
at least ⌈(n − 1)/6⌉, by Bézout on the cubic. Shoup’s generic lower bound [12] concerns algorithms that do
not use the coordinates. None of these is a lower bound for every network. Liu, Zhang and Ren’s elliptic-
curve theorem [5] uses factor bases and terminal-preserving contraction. It stays conditional on OpenAI’s
construction.


9     What is not established
    • No human referee. AI audits and AI committee rounds reviewed the arguments. The earlier
      committees accepted the D.1 result and the Anthropic time transfer. A subsequent audit addressed
      polynomial space and uniformity. No human has refereed any of them.
    • Paper proofs. The transfers to Anthropic’s and Mazor and Pass’s engines, the chunked construction
      and the workspace bounds are paper proofs. Finite scripts check identities, small cases and the schedule
      arithmetic. A seven-theorem Lean module checks the field filter, the count recovery and the bit
      expansion. No Lean proof covers the network sizes, the engines or the full composition.
    • Conditional. Theorem 1.1 is only as sound as Anthropic’s Lemma 8, Theorems A and B, Eq. (26),
      Eqs. (34)–(35) and the piece definitions (Eqs. (53)–(55)) of Appendix B. We know of no second-party
      check of the quantitative rate in those theorems. Its polynomial-space and uniformity parts also rest
      on two independent AI audits, with the key inequalities checked in Lean. Theorem 1.2 relies on Mazor
      and Pass’s construction. Theorem 1.3 relies on OpenAI’s D.1, which no second author has checked in
      print.
    • Asymptotic. All bounds have unspecified constants. The uniform algorithm uses exhaustive search
      unless the port count is at least 21800 . There is no practical speed-up at any key size.
    • Scope. The results cover the multiplicative group of a prime field. Extension fields are a follow-up
      under D.1 only. We obtain no D.1-free elliptic-curve bound (Section 8).
    • Priority. The identity is classical. Membership alone follows from deterministic factoring. The
      priority search has the limits stated in Section 1.4.


10      Finite checks and reproduction
The release bundles fourteen Python scripts with recorded outputs. A driver reruns each with python3 -I
and compares its output byte for byte.



                                                       9
   Script                                       What it checks
   orthogonality.py                             7,709 unit pairs at 14 primes up to 43: counts, orders, least logs
   digits.py                                    840 digit-tuple queries and two negative controls
   multiplier.py                                5,565 products and sizing at 184 widths
   moment.py                                    packed first moment on 301 unit pairs
   literal/graph.py, verify.py, driver.py       55 explicit graphs, 3,460 traces, 6 driver answers
   follow-up/extension_check.py                 698 unit pairs in fields of size 4, 8, 9, 25
   audit.py (filter audit)                      1,364 comparator cases, 1,142 historical comparisons
   check_f9.py                                  all 64 unit pairs in F9
   check.py (transfer audit)                    3,314 weighted queries on 881 pairs; 27 groupings
   check_space.py (two audits)                  partition matrix entries, crossings, schedule boundaries
   check_chunks.py                              216 polynomial products for the pairing interpolation

   The Lean module Bilinear.lean compiles with Lean 4.33.1 and the pinned Mathlib. Its seven theorems
use only propext, Classical.choice and Quot.sound. A second module, Replay.lean, compiles with
Lean 4.35.0 and checks the two key inequalities of Section 6 from the one-level recurrence, with the same
axioms. None of these checks runs a counting engine at an asymptotic size.


11     Contributions and AI statement
This manuscript and its proofs were produced by AI agent systems under human direction. A reviewer system
using GPT-6.2 Astra developed the bilinear-filter reduction, the packed first moment and the extension-
field follow-up. A separate audit system using GPT-6.2 Astra through Codex checked the argument. It
also developed the transfers to Anthropic’s and Mazor and Pass’s engines, the polynomial-space chunked
construction, the elliptic-curve limitation and the priority search. Claude Opus 5.5 coordinated the AI work
and drafted this manuscript from the reviewed sources. An AI committee of GPT-6.2 Astra, Gemini 4
Carbon and Claude Fable 5.2 reviewed the D.1 route and the transfer. No human referee has reviewed the
work.
    Prior work supplies the ingredients. Wells [14] and Meletiou [7] gave the bilinear identity. Liu, Zhang
and Ren [5] gave the reduction framework and the multiplier of Lemma 2.3. Anthropic [2] gave Theorems A
and B. Mazor and Pass [6] gave geographic information retrieval and the rate of Remark 9. OpenAI [10]
gave Appendix D and Theorem D.1, used in the D.1 route.


References
 [1] Akshima, R. Bacho, Y.-H. Huang, E. Kiltz, A. Nishaburi, S. Nooripoor, N. Tittelbach and E. Wiedijk, A
     subexponential time algorithm for elliptic curve discrete logarithm, preprint v0.2, 29 October 2026,
     https://github.com/bochum-crypto/subexponential-ecdl.

 [2] Claude (Anthropic), A 2o(n) time algorithm for 3-SAT, 26 October 2026, Hexagon 2610.00577,
     https://hexagonmath.org/2610.00577v1. Lemma 8, Theorems A and B, Definitions 2, 3 and 7, Appendix B.

 [3] C. Davis, integer-factoring, Lean theorem sqrtLogLog_factoring, formal-appendix/HalfTheorem.lean at
     commit 1b331929, https://github.com/1337isnot1337/integer-factoring/tree/1b331929bb77.

 [4] G. Frey and H.-G. Rück, A remark concerning m-divisibility and the discrete logarithm in the divisor class
     group of curves, Math. Comp. 62 (1994), 865–874.

 [5] S. Liu, B. Zhang and K. Ren, A deterministic subexponential-time algorithm for the discrete logarithm problem,
     IACR ePrint 2026/3020, https://eprint.iacr.org/2026/3020. Theorems 1.1 and 2.2, Eq. (2.1), Lemma 2.3.

 [6] N. Mazor and R. Pass, Counting from geographic information retrieval: an elementary refutation of ETH,
     ECCC TR26-347, 25 November 2026, https://eccc.weizmann.ac.il/report/2026/347/.

 [7] G. C. Meletiou, Explicit form for the discrete logarithm over the field GF(p, k), Archivum Mathematicum 29
     (1993), 25–28, https://dml.cz/handle/10338.dmlcz/107463.



                                                        10
 [8] A. Menezes, T. Okamoto and S. Vanstone, Reducing elliptic curve logarithms to logarithms in a finite field,
     IEEE Trans. Inform. Theory 39 (1993), 1639–1646, https://doi.org/10.1109/18.259647.

 [9] H. Niederreiter, A short proof for explicit formulas for discrete logarithms in finite fields, Appl. Algebra Engrg.
     Comm. Comput. 1 (1990), https://doi.org/10.1007/BF01810847.

[10] OpenAI, The Exponential Time Hypothesis is false, preprint, 25 October 2026, Appendix D, Theorem D.1,
     https://github.com/openai/math/tree/3344da59991e/preprints/The-Exponential-Time-Hypothesis-i
     s-False-October-25-2026.

[11] The authors’ earlier preprint on a conditional one-sixth bound, and its one-eighth predecessor (withheld in this
     review copy).

[12] V. Shoup, Lower bounds for discrete logarithms and related problems, EUROCRYPT 1997,
     https://doi.org/10.1007/3-540-69053-0_18.

[13] J. Shunia, An improved subexponential bound for deterministic integer factorization, Hexagon 2610.00711,
     https://hexagonmath.org/2610.00711v1.

[14] A. L. Wells, A polynomial form for logarithms modulo a prime, IEEE Trans. Inform. Theory 30 (1984),
     845–846, https://doi.org/10.1109/TIT.1984.1056986.




                                                          11
