# NOVELTY: prior-art search (2026-11-27; revised after publication review round 1, and for version 3.2 after a screening of all 1230 notes of the main prior repository)

## Bottom line

- **The parity obstruction (note §3) is mostly known**, and the note says so in its title, abstract, §3 and §7. Notes of the public repository `1337isnot1337/integer-factoring` (Apache-2.0, AI-assisted research on factoring via the same OpenAI machinery), dated 2026-10-30 and 2026-10-31, contain:
  - the tapered Hermite witness, which makes the $MD/u$ precision scale necessary on D.1's admissible polynomial class;
  - parity-versus-count thresholds showing that parity needs about the same precision as the full count;
  - single-packet binary networks whose local data vanish to precision $\Theta(La)$, stronger than our Lemma 3.1 inside one packet;
  - **finite certificates that one $L=8$ packet with a fixed binary row tensor realizes the tapered witnesses at full wire scale $M=8$ for $u=1,2,3$** [INT-8]. This is membership in the span of real networks that our Proposition 3.4 uses. We missed it in version 1; the publication reviewer Astra found it at the revision we had listed.
  - all-size one-packet realization of every degree-at-most-$L$ grid-integral polynomial [INT-P].

  - (version 3.2) **the exact content of the diagonal entry $W_{xx}$, i.e. our Lemma 3.1, and its power over packets**, in `exterior-majority-precision-witness.md` [INT-E] (formula (8) at $I=\{x\}$, and its §1 product step). We read that note for version 3.1 but did not cite it. It also gives a precision witness of order $MD_t/u$ for **every** $L$, but for the exterior lift, a deformation D.1 does not use; its own text says that its equations do not apply to the Boolean polynomial.

  What remains ours is small:
  - the equal-aggregate pair inside any packing (Corollary 3.2);
  - the remark that additive recovery needs only the span of real networks (Proposition 3.4);
  - Corollary 3.5. Products across packets carry a one-packet witness to any number of full packets, so the $L=4$ computation and the prior $L=8$ certificate give the lift for every $M$ at those fixed packet lengths. Growing $L$ stays open (for D.1's Boolean lift; [INT-E] settles the exterior lift). The product step itself is in [INT-E] §1 (version 3.2 credit); what is ours is its use for module membership.
  - Proposition 3.6, supplied by the publication reviewer Astra. At fixed $L\in\{4,8\}$, pinning one diagonal edge in each of $P$ packets gives a same-graph pair with counts 1 and 0 whose aggregates agree to precision $P(a+1-i)\ge MD_t/(16u')$, so any aggregate recovery map needs that precision. **Corrected in version 3.2:** its fixed-$L$ conclusion also follows from the cited [INT-T] (one-packet tensors with contraction 1 and content $(L/4)(a-u+1)$ at levels below $u$; $P$ copies against a same-graph zero network; $4u(a-u+1)\ge L$ for $L\in\{4,8\}$), and its polynomial $G_1^P$ and exponent are in [INT-E]. What is ours is the Boolean pin realization on the prescribed graph, stated for aggregate recovery on real networks; the exponent $P(a+1-i)$ is [INT-E]'s (corrected after the committee round on version 3.2). The version 3.1 sentence "[INT-A] and [INT-T] ... do not multiply across packets" was too strong: multiplying across packets is immediate, and [INT-E] states it.
  - the $L=4$ multi-packet computations;
  - the observations on characteristic 2, $V$-adic deformations, involutions and separators.
- **Barrier 1 is partly known.** The exact 2-adic Smith exponents of one same-tile Cauchy block, and a mode-count theorem for those Smith channels, are in [INT-S] (2026-10-30). (Version 3.2) `arithmetic-cauchy-powers.md` [INT-CP] and `arithmetic-cauchy-factorial-law.md` [INT-CF] extend that one-class profile to all matrix sizes, all primes and entrywise positive powers of the Cauchy matrix (including its entrywise square). That note says explicitly that it is not a lower bound for other schemes. The scheme-independent statements appear new: Cauchy–Binet majorization over every integral linear mode scheme, the whole-block cap via the union formula, and the $2^{1.8M/\sqrt u}$ bound for every scheme with per-row pruning on $1/8$-dense packets. The single-class closed form itself is a classical Cauchy-determinant computation.
- **Barrier 3 appears new as stated.** Lemma 4.1 (the flattening bound) is standard; we attribute its use for engine barriers to Tulsyan. The meta-point of Proposition 4.5 also appears in Majdoddin. The components we claim as new are:
  - Theorems 4.2 and 4.3: the seed-local and R-oblivious-chain bounds for elliptic-curve decomposition networks;
  - Theorem 4.4: the expander ceiling for open-edge inputs in this setting;
  - the corrected Proposition 4.6.

  We found none of these elsewhere.

- **Version 3.2 addition: the packet length $L=16$** (paper §3.3, "The next length"). No new web search was run for it; this entry rests on the prior notes and the full read of the repository described below.
  - [INT-E] already gives a precision witness uniform in $L$ for the **exterior** lift; it does not transfer to D.1's Boolean lift, which is what our $L=16$ results are about.
  - The membership certificate at $L=16$ uses the fixed-row jet-module method of [INT-8] at the next length. [INT-8] certifies by minimum-valuation elimination; our implementation is a two-modulus Hermite normal form. The method is prior work; the $L=16$ certificate itself (all $2^{16}$ column states, 497 jet coordinates) is, as far as we found, new.
  - The pinned pair at $L=16$ extends Proposition 3.6 (Astra's pinned pair) from one pinned edge per packet to a whole pinned packet. Its single-packet contents are of the kind studied in [INT-A] and [INT-T]; in particular the value 79 at odd nodes, and so $K=256/79$, already follow from [INT-A]'s all-size alternating packet ($16\cdot5-1$) by repetition. The exhaustive optimality, the all-level value 35 ($K=256/(35u')$) and the mixture certificate are, as far as we found, new.
  - Prior context we did not cite in version 3.1: the repository's note `canonical-packet-upper-frontier.md` [INT-U] already asks whether an $O(L\log L)$ content bound holds for canonical binary packets, and settles $L=4$ for all binary tensor pairs. Version 3.2 proposed $L(a+1)-\tfrac12$ as a sharp mixture ceiling for fully pinned endpoints. Version 3.3 gives two counterexamples to that constant. The broader order bound in [INT-U] remains open.

**Version 3.3.** [INT-A] supplies the alternating construction. [INT-U] poses the broader order question. At length 32 the pathway pilot computed the positive-endpoint first-coefficient bound. The successor review derived the negative-endpoint bound and established the sharp pair maximum. An independent all-state scan recovered that maximum, found the next score (255 on 32 masks) and produced the full pair-sum histogram. The exchanged odd-site states at 4,096 and 8,192 give explicit counterexamples. The length-32 certificate extends the fixed-row method of [INT-8] and the two-modulus calculation at 16 to the witnesses of [INT-H]. This revision adds no external priority claim. [Methods and provenance](code/v33/README.md)

Confidence: high for the overlaps found. Medium for "appears new". **Coverage (version 3.2).** The repository above has **1230** notes at commit `1b331929` (version 3.1 said "about 700, of which we read 17"). A further internal job screened all of them (many first reads used excerpts): a keyword sweep sorted them into tiers; readers run on a locally hosted open-weight model (GLM-5.3-Flash) read 220 in full and the others from their first 2,500 or 5,000 characters; all 557 flagged notes were re-read in full; the coordinating agent and a hosted reader checked 30 notes at statement level; every quoted sentence was string-checked in the pinned files; GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2 reviewed the verdict. The verdict, in the committee's scoped wording: at commit `1b331929bb77`, that review identified no separate statement of our claimed-new results (Lemmas 2.1–2.2 as a majorization over every integral linear mode scheme; Lemma 2.3's union formula and Theorem 2.4's whole-block cap; Theorem 2.5; Corollary 3.2; Proposition 3.4; Corollary 3.5; Theorems 4.2–4.4; the corrected Proposition 4.6) in our full setting. It rests on those model reads for most notes; an absence claim cannot be stronger than that. The literature on the October 2026 engines is weeks old.

## How we searched

- **Research library** (hybrid embedding and keyword search over stored papers):
  - "barriers counting engines cut rank lower bound shared bits tensor network";
  - "elliptic curve decomposition network partial sums cut rank lower bound shared bits index calculus";
  - Vandebroek; Szeider.
- **Perplexity** (public, generic questions):
  1. parity versus exact counting for p-adic Hermite interpolation, and precision-loss lower bounds;
  2. 2-adic valuations and Smith normal forms of Cauchy matrices;
  3. cut-rank and flattening lower bounds on tensor-network size, and their limits (expanders, circuit lower bounds);
  4. lower bounds for index calculus on elliptic curves (summation polynomials, partial sums, network size);
  5. barriers for the 2026 counting engines and optimality of $s/\sqrt{\log s}$.
- **Exa**: optimality of the $s/\sqrt{\log s}$ exponent of Theorem D.1, and lower bounds on mode tuples.
- **Hits read in full or in the relevant parts.**
  - From `1337isnot1337/integer-factoring` at head `1b331929bb774ae8dcb8f50cdd10a3243b7c649f`: `INDEX.md` and 15 notes, among them `cauchy-two-adic-smith.md`, `tapered-hermite-precision-witness.md`, `canonical-packet-decoder-frontier.md`, `canonical-alternating-packet.md`, `multilevel-thue-morse-packet.md`, `exterior-majority-precision-witness.md`, `eight-wire-cauchy-lattice.md`, `cauchy-packet-realization.md`, `cell-minor-caps.md`, `minimum-cut-rank-budget.md`, `parity-factor-transfer.md`, `native-parity-hashes.md` and `fixed-precision-count-lifting.md`.
  - Tulsyan, Hexagon 2611.00149v1.
  - Majdoddin, arXiv:2610.41622.
  - Dias–Lima, arXiv:2611.00517.
  - Kaarelson v2, the limitations sections.
  - OpenAI's Appendix D source (`quantitative-contraction.tex`).
  - Part of the reading was done by a Claude Sonnet sub-agent. We re-checked the key passages in the fetched files ourselves.

## Closest prior work, claim by claim

### Barrier 1 (mode weights)

- **[INT-S]** `research/cauchy-two-adic-smith.md`, first commit `bbe78b3e2870024ff9a8c3074432a55c1a000c25` (2026-10-30).
  - It gives the exact Smith exponents $\sigma_k=2k+2v_2(k!)$ of the same-tile block $1/(c+2(a-b))$. It identifies the block in D.1, with $\beta=a+1-i$. These are our $e_{k+1}-(a+1-i)$ for one class.
  - It gives the least $r\times r$ minor valuation $r(r-1)+2\sum v_2(k!)$, with the Vandermonde argument.
  - It gives a mode-count theorem: $\log A(P)=\Theta(gd/\sqrt u)$ for $g$ independent blocks with those Smith weights.
  - Its scope, verbatim: "It does **not** give a replacement factorization of the entire crossing operator with that slope: a complete column tile also interacts with other row tiles." And: "This is a limitation of enumerating all monomials permitted by the valuation budget. It is not a lower bound for tensor contraction, for the source algorithm under more structural changes, or for factoring."
- **Difference.** Our Lemmas 2.1–2.2 bound *every* integral linear mode scheme through Cauchy–Binet. Lemma 2.3's union formula and Theorem 2.4 handle the whole source-group block, including the interactions with other tiles that [INT-S] leaves out. Theorem 2.5 covers per-row pruning and packets that are only $1/8$ dense. (Narrowed in version 3.2.) Cauchy–Binet prefix bounds on Smith orders, the tool of Lemma 2.1, do appear in the repository's factoring notes for other objects: `multichannel-rectangular-cofactors.md` (line 35: "Cauchy--Binet implies that every `k`-minor of `T` has order at least the sum of the `k` smallest exponents in that repeated multiset."), `block-gaussian-two-axis-profile-floor.md`, `auxiliary-binary-gauge-floor.md` and `cell-minor-caps.md`. What we did not find is the majorization over every integral linear mode scheme of D.1.
- `cell-minor-caps.md` (2026-10-31) has a related flavour: "every k-cell endpoint minor bounds each normalized Smith profile prefix". It concerns a different object (crossing decompositions over $\mathbb F[t]$), not 2-adic mode enumeration.
- **Vandebroek** [VAN] gives Newton modes and explicit constants. He changes the constant by $\sqrt2$, not the exponent. That is consistent with Barrier 1; he states no lower bound.
- **Dias–Lima** [DL, Proposition 4.1] lower-bound the running time *certified by D.1's own proof* (the root's estimate), with numerics showing that the tuple count is close to the estimate. That is a statement about one scheme, not about all linear schemes.

### Parity (note §3; mostly prior work)

- **[INT-H]** `research/tapered-hermite-precision-witness.md`, first commit `bbe78b3e2870024ff9a8c3074432a55c1a000c25` (2026-10-30).
  - It gives the witness $F(T)=\prod_{q\ne0}(1-T/q)^{m_{v_2(q)}}$ with a taper $m_i=h\max(u-i,0)$. This is the same polynomial as our Lemma 3.3.
  - Verbatim: "That scale is necessary for the polynomial class assumed in its Hermite lemma."
  - It has the same open gap as ours, verbatim: "This result does **not** prove that a contraction polynomial actually realizes the witness."
- **[INT-D]** `research/canonical-packet-decoder-frontier.md` (first commit `b53aba6`, 2026-10-31).
  - Exact parity-versus-count thresholds for one canonical packet: 3 versus 4 bits at $L=2$, and 12 versus 13 bits at $L=4$.
  - An all-size construction needing $L(a+1)+1$ bits for the full count. Verbatim: "This sharpens the parity lower witness by one bit for the full count."
- **[INT-A]** `research/canonical-alternating-packet.md` (`dcd2cc0`, 2026-10-31). Binary single-packet networks with contraction 1 whose local polynomials at every odd centre vanish modulo $2^{L(1+\log_2L)-1}$.
- **[INT-T]** `research/multilevel-thue-morse-packet.md` (`94aa979`, 2026-10-31). The same at all levels below $u$, modulo $2^{(L/4)(a-u+1)}$.
- **[INT-8]** `research/eight-wire-cauchy-lattice.md` (first commit `dcd2cc0`, 2026-10-31). A finite module certificate. With the row tensor fixed to the zero state, every $\mathbb Z_{(2)}$-polynomial of degree at most 120 is realized by a column tensor over $\mathbb Z_{(2)}$ for one $L=8$ packet. So are three tapered witnesses at $M=8$, $u=1,2,3$, with taper $h=\lfloor8/u\rfloor$. Verbatim: "This closes the actual-packet realization question for these three finite examples over `Z_(2)`."
- **[INT-P]** `research/cauchy-packet-realization.md` (first commit `bef13f1`, 2026-10-31). An all-size affine realization of every grid-integral polynomial of degree at most $L$ by one packet. Verbatim: "Its degree range is too small to realize the full tapered-Hermite witness at the source's wire scale."
- **[INT-E]** `research/exterior-majority-precision-witness.md` (first commit `070fe00a`, 2026-10-31; cited from version 3.2). Its exact content formula (8) at $I=\{x\}$ is our Lemma 3.1, with equality; its §1 product step ("the deformation is `F_I(T)^g`. Its local contents multiply by `g`.") gives $G_1^P$ with content $P(a+1-i)$. Its majority witness ($|I|=L/2$) reaches $MD_t/(16u)$ for every $L$, for the exterior lift only. Verbatim: "Equations (6)--(14) do not apply to that polynomial."
- **[INT-U]** `research/canonical-packet-upper-frontier.md` (`b53aba63`, 2026-10-31; cited from version 3.2). Verbatim: "At packet length four, the largest possible minimum odd-center content among **all binary tensor pairs with odd original contraction** is 11." It also proves a $p+O(L)$ endpoint-visibility bound for zero-state rows with nonnegative canonical $p$-bit columns and odd contraction, raises the $O(L\log L)$ question, and discusses the distinction between arbitrary rational realizations and canonical inputs that underlies our Proposition 3.4 and the [INT-8] discussion.
- **[INT-V]** `research/canonical-affine-code-visibility.md` (`be863ce9`, 2026-11-01; cited from version 3.2). Verbatim: "The alternating point-row, point-column example has minimum content 31, so 32 bits is the sharp visibility threshold for this finite class."
- **Consequence for our claims.** The polynomial-lattice witness, parity-versus-count, and network membership at $L=8$ are prior work. Our Lemma 3.1 is weaker than [INT-A] and [INT-T] inside one packet, and (version 3.2) it is exactly the case $I=\{x\}$ of [INT-E]'s formula (8). What we add:
  - Corollary 3.2, an equal-aggregate pair inside any network and packing;
  - Proposition 3.4, the remark that additive recovery sees only the span;
  - Corollary 3.5, the propagation of a one-packet certificate to any number of packets of the same length (via products across packets), applied to our $L=4$ computation and to [INT-8];
  - the $L=4$ computations: witness membership for 1 to 3 packets, equal least-tested $\kappa$, and indices $2^{74}$, $2^{285}$ and $2^{759}$.

  Neither those notes nor ours prove the lift for packet length growing as in D.1. [INT-A] itself says that it "does not supply the `Theta(L^2)` loss of the abstract tapered witness".
- **Dias–Lima** [DL] prove the zero-data argument for the clause-product scheme over $\mathbb Q$ (their Lemma 6.2). They state that the preprint's "parity form and tensor contraction escape these limits", and they leave those open.
- **Classical background.** Parity is easier than counting in some settings: Björklund–Husfeldt [BH], the parity Holant classes of Guo–Lu–Valiant [GLV], and the parity-counting self-reduction of Björklund–Kaski–Williams [BKW]. None of these is at the scale of D.1. Our barrier does not contradict them, because it is confined to D.1's shape.

### Barrier 3 (partial sums)

- **Tulsyan** [TUL]. Cut-rank (flattening) barriers for local networks of the counting engines: the permanent row cut, Hamiltonicity and grid levels. The cut-rank lemma (our Lemma 4.1) is the same standard bound. The paper does not treat elliptic curves, decomposition networks, expanders or partial sums; our search of its text for "elliptic" and "expander" found nothing. It also says that no unconditional bound on shared bits is possible without separating P from P^#P, which is the same meta-point as our Proposition 4.5, in a different form.
- **Majdoddin** [MAJ, Remark 2.9]: "A bound above N 3 would be a superlinear lower bound for an explicit degree-4 polynomial, which is out of reach". This is the same kind of meta-barrier, for signed network sums.
- **Kaarelson** [KAA] lists routes he tested that stay at $p^{1/2}$ or need logarithms: filters for list merging, additive characters applied to $S_3$, lattices, and others. He states that "A super-linear wire lower bound for multipliers modulo p, which would settle the question, is not known". He proves no partial-sum cut theorem.
- **Bochum** [BOC] and **2026/3020** [LZR] construct $O(mb)$-edge networks and state no lower bound.
- **Summation polynomials.** Semaev's polynomials, and Kosters–Yeo's NP-completeness of deciding whether $S_r$ vanishes (arXiv:1503.08001), are about a different representation (no auxiliary variables). No network-size lower bound was found there.
- **Not found.** Seed-local or R-oblivious-chain edge bounds for elliptic decomposition networks. The O(b)-edge expander ceiling in this setting. The fixed-target collapse with genericity.

## References

As in the paper (`paper/paper.tex`). Repository identifiers:

- `1337isnot1337/integer-factoring`: the notes were read at head `1b331929bb774ae8dcb8f50cdd10a3243b7c649f` (2026-11-22). First commits:

  | Note | First commit | Date |
  |---|---|---|
  | `cauchy-two-adic-smith.md` | `bbe78b3e2870024ff9a8c3074432a55c1a000c25` | 2026-10-30T22:44Z |
  | `tapered-hermite-precision-witness.md` | `bbe78b3e2870024ff9a8c3074432a55c1a000c25` | 2026-10-30T22:44Z |
  | `canonical-packet-decoder-frontier.md` | `b53aba63842b84c44a171b96f2377ae0aa6aa63f` | 2026-10-31T04:55Z |
  | `canonical-alternating-packet.md` | `dcd2cc0e5df13a5eeb9221a01b81bd7c30262a5d` | 2026-10-31T04:41Z |
  | `multilevel-thue-morse-packet.md` | `94aa97954578d56fa267bb5ee0f29a51544b0700` | 2026-10-31T16:31Z |
  | `eight-wire-cauchy-lattice.md` | `dcd2cc0e5df13a5eeb9221a01b81bd7c30262a5d` | 2026-10-31T04:41Z |
  | `cauchy-packet-realization.md` | `bef13f1b7987440ada0d677cc79bca467f243c0f` | 2026-10-31T04:27Z |
  | `cell-minor-caps.md` | `2d5b86c86ca59a2dead90939c06e813281934ee2` | 2026-10-31T21:49Z |
  | `exterior-majority-precision-witness.md` (v3.2) | `070fe00a87856ebda96b0aee34d943948719fe71` | 2026-10-31T00:04Z |
  | `canonical-packet-upper-frontier.md` (v3.2) | `b53aba63842b84c44a171b96f2377ae0aa6aa63f` | 2026-10-31T04:55Z |
  | `canonical-affine-code-visibility.md` (v3.2) | `be863ce999f5c3f3949afa38fafd9722c7405ad7` | 2026-11-01T05:31Z |
  | `arithmetic-cauchy-powers.md` (v3.2) | `d282ead500f0cc2f8478b97b505475c5e96ea34c` | 2026-10-31T07:37Z |
  | `arithmetic-cauchy-factorial-law.md` (v3.2) | `15bfd3957a6cabf484a59d4449695a1cbddc23ee` | 2026-10-31T07:19Z |
  | `multichannel-rectangular-cofactors.md` (v3.2, [INT-MC]) | `7e1c1d8e6e38239eb4c71655fb619f54accb199a` | 2026-11-01T11:22Z |

- Tulsyan: Hexagon 2611.00149v1. Majdoddin: arXiv:2610.41622v1. Dias–Lima: arXiv:2611.00517v1.
