## (1) Break attempt — no failing step given D.1

I pushed on the six places an error would hide; each survives.

- **Counting identity / sign.** Σ_{j<n}(h a^{-i})^j = n·[a^i=h], since h a^{-i}∈F_p^× has order | n so its n-th power is 1. n^{-1}=−1. Count ≤ n<p recovers an integer. `orthogonal`/`recover_count` close this in Lean. The sign trap (a^{ij} vs a^{-ij}) is exactly what Codex's p=7 check flags; the manuscript uses a^{-ij}. Clean.
- **Single bilinear coupling.** Only ij is a product of two unknowns; h^j and (a^{-1})^{ij} are *fixed-base* powers evaluated locally. So one multiplier (Lemma 2.3, <1100(b+1) edges, degree <136(b+1)^{3/4}) suffices.
- **Block decomposition.** Π_B W_B mod p = h^j a^{-ij} (block_powers); distributing the integer bit-expansion gives S(I)≡Σ_t 2^{Σt_B}C_t (bit_counts). Exact, pre-reduction.
- **Precision.** C_t≤n²<2^{2b}<2^{P0}, P0=2b+1, ℓ=1; `two_adic_outer` lifts exactly. Power-of-two weights reduced mod p outside the net — no O(b²) ring blowup.
- **D.1 fit.** s=Θ(b): O(b) edges; degree max(3,b^{3/4})<⌈s^{9/10}⌉≈b^{0.9}; poly vertices; entries Boolean; per-vertex entry = one modular exponentiation = poly(b)≪2^{As^{9/10}}; equality-tree + subdivision (Eq. 2.1) preserve parsimony and bipartiteness. All simultaneously.
- **Outer loop.** b^r=2^{O(b^{1/4}log b)} tuples × (b+1) recovery rounds × 2^{O(b/√log b)} per contraction = 2^{O(b/√log b)}, poly space (streamed).

I could not break it **conditional on D.1**. The only genuinely unproved step is D.1 itself (it "refutes ETH"; unrefereed). That is the engine, not this reduction.

## (2) Is the premise D.1, or stronger?

Exactly **D.1 as printed** (source-appendixD.txt = LZR Thm 2.2), used as a black box over a single bipartite network with ℓ=1. It does **not** invoke the Lean `AppendixD4.Closed`/`OneStep` interface. Per VERDICT-M2, `Closed` is strictly stronger than D.4's text (arbitrary schedules, caller-chosen start depth/precision; indexed branch access). This reduction needs none of that — a single first-level contraction. So the premise is **weaker than the Lean premise** of 2026/3020, and **identical** to the paper-level premise 2026/3020's own D.2/D.3 use. No vacuity, no extra hidden hypothesis in this specialization (Boolean entries, P0≤Cs satisfied).

## (3) Priority

The **bilinear kernel is prior art**: Wells (IEEE-IT 1984) and Meletiou (Arch. Math. 1993, Eqs. (7)–(10)) already weight equality indicators by index and expand with ij in the exponent; Niederreiter (1980) gives explicit DL formulas; Lahtonen/Winterhof are adjacent. Codex's identification is credible and correctly notes the manuscript replaces Meletiou's weight-i first moment (which has 1/(1−a^j) poles at nongenerators) by interval+bit indicators, restoring validity for arbitrary bases. What is **not** in the literature is the *combination* "bilinear filter + linear-edge multiplier + external bit selection + D.1 ⇒ 2^{O(b/√log b)}". That cost reduction's priority is genuinely open; the manuscript correctly does not claim the identity as new.

## (4) Verdict: **HOLDS-CONDITIONAL**

Honest one-sentence statement: *Assuming OpenAI Appendix D Theorem D.1 exactly as printed (the unrefereed Boolean-tensor contraction bound) and LZR's Lemma 2.3 multiplier, the discrete logarithm in F_p^× for b-bit p is computable deterministically in 2^{O(b/√log b)} time and poly(b) space — improving 2026/3020's 2^{O(b/√log log b)} time and 2^{O(b/(log b)^{1/4})} space, with no consequence for elliptic curves.* Caveats to print alongside: (a) the result is only as sound as D.1, which is extraordinary and unverified; (b) Bilinear.lean checks only the arithmetic core (orthogonality, bit-count lift, block product) — the runtime, graph-size asymptotics, and block/exponent identification remain unformalized paper arguments; (c) priority for the identity rests with Wells/Meletiou.

## Next steps
1. **Formalize the graph-size/degree accounting** (edges O(b), degree <⌈s^{9/10}⌉, P0=2b+1) as a Lean `BTNInstance` meeting a stated D.1 interface, not just the arithmetic. Payoff: converts the remaining paper argument into a machine-checked reduction. Milestone: a Lean lemma producing a witness network for given b with all D.1 hypotheses discharged.
2. **Audit the manuscript's D.1-vs-Closed boundary against VERDICT-M2** to confirm the single-call specialization truly avoids every `Closed`/`OneStep` clause flagged stronger-than-text. Payoff: certifies the weaker premise claim. Milestone: a clause-by-clause table showing the reduction touches only D.4's own schedule.
3. **Settle priority with a direct read of Wells 1984 and Meletiou §II** (fetch full text) to delimit exactly what is new (the cost bound) vs. inherited (the kernel). Payoff: a defensible novelty statement before any public claim. Milestone: a one-paragraph priority note citing Eq. numbers.