# Lever B: can some relation rows be public?

Builder note, 2026-11-28. Files in this folder:
- `leverB.py`: the cost model. It imports an unchanged copy of `floor_mnfs.py`.
- `leverB_output.txt`: the output of `leverB.py` (about 20 s).
- `lemma.tex`: the lemma statements.

## Plain English

**Verdict: NO-GO for the pair now. Lever B is a research target, not a build.**

- **The split is not the problem.** A dependency that has public rows and at least one private row splits N with probability `1 − 2^{1−ω(N)} ≥ 1/2`. The proof is the E.5 fibre argument with no change. The supplement already proves this (r20, "What a public row must contribute").
- **Coverage is the problem.** We must prove that a dependency with a private row exists. With few private rows, this needs the public rows to cover the parity vector of the private row. The supplement's (33)–(34) reduces coverage to one inequality, a parity domination with constant K. Nobody has proved it for any cheap public sampler.
- **Only ordinary relations are cheap.** Any public row that starts from a uniform square with a known root costs the same as a private row. Quadratic-sieve-style public rows have a smaller top value, but their smoothness cannot be proved (this is why a rigorous QS does not exist), and their top-prime law is a thin set.
- **For ordinary relations, (33) contains a parity-barrier statement.** One functional is "all columns". For this functional, (33) asks for a lower bound on how often smooth relations have odd Liouville parity. RH, Dirichlet GRH, Cureton–Thorner and Younis do not give this. The full inequality is a "relations generate the parity space" theorem. It is the same kind of input that Lee–Venkatesan state as a conjecture (their Conjecture 7.82) for the split of a public-only NFS.
- **If coverage were proved**, the honest floor is **1.9105179** with multiple fields and **1.9240469** with one field (K = L[0]). The single private target costs only 1.1006 and never binds.
- **The margin is thin.** The floor rises by about 1.5 × κ when K = L[κ]. It stays below 1.9230 only for κ < **0.0083**. It stays below today's 1.9464 only for κ < 0.0239. With one field it is above 1.9230 for every K.

## 1. What E.5 needs

Source: KeyBreak §2.1, §5.4 (pp. 15–18), Appendix E.4 (Theorem E.5, pp. 91–92), E.6 (pp. 94–96). "E.5" here means Theorem E.5, the conditional root-fibre law.

**Private component.** Each row starts with a secret uniform n-bit block h. The program releases only `R = h² mod N`. Lattice reduction gives a short pair (u, v) with `u ≡ Rv`. The descent writes R as a product of atoms, so that `R ≡ q·∏ψ(a − bα)^c (mod N)` (5.3). The program stores h in a fixed-width record and never compares, sorts or copies it. All timing is padded. Thus nothing public depends on which square root of R was chosen.

**What the screen certifies.** The "private screen" is not a secrecy check. It is the search cost of a private row: a uniform square must reduce to `(u, v)` whose two √N-size coordinates factor into band primes. The smoothness term is `2/(9T²)`; the ECM work to find the band primes is `(2√2/3)T`. Their sum is `P(T) ≥ (4/3)^{1/3} = 1.1006`. Every row pays it, because every row needs its own uniform square.

**The square certificate** (Prop. E.3) is separate. Sampled quadratic characters, fixed before the rows, make sure that a zero parity vector means a true square in every field. It concerns the group of square classes, so it also holds for any public row in the same fields.

**Where 1/2 comes from.** Fix the whole public transcript up to the first private product. It fixes the dependency I and the public root Y. The group µ_N of square roots of 1 acts on each private block. This action keeps every released square and every public decision. So, given the transcript, each selected h_i is uniform among the 2^{ω(N)} roots of R_i, independently. If I has a private row, `X/Y = ∏h_i / Y` is uniform in µ_N. Only X = ±Y fails, so the split probability is `1 − 2^{1−ω(N)} ≥ 1/2`. No character independence is needed.

**What breaks if a row is public.** A public row (ratio 1, or a known root) adds no secret. If all rows of I are public, X and Y are both functions of public data. Then `X/Y ∈ µ_N` is a fixed vector of signs. Its value at each p | N is a Legendre-type symbol at a secret prime. The proof then needs an equidistribution theorem for those signs, which nobody has. This is the heuristic step of every NFS, and Lee–Venkatesan state it as Conjecture 7.82. A dependency that is **mixed** is fine. The only new question is whether a dependency with a private coordinate must exist.

**Count of rows.** With only private rows, C + 1 rows give a dependency by pigeonhole (C = column count = L[D]). This is why the floor charges L[D] private rows at `D + P(T)`. That charge caps D near `c − 1.1006 ≈ 0.84` and gives 1.9464.

## 2. Designs

Let P be the public rows, S the private rows. The dimension of the private projection of the left kernel is `d_s = m_s − rank[P;S] + rank P` (supplement r20). We need `d_s ≥ 1`. With m_s private rows, this needs `m_s > codim(span P) ∩ (directions that S uses)`. The supplement's (34) gives a sharp sufficient form: one private row S is covered by m = 4KD public draws from a law Q with probability ≥ 1/2 if

    (33)  Pr(ℓS = 1) ≤ K·Pr_Q(ℓU = 1) + η/2   for every binary functional ℓ on the registry.

The proof of (34) uses exchangeability. No rank lemma is needed beyond (33). So for every design, the question is "which cheap Q satisfies (33) with K = L[o(1)]?"

| Design | Rigorous split ≥ const? | New lemma needed | Hypotheses beyond RH/GRH/CT/Younis | Floor |
|---|---|---|---|---|
| Today: all rows private | yes (E.5) | none | none | 1.9464 (c2) |
| (a) Mixed: 1 private target + ordinary relations (MNFS) | yes, if covered (E.5 unchanged) | coverage (33) for ordinary relations; contains a Liouville-parity lower bound | none known to suffice; needs a new parity / generation theorem | **1.9105** if K = L[0]; < 1.923 iff κ < 0.0083 |
| (a) same, one field | same | same | same | 1.9240 (> 1.923 for every K) |
| (a′) Mixed: few private rows, codimension bound for span P | yes, if codim ≤ L[D_p] | rank/codimension lemma for an NFS relation matrix | same (open; the rank question of rigorous NFS-DL) | same as (a) |
| (a″) Closed pairs `T₁(p)+T₂(p)` (two descents of one public top prime) | yes, if covered | (33) for this law. It fails on "p-deterministic" functionals; Legendre symbols mod p_i are exact examples (harmless); need "no others" | needs an inverse / generation theorem | same as (a) (the tier binds) |
| QS-style public rows (`t² − N`, known root) | yes, if covered | rigorous smoothness of `t² − N` (open: rigorous QS) + law matching on a thin set | yes in effect (open) | not modelled |
| Public rows from uniform `t²` (known t) | yes, K = 1 | none | none | no gain: costs the private screen (the supplement's baseline) |
| (b) Character sums replace the hidden square | **no** | equidistribution of the sign vector X/Y at the secret primes p, q dividing N | yes: Lee–Venkatesan Conj. 7.82 type | — |
| (c) Schnorr–Seysen–Lenstra / class groups | yes, but at L[1/2] | relations come from reduced forms of size ~√N; no L[1/3] version | none at L[1/2] | L[1/2]: out of range |
| (d) Randomize the square root (Couveignes/Montgomery) | **no** | in odd degree the field root is unique up to ±1; the only freedom is the choice of dependency, which reduces to (b) | as (b) | — |

**Notes on each design.**

(a) The split is proved. The cost is proved (this is Coppersmith's or GNFS's relation cost). Only (33) is open. Its small-weight cases look provable: for ℓ with a small total incidence mass, Bonferroni with exact counts of relations divisible by one or two prescribed ideals gives `Pr(ℓU=1) ≥ ½·Σπ(x)`. KeyBreak's Appendix G counts give these counts under Dirichlet GRH. Heavy ℓ are the problem. For `ℓ = all columns`, `ℓU` is the Liouville parity of `G(P)·N(a − bα)` (up to sign and Q columns). If the private row has odd Liouville parity with probability > η/2, then (33) needs `Pr_Q(λ = −1) ≥ L[−κ]` on smooth relations of one fixed field. This is a parity-barrier statement for values of a binary form of degree d → ∞. No sieve or zero-free input gives it. The Poisson view does not help: for heavy ℓ that include small primes, "exactly one odd column" is exponentially rare (it means the value is p·square).

(a′) is the same gap in rank language. Coupon collection makes the unhit columns few with L[D + o(1)] rows. A proof of rank is a random-matrix theorem with dependent, heavy-tailed rows. It is the open rank step of rigorous NFS-DL.

(a″) is new here and worth a note. Pairs of descents of one top prime p are closed (ratio p/p = 1). They need no private screen, so they cost only old near + chain + tier. The private row is `S = Σ_t T(p_t)`. A Fourier step gives `Pr(ℓS=1) ≤ Pr_S(∏_t s_ℓ(p_t) = −1) + O(k)·Pr_Q(ℓU=1)`. Here `s_ℓ(p)` is the majority parity of ℓ on the descents of p. The second term is fine (K = O(k) = L[o(1)]). The first term needs: "if ℓ is nearly fixed on the descents of each p, then s_ℓ is nearly a Legendre product `∏(p/p_i)^{ε_i}`". The Legendre functionals exist, on the certificate event. For any row, `(R/p_i) = (q/p_i)·χ_{𝔭_i}(γ)` is a linear functional on the parity span, and it is fixed on T(p) as `(p/p_i)`. They are harmless, because the top primes of S satisfy `∏(p_t/p_i) = (uv/p_i) = 1`. Proving that **no other** near-fixed functional exists is an inverse ("generation") theorem. It is open.

(b) X/Y at p | N equals `(X/p)·χ_{𝔭}(β)` (for p ≡ 3 mod 4). This is a product of characters evaluated at a **fixed secret** prime. The algorithm's randomness (field, points) does not act on p. GRH gives equidistribution over primes, not at one prime. This is exactly the step that Lee–Venkatesan leave as a conjecture.

(c) Lenstra–Pomerance (1992) is rigorous under GRH, but only at L[1/2, 1]. Random-exponent relations make generation provable, but their reduced elements have norm about √|disc| ≈ N^{1/2}, and N^{1/2}-size smoothness at L[1/3] bounds is too rare. In a degree-d NFS field, `disc ≈ M^{2d} ≈ N²`, which is worse.

(d) The field square root is unique up to sign in odd degree. Couveignes and Montgomery compute the same element. Twisting by a public square cancels. A hidden twist is a private row. So the only random choice is the dependency, and that is design (b).

## 3. Cost model (most promising design: (a), conditional on (33))

The change against `floor_mnfs.py`:
- **Remove** the L[D] private rows. **Add** one private target. Its private screen and old near are paid once (budget j = c): `min_T max(P(T), j_old(T)) = 1.1006` at T = 0.778.
- Public supply: `2e − R − A + δ ≥ D + κ` (that is, 4KD relations, K = L[κ]).
- Public points `2e`. Algebraic tests `2e − R + δ`.
- Prescribed sparse solve `2D + κ` (Wiedemann; supplement r20).
- Products and roots `35(D + κ)/17` (all sampled public rows may enter).
- The old field is one of the L[δ] public fields, so S's columns are public columns. GAP(transfer) does not arise: each relation lives in one field.

Results (`leverB_output.txt`):

| κ (K = L[κ]) | MNFS floor | one-field floor |
|---|---|---|
| 0 | **1.9105179** (D = 0.928, δ = 0.100, κ_deg = 1.414) | **1.9240469** (D = 0.9345) |
| 0.002 | 1.9135411 | 1.9267928 |
| 0.005 | 1.9180516 | 1.9310738 |
| 0.010 | 1.9255114 | 1.9377970 |
| 0.020 | 1.9405534 | 1.9515956 |

- Break-even with GNFS 1.9230: κ < 0.00833 (MNFS only).
- Break-even with today's 1.94637: κ < 0.02387.
- Binding rows at κ = 0: products and roots `35D/17` = public points `2e` = algebraic tests. The private target (1.1006) is far below.
- Guards hold at both optima (`A < 36κ/25`, `X < 25κ/12`, `eκ² > 6/5`, `1/κ³ < 15/4`).
- Cross-check: the supplement's own r20 conditional target (b fixed, draw cost 1.09, κ = .005) is reproduced exactly: 1.937642213371.

These floors are lower bounds of the same kind as the mnfs-track (c) rows: chain, bridges, entry, cleanup and probes cost zero. They are also **conditional** on (33).

## 4. GO / NO-GO

**NO-GO** for the pair to build on public rows now.

Exact reason. The split guarantee holds. The cost of the public relations is proved. But the coverage inequality (33) with K ≤ L[0.0083] is needed to cross 1.9230, and nobody has proved (33) for any public sampler cheaper than a private row. For ordinary relations, (33) includes a lower bound on odd Liouville parity of smooth binary-form values (the parity barrier). In full it is a generation theorem for the parity space of NFS relations, modulo the Legendre directions. RH, Dirichlet GRH, Cureton–Thorner and Younis give first and second moments of incidence counts. These handle small-weight functionals only.

**GO for the researcher, as a scoped open problem**, with these targets (statements in `lemma.tex`):
1. Lemma A (mixed split): proved; restated for the record.
2. Lemma B (small-weight coverage): a provable piece. Sketch in `lemma.tex`. It uses Appendix G counts with one and two prescribed ideals.
3. Hypothesis H_cov(κ): the exact missing statement. Proposition C shows that H_cov contains the Liouville instance, so the researcher sees the difficulty at once.
4. Theorem D (conditional floor): H_cov(κ) ⇒ floor `f(κ)`, with `f(0) = 1.9105179`.

What would change the verdict: a proof of H_cov for heavy functionals (for example a "pretentious" inverse theorem: a ±1 completely multiplicative function on ideals and primes that is nearly constant on smooth relations must be near a Legendre product mod the primes of N), or a public sampler with a built-in random exponent that makes generation provable at L[1/3] cost. I know of neither.

```d2
direction: right
split: "Mixed split\n(E.5 fibre law)\nPROVED"
cov: "Coverage (33)\nK ≤ L[0.0083]\nOPEN"
cost: "Public relation cost\n(Coppersmith)\nPROVED"
floor: "Floor 1.9105\n(conditional)"
priv: "One private target\n1.1006, never binds"
split -> floor
cov -> floor: "needed"
cost -> floor
priv -> floor
liou: "Liouville parity of\nsmooth relations\n(parity barrier)"
liou -> cov: "contained in"
```

## Sources

- KeyBreak [K]: `factoring/F3/src-manuscript/sjtu.txt`, §2.1, §5.1–5.4, Appendix E.1, E.4 (Thm E.5), E.6, (E.27).
- T3 supplement r20: `pair-factoring/work/T3/supplement.tex`, ¶"What a public row must contribute" (l.5051), ¶"How much rank a public sampler must cover" (33)–(34) (l.5236), ¶"A conditional cost target" (l.5320).
- J. Lee, R. Venkatesan, *Rigorous analysis of a randomised number field sieve*, J. Number Theory 187 (2018) 92–159, arXiv:1805.08873: relations are found rigorously at (64/9)^{1/3} and 1.9019; a non-trivial split needs their Conjecture 7.82 (abstract and §2, read through the search tool's extract).
- H. W. Lenstra Jr., C. Pomerance, *A rigorous time bound for factoring integers*, JAMS 5 (1992): L[1/2, 1] under GRH (cited from memory, not re-read).
