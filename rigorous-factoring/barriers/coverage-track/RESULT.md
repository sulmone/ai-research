# Coverage track: can we prove H_cov(κ) for κ < 0.0083?

Builder note, 2026-11-28. Files in this folder:
- `proof.tex` / `proof.pdf`: the lemmas, with full proofs (3 pages, compiles).
- `pivot_floor.py` → `pivot_floor_output.txt`: floor of the new pivot design.
- `dilution_floor.py` → `dilution_floor_output.txt`: leverB floor with a fixed old field.
- `leverB.py`, `floor_mnfs.py`: unchanged copies; `leverB_output.txt` is a rerun (same numbers).

## Plain English

**Verdict: BLOCKED for H_cov(κ) as stated. I give one REDUCTION to a weaker,
cleanly stated condition C_σ. C_σ is still open.**

- I proved nothing that gives H_cov(κ) for any κ.
- **The parity barrier applies in a precise form** (Proposition 6). Suppose a
  heavy functional ℓ is nearly fair on the true relation law. Then condition
  that law on "ℓU even". The new law has the same one-, two- and k-point
  incidence counts, up to a factor near 1, and ℓ is never odd. Lemma B, the
  Appendix G counts and every "parity stability" argument use only such
  counts. So these inputs cannot prove (33) for ℓ, not even with a
  sub-exponential K. The sub-exponential slack does not help. In the twisted
  law, odd parity has probability 0, not a small positive value.
- **H_cov with a fixed old field cannot pass 1.923** (Lemma 4). This is the
  committee's observation (r1/astra.md), and I checked it. Draws from the
  other fields never touch the old field's algebraic columns. So (33) forces
  K ≥ L[δ]. When κ is tied to δ, the best floor is **1.9240** (single field).
  The fix is to draw the private row's field at random. Then 1.9105 is again
  the conditional target.
- **New design: rank from pivots, with no parity input** (Lemma 1,
  Theorem 3). Each column gets one public relation in which it is the largest
  odd prime. This gives a triangular block, so the rank is certain. We then
  need L[c_p] private rows. The proof is complete except for one count
  lemma, H_piv. H_piv is a Type-I count, not a parity statement. **But the
  floor is 1.9455.** With the inputs nearest to KeyBreak Appendix G, the
  floor is **1.9464**, which is no gain. The lowest pivots must be smooth at
  the small bound L[c_p]. That is the same balance that gives today's
  1.9464. So **certified rank alone cannot reach 1.923**. A cost below 1.94
  needs the generic rank of random relations, and generic rank needs parity
  information.
- **Weaker sufficient condition C_σ** (Proposition 7). Use L[σ] private rows,
  with σ ≤ 0.81. They are free at c = 1.9105. Then (33) is not needed. It is
  enough that the public relations leave fewer than L[σ] independent
  "nearly never odd" directions. A twisted (barrier) world kills only O(Λ)
  directions, so it does not refute C_σ. But C_σ still needs p_ℓ ≥ L[−κ] for
  most heavy ℓ. Nobody knows how to prove that.

## Route 1: design the heavy functionals away

**Proved.** Lemma 5: take r+1 private rows and any known rank-r map A. A
subset chosen from public data has its sum in ker A, and Lemma A still holds
(the private vectors are computed from the released R_i). This removes ℓ = 𝟏
with 2 rows, and any known family of up to L[0.81] functionals with
L[0.81] rows, at no cost to the floor. Lemma 9: scaling a point by c never
flips 𝟏, because d is odd and every registry-smooth (p) has Σe_i = d. So
𝟏 has no cheap "pairing" fix.

**What remains.** For each ℓ outside row(A), all lifts ℓ+h have the same
private parity. So (33) needs `Pr(ℓS=1) ≤ K·min_h p_{ℓ+h} + η/2`. The
requirement is not weaker, only shifted. The heavy cone has 2^{L[D]}
members, for example the truncated Liouville parities λ_{≤y}, one for each
level y. A known subspace removes only its own members.

**Assessment.** A useful pre-step, not a fix. BLOCKED by Proposition 6 for
every functional that is not designed away.

## Route 2: parity by construction (mixed prescriptions)

**Proved (negative).** In the twisted law μ' of Proposition 6, the cofactor
parity under prescription x is exactly ℓ(x). So "stability" fails as badly
as it can, and μ' still matches all prescribed-ideal counts. Stability
cannot follow from the counts in G.6/G.9/G.25, or from any finite number of
prescribed ideals. The committee's uniform even-parity example is the case
k = d − 1.

**Exact remaining statement.** For heavy ℓ, there must be prescriptions
x ∈ supp ℓ and y ∉ supp ℓ whose cofactor ℓ-parity laws overlap by at least
L[−κ]. This is a parity statement about ℓ itself.

**Assessment.** BLOCKED by the same barrier. Randomizing over structured
families of prescriptions does not change this, because μ' is consistent with
every family at once.

## Route 3: known cancellation

The research library gives Fouvry–Tenenbaum (friable integers in progressions)
and Matthiesen–Wang (ANT 19:10, 2025: smooth values of *fixed systems of linear
forms*). The committee cites de la Bretèche–Tenenbaum and Helfgott (binary
cubics); I did not re-read those two. All of these use
fixed degree, or bilinear (Type II) structure in dense variables. Our
relations are values of a form of degree d → ∞ at L[1/3] points, with norms
near L[2/3]. No Type II range exists there. The elementary n ↔ 2n trick
becomes the free relation v_c, and Lemma 9 shows that it never flips 𝟏.

**Assessment.** BLOCKED. Nothing known gives even a sub-exponential lower
bound for odd parity of these relations.

## Route 4: weaken (33)

**Proved.**
1. Lemma 2 (codimension criterion) and Proposition 7 (C_σ). If some unknown
   subspace H with dim H < L[σ] satisfies `Σ_{ℓ∉H} (1−p_ℓ)^m ≤ 1/4`, then
   L[σ] private rows give a dependency with a private coordinate. Then E.5
   splits N.
2. Lemma 1 + Theorem 3 (the pivot design). The rank is certain, given
   H_piv.

**Exact remaining statements.**
- **C_σ (σ ≤ 0.8099, m = L[D+κ], κ < 0.0083).** In plain words: all heavy ℓ
  except those in a subspace of dimension below L[0.81] must have
  Pr_Q(ℓU=1) ≥ L[−κ]. Per-field strata are allowed. It is weaker than H_cov
  in three ways. It does not compare Q with S. It allows a huge exceptional
  subspace. Twisted worlds do not refute it. But it is open, and laws with
  L[o(1)]-close k-point counts can break it.
- **H_piv** (for the pivot design). For all but L[c_p] columns x, the
  special-q search at x, with child cutoffs below x, finds a relation within
  the tier budget. For rational columns over L[δ] fields with independent
  forms that share G, the proof looks short. Use G.6 (a_P ≥ p_A), the G.9
  two-point bound, and Paley–Zygmund in each field. Independence across
  fields then gives Poisson tails. For algebraic columns, Theorem 3.1 gives
  only a D^{−3A} failure fraction, averaged over a band. This is far from
  the L[−0.1] we need. That gap is why the provable version falls back to
  1.9464.

**Assessment.** The pivot route is sound but has no value for the constant.
It shows that 1.9455 is the floor for any certified-rank design in this
ledger. C_σ is the cleanest open target that the classical barrier argument
does not refute. I estimate under 5% that it can be proved with known tools.

## Floors (relaxed ledger, as in leverB; lower bounds, conditional)

| Design | Needs | Floor |
|---|---|---|
| Today, all rows private | nothing new | 1.9464 |
| leverB, fixed old field, balanced fields | H_cov(κ ≥ δ) | **1.9240** (κ=0), 1.9296 (κ=.005) |
| leverB, random private field | H_cov(0) | 1.9105 (κ<0.0083 keeps it below 1.923) |
| leverB + L[σ] private rows | C_σ, κ = 0 | 1.9105 (rows free for σ ≤ 0.81) |
| Pivots, all columns | H_piv (algebraic part open) | 1.9455 |
| Pivots, algebraic columns free | H_piv (rational only) | 1.9464 (no gain) |

```d2
direction: right
hcov: "H_cov(κ)\nfixed old field" {style.fill: "#f4cccc"}
rnd: "H_cov(κ)\nrandom private field"
cs: "C_σ\n(L[σ] private rows)"
piv: "Pivots\n(no parity)"
bar: "Parity barrier\n(Prop. 6)"
f1924: "1.9240"
f1910: "1.9105"
f1945: "1.9455"
hcov -> f1924: "dilution"
rnd -> f1910
cs -> f1910
piv -> f1945: "H_piv"
bar -> rnd: "blocks"
bar -> cs: "does not refute"
```

## Final verdict

**BLOCKED** for H_cov(κ), κ < 0.0083, by the parity barrier in k-point form
(Proposition 6). This bars every route that uses prescribed-ideal counts,
including routes 1 and 2. With a fixed old field it is also false in effect
(Lemma 4: floor 1.9240).

**REDUCED** to C_σ. This is a strictly weaker sufficient condition that
avoids the twisted-world refutation, but it is open. The only parity-free
route (pivots) costs 1.9455, so a constant below 1.923 needs parity input.
