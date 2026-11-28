# grh-lean-consequences: conditional reductions toward consequences of GRH, in Lean 4

Lean 4 proofs of **conditional reductions** toward some classical consequences of GRH for
Dirichlet L-functions, connected to a public Lean proof of GRH (grh-lean); and Lean proofs of
self-contained algebraic and combinatorial steps of IACR ePrint 2026/3020.

> Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her
> self-hosted home AI system, and reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon,
> Claude Fable 5.2). See "Provenance and AI disclosure".

- **The report:** [paper/paper.pdf](paper/paper.pdf) (historical snapshot of 27 November 2026), a short technical report built
  from this README, NOVELTY.md and CHECKS.md (source [paper/paper.tex](paper/paper.tex); rebuild
  with `sh paper/build.sh`). [paper/FIDELITY.md](paper/FIDELITY.md) maps each section of the
  report to the reviewed text. The report was reviewed in one round by the same AI committee
  (Astra, Carbon, Fable: all "ready after minor fixes"; fixes applied, answers in
  [review/DEFENSE-REPORT.md](review/DEFENSE-REPORT.md)). No human has refereed it. A later correction round, from an audit by an independent AI reviewer and amended by the same committee (27 November 2026), is recorded in [review/DEFENSE-HANDOFF.md](review/DEFENSE-HANDOFF.md); the final release review in [review/DEFENSE-RELEASE.md](review/DEFENSE-RELEASE.md).
- **Code:** [code/](code/) is the Lake project: the core library `code/GrhConsequences/`, the
  bridge `code/bridge/`, the scripts `code/scripts/` and the logs `code/checks/`. Run Lake
  commands from `code/`; `bash code/scripts/check-all.sh` replays every check from the project
  root.
- **Review:** the committee rounds are in [review/](review/) (`DEFENSE-R1.md` to
  `DEFENSE-R3.md`, and `DEFENSE-REPORT.md` for the report); the publication review converged at
  round 3.

[![Dependency chain](paper/figures/chain.svg)](paper/figures/chain.svg)

*The dependency chain. Green: proved (here or upstream). Red, dashed edge: the open link
"GRH ⇒ X" in this package. The grey box shows the separate GPL-3.0 bridge. It supplies the subgroup bound at C = 21/5 and the strong smoothed bound. Source: [paper/figures/chain.d2](paper/figures/chain.d2) (render with
`d2 chain.d2 chain.svg`).*

## Status

- **These are conditional reductions with explicit analytic hypotheses; no theorem here is yet a
  consequence of GRH alone.** Every GRH result keeps an open analytic hypothesis "GRH ⇒ X", where X is an explicit character-sum or subgroup bound
  (Bach 1990, Bach 1997). The skeleton route (`deterministic_primRoot_skeleton_grh`) keeps a
  chain of two open implications instead: GRH ⇒ log-derivative bound (Step A), and
  log-derivative bound ⇒ weak smoothed bound (Steps B/C). The `code/bridge/` project imports
  grh-lean's proof of GRH, but that import only turns the hypothesis "GRH ⇒ X" into "X". So the
  bridged theorems are consequences of the bound X, which this package assumes. GRH does no other logical work
  here yet.
- Prior Lean work proves the substantive estimates behind two of the hypotheses: the unit form
  of Bach's subgroup bound (ankeny-grh, lls-grh), and the strong smoothed estimate for primitive
  characters at integer cutoffs (`Ankeny.norm_bachSum_le` and
  `Erdos985.Analytic.bach_principal_of_GRH`, in the same senamakel collection). The [GPL-3.0 bridge](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge)
  supplies the subgroup bound at C = 21/5 and the strong smoothed bound.
  Package A keeps its original Lean declarations, hypotheses and Apache-2.0 license.
  For `PrimRoot.BachLemma21` and for Step A / Steps B/C we found no Lean proof.
- Rudich–Rousseau's factoring theorem enters the core library as a hypothesis and is
  discharged in `code/bridge/` by their Lean proof. The cost statement is oracle-call accounting:
  it bounds the machine steps over the list of oracle queries. It does not run `primRoot` on a
  Turing machine.
- The ePrint 2026/3020 part formalizes **standalone steps** of that paper, each with named
  hypotheses. It does not formalize the paper's algorithm or its main theorem, and it does not
  show that the paper is correct.
- We claim no new theorem of mathematics.

## What is new here

As far as our search found, what is new is the formalization of three things:

1. **An executable complete-factorization variant of the classical primitive-root
   construction.** `PrimRoot.primRoot` factors `p − 1` completely through a
   smallest-prime-factor oracle, finds one witness `a_ℓ` with `a_ℓ^((p−1)/ℓ) ≢ 1` per prime
   factor `ℓ`, and returns the product of the components `a_ℓ^((p−1)/ℓ^e)`. Lean proves that the
   output is a primitive root whenever the oracle is correct and every witness scan succeeds.
   The witness search bound is derived from Bach 1997, Lemma 2.1 (an ERH character-sum bound),
   or from a subgroup bound. This is the classical construction; Bach 1997 (Algorithm 3.1,
   Theorem 3.2) uses the same product idea with only a *partial* factorization and returns a
   list of candidates. We formalize the full-factorization case only.
2. **Oracle-call accounting instantiated with Rudich–Rousseau's time bound.** With their Lean
   Turing machine for `Nat.minFac` (finite stack alphabets), the machine steps over the oracle
   queries of factoring `N` total at most `log₂ N · C_k · 2^(size N / k)` for every `k ≥ 1`.
   Lean ties the factorization to exactly these queries (`factorize_eq_map_oracleCalls`).
   Division, exponentiation and the scan are not costed.
3. **Lean proofs of standalone steps of IACR ePrint 2026/3020** (algebraic and combinatorial
   cores, each under named hypotheses): Lemma 4.4(a)–(b) (cardinality and halving),
   Proposition 4.1 (given coverage), Lemma 3.2 with the 7/8 coverage (under `HashHyp` and the
   numerical assumptions), and the recombination identity behind Lemma 5.1(ii) modulo (D.12).
   Three further files formalize lemmas **motivated by** proposals from an unpublished AI review
   of the paper. The paper's authors report that their theorems were verified in Lean on the
   Prove2Me platform. On 27 November 2026 the Prove2Me cards showed statements only. Public
   Formalpedia material for the same theorems is at
   [prove2me/formalpedia@627eb172, `envs/0df444a`](https://github.com/prove2me/formalpedia/tree/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a). The companion package
   [`independent-replays`](../independent-replays/records/detdlp/REPORT.md) reconstructs the
   conditional root `DetDLP.theorem_1_1_from_appendix_d` from that material and checks it at the
   published conditional type, with the premise `OpenAIAppendixDPremise` still explicit. The
   original proof bodies have not been compared with that reconstruction or with our files
   (see "Prior and parallel work").

## What each final theorem assumes

| Theorem (Lean) | Open hypothesis left | Prior work and separate checks |
|---|---|---|
| `GrhBridge.primRoot_final` | `GRH ⇒ ∃ A, PrimRoot.BachLemma21 A` (Bach 1997, Lemma 2.1) | not found in Lean; outside the scope of the adapter below |
| `GrhBridge.primRoot_final_subgroup` | `Miller.BachFromGRH C` (Bach 1990, Theorem 2 form) | the unit form, which implies ours (`Miller.bachSubgroupBound_of_unit`): ankeny-grh (`C = 21/5`), lls-grh (`C = 2`) |
| `GrhBridge.deterministic_primRoot_skeleton_grh` | Step A (`CharSum.GRHtoLogDerivBound`) and Steps B/C (`CharSum.LogDerivToSmoothed`), two open implications | not found in Lean; outside the scope of the adapter below |
| `GrhBridge.miller_witness_grhLean` | `Miller.BachFromGRH 2` | as for `primRoot_final_subgroup` (lls-grh, `C = 2`) |
| `GrhBridge.miller_witness_grhLean_smoothed` | `GRH ⇒ ∃ C, CharSum.SmoothedPsiBound C` | the primitive integer-cutoff estimates of ankeny-grh and erdos-985 (prior work); the GPL bridge supplies the all-character, real-cutoff bound via DirichletSmoothing |
| `Eprint3020.*` | the hypotheses named in the table of section 3 | — |

The primitive-root predicate is `orderOf (x : ZMod p) = p − 1` (multiplicative order in
`ZMod p`); it forces `x` to be a unit that generates `(ZMod p)ˣ`.

## Prior and parallel work

For the subgroup route, prior work reports the unit form of Bach 1990's bound, which implies
ours. Read these first. The original survey read README files and one statement file. The GPL bridge records the checks for both routes below.

- **senamakel/lls-grh** (github.com/senamakel/lls-grh, commit
  649ccd812871bba1c41e7a9783ac267d4bdce574, GPL-3.0, Lean v4.36.0). By its README it proves,
  from GRH stated as `DirichletLNonvanishingRightOfHalf`, every theorem of
  Lamzouri–Li–Soundararajan (2015), **Bach's subgroup bound with constant 2 in the unit form**
  (`LLS.bach2_of_GRH : Ankeny.BachSubgroupBound 2`), the least nonresidue bound `2 log² p`, and
  **Miller's test with witnesses `a ≤ 2 log² n`** (`LLS.miller2_of_GRH`). Its README records
  fifteen `native_decide` axioms for the constant-2 results.
- **senamakel/conjectures-lean** (commit f34a5482921096c7f0a7c40e43aca1dc21987635, GPL-3.0),
  folders `ankeny-grh` (`Ankeny.bach_of_GRH : BachSubgroupBound (21/5)`, with eight
  `native_decide` axioms by its README), `miller-grh` (deterministic Miller–Rabin and an
  executable test proved correct), `bach-corollaries-grh` (small generators of `(ℤ/m)ˣ`,
  deterministic Solovay–Strassen, Miller's factoring reduction) and `shoup-grh` (the least
  primitive root `g(p) ≤ C ω(p−1)^{21/5} (log p)²`). `ankeny-grh` also has
  `Ankeny.leastNonresidue_of_bach`, the quadratic case of our nonresidue reduction.
- Their GRH comes from `leanprover-community/riemann-hypothesis`, the community-maintained
  version of L. Alpöge's Lean proof. Ours comes from `lsernau/grh-lean` (commit
  72fead102f663d5c7a407964a13dc0cf9d977207), which its README describes as a separate, shorter
  rewriting of Alpöge's proof. Both state GRH with a `Statements.lean` taken from Alpöge's
  proof; we checked the text only for grh-lean. We did not record which riemann-hypothesis
  commit the senamakel projects use.
- **The two subgroup predicates differ.** `Ankeny.BachSubgroupBound c` (ankeny-grh,
  `Ankeny/Statement.lean` at the commit above) asks for a **unit** `a ∉ H` with
  `a.val ≤ c log² q`. Our `Miller.BachSubgroupBound c` asks for a positive integer
  `a ≤ c log² n` such that no unit equal to `a` lies in `H`; a non-unit counts as omitted (mod 6
  with `H = {1}`, ours accepts `a = 2`, while the least unit outside `H` is 5). Ours is Bach 1990's
  Theorem 2 form; the unit form corresponds to his Theorem 3, where he proves constant 3. The
  unit form implies ours with the same constant; Lean proves this for our own restatement of
  the unit form (`Miller.UnitSubgroupBound`, `Miller.bachSubgroupBound_of_unit`).
- **The Apache Miller section (`code/GrhConsequences/Miller/`) is not new and is weaker** than that work.
  The separate GPL project proves the sharp exponent-eight cutoff from the seven-eighths strip. [sharp-miller-cutoff](https://github.com/sulmone/ai-research-gpl/tree/main/sharp-miller-cutoff).
- **ePrint 2026/3020 in Lean elsewhere.** The paper (p. 23) states that its theorems "passed
  the Lean verification on https://prove2.me/". On 27 November 2026 the public cards there showed
  `DetDLP.theorem_1_1_from_appendix_d` and `DetDLP.proposition_3_3_from_appendix_d` as proved,
  each with the hypothesis `OpenAIAppendixDPremise`, and the paper's Theorem 2.2 as open. On that
  date the cards showed no proofs, axiom lists or dependencies without a login. Public
  Formalpedia solution files are at [prove2me/formalpedia@627eb172, `envs/0df444a`](https://github.com/prove2me/formalpedia/tree/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a)
  (for example [the Theorem 1.1 solution](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_theorem_1_1_from_appendix_d.lean)). **Checked:** `independent-replays`
  reconstructs the conditional root from that material and Lean accepts it at the published
  conditional type ([report](../independent-replays/records/detdlp/REPORT.md)). **Not compared:**
  the original intermediate proof bodies in each submission's environment, and Theorem 2.2. Our
  `Eprint3020` files are independent of that work and fully public; we cannot say which steps
  overlap.
- Details and the search record are in NOVELTY.md.

## Contents

| Folder | What it contains | Depends on |
|---|---|---|
| `code/GrhConsequences/CharSum.lean` | The GRH statement (verbatim copy of grh-lean's), the smoothed prime sum `psi1`, and the open analytic hypotheses | Mathlib |
| `code/GrhConsequences/PrimRoot/` | The group theorem, factoring through a smallest-prime-factor oracle, the executable function `primRoot`, the nonresidue bound from each form of the analytic hypothesis | Mathlib |
| `code/GrhConsequences/Miller/` | Miller's reduction (strong liars lie in a proper subgroup), small Miller witnesses from a subgroup bound | Mathlib |
| `code/GrhConsequences/Eprint3020/` | Standalone steps of ePrint 2026/3020, three lemmas motivated by its review, a toy instance of `HashHyp` | Mathlib |
| `code/bridge/` | Discharges GRH with grh-lean and Rudich–Rousseau's Theorem 1 with their proof | the core library, grh-lean, Rudich–Rousseau |
| `code/scripts/` | `Axioms.lean` and `check_axioms.py` (axiom records), `bridge-build.sh` and `bridge-inner.sh` (sandboxed bridge build; any failed step gives a nonzero exit), `bridge-negative-tests.sh` (checks that injected failures are caught), `check-all.sh` (clean replay of every check), `numerics/` (Python observations on two hypotheses) | |
| `code/docs/recombination-identity.md` | The dictionary between ePrint 2026/3020 §5.1 and the Lean recombination files | |
| `CHECKS.md`, `code/checks/` | Commands, results and logs of the clean replays | |
| `NOVELTY.md` | Prior-art search and what is new | |
| `paper/` | The technical report (`paper.tex`, `paper.pdf`, `refs.bib`, `build.sh`, `FIDELITY.md`, `figures/`) | |
| `review/` | The committee rounds and our answers (`DEFENSE-R1.md`–`DEFENSE-R3.md`, `DEFENSE-REPORT.md`, `DEFENSE-HANDOFF.md` for the correction round after an independent review, and `DEFENSE-RELEASE.md` for the final release review) | |

```
                 Mathlib (56a005855ea17e0b0958f73ec801ae140b0a1679)
                        |
          +-------------+--------------------+
          |                                  |
   core library: GrhConsequences        grh-lean (72fead1,     Rudich-Rousseau
   (GRH, RR Theorem 1 and the            grh-compact)          (c91cc3f)
    analytic step are hypotheses)            |                     |
          |                                  |                     |
          +---------------> bridge/ <--------+---------------------+
                    (GRH and RR Theorem 1 discharged;
                     the analytic step is still a hypothesis)
```

## What is proved

"Proved" below means: the Lean kernel accepted the proof, and `#print axioms` lists only
`propext`, `Classical.choice` and `Quot.sound` (some theorems use a subset). No Lean file in this
repository uses `sorry`, `admit`, `native_decide` or an `axiom` declaration (a comment
mentions `native_decide` once). CHECKS.md has the output.

### 1. Primitive roots (`PrimRoot`)

Proved with no hypothesis:

```lean
-- the group theorem, for any finite commutative group (factorization given as data)
theorem PrimRoot.orderOf_prod_witnesses_of_factorization [CommGroup G] [Fintype G]
    (F : Finset ℕ) (e : ℕ → ℕ) (hF : ∀ ℓ ∈ F, ℓ.Prime) (he : ∀ ℓ ∈ F, 0 < e ℓ)
    (hprod : ∏ ℓ ∈ F, ℓ ^ e ℓ = Fintype.card G)
    (a : ℕ → G) (ha : ∀ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ) ≠ 1) :
    orderOf (∏ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ ^ e ℓ)) = Fintype.card G

-- the executable function is correct for a correct oracle whenever every scan succeeds below B
theorem PrimRoot.primRoot_orderOf [Fact p.Prime] (spf : ℕ → ℕ)
    (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) (B : ℕ)
    (hB : ∀ ℓ ∈ (p - 1).primeFactors,
      ∃ a, 2 ≤ a ∧ a < B ∧ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1) :
    orderOf ((primRoot spf p B : ℕ) : ZMod p) = p - 1
```

Also proved: `factorize spf N = N.primeFactorsList` for a correct oracle;
`factorize spf N = (oracleCalls spf (Nat.log 2 N) N).map spf` for any oracle; at most `log₂ N`
oracle calls, each on an input `≤ N` (`oracleCalls_length_le`, `oracleCalls_le`); the length of
`Computability.encodeNat m` is `Nat.size m`; correctness with `B = p` and no hypothesis
(`primRoot_orderOf_full`). Not a proof, but run during the build: `#eval` gives
`primRoot Nat.minFac 1000003 1000003 = 32032` (PARI's `znorder` confirms it is a primitive root).

Rudich–Rousseau's Theorem 1 enters as the `Prop` `PrimRoot.RRTheorem1` (their
`Factoring.subexponentialRate` with `FactorsWithin` unfolded; the alphabet-finiteness clause is
pulled in front of `∀ k`, which is equivalent). From it:

```lean
theorem PrimRoot.RR_factorize_cost_bits (hRR : RRTheorem1) :
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (Nat.size N / k))
```

This bounds the machine steps over the oracle queries only, charging one query per
factoring step (the recursion of `factorFuel` mentions `spf N` twice; the accounting assumes the
answer is reused). Division, modular exponentiation and the scan are not costed, and there is
no Turing machine for the whole algorithm.

The witness scan needs an analytic input. We prove the nonresidue bound (a witness `a ≥ 2`; the
statements do not assert that `a` is prime) from each form of it:

- `witness_le_of_bach21`: from `BachLemma21 A`, `a ≤ 4A²(1 + log p)² + 1`;
- `witness_le_of_smoothed`: from `SmoothedPsiBound C`, `a ≤ 16C²(log p)² + 1`;
- `witness_le_of_smoothed_weak`: from the weak form, which has an extra factor `(1 + log x)²`
  in the error, `a ≤ (324 C log p)⁴ + 1`;
- `witness_le_of_subgroupBound`: from `Miller.BachSubgroupBound C`, `a ≤ C (log p)²`.

The final theorems are in the bridge (`code/bridge/GrhBridge/PrimRoot.lean`):

```lean
theorem GrhBridge.primRoot_final
    (hA : CharSum.DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, PrimRoot.BachLemma21 A) :
    (∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (Nat.size N / k))

-- abbreviated; full statement in bridge/GrhBridge/PrimRoot.lean
theorem GrhBridge.primRoot_final_subgroup {C : ℝ} (hB : Miller.BachFromGRH C) :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (subgroupScanBound C p) : ℕ) : ZMod p) = p - 1 ∧ ...) ∧
    ∃ M : Turing.TM2ComputableInTime ..., (∀ k, Finite (M.tm.Γ k)) ∧ (the same cost bound)
```

Here `bachBound21 A p = ⌊4A²(1 + log p)² + 1⌋ + 1` and `subgroupScanBound C p = ⌊C (log p)²⌋ + 1`
(noncomputable real floors). How to read them:

- Each is a **conjunction**. The first conjunct runs `primRoot` with the function `Nat.minFac`
  as oracle. The two counting conjuncts hold for any oracle. The last conjunct is the oracle
  accounting above; it does not mention `p` or `primRoot`, and the only link to the first
  conjunct is that `M` computes `Nat.minFac` and that `factorize` uses exactly the queries in
  `oracleCalls`.
- Since GRH is proved, the hypothesis `hA` is equivalent to `∃ A, BachLemma21 A`, and `hB` to
  `BachSubgroupBound C`.
- **Prose, not Lean:** with these bounds, a full implementation would spend time `p^{o(1)}`,
  dominated by factoring `p − 1`. We have not proved any total running time.

### 2. Small Miller witnesses (`Miller`)

Proved with no hypothesis (Miller 1976):

```lean
theorem Miller.strongLiars_le_proper_subgroup (n s d : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnp : ¬ n.Prime) (hsd : n - 1 = 2 ^ s * d) (hd : Odd d) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ a : (ZMod n)ˣ, IsStrongLiar n s d (a : ZMod n) → a ∈ H
```

From the subgroup bound `Miller.BachSubgroupBound C` (every proper subgroup of `(ZMod n)ˣ`,
`n > 1`, omits some positive integer `a ≤ C (log n)²`, where a non-unit counts as omitted; see
"Prior and parallel work"), every odd composite `n` has a Miller witness `a ≤ C (log n)²`
(`exists_small_millerWitness`). From `SmoothedPsiBound C` we prove the subgroup bound with
`16 C² (log n)² + 1` (`subgroupBound_of_smoothed`). Kernel `decide` checks cover all odd
composites below 1000. In the bridge:

```lean
theorem GrhBridge.miller_witness_grhLean (hBach : Miller.BachFromGRH 2) (n : ℕ) (hn : 1 < n)
    (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ Miller.IsMillerWitness n (a : ZMod n)
```

`BachSubgroupBound 2` is not refuted by small cases: `code/scripts/numerics/check_miller_bach.py`
checks it for every `n ≤ 30000` (`n = 2` holds vacuously, since `(ZMod 2)ˣ` is trivial). Prior
Lean work proves this Miller statement with no open hypothesis.

### 3. Standalone steps of ePrint 2026/3020 (`Eprint3020`)

The paper: S. Liu, B. Zhang, K. Ren, "A Deterministic Subexponential-time Algorithm for the
Discrete Logarithm Problem", IACR ePrint 2026/3020 (dated 23 November 2026). Its main theorem
assumes the Boolean tensor contraction theorem of OpenAI's preprint "The Exponential Time
Hypothesis is false" (25 October 2026, Theorem D.1; the paper's Theorem 2.2). These files
formalize steps that do not use that theorem. Where the paper takes a fact from its Theorem 3.1,
the fact is an explicit hypothesis. The Lean names follow the paper's numbering
(`lemma_4_4_a`, `lemma_3_2`, `lemma51_ii`); each names **the formalized core under the listed
hypotheses**, not the paper's full lemma.

| Paper item | Lean | Formalized | Assumed or not formalized |
|---|---|---|---|
| Lemma 4.4(a)–(b), algebraic core | `CosetUpdate.lemma_4_4_a`, `lemma_4_4_a'`, `lemma_4_4_b`, `update_eq_coset`, `kerLat_contains`; mod-12 example by `decide` | cardinality `card A' · M = card A · g*` of a nonempty update, and halving when the representative violates the congruence; the update is a coset of the kernel lattice | the HNF update and its bit cost; `update_eq_coset` takes a satisfying lift as input |
| Proposition 4.1 | `FixedShift.prop_4_1`, `abstract_soundness` | soundness: the labels equal the discrete logs, uniquely mod `M` | coverage `hcover` (from the paper's Theorem 3.1); `G = ⟨P⟩` with `addOrderOf P = M`; (4.1) and (4.2) |
| Lemma 3.2 and the 7/8 coverage | `Coverage.lemma_3_2`, `coverage_of_Phi_lt`, `expect_Phi_le`, `avg_W`, `var_W_le`, `avg_C_le_paper`; toy instance `CoverageExample.hashHyp_toy` | `E[Φ] ≤ 373/336`, a seed with coverage strictly above `7/8`, and a 2m-term decomposition of every element | `HashHyp` (marginal `θ`, pairwise `≤ θ²`); `4096 m ≤ q`, `µ ≥ 16 · card G`, `card G / n ≤ 64/63`; the concrete affine hash family; the deterministic seed search (a good seed exists by averaging). The toy instance shows `HashHyp` alone is satisfiable, not the numerical assumptions |
| Lemma 5.1(ii), algebraic core | `Recombination.NodeData.lemma51_ii`, `lemma51_ii_superset`, `BTN.btn_lemma51_ii`, `btn_lemma51_ii_two_adic`, `btn_lemma51_ii_ZMod`, `NodeData.child_eq_packets` | the conditional ring identity `F_η ≡ Σ_β Π_g Z_{g,β}(η_g) (mod I)` pointwise in `η`, with each group child reading only its own boundary bits | (D.12) of OpenAI's Appendix D (`BTN.D12`); `c_{x,Z} ∈ J^{w_Z}`; `J^p ≤ I`; the child networks, packet locality, mode count, enumeration and part (iii). No instance of `D12` with a nonzero mode is given |
| Motivated by review proposal: second-moment isolation | `SecondMoment.main_A`, `main_B`, `sol_ge_nonzero` | a finite pointwise lower bound on `Pr[X_R = 1]` | independent per-slot seeds; (H1) `Pr[A ∈ F_i] = θ`; (H2) `Pr[A, B ∈ F_i] ≤ θ²`; the limit `3/16 − o(1)` |
| Motivated by review proposal #2: Bézout extraction | `Bezout.dependency_cancels`, `bezout_combine`, `primitive_form_surjective`, `primitive_form_fiber_card` | cancellation, `d • P = Q`, equal fibres of `v ↦ wᵀv` for `gcd(w) = 1` and `M ≠ 0` (for `M = 2`, `w = 0` the fibres are not equal) | an additive group annihilated by `M`; a supplied null relation `wᵀA = 0`, or two relations with `gcd(V₁, V₂, M) = 1`; independence after row acceptance; the `6/π²` probability |
| Motivated by review proposal #1: parity descent | `ParityDescent.descend_mem` | greedy descent by prefix parity ends at a witness | a finite set of bit vectors of odd size; gadget parsimony; oracle cost |

The "review proposals" come from an AI review of the paper that is not published. The three
rows marked "motivated by" are standalone lemmas; we make no claim that they match a published
text. `lemma_3_2` also states the arithmetic fact `373/336 < 64/57` as a conjunct.

Review status, first committee (two reviewers, one round on statement fidelity): every
`Eprint3020` statement except the recombination was ruled faithful, with substantive and
satisfiable hypotheses. The recombination was ruled to hold as a conditional algebraic identity,
with the named gaps in the table. No instance of `D12` with a nonzero mode is demonstrated, so
the recombination identity is shown only as a conditional identity, not as non-vacuous. One
review point is fixed here: `recombination_superset`
needs a superset of the *unfiltered* support, which the (D.14) tuple set need not be; the
added `lemma51_ii_superset` extends the *filtered* sum instead.

## The remaining analytic hypothesis, and the next step

The open hypothesis has these forms, all stated in Lean and none proved here:

- `PrimRoot.BachLemma21 A`: Bach 1997, Lemma 2.1, for prime moduli: for `χ ≠ χ₀`,
  `‖Σ_{n<x} Λ(n)χ(n)(1 − n/x)‖ ≤ A√x log p`, and `‖Σ_{n<x} Λ(n)χ₀(n)(1 − n/x) − x/2‖ ≤ A√x`
  (Bach: `A = 4` suffices).
- `CharSum.SmoothedPsiBound C`, in the style of Bach 1990: for every modulus `N ≥ 2` and
  `x ≥ 1`, `‖Σ_{n≤x} Λ(n)χ(n)(x − n)‖ ≤ C x√x log N` for `χ ≠ 1`, and
  `Re Σ_{n≤x} Λ(n)χ₀(n)(x − n) ≥ x²/2 − C x√x log N`.
- `CharSum.SmoothedPsiBoundWeak C`: the same with an extra factor `(1 + log x)²` in both
  errors. It yields only a `(log p)⁴` scan bound.
- `Miller.BachSubgroupBound C`: Bach 1990, Theorem 2 form ("Let G be a nontrivial subgroup of
  Z/(m)* such that n ∈ G for all positive n < x. Then x < 2(log m)²", Math. Comp. 55, p. 372),
  stated with `≤`.

The step "GRH ⇒ this bound" uses classical analytic number theory. The grh-lean and Mathlib
imports at these pins do not discharge the analytic hypotheses in this package.

**Results in the separate GPL-3.0 bridge.** [grh-lean-bach-bridge](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge)
uses grh-lean’s proof of GRH. For moduli at least 2^17, it uses ankeny-grh’s analytic proof.
Below 2^17, Lean’s kernel checks certificates in place of eight upstream `native_decide` calls.
This gives the unit and coprime forms of the subgroup bound at C = 21/5.
The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

The bridge proves the conclusion of `GrhBridge.primRoot_final_subgroup` at C = 21/5.
It also proves its executable construction correct for every prime.
For each odd composite n, it gives a Miller witness with 0 < a < n and a ≤ (21/5)(log n)².
Its deterministic Miller-type test accepts exactly the primes among odd n > 1.
The report describes the earlier 1100 version as of 27 November 2026.
The bridge keeps those C = 1100 theorems, which need no certificates.
Package A’s `GrhBridge.miller_witness_grhLean` still requires `Miller.BachFromGRH 2`.

**Smoothed route.** The bridge includes the independent reviewer’s DirichletSmoothing library. It uses
`Ankeny.norm_bachSum_le` for primitive nonprincipal characters and
`Erdos985.Analytic.bach_principal_of_GRH` for the untwisted zeta sum at conductor 1.
Both upstream estimates have integer cutoffs. Interpolation and conductor reduction give
the exact `CharSum.SmoothedPsiBound (32 + 100 / Real.log 2)`, for every modulus
`N ≥ 2` and every real `x ≥ 1`. The bridge applies this bound to package A’s smoothed-route reductions with the standard Lean axioms.

The map from ankeny-grh’s unit bound to this package’s subgroup predicate is
`GrhBachBridge.ours_of_ankeny`. It works for every constant.
The bridge ports upstream GPL-3.0 code from Lean 4.36 to 4.35.
Upstream, ankeny-grh uses eight `native_decide` calls for 21/5, and lls-grh uses fifteen for 2.
The bridge replaces the eight calls for 21/5. Its README also credits amrehan/grh-miller
for the earlier constant-2 Miller witness theorem and deterministic test from GRH with the standard axioms.

A self-contained route instead: `PrimRoot/Skeleton.lean` splits the gap into Step A
(`CharSum.LogDerivBound`: a bound on `L'/L(s, χ)` for `Re s ≥ 1/2 + ε` under GRH, by
Borel–Carathéodory; all ingredients are in grh-lean or Mathlib) and Steps B/C
(`CharSum.LogDerivToSmoothed`: Perron's formula for the kernel `x^{s+1}/(s(s+1))` and a contour
shift). Both are open implications; with GRH in hand, together they imply both the
log-derivative bound and
`∃ C, SmoothedPsiBoundWeak C`. They give a `(log p)⁴` scan bound
(`deterministic_primRoot_of_skeleton`). We did not write the corresponding weak-form Miller
theorem.

## Build and replay

Requirements: elan (Lean v4.35.0 is installed from `code/lean-toolchain`), git, bubblewrap for the
sandboxed bridge build, Python 3 and uv for the numerics, about 8 GB of disk for the core
library and 16 GB with the bridge. Pinned revisions (full hashes, also in both
`lake-manifest.json` files):

- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (`code/lakefile.toml`, `code/bridge/lakefile.toml`);
- grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, subdirectory `grh-compact`;
- Rudich–Rousseau c91cc3f4947caca8977e81a5d14244f73b5ae2b1.

```bash
cd code                   # the Lake project root
# core library: Mathlib only, a few minutes after the cache download
lake exe cache get        # downloads Mathlib's prebuilt files (trusted, not rebuilt)
lake build
lake env lean scripts/Axioms.lean
python3 -I scripts/check_axioms.py scripts/Axioms.lean <saved output>

# bridge: grh-lean and Rudich-Rousseau; about 25 minutes and ~24 GB RAM on 32 cores
scripts/bridge-build.sh fetch          # network; no third-party Lean code is compiled
scripts/bridge-build.sh build          # bubblewrap, no network, sources read-only

# everything at once, from a clean .lake, logs in code/checks/; stops at the first failure
bash scripts/check-all.sh   # or, from the project root: bash code/scripts/check-all.sh
```

The bridge requires grh-lean's compact edition through Lake's `subDir` field:

```toml
[[require]]
name = "GRH"
git = "https://github.com/lsernau/grh-lean"
rev = "72fead102f663d5c7a407964a13dc0cf9d977207"
subDir = "grh-compact"
```

The sandbox makes the whole package read-only except four build directories (the core
library's, the bridge's, and the two third-party trees' own `.lake`). It retries `lake build`
up to three times, because a few grh-lean modules crash Lean transiently (exit code 139) on a
heavily loaded host; a rerun rebuilds only the failed modules. Without the sandbox,
`cd code/bridge && lake exe cache get && lake build && lake env lean scripts/Axioms.lean` does the
same, but runs third-party code unsandboxed (run `ulimit -s unlimited` first).

## Trust story: what you must read to trust each result

The Lean kernel checks the proofs. You must still read the **statements** and the definitions
they use, and trust the toolchain and Mathlib's prebuilt files.

| Result | Read | What was checked |
|---|---|---|
| Any core theorem | its statement; the definitions it mentions | build from clean; `#print axioms` checked by script; `leanchecker` replay of every core module (CHECKS.md) |
| GRH hypothesis | `CharSum.DirichletLNonvanishingRightOfHalf` (5 lines) against grh-lean's `src/Statements.lean` | `GrhBridge.grh_statement_agrees` (`Iff.rfl`) is a convenience check that the copy is exact; the real link is that `GrhBridge.grh` typechecks at our own type |
| GRH discharged | `GrhBridge.grh` | grh-lean at 72fead1 (compact, about 76,000 lines), compiled from source in our sandbox, `#print axioms`, and a scan of its sources for `sorry`, `native_decide`, kernel options and `axiom` declarations. Separately, on the author's machine, grh-lean's compact edition passed `leanchecker` on all 794 modules, and `lake comparator --paranoid` accepted it with all seven kernel runs (nanoda twice, the Lean paranoid kernel, lean4lean, con-leche, con-ron and the Lean default kernel): "Your solution is okay!". A. Sutherland's page for this commit (math.mit.edu/~drew/shortgrh/, updated 27 November 2026) states: "lake comparator --paranoid (Lean v4.35.0) reports “Your solution is okay!” for both editions". None of these external-kernel runs covers our bridge modules; those are replayed only by `leanchecker` inside `check-all.sh` (CHECKS.md) |
| RR Theorem 1 discharged | `PrimRoot.RRTheorem1` against Rudich–Rousseau's `Challenge.lean`; `GrhBridge.rrTheorem1` | compiled from source in our sandbox; on the author's machine, `lake comparator --paranoid` accepted c91cc3f with six kernels |
| Primitive-root results | `PrimRoot.primRoot` (about 10 lines), `factorize`, `oracleCalls`, and the hypothesis used | the hypothesis texts against Bach 1997 (Lemma 2.1) and Bach 1990 (Theorem 2), both read |
| Miller results | `Miller.IsStrongLiar`, `IsMillerWitness`, `BachSubgroupBound` | as above |
| ePrint 2026/3020 steps | each statement and its hypotheses against the paper (table in section 3) | the committee's fidelity ruling is a review, not a proof |

The numerical scripts (`code/scripts/numerics/`, re-run in CHECKS.md) report observations, not
proofs: the largest ratios for `BachLemma21` with `p ∈ {3, …, 397, 1009, 10007}` on two grids
of real `x` up to 20000, and a check of `BachSubgroupBound 2` for every `n ≤ 30000`. They do not
test GRH and cannot show that the universally quantified analytic hypotheses hold.

## How this relates to ePrint 2026/3020

The `Eprint3020` folder formalizes standalone steps of ePrint 2026/3020 and three lemmas
motivated by an unpublished review of it. Every place where the paper uses its Theorem 3.1 (the
covering seed) or its Theorem 2.2 (OpenAI's contraction theorem) is either an explicit
hypothesis or outside the formalized statement. These Lean results therefore say nothing about
whether OpenAI's Appendix D, on which the paper's main theorem rests, is correct. The
primitive-root and GRH parts are independent of 2026/3020. The paper's Proposition 3.3 (a
primitive root via its Theorem 2.2) is a different route and is not formalized.

## Provenance and AI disclosure

- **Author and responsibility.** Diana Sulmone directed this work, chose the questions, and
  decided to publish it. She takes responsibility for its release. She did not check every
  step line by line; the Lean statements were checked by the process below, not by a human
  referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work: it assigned
  research jobs, ran the checks, kept the logs, and ran the review committee.
- **Who did what.**
    - Mathematics, code and text: Claude models by Anthropic (Claude Opus 5.5 as research
      lead; Claude Sonnet 5.5 and Claude Haiku 5.5 as readers and sub-agents), with a locally
      hosted open-weight model (GLM-5.3-Flash) for drafts and second opinions.
    - All Lean files were written by Claude agents and checked by the Lean kernel. This
      package (deduplication, namespaces, the bridge project, the added lemmas listed in the
      appendix, this README) was assembled by Claude Opus 5.5.
- **Machine checks.** Lean v4.35.0 kernel, Mathlib commit
  56a005855ea17e0b0958f73ec801ae140b0a1679; `#print axioms` shows only `propext`,
  `Classical.choice` and `Quot.sound` for every listed declaration of the core library and the
  bridge, checked by script; `leanchecker`, which is Lean's own kernel checker re-run on the
  compiled files (the same kernel implementation, not an independent one), replays every core
  and bridge module. The post-revision clean replay passed; see CHECKS.md. No independent
  (external) kernel was run on the core library or the bridge modules.
- **Review committee.** Independent AI reviewers examined the work like a thesis defense.
  First committee (one round, statement fidelity of the `Eprint3020` part only): GPT-6.2 Astra
  (OpenAI, through Codex, read-only access to the files) and Gemini 4 Carbon (Google, text
  only); verdicts as in section 3. Publication review of the whole package (round 1): Astra,
  Carbon and Claude Fable 5.2 (Anthropic); all three: "ready after revisions". Round 2: Carbon
  "ready", Fable "ready after minor fixes", Astra "not ready" on one replay-script defect and
  four wording points. Round 3: Carbon "ready"; Astra and Fable "ready after minor fixes", no dissent. The objections and our answers are in review/DEFENSE-R1.md, review/DEFENSE-R2.md and review/DEFENSE-R3.md. The model that wrote the work never reviewed it. One reviewer (Claude Fable 5.2) is an
  Anthropic model, as are the authoring models.
- **What is not established.** No human referee has checked these statements. The analytic
  hypothesis is open here. The 2026/3020 steps do not establish the paper's main theorem.
- **Prior art.** See "Prior and parallel work" and NOVELTY.md.

## Sources

- grh-lean: github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  edition `grh-compact`, Apache 2.0. Theorem `LFunction_ne_zero_of_half_lt_re`.
- Rudich–Rousseau, "Deterministic factoring in time N^{o(1)}":
  github.com/IsaacRudich/SubexponentialDeterministicFactoring, commit
  c91cc3f4947caca8977e81a5d14244f73b5ae2b1, Apache 2.0. Theorem `Factoring.subexponentialRate`.
- E. Bach, Explicit bounds for primality testing and related problems, Math. Comp. 55 (1990)
  355–380, doi:10.1090/S0025-5718-1990-1023756-8.
- E. Bach, Comments on search procedures for primitive roots, Math. Comp. 66 (1997)
  1719–1727, doi:10.1090/S0025-5718-97-00890-9.
- G. L. Miller, Riemann's hypothesis and tests for primality, J. Comput. System Sci. 13 (1976)
  300–317.
- Y. Lamzouri, X. Li, K. Soundararajan, Conditional bounds for the least quadratic non-residue
  and related problems, Math. Comp. 84 (2015) 2391–2412, arXiv:1309.3595.
- S. Liu, B. Zhang, K. Ren, A Deterministic Subexponential-time Algorithm for the Discrete
  Logarithm Problem, IACR ePrint 2026/3020.
- OpenAI, The Exponential Time Hypothesis is false, preprint, 25 October 2026,
  github.com/openai/math (`preprints/`).
- senamakel/lls-grh at 649ccd812871bba1c41e7a9783ac267d4bdce574; senamakel/conjectures-lean at
  f34a5482921096c7f0a7c40e43aca1dc21987635.

## License

Apache License 2.0; see LICENSE and NOTICE.

## Appendix: provenance of the files

The files come from four internal research jobs, merged here with one copy of each shared
definition: internal job G1 (`PrimRoot`, the bridge's primitive-root part), internal job G12
(`Miller`), internal job G10 (`Eprint3020` except `Recombination`), internal job M9
(`Eprint3020/Recombination`). The job labels mean nothing outside the author's records; they are
kept so the files can be traced to the logs. Namespaces were renamed; proofs were not changed,
except for these additions made while packaging: `PrimRoot/FromSubgroup.lean`,
`PrimRoot.factorFuel_eq_map_oracleCalls`, `PrimRoot.factorize_eq_map_oracleCalls`, the
finiteness clause in `RR_factorize_cost` and `RR_factorize_cost_bits`,
`Miller.UnitSubgroupBound`, `Miller.bachSubgroupBound_of_unit`,
`Eprint3020/CoverageExample.lean`, `Recombination.NodeData.sum_filter_eq_sum_superset` and
`lemma51_ii_superset`.
