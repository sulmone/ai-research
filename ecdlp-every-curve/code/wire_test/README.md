# Wire-level test of Lemma 4.3 (added in version 1.3)

This folder builds the decomposition network N(S, R) of the note's Lemma 4.3 edge by edge, from the
gadgets of Bochum's note, contracts it **exactly**, and compares Contract(N(S, R)) with the
brute-force count X_R from plain curve arithmetic. Version 1.2 of the note named the absence of such
a test as its main untested paper step (§4.3, §12).

## Result (computed)

**No counterexample.** Contract(N(S, R)) = X_R holds on **132 of 132 configurations**, for every
target R in E(F_p) and every seed checked:

- 38 curves with p = 5 to 31, 20 of them with a non-cyclic group (among them Z/2×Z/2, Z/2×Z/4,
  Z/3×Z/3, Z/4×Z/4, Z/5×Z/5 and Z/6×Z/6); m = 2, 3, 4 and 5; s the smallest and largest prime in
  [2p, 4p]; several thresholds τ, including τ = 1 and τ = s for p ≤ 7; two readings of the switched
  constraints ("gated" equality, as in the parsimony paragraph of the proof, and the literal
  "product" form σ(C − D) = 0; 7 configurations use the second).
- **Seeds.** On 94 configurations the count was compared explicitly for **all** seeds
  (α_i ∈ F_s^*, β_i ∈ F_s) and all targets. On the other 38 it was compared for a stated sample of
  seeds (16 configurations with m = 2 and large s: all first-slot seeds times a uniform sample of
  second-slot seeds; 9 configurations with m = 3: all first-slot seeds times a uniform sample of
  (second, third)-slot seed pairs; 13 configurations with m = 4, 5: 200 random seed tuples per
  target). In total 1.10·10^10 (seed, target) pairs were
  compared, plus 300 random pairs per configuration against an independent dynamic programme.
- **Block tensors.** On every configuration the network is contracted in blocks, with the seed and
  target words left open. The tensor of the chain block (all curve-equation and point-addition
  gadgets) equals, entry by entry over **all** bit assignments of its interface words, the indicator
  of "affine points with sum R", and each hash-block tensor equals the indicator of its hash
  condition. So every valid tuple has exactly one satisfying extension, and every other assignment
  of the interface words (also non-canonical ones) has none: the network is parsimonious on these
  instances. Together the two tensor checks imply the count check for all seeds, also on the 38
  sampled configurations; the count check was still computed separately.

Further checks (computed; `--extended`):

- **Sub-gadget check.** 216 gadget instances (Lemma 2 adder, comparison, zero test and gated
  equality; the multiplier; Lemma 8 add_mod and mul_mod; Corollary 1; Corollary 2 point validity,
  zero test and full point addition in both modes; one Lemma 4.3 hash slot), p = 5 to 31, each
  exhaustive over all interface bit assignments: all PASS.
- **Whole-network cross-check.** 2680 literal hard-coded networks N(S, R), with α_i, β_i and R
  pinned as public constants and nothing left open, each contracted in one sweep to one number:
  0 mismatches with X_R (p = 5 to 31, m = 2 and 3, random seeds and targets).
- **Negative controls.** Removing the constraint (1 − σ4 − σ5)λ = 0, or the equation ζ·e = 0 of a
  zero test, makes the test fail with a traced count (5 and 25 instead of 1). Two other removals
  pass on the one curve tested (y² = x³ + 1 over F_5, m = 2); this is curve-specific and does not
  make them redundant in general: the canonical-form checks inside Lemma 8 are needed, as Bochum's
  text says (the add_mod gadget alone accepts (4, 2, 6) mod 5 without its check z < q, and on
  y² = x³ + 4x over F_5 that removal gives two chain extensions for (1,0) + (1,0) = O).

## Scope and caveats (read before citing)

- **Substituted multiplier.** Bochum's Theorem 3 multiplier (Schönhage–Strassen, O(d) edges,
  degree O(d^{3/4})) was **not** built. A schoolbook multiplier (O(d²) edges, degree 5) stands in
  for it. Both are parsimonious encodings of a·b = z on the same interface words. The test
  therefore checks the composition of Bochum's Lemma 2, Lemma 8, Corollary 1, Corollary 2 and the
  note's Lemma 4.3 as written, with a parsimonious multiplier. It does **not** test Theorem 3, and it
  does not test the O(mb) edge or O(b^{3/4}) degree bounds: here the edge count grows like m·b²
  (`recorded/scaling.txt`), and the maximum degree is 5.
- **Small parameters only.** p ≤ 31; m ≤ 5; m = 3 only for p ≤ 13; m = 4 only for p ≤ 7; m = 5
  only for p = 5.
- **Exactness of the counts.** The contraction keeps exact int64 counts with an overflow guard
  that runs after each row merge; a wrapped sum inside one merge would escape it. A replay in exact
  Python integers on three configurations (p = 5, m = 2; p = 13, m = 3; p = 31, m = 2) found no row
  merge at all (every count stays 1); the other 129 configurations were not replayed. The final
  step uses float64 products of small integers, exact at these sizes (at most 32,768 tuples).
- **Choices of reading.** ι is a mod-p word forced into {0, 1} (Corollary 2 says "a bit ι"; a single
  padded edge gives the same counts); gating (12) twice, by σ4 and by σ5, instead of once by σ4 + σ5;
  Lemma 8's (d+1)-bit adders read as zero-extended inputs. These readings give the same counts.
- A committee reviewer (GPT-6.2 Astra) read the code for faithfulness to Bochum's gadgets and to
  Lemma 4.3. It found no blocking objection and no counterexample; it checked the zero tests, the
  five selectors, unconditional evaluation, λ = 0 in inactive cases, validity on all three points,
  and traced every hash boundary bit to x_i or y_i[0] in all 132 configurations.

## Files

| File | Content |
|---|---|
| `btn.py` | minimal Boolean tensor network framework (one bit per edge, a 0/1 predicate per vertex; Bochum's composition rule) |
| `gadgets.py` | bit-level gadgets: Lemma 2, the schoolbook multiplier, Lemma 8, Corollaries 1 and 2, and `build_decomposition`, which builds N(S, R) of Lemma 4.3. `MUT` holds the negative controls (empty = faithful). `ALT_MUL` and `ALT_L2` are hooks for a second implementation (unused here). |
| `contract.py` | exact contraction by sparse variable elimination (frontier sweep); it uses only the vertex predicates |
| `ec.py` | plain curve arithmetic, group structure, brute-force X_R (dynamic programme over partial sums) |
| `wire_test.py` | one configuration: build, contract, compare (`python3 -I wire_test.py p aE bE m s tau [gated\|product]`) |
| `run_configs.py` | the 132 configurations (`all`: 92, `extra`: 40), in parallel |
| `compare.py` | compares a fresh `out/results.jsonl` with `recorded/results.jsonl` on every deterministic field |
| `summarize.py` | tables `summary_all.md` (per configuration) and `summary_curves.md` (per curve) |
| `test_gadgets.py`, `monolithic.py`, `mutants.py`, `scaling.py` | sub-gadget check, whole-network cross-check, negative controls, size table |
| `run.sh` | runs everything and compares with `recorded/` |
| `recorded/` | outputs of the original run (2026-11-27) |
| `out/` | outputs of the fresh re-run recorded in `../../CHECKS.md` |

## Run

```sh
bash code/wire_test/run.sh              # 132 configurations + sub-gadget check p <= 13; about 1.5 min with 8 workers
bash code/wire_test/run.sh --extended   # also p = 17..31 gadgets, 2680 whole networks, controls, sizes; about 30 min more
```

`code/run_all.sh` calls the first form. The worker count is `WIRE_WORKERS` (default min(8, CPU
count)); the results do not depend on it. Python 3.14.0 and numpy 2.5.5 are fetched by `uv`.
The exit status is 0 only if every configuration passes and every deterministic output equals the
recorded one (timings are removed before comparing).

## Provenance

The code was written by a Claude agent in an internal job of 2026-11-27 (the framework in
`btn.py` by the coordinating agent). Two independent second implementations, of the Lemma 2
gadgets and of the multiplier, written by a locally hosted open-weight model (GLM-5.3-Flash) and
graded exhaustively, were spliced into N(S, R) on 6 configurations each and also passed; that
code is not included here.
