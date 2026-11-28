# lean4lean and `New.Variety.tiltTheory`: removing one `have`

Evidence for a one-file change to `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(called "the repository" below). Measured on 2026-11-27. Revised after three review rounds
(`review/DEFENSE-R1.md`, `review/DEFENSE-R2.md`, `review/DEFENSE-R3.md`). Addendum of 2026-11-28 (UTC):
two minimal reproducers (section ["Minimal reproducers"](#minimal-reproducers)) and corrected
credit to earlier upstream work (pull requests #5996 and #5666, issue #7560 and pull request #8358
of the repository).

> Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her
> self-hosted home AI system, and reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon,
> Claude Fable 5.2). See "How this was made".

- **Status:** reviewed by the AI committee in three rounds (all three reviewers: "ready after minor
  fixes"; fixes applied, answers in [review/](review/)). The short report has not been reviewed as a whole; its addendum section was.
  The 2026-11-28 addendum: see [review/ADDENDUM-2026-11-28.md](review/ADDENDUM-2026-11-28.md).
  No human has refereed this work.
- **Numbers checked mechanically:** `python3 -I code/scripts/verify-numbers.py` checks every
  reported number of this README, the report and the result tables against the run records
  ([results/verify-numbers.out](results/verify-numbers.out): 490 numbers OK, 10 exempt, 0 mismatches, 0 without a source). See
  ["Mechanical check of the numbers"](#mechanical-check-of-the-numbers).
- **The report:** [paper/paper.pdf](paper/paper.pdf), a short technical report built from this README
  (source [paper/paper.tex](paper/paper.tex); rebuild with `sh paper/build.sh`).
  [paper/FIDELITY.md](paper/FIDELITY.md) maps each section of the report to this README.
- **Code:** [code/](code/): the patches (`code/patches/`), the sandbox and run scripts
  (`code/scripts/`), the trusted Mathlib wrappers (`code/wrapper/`, `code/wrapper-4.35/`), the
  bisection files (`code/bisection/`) and the definitional-equality check (`code/checks/`).
- **Results:** [results/](results/): tables, digests, axiom outputs and the record of every run.
  Checks performed: [CHECKS.md](CHECKS.md).

## Summary

- **Main result, on the repository's `main`** (commit 8c828edadfd659acdec2107f13ecf010284f919a,
  Lean v4.37.0-rc1). We exported `New.Variety.tiltTheory` with all its dependencies and ran the
  lean4lean bundled with the toolchain on it. The two runs differ only by the change.

  | `tiltTheory` | lean4lean | time | peak memory |
  |---|---|---|---|
  | unchanged (`have h_supp := tiltTheory_supp Ω M ac`) | killed at the 32 GiB cap, no verdict | 20 min 40 s | reached the 32 GiB cap |
  | with the change | accepted | 3 min 39 s | 1.85 GB |

- **Controlled bisection, on the earlier toolchain** (grh-lean 72fead10, Lean v4.35.0). With the
  same auxiliary theorems, only the shape of the definition body changes. The `have` together with
  the flat structure instance reached 8.7 GB (last sample) after 6.5 min, still growing, and we
  stopped it with no verdict; without
  the `have` it passes at 0.96 GB; with the
  `have` but the `TorsionCoeff` part named as its own `def` it also passes at 0.96 GB. So the cost
  comes from the `have` and the flat structure instance together, and removing the `have` is a
  sufficient fix (naming the `TorsionCoeff` part is another one). On v4.37 we did not repeat the
  bisection; there the mechanism is by analogy.
- **PR #5666 alone does not fix it.** PR
  [#5666](https://github.com/leanprover-community/riemann-hypothesis/pull/5666) by dga471 (merged
  2026-11-26) moved the proof of `h_supp` into the lemma `tiltTheory_supp` but kept the `have`.
  `main` 8c828eda contains #5666: its merge commit a02c9cde6a9b847eccd879a60905ba167786da24 is the
  merge base of the two (GitHub compare API), and `main`'s file has #5666's lemma, its docstring
  sentence and the line `have h_supp := tiltTheory_supp Ω M ac`. (The same API reports 4,885
  commits on `main` that are not in the merge commit; the repository merges batch branches often,
  and PR numbers rose from 5666 to 9551 in 36 hours, which we infer explains the number.) So the
  "unchanged" row above is
  `main` with #5666. (#5666 added the lemma as `private lemma`; on `main` it is now `lemma`.) On v4.35.0, the #5666 form, measured as the
  renamed copy `tiltTheoryU`, was also killed at a 32 GiB cap.
- **Prior work.** Andrew Sutherland's verification page (<https://math.mit.edu/~drew/shortgrh/>)
  documented the problem, on another machine, for grh-lean 72fead10 before #5666: lean4lean
  needed 332 GB on the readable edition's whole export, 2 h 12 min of it on `tiltTheory`. #5666
  cites "a Zulip report that `lean4lean` runs out of memory (125 GB) on `tiltTheory`" (we did not
  read that report). **The change itself was proposed before us:** pull request
  [#5996](https://github.com/leanprover-community/riemann-hypothesis/pull/5996) by rohanarun
  (2026-11-26, closed without merge, part of a larger pull request) already removed the
  `have h_supp` and applied the lemma in place (its diff), so that `def tiltTheory` is a direct
  constructor, "preventing `lean4lean` OOM" (its description). This package does not claim the idea. It adds measurements: that #5666 alone does not fix it; the effect of removing the
  `have` (targeted runs on `main` and on v4.35.0, a controlled bisection with controls); the
  declaration-set localization to `def tiltTheory`; and a 30-line Mathlib-only file on which
  lean4lean's memory grows to a 16 GiB cap (`ReproA`, section "Minimal reproducers"). We think, without
  demonstration, that it is related to the `tiltTheory` case. The mechanism inside lean4lean is a
  hypothesis.
- **What remains open.** End-to-end lean4lean verification of `main` is not done. On `main`,
  lean4lean stops on the whole solution export at a different declaration,
  `New.Data.quotientPair._proof_8` (in `src/New/Determinant/Chain/Moduli.lean`, which the change
  does not touch), with "(kernel) deep recursion detected". This happens both with and without the change (both measured; it fails on the 137,296th declaration, before `tiltTheory`). None of the stack and fuel
  settings we tried got past it (section "The quotientPair stop"). Separately, Lean's own replay
  checker `leanchecker`, which we ran on the module `New.Determinant.Chain.Moduli` of unchanged
  `main`, rejects the same declaration, although the build accepts it. This is known upstream:
  issue [#7560](https://github.com/leanprover-community/riemann-hypothesis/issues/7560) of the
  repository (open) reports it for the whole export, with its cause and a Mathlib-only reproducer, and pull request
  [#8358](https://github.com/leanprover-community/riemann-hypothesis/pull/8358) (open) proposes a
  fix. Our `ReproB` reproduces it independently (section "Minimal reproducers").

All numbers are "measured here" unless a row says otherwise. Our measurements and Sutherland's come
from different machines; we compare them only as such.

## Prior work, and what this package adds

Sutherland's page (fetched 2026-11-27 20:56:55 UTC; page text sha256
`ec141bf7317a3fc2aaaa47e6a240edc796dba6f4264678166072ffb9672257b8`; "Page last updated 2026-11-27
17:27 UTC") reports for the readable edition of grh-lean 72fead10 (Lean v4.35.0, before #5666): "On
the readable edition it took 2 h 35 min and 332 GB, of which 2 h 12 min (7,917,635 ms by its own
report) went on the single definition New.Variety.tiltTheory". It ran lean4lean on exports only,
because "The lean4lean shipped with Lean v4.35.0 does not read this toolchain's compiled files
(“incompatible header”)". For the compact edition it reports 28 min 39 s and 7 GB.

Earlier upstream work, read on 2026-11-28 through the GitHub API (titles, states, dates and the
quoted sentences in `results/external/upstream-items.txt`):
- PR #5666 by dga471 (merged 2026-11-26) moved the proof of `h_supp` into a lemma and kept the
  `have`. Its motivation was "a Zulip report that `lean4lean` runs out of memory (125 GB) on
  `tiltTheory`, and that extracting `h_supp` into its own lemma avoids this". We did not read the
  Zulip report.
- PR #5996 by rohanarun (opened and closed on 2026-11-26, not merged) proposed, among many other
  changes, to take the `have h_supp` out of `def tiltTheory` "so `def tiltTheory` is a direct
  `Theory (genericTestOver Ω) where functor := ...` constructor" and "downstream projections reduce
  without expanding `h_supp` (preventing `lean4lean` OOM)". Its diff of `PeriodCoefficients.lean`
  deletes the `have h_supp` and replaces `h_supp c I` by `tiltTheory_supp Ω M ac c I`, as this
  package does. That is essentially the change of this package. The idea is therefore not ours.
  Its description also gives a mechanism (projections reducing without expanding `h_supp`) that
  differs from our hypothesis; neither is tested. We found #5996 after the measurements, on
  2026-11-28 (UTC); it was based on an earlier `main` ("`686902ae1d`, Lean `v4.35.0`") and was closed
  after 7 minutes. We did not measure its version.
- Issue #7560 (open) and PR #8358 (open) of the repository: the `quotientPair` stop (below).

What this package adds, all measured (details below):
1. the finding that PR #5666 alone does not fix it, on `main` and on v4.35.0;
2. the measured effect of removing the `have` (applying the lemma in place): targeted runs on
   `main` (v4.37.0-rc1) and on v4.35.0, and a controlled bisection with controls that points to the
   `have h_supp := …` binding together with the flat structure instance; why lean4lean is slow on it
   is a hypothesis;
3. the localization by declaration sets: everything in the unchanged export except
   `def tiltTheory` passes;
4. `ReproA`, a 30-line Mathlib-only file on which lean4lean's memory grows to a 16 GiB cap while
   Lean's kernel checks it in seconds (section "Minimal reproducers"). We found no report of this
   case in the titles of all 70 issues and pull requests of the lean4lean repository and in the
   results of GitHub issue searches in the lean4lean and leanprover/lean4 repositories (2026-11-28
   UTC; queries and results in `results/external/upstream-items.txt`). Those results include
   leanprover/lean4#16290, whose title says that lean4lean and other checkers "exit non-zero at
   their own limits" on a 2.45 GB export; its body does not mention `PadicAlgCl`, `tiltTheory` or
   `Fact`.
   We did not search Zulip, where #5666 locates "a Zulip report" of the `tiltTheory` memory
   problem; this case may have been discussed there.

Issue drafts exist for both reproducers; nothing has been sent. The draft for `ReproB` will not be
sent: issue #7560 already reports it.

## Units and how peaks were measured

- GB = 10^9 bytes, GiB = 2^30 bytes. Memory caps are systemd `MemoryMax` values, in GiB
  (`32G` = 32 GiB = 34.36 GB), with no swap.
- "Peak" for a run that finished is GNU `time`'s "Maximum resident set size", which is in KiB
  (1,024 bytes); for example 1,811,272 KiB = 1.85 GB.
- For a run killed at its cap or stopped by us there is no measured peak. We give the cap, or the
  last cgroup `MemoryCurrent` sample (every 30 s, in bytes), and say which.
- The reproducer records (`results/repro/`) differ: there, peak memory is the cgroup's
  `memory.peak` (GNU `time` measured only the sandbox wrapper), and memory was sampled every 15 s
  (section "Minimal reproducers").
- Sutherland's figures are given as he reports them.
- Times of day in the records are local time (CST, UTC−6); the upstream reads and the addendum date
  are UTC.
- Wall times are indicative: the host was shared, and its load changed during the day (see
  "Host and reliability").

## The change

`code/patches/main-8c828eda.patch`, against `main` at 8c828edadfd659acdec2107f13ecf010284f919a:

```diff
--- a/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
+++ b/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
@@ -605,8 +605,9 @@
 /-- The support statement behind `tiltTheory`. Let `J = PadicTest.tiltNearZeros c I`, so the maps of
 tests killing `I` are those whose tilt factors, uniquely, through the perfect algebra `R♭ ⧸ J`.
 Then restriction of cohomology to these maps is onto as soon as `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is, and a
-section that dies along these maps has image zero in `(R♭ ⧸ J) ⊗ M`. It is a separate lemma so that
-`tiltTheory` stays small for the kernel. -/
+section that dies along these maps has image zero in `(R♭ ⧸ J) ⊗ M`. It is a separate lemma, and
+`tiltTheory` applies it in place rather than binding it with `have`, so that `tiltTheory` stays
+cheap for the kernel: with the `have`, lean4lean's check of `tiltTheory` is very expensive. -/
 lemma tiltTheory_supp {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p]
     [Algebra Ω ℂ_[p]] (M : ModuleCat OFlat)
     (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) (c : PadicTest)
@@ -646,7 +647,6 @@
 def tiltTheory {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
     (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
     Theory (genericTestOver Ω) :=
-  have h_supp := tiltTheory_supp Ω M ac
   { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
     prime_smul_eq_zero c x := ULift.down_injective (show p • x.down = 0 by
       simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat])
@@ -657,13 +657,15 @@
       hasZariskiDescent_genericOver (k := ℚ) (𝟭 PadicTest)
         ⟨exists_isQuotientByElem, fun f g hfg ↦ (bijective_prod_tilt f g hfg).map_prod
           (moduleCoeff (MonoidalCategory.tensorRight M) ⋙ forget AddCommGrpCat)⟩
-    -- By `h_supp` it is enough that `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is onto.
+    -- By `tiltTheory_supp` it is enough that `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is onto.
     restrict_surjective c I :=
-      (h_supp c I).1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
+      (tiltTheory_supp Ω M ac c I).1
+        (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
     dies_near c I x hx n hn hI := by
-      -- By `h_supp`, `x` has image zero in `(R♭ ⧸ J) ⊗ M`.
+      -- By `tiltTheory_supp`, `x` has image zero in `(R♭ ⧸ J) ⊗ M`.
       obtain ⟨a, ha, h_dies⟩ :=
-        c.mem_nearZeros_of_rTensor_eq_zero I M x.down (congrArg ULift.down ((h_supp c I).2 x hx))
+        c.mem_nearZeros_of_rTensor_eq_zero I M x.down
+          (congrArg ULift.down ((tiltTheory_supp Ω M ac c I).2 x hx))
       -- `1 - a ∉ n`, since `a ∈ I ≤ n` and `1 ∉ n`.
       exact ⟨(1 - a : c.GenericRing), (n.sub_mem_iff_left (hI ha)).1.mt n.one_notMem, fun d f hf ↦
         congrArg _ (h_dies d f hf)⟩ }
```

- The type of `tiltTheory` is unchanged (the signature lines are not in the diff). Only its body,
  the lemma's docstring and two comments change. No theorem statement changes.
- The new `tiltTheory` is definitionally equal to the old one. Its only data field, `functor`, is
  unchanged; the other four fields are proofs. `code/checks/Fidelity.lean` defines `tiltTheoryOrig` as the original definition, verbatim, and proves
  `tiltTheory Ω M ac = tiltTheoryOrig Ω M ac := rfl` against the patched build. Lean accepts it, and
  `#check` shows the same type for both (output: `results/fidelity-main-8c828eda-patched.txt`).
  `tiltTheoryOrig` is the original source re-elaborated in the patched environment, not the old
  compiled term. (We also confirmed that the patched build's `tiltTheory` has no `h_supp` and the
  unpatched one does.)
- On `main` the lemma is `lemma tiltTheory_supp`. #5666 itself added it as `private lemma`
  (per the PR's diff), and the v4.35.0 patches follow #5666; `main` changed it later.
- The `main` patch's docstring was reworded after review so that it carries no measurement. (The
  v4.35.0 patches keep the docstring they were measured with, which says "more than 32 GB" for the
  32 GiB cap; they are historical and not proposed upstream.) The kernel
  terms are unchanged by that: rebuilt with the new docstring, the whole solution export is
  byte-identical to the one measured (sha256 `b21727b0…596068b2`), and the targeted export has the
  same size (639,785,833 B) and passes again (2 min 50 s, 1.84 GB). The round-0 targeted export's
  hash was never recorded; the round-1 one is `8c7f0662…3d5558`.

## Results on `main` (8c828eda, Lean v4.37.0-rc1)

Pins (full commits): repository 8c828edadfd659acdec2107f13ecf010284f919a; Lean v4.37.0-rc1
(0b77e12952ad39077d80d8bd6b66d601f225c321); Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8;
TauCeti 2a9233e5be32675476ae438bef6f6dd4ba93eb64; other dependencies as in `code/wrapper/lake-manifest.json`.

Checker and exporter: the toolchain's bundled `lean4lean` (sha256
`baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97`, byte-identical to the one in
v4.35.0; it contains the string "4.35.0-nightly-2026-09-06"; run without `--import` it reports
"incompatible header" for the v4.37.0-rc1 `.olean` files) and the bundled `leanexport` (lean4export
3.1.0 per the export header; sha256 `4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542`).
`lean4lean --version` does not print a version.

### Targeted exports (`leanexport Lib.PadicComparison.Primitive.PeriodCoefficients -- New.Variety.tiltTheory`)

| run | export | lean4lean | time | peak memory |
|---|---|---|---|---|
| `m-before`: unchanged | 640,022,186 B, sha256 `ccb76f06e96a5bf797732e4dbab93cc4ee8c2690ea230883e989d066724b3812` (re-made in round 1: same hash) | killed by the OOM killer at the 32 GiB cap, no verdict | 20 min 40 s | reached the 32 GiB cap; last sample 34.36 GB |
| `m-after`: with the change | 639,785,833 B | accepted, "checked 77924 declarations" | 3 min 39 s | 1.85 GB (1,811,272 KiB) |
| `m-before-aux`: unchanged; `tiltTheory_supp` and all 15 `tiltTheory._proof_N` (THP off) | 639,904,395 B, sha256 `d6020e53e99377a8530e4291101f3016ebd9d94f5a0b4ef21e064dc2b340c96c` | accepted, "checked 77923 declarations" | 2 min 46 s | 1.85 GB (1,804,368 KiB) |
| `m-before-aux2`: unchanged; the same plus the structures `Theory`, `TorsionCoeff` and `TorsionCoeff.functor`, i.e. everything except `tiltTheory` (THP on, as `m-before`) | 638,636,717 B, sha256 `ffc922fef2e97fe77e27427eb21e4dbb78c55fad1572eb4d399c4fba298d88b5` | accepted, "checked 77926 declarations" | 2 min 35 s | 1.85 GB (1,804,768 KiB) |

- `m-before` memory (cgroup samples): 0.9 GB at 2 min, 4.6 GB at 6 min, 13.9 GB at 10 min, 22.7 GB
  at 14 min, 30.8 GB at 18 min. Its log shows 77,916 declaration lines and then nothing for the last
  17 min. lean4lean's `--verbose` output is buffered, so the log does not show which declaration it
  was on.
- Declaration sets (`code/scripts/decl-set-diff.py`, by kind and name): `m-before` minus `m-before-aux`
  is `tiltTheory`, `TorsionCoeff.functor` and the structures `Theory` and `TorsionCoeff` (their
  constructors and recursors). `m-before` minus `m-before-aux2` is only `def New.Variety.tiltTheory`.
  `m-before` minus the patched export is `tiltTheory._proof_13`, `_proof_14`, `_proof_15`; nothing
  is in the patched export and not in `m-before`.
- `decl-set-diff.py` compares kind and name only, not content, and lists an inductive by its type,
  constructor and recursor names (so its counts are not lean4lean's). That is enough here because
  the three unchanged exports come from the same build. Outputs: `results/decl-set-diff-*.txt`.
- `m-before-aux2` is smaller than `m-before-aux` although it has three more declarations. We did not
  investigate; we infer it comes from a different traversal order of the roots (expression records
  shared or numbered differently).
- What passed: every declaration of the unchanged export except `tiltTheory` itself, together, in
  one run with the same THP setting as `m-before` (`m-before-aux2`). We infer that the cost on `main`
  is in checking the definition `tiltTheory`; the log of `m-before` does not show it directly.
- Counts reconciled: lean4lean counts the four `quot` records as one. Unchanged export: 16,288 `def`
  + 60,152 `thm` + 1,481 `inductive` + 3 `axiom` + 4 `quot` + 2 `opaque` = 77,930 records = 77,927
  lean4lean declarations; `m-before-aux2` checks 77,926 of them (all but `tiltTheory`). With the
  change: 60,149 `thm` (3 fewer), 77,927 records = 77,924 checked.
- An earlier attempt, `m-before-interrupted`, was cut off by a host restart at 13 min and 17.0 GB,
  on the same curve as `m-before` (`results/logs/main-l4l-m-before-interrupted.log.mem`).

### Whole tree

- `lake build` (default targets, 23,291 jobs) with the change: completed. The first attempt had
  three crashes in modules the change does not touch (`Lib.SiegelWeil.Mass` and
  `Lib.CM.FormalGroup.FormalParameter` exit 139; `New.Reduction.Data.Magnitudes` exit 134,
  "lean::exception: incomplete case"). In the retry these three were "Built" from source, not
  "Replayed" (Lake writes no outputs for a failed job). Unpatched `main` also built (23,291 jobs).
- `#print axioms` (the repository's `scripts/PrintAxioms.lean`): each of the five theorems
  "depends on axioms: [propext, Classical.choice, Quot.sound]", with the change
  (`results/axioms-main-8c828eda-patched.txt`) and without it (`results/axioms-main-8c828eda-unpatched.txt`).
  This shows only which axioms are used. Statement preservation comes from the diff and the
  definitional-equality check above. No independent checker has yet accepted the whole of `main`.
- Solution exports, made as `lake comparator` makes them (`leanexport Main -- Quot Quot.mk
  Quot.lift Quot.ind` + the five theorems + `propext Quot.sound Classical.choice`):

| solution export of `main` | export | lean4lean | time | peak memory |
|---|---|---|---|---|
| with the change | 4,364,612,096 B, sha256 `b21727b01b97a09292608054ab446c45c7861dc629837653ae7f2875596068b2` | fails on the 137,296th declaration: "(kernel) deep recursion detected" at `_private.New.Determinant.Chain.Moduli.0.New.Data.quotientPair._proof_8`; `tiltTheory` not reached | 11 min 9 s | 6.45 GB |
| with the change, `ulimit -s unlimited` (has no effect on the worker thread; see below) | same | same declaration and message | 23 min 3 s (heavy host load) | 6.46 GB |
| unchanged | 4,364,693,674 B, sha256 `2ba6b7120f7b5df9711c0ee16d0653e9194ecdad83e401028784c78e8957b489` | fails on the 137,296th declaration, the same one, same message; `tiltTheory` not reached | 9 min 5 s (THP off) | 6.46 GB (6,304,432 KiB) |

### The `quotientPair` stop

The reason for the message, according to the source we read (github.com/digama0/lean4lean at
23fd0341e823a332ce5df21a1897c8afcbf34471, 2026-11-21, on toolchain v4.36.0; it need not be the exact
source of the bundled binary): in `Lean4Lean/FuelConfig.lean` and `Methods.withFuel` in
`Lean4Lean/TypeChecker.lean`, "deep recursion detected" is thrown when the fuel `recDepth` (default
50,000) runs out. The bundled binary contains the `--config:<field>=<value>` flag and the field name
`recDepth` (checked with `strings`), and `--config:recDepth=N` changed the runs below. Declarations
are checked in a worker thread. Its stack size comes from `LEAN_STACK_SIZE_KB`, not from
`ulimit -s`: with 4194304 set, a 4.0 GiB mapping appeared in the process.

Runs on the export of `New.Data.quotientPair` and its dependencies (`leanexport
New.Determinant.Chain.Moduli -- New.Data.quotientPair`; 1,303,304,458 B, sha256
`8798ada2544748f38c4570d29c1f7ffbf2a9e13c296fc21977c269e19044306a`; with the change; all with THP
off via `code/scripts/nothp.py`):

| `LEAN_STACK_SIZE_KB` | lean4lean flags | cap | result (checker's last line) | time | peak memory |
|---|---|---|---|---|---|
| default | none | 16 GiB | "uncaught exception: at _private.New.Determinant.Chain.Moduli.0.New.Data.quotientPair._proof_8: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit" | 8 min 27 s | 2.28 GB |
| 1048576 | none | 16 GiB | same line | 8 min 29 s | 2.28 GB |
| 4194304 | none | 16 GiB | same line | 9 min 20 s | 2.28 GB |
| default | `--config:recDepth=500000` | 16 GiB | same line | 10 min 31 s | 3.52 GB |
| 1048576 | `--config:recDepth=500000` | 16 GiB | same line | 10 min 35 s | 3.52 GB |
| 1048576 | `--config:recDepth=2000000` | 24 GiB | "Stack overflow detected. Aborting." (signal 6) | 8 min 21 s | 9.06 GB |
| 4194304 | `--config:recDepth=5000000` | 32 GiB | same line as the first row | 10 min 49 s | 27.17 GB |

None of the tested settings completed. Not done: turning `quotientPair._proof_8` into an axiom of
the same type and checking the rest of the whole export; one attempt (`main-l4l-m-full-ax`) was
stopped during parsing because of host load, with no result. These runs do not show whether more fuel and stack would
suffice, or whether the check terminates at all. The message is the generic one for
`KernelException.deepRecursion`, which can also come from a stack guard rather than from fuel; at
`recDepth` 5,000,000 with a 4 GiB stack we cannot tell which limit was hit. The build accepts the
proof, but Lean's own replay checker `leanchecker` rejects the same declaration with the same message
(section "Minimal reproducers"; issue #7560 reports the same for the repository's whole export).
An earlier version of this README said that Lean's kernel accepts the proof; that was true only of
the kernel check during the build.

## Results on grh-lean 72fead10 (Lean v4.35.0)

Pins: grh-lean https://github.com/lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207,
readable edition `grh/`; Lean v4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 (`code/wrapper-4.35/`). lean4lean: the same binary as above.
leanexport: the one bundled with v4.35.0 (sha256
`f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074`). THP was on for all v4.35.0 runs.

### Targeted exports (one declaration plus all its dependencies)

| row | `tiltTheory` as | lean4lean | time | peak memory |
|---|---|---|---|---|
| `orig` | at 72fead10 (before #5666) | killed at the 64 GiB cap, no verdict | 36 min | reached the 64 GiB cap; last sample 68.2 GB |
| `vU` | #5666 form, measured as the renamed copy `tiltTheoryU` (`have h_supp := tiltTheory_suppU Ω M ac`) | killed at the 32 GiB cap, no verdict | 26 min | reached the 32 GiB cap; last sample 34.0 GB |
| `patched-tilt` | #5666 + this change (`code/patches/grh-lean-72fead10-full.patch`) | accepted | 1 min 59 s | 0.96 GB |
| `compact-tilt` | compact edition `grh-compact/`, its own `tiltTheory` | accepted | 2 min 41 s | 0.97 GB |
| `vC` | compact form ported to the readable edition (`tiltTheoryC`) | stopped by us after 20 min, no verdict | 20 min | reached 23.7 GB (last sample), still growing |

### Whole solution export

| solution export | source | machine | declarations | time | peak |
|---|---|---|---|---|---|
| readable, #5666 + this change | measured here | this host | 216,561 | 35 min 13 s | 6.60 GB (6,448,656 KiB) |
| readable, 72fead10 (before #5666) | Sutherland's page | his machine | 216,568 | 2 h 35 min | 332 GB (as reported) |
| compact | Sutherland's page | his machine | 204,580 | 28 min 39 s | 7 GB (as reported) |

The patched readable export has 7 declarations fewer than Sutherland's unpatched one. We did not
compare them declaration by declaration. We infer the difference comes from the auxiliary
declarations of the old body (`tiltTheory._proof_N`) being replaced by those of the new lemma.

Axioms of the five theorems with #5666 + this change: `[propext, Classical.choice, Quot.sound]`
(`results/axioms-grh-lean-72fead10-patched.txt`). Build: 9,852 jobs, no errors (one transient exit
139 in `New.Spanning.Unfolding.Climbing` on the first attempt, clean on retry).

## Bisection (Lean v4.35.0)

Lean moves every proof inside `tiltTheory` into an auxiliary theorem (`tiltTheory._proof_N`). So the
body of the definition is small: `have h_supp := …; { functor := …, prime_smul_eq_zero := _proof_10 …,
zariski_descent := _proof_13 …, restrict_surjective := _proof_2 … h_supp, dies_near := _proof_3 … h_supp }`.
The variants are in `code/bisection/TltScratch.lean` (R = original, U = #5666 form, C = compact port);
the diagnostics in `code/bisection/TltDiag*.lean`.

- The tested auxiliary theorems pass lean4lean alone: the `h_supp` proof `tiltTheoryR._proof_9`
  (2 min 28 s, 0.87 GB), the #5666 lemma `tiltTheory_suppU` (2 min 30 s, 0.87 GB), the field proofs
  `tiltTheoryU._proof_2`, `tiltTheoryU._proof_3`, `tiltTheoryR._proof_14` (0.50 GB each) and
  `tiltTheoryC._proof_1` (0.37 GB).
- Each field restated at the exact type the structure expects passes: p-torsion 0.37 GB; Zariski
  descent through `genericOver` over ℚ 0.69 GB; the perfectness instance 0.73 GB; the acyclicity
  argument 0.84 GB; the factorisation and membership arguments 0.40 and 0.41 GB.
- Exception, in the compact port only: its `dies_near` proof `tiltTheoryC._proof_2` (compact-style
  `congr(⟨$…⟩)`) was killed at a 10 GiB cap on its own. That is a second, different slow part (inside
  a proof). It is why a literal port of the compact form is not the right patch. We did not establish
  why the compact edition's own `tiltTheory` is cheap.
- The same auxiliary theorems, three shapes of the body (`code/bisection/TltDiag4.lean`):

| row | definition body | lean4lean | time | peak memory |
|---|---|---|---|---|
| `dTH4` (`tlt_th4`) | `have h_supp := …` + flat structure instance (the #5666 shape) | stopped by us after 6 min 31 s, still growing, no verdict (its two peers had already passed in under 3 min below 1 GB, and it was following `vU`'s curve; we stopped it to save time rather than wait for the 10 GiB cap) | — | reached 8.7 GB (last sample) |
| `dTH2` (`tlt_th2`) | no `have`; lemma applied in place | accepted | 2 min 48 s | 0.96 GB |
| `dTH3` (`tlt_th3`) | `have h_supp := …`, but the `TorsionCoeff` part named as its own `def` | accepted | 2 min 45 s | 0.96 GB |

So the cost is in checking the definition body when the `have` and the flat structure instance
occur together, not in the tested proofs. All rows: `results/targeted-lean4lean-4.35.tsv`.

Why (a hypothesis, not traced in lean4lean's source): a `have` inside a definition is a `let` for
the kernel. With the `let` and the flattened instance (`Theory.mk (TorsionCoeff.mk …) …`), some
check of the body in lean4lean may stop sharing work. Lean's own kernel accepts the same body
quickly.

## Minimal reproducers

Two Mathlib-only files in `code/repro/`, run on 2026-11-27 (CST) with Lean v4.37.0-rc1 and Mathlib
31ce06ea. The commands, the expected outcomes and a table of the main runs are in
[code/repro/README.md](code/repro/README.md); the records are in `results/repro/`. In these
records, peak memory is the cgroup's `memory.peak` (GNU `time` measured only the sandbox wrapper),
memory is sampled every 15 s, and every cap is 16 GiB. The OOM kills are recorded by systemd and
by the kernel ("Memory cgroup out of memory", `constraint=CONSTRAINT_MEMCG`); these lines are
quoted in each run's `.meta`. After packaging, 11 commands were run again on the shipped files,
outside the sandbox, with Mathlib and its pinned dependencies plus the local output folder on
`LEAN_PATH` (`results/repro/rerun-*`; listed in `code/repro/README.md`). Each had the same outcome
as its original, and the three exports came out byte-identical to the measured ones
(`results/repro/rerun-exports-check.txt`). lean4lean on `reproA` and `reproA_same` was not re-run.

### `ReproA`: a lean4lean memory blow-up

`ReproA.lean` (30 lines) builds a term in `MetaM` and adds, with `addDecl`, the theorem
`reproA : ∀ (p : ℕ) (h1 h2 : Fact p.Prime), L = R`, proved by `Eq.refl L`. Here `R` is the metric
space structure of `PadicAlgCl p` built with the proof `h2`, and `L` is the same term built with
`h1`, put in weak head normal form (at transparency `.all`). The control `reproA_same` is the same
construction with `h1` on both sides. The two sides are equal by proof irrelevance. The
declaration sets (kind and name) of the two exports differ only by `thm reproA` and
`thm reproA_same` (`results/repro/decl-set-diff-reproA-vs-reproA_same.txt`); the contents of the
common declarations were not compared.

| run | checker | result | time | peak memory |
|---|---|---|---|---|
| `lean-ReproA` | `lean` (kernel check at `addDecl`) | accepted | 7.4 s | 2.88 GB |
| `leanchecker-ReproA1` | `leanchecker`, module with only `reproA` | accepted | 2.2 s | 0.20 GB |
| `l4l-reproA` | lean4lean on the export of `reproA` (205,851,057 B) | killed by the kernel OOM killer at the 16 GiB cap, no verdict | 6 min 51 s | last sample 17.04 GB |
| `l4l-reproA_same` | lean4lean on the export of `reproA_same` (control) | accepted, "checked 34271 declarations" | 1 min 14 s | 1.55 GB |

So the construction with two different `Fact` proofs ran out of memory in lean4lean, while the
control with one proof passed, and Lean's kernel checks both forms in seconds. The run used the lean4lean bundled with the toolchain (`baaec030…`,
the binary of the main results). A diagnostic build of lean4lean `master` 23fd0341 behaves the
same way: killed at the 16 GiB cap after 7 min 25 s (`l4l-reproA-head`). That executable is a
local diagnostic build, which we report as built from that source with a trace patch and with two
primitive checks skipped that fail on v4.37 exports; neither the binary nor the patch is shipped,
so this provenance cannot be audited from the package. We do not know whether either run would finish with more memory. The term is
synthetic: Lean's elaborator would not normally produce `L`.

`ReproA` is the smallest case of such a blow-up that we found. We think, without demonstration,
that it is related to the cost in `tiltTheory`. The only link is diagnostic: in stack samples of the
diagnostic build on `tiltTheory` (not shipped), lean4lean was comparing `PadicComplex p` structures
whose `Fact p.Prime` arguments were different proofs (one through `InvertsPrime.toThePrime`, one
through `EmbeddedInQpBar.toThePrime`) while its memory grew. This leaves a gap: the bisection
attributes the cost in `tiltTheory` to the `have` together with the flat structure instance, and
`ReproA` has neither. We have not explained how the `have` leads to that comparison.

### `ReproB`: build versus replay under the module system

`ReproB.lean` is a `module` file with one theorem,
`reproB (x y : ℝ) (h1 : 1e6 * x ≤ y) (h2 : 1 ≤ x) : 0 < y := by grind`. `ReproBnm.lean` has the
same statement and the same `by grind` without `module`/`public`.

| run | checker | result | time | peak memory |
|---|---|---|---|---|
| `lean-ReproB` | `lean`, `module` file | accepted (exit 0) | 0.8 s | |
| `lean-ReproBnm` | `lean`, without `module` | rejected: "(kernel) deep recursion detected" at the `grind` | 1.1 s | |
| `leanchecker-ReproB` | `leanchecker ReproB` (replay of the compiled module) | rejected: "while replaying declaration '_private.ReproB.0.reproB._proof_1_1': (kernel) deep recursion detected" | 1 min 3 s | 9.09 GB |
| `chk-ReproB-409600` | the same, with `ulimit -s unlimited` and `LEAN_STACK_SIZE_KB=409600` set | the same error | 21 s | 3.81 GB |
| `chk-ReproB-4G` | the same, with `LEAN_STACK_SIZE_KB=4194304` set | killed by the kernel OOM killer at the 16 GiB cap, no verdict | 1 min 18 s | |
| `l4l-ReproB` | lean4lean on the export of `reproB` (32,775,908 B) | rejected, the same declaration and message | 6.5 s | 0.32 GB |
| `l4l-ReproB-s409600-1000000` | lean4lean, `LEAN_STACK_SIZE_KB=409600`, `--config:recDepth=1000000` | "Stack overflow detected. Aborting." | 15 s | 3.27 GB |

For `chk-ReproB-4G`, systemd reports a "13.0G memory peak", but the kernel's kill line shows
`anon-rss:16690396kB`, which is at the cap. The three `leanchecker` runs differ in time and memory
in a way we did not explain; we do not know whether `leanchecker` uses `LEAN_STACK_SIZE_KB`. We
found no `leanchecker` option for a recursion limit or a stack size: the option strings in the
binary are `--from-export`, `--verbose`, `--silent` and `--fresh`. `lean --tstack=400000` gives the
same error on `ReproBnm.lean` (`lean-ReproBnm-tstack`). On the repository itself (unchanged `main`
8c828eda), `leanchecker New.Determinant.Chain.Moduli` rejects `quotientPair._proof_8` in the same way
(`leanchecker-moduli`, 1 min 9 s, 13.06 GB), also with `ulimit -s unlimited` and
`LEAN_STACK_SIZE_KB=400000` (`leanchecker-moduli-stack`).

**This is known upstream.** Issue #7560 of the repository (opened 2026-11-26, open when we read it
on 2026-11-28 01:22 UTC) reports: "Lean default kernel rejects the solution: while replaying
declaration '_private.New.Determinant.Chain.Moduli.0.New.Data.quotientPair._proof_8'". It gives a
reproducer "With Mathlib alone", counts 362 rejected declarations of `main`, and explains the cause:
"In a `module` the `grind` proofs do compile: Mathlib's real arithmetic is not exposed there (see
#6397), and the kernel checks each file against that view. A replay checks every proof with every
definition visible, as a file without `module` does, and there they still fail." PR #8358 (open)
proposes a fix in the repository. Lean issue leanprover/lean4#15607 (closed) is a related report of
a `grind` proof that the kernel rejects with deep recursion. The first recorded build of `ReproB`
started at 00:56:34 UTC on 2026-11-28 (18:56:34 CST, `lean-ReproB.meta`), and our first recorded
read of #7560 is at 01:23:59 UTC (`upstream-items.txt`), after the reproducer runs. So our runs
confirm #7560 independently, and they add
the `leanchecker` stack settings and the lean4lean results. We did not check #7560's explanation
ourselves.

**What it shows, and what it does not.** The build accepts the proof. Lean's kernel rejects the
proof term that `grind` produces for the same statement without the module system, and it rejects
the compiled auxiliary proof on `leanchecker` replay. That is a discrepancy between build and
replay, on this toolchain and this Mathlib. It is **not** a demonstration of unsoundness: this
experiment shows no accepted false statement (the statement of `reproB` is true, and the replays
reject a proof rather than accept one). Nor is it shown to be a kernel bug; it may be a resource
limit of a replay that sees every definition. Two questions stay open, and neither was established
here: whether the compiled proof term is well-typed in the full environment, and whether a replay
could check it with a higher recursion limit, more stack or more memory than the replay had. Our
larger stacks did not help, and #7560 reports that `quotientPair._proof_8` still fails at
`maxRecDepth` 65536.

**What it implies for re-checking projects that use the module system.** A successful `lake build`
does not imply that a replay of the same declarations succeeds. We ran `leanchecker` and lean4lean;
#7560 and #8358 report the same for `lake comparator`. A re-check has to run the replay itself.

## Host and reliability

One x86-64 host (AMD Ryzen Threadripper 9980X, 64 cores / 128 threads, 251 GiB RAM, Linux kernel
7.0), shared with other jobs. Our runs used 32 cores. The memory figures do not depend on the load;
the wall times do. From about 13:45 to 14:30 CST, transparent-huge-page compaction slowed Lean
processes many times over. Runs from then on used `code/scripts/nothp.py` (THP off): the round-1 `main`
runs and all `quotientPair` runs; in round 2, `m-before-aux2` ran with THP on to match `m-before`.
The two whole-export runs with the change and the targeted `main` runs before 13:45 ran with THP on,
as did all v4.35.0 checker runs. The `.meta` file of each run records its settings (the THP state
of the older runs is given here, not in their `.meta`).

## How to reproduce

Needs: Linux with `bwrap`, systemd user sessions (for the memory cap), `elan`, `git`, GNU `time`,
`perl`, `python3`. About 40 GB disk and 32 cores. The "before" runs need a 32 GiB cap (64 GiB for
the v4.35.0 `orig` row).

The repositories' code is untrusted here. It is built and exported only inside `code/scripts/sandbox.sh`
(no network, source read-only, only `.lake` and the TauCeti package writable, `$HOME` is
`/sbx-home`). Mathlib comes from a separate trusted wrapper project, so the repository's
`lake exe cache` is not run. `CPUS` sets the `taskset` core list for the checker runs.

`code/scripts/export.sh` runs `lake env leanexport` and does **not** rebuild. Each source state below
therefore has its own checkout, its own `LAKE_DIR`, and an explicit `build.sh` before its exports.
Exports are written as `$W/out/exports/<name>.ndjson` under the names in
`results/export-hashes.sha256` (64-hex sha256, two spaces, relative path; standard
`sha256sum` format), so they can be checked with
`(cd $W/out && sha256sum --check $PKG/results/export-hashes.sha256)` (add `--ignore-missing` to
check a partial set).

### `main` (Lean v4.37.0-rc1)

```bash
# 0. Run from this project folder (lean4lean-tilttheory/); PKG is the project folder
PKG=$PWD; W=$PWD/work; mkdir -p $W/home $W/lake-unpatched $W/lake-patched $W/out/exports
elan toolchain install leanprover/lean4:v4.37.0-rc1
export TOOLCHAIN=$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc1 CPUS=0-31

# 1. Sources: one checkout per source state
git clone https://github.com/leanprover-community/riemann-hypothesis $W/rh-unpatched
git -C $W/rh-unpatched checkout 8c828edadfd659acdec2107f13ecf010284f919a
git clone $W/rh-unpatched $W/rh-patched && git -C $W/rh-patched checkout 8c828edadfd659acdec2107f13ecf010284f919a
git -C $W/rh-patched apply $PKG/code/patches/main-8c828eda.patch
git clone https://github.com/TauCetiProject/TauCeti $W/tauceti
git -C $W/tauceti checkout 2a9233e5be32675476ae438bef6f6dd4ba93eb64

# 2. Trusted Mathlib at the repository's pin, with Mathlib's own cache
mkdir $W/wrap && cp $PKG/code/wrapper/lakefile.toml $PKG/code/wrapper/lean-toolchain $PKG/code/wrapper/lake-manifest.json $W/wrap/
(cd $W/wrap && lake exe cache get)
mkdir -p $W/rh-unpatched/.lake $W/rh-patched/.lake $W/wrap/.lake/packages/TauCeti   # mount points
export PACKAGES=$W/wrap/.lake/packages TAUCETI=$W/tauceti SBX_HOME=$W/home
E=$W/out/exports
TL="Main Quot Quot.mk Quot.lift Quot.ind riemannHypothesis riemannZeta_eq_zero_re \
  LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive \
  propext Quot.sound Classical.choice"                     # the solution-export list
AUX="New.Variety.tiltTheory_supp $(for i in $(seq 1 15); do echo New.Variety.tiltTheory._proof_$i; done)"

# 3. Unpatched state: build everything, axioms, exports, lean4lean
export REPO=$W/rh-unpatched LAKE_DIR=$W/lake-unpatched
$PKG/code/scripts/build.sh $W/out/build-unpatched.log          # retry once if a module crashes (exit 134/139)
$PKG/code/scripts/sandbox.sh -- bash -c "ulimit -s unlimited; lake env lean scripts/PrintAxioms.lean" > $W/out/axioms-unpatched.txt 2>&1
PC=Lib.PadicComparison.Primitive.PeriodCoefficients
$PKG/code/scripts/export.sh $E/main-unpatched-tiltTheory.ndjson $PC New.Variety.tiltTheory
$PKG/code/scripts/export.sh $E/main-unpatched-tiltTheory-aux.ndjson $PC $AUX
$PKG/code/scripts/export.sh $E/main-unpatched-tiltTheory-aux2.ndjson $PC New.Variety.Theory \
  New.Variety.TorsionCoeff New.Variety.TorsionCoeff.functor $AUX
$PKG/code/scripts/export.sh $E/main-unpatched-full.ndjson $TL
$PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-before.log $E/main-unpatched-tiltTheory.ndjson 32 2700
python3 -I $PKG/code/scripts/nothp.py $PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-before-aux.log $E/main-unpatched-tiltTheory-aux.ndjson 16 1800
$PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-before-aux2.log $E/main-unpatched-tiltTheory-aux2.ndjson 32 2700
python3 -I $PKG/code/scripts/nothp.py $PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-full-unpatched.log $E/main-unpatched-full.ndjson 32 2700
python3 -I $PKG/code/scripts/decl-set-diff.py $E/main-unpatched-tiltTheory.ndjson $E/main-unpatched-tiltTheory-aux2.ndjson

# 4. Patched state: build everything, axioms, definitional equality, exports, lean4lean
export REPO=$W/rh-patched LAKE_DIR=$W/lake-patched
$PKG/code/scripts/build.sh $W/out/build-patched.log
$PKG/code/scripts/sandbox.sh -- bash -c "ulimit -s unlimited; lake env lean scripts/PrintAxioms.lean" > $W/out/axioms-patched.txt 2>&1
$PKG/code/scripts/sandbox.sh --ro-extra $PKG/code/checks -- bash -c "ulimit -s unlimited; lake env lean $PKG/code/checks/Fidelity.lean"
$PKG/code/scripts/export.sh $E/main-patched-tiltTheory.ndjson $PC New.Variety.tiltTheory
$PKG/code/scripts/export.sh $E/main-patched-full.ndjson $TL
$PKG/code/scripts/export.sh $E/main-patched-quotientPair.ndjson New.Determinant.Chain.Moduli New.Data.quotientPair
$PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-after.log $E/main-patched-tiltTheory.ndjson 32 2700
$PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-m-full-stack8m.log $E/main-patched-full.ndjson 32 10800   # row m-full-stack8m
# the quotientPair stop, one row of that table (others: vary LEAN_STACK_SIZE_KB and LEAN4LEAN_FLAGS)
LEAN_STACK_SIZE_KB=4194304 LEAN4LEAN_FLAGS=--config:recDepth=5000000 \
  python3 -I $PKG/code/scripts/nothp.py $PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-qp.log $E/main-patched-quotientPair.ndjson 32 2400

# 5. Check the exports against the recorded digests (all seven must be present)
(cd $W/out && sha256sum --check $PKG/results/export-hashes.sha256)
```

### grh-lean 72fead10 (Lean v4.35.0)

Three source states, each with its own checkout and `LAKE_DIR`: the unpatched readable edition
plus the bisection files (rows `orig`, `vU`, `vC`, `a-*`, `d*`); the readable edition with
`code/patches/grh-lean-72fead10-full.patch` (#5666 + this change; rows `patched-tilt`, `patched-full`);
and the compact edition (row `compact-tilt`). All v4.35.0 patches apply with
`git -C <checkout>/grh apply` (paths `src/…`): `full`, `pr5666-only` and `compact-port` apply to
72fead10; `plus-pr5666-followup` applies on top of `pr5666-only`, and the two together give the same
file as `full`.

```bash
PKG=$PWD; W=$PWD/work435; mkdir -p $W/home $W/lake-orig $W/lake-full $W/lake-compact $W/out/exports435
elan toolchain install leanprover/lean4:v4.35.0
export TOOLCHAIN=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0 CPUS=0-31
unset TAUCETI
for s in orig full compact; do
  git clone https://github.com/lsernau/grh-lean $W/grh-lean-$s
  git -C $W/grh-lean-$s checkout 72fead102f663d5c7a407964a13dc0cf9d977207
done
cp $PKG/code/bisection/*.lean $W/grh-lean-orig/grh/src/Lib/
git -C $W/grh-lean-full/grh apply $PKG/code/patches/grh-lean-72fead10-full.patch
mkdir $W/wrap && cp $PKG/code/wrapper-4.35/* $W/wrap/ && (cd $W/wrap && lake exe cache get)
mkdir -p $W/grh-lean-orig/grh/.lake $W/grh-lean-full/grh/.lake $W/grh-lean-compact/grh-compact/.lake
export PACKAGES=$W/wrap/.lake/packages SBX_HOME=$W/home
E=$W/out/exports435

# a. unpatched readable + bisection files
export REPO=$W/grh-lean-orig/grh LAKE_DIR=$W/lake-orig
$PKG/code/scripts/build.sh $W/out/build-orig.log Lib.TltScratch Lib.TltDiag Lib.TltDiag2 Lib.TltDiag3 Lib.TltDiag4
#    then for each such row of the table below:
#    $PKG/code/scripts/export.sh $E/<row>.ndjson <module> <declaration>

# b. readable + full.patch
export REPO=$W/grh-lean-full/grh LAKE_DIR=$W/lake-full
$PKG/code/scripts/build.sh $W/out/build-full.log                # all default targets, including Main
$PKG/code/scripts/sandbox.sh -- bash -c "ulimit -s unlimited; lake env lean scripts/PrintAxioms.lean" > $W/out/axioms-435.txt 2>&1
$PKG/code/scripts/export.sh $E/patched-tilt.ndjson Lib.PadicComparison.Primitive.PeriodCoefficients New.Variety.tiltTheory
$PKG/code/scripts/export.sh $E/patched-full.ndjson Main Quot Quot.mk Quot.lift Quot.ind riemannHypothesis \
  riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re \
  LFunction_eq_zero_re_of_isPrimitive propext Quot.sound Classical.choice

# c. compact edition
export REPO=$W/grh-lean-compact/grh-compact LAKE_DIR=$W/lake-compact
$PKG/code/scripts/build.sh $W/out/build-compact.log Lib.PadicComparison.Primitive.TiltedTheory
$PKG/code/scripts/export.sh $E/compact-tilt.ndjson Lib.PadicComparison.Primitive.TiltedTheory tiltTheory

# d. digests, then the checker on each row
(cd $W/out && sha256sum --check $PKG/results/exports-4.35.sha256)      # after all 24 rows are exported
#    $PKG/code/scripts/lean4lean-capped.sh $W/out/l4l-<row>.log $E/<row>.ndjson <cap> <timeout>
```

We followed this recipe on 2026-11-27 (round 2) with the packaged scripts in fresh directories
(Mathlib packages from a trusted workspace at the same pins): state a built (9,122 jobs) and all 21
of its row exports have exactly the sizes recorded when they were measured; state b built (9,852
jobs), its axiom output is identical, `patched-full` has exactly the recorded sha256 (`ba525bc1…`,
the one digest recorded at measurement time) and `patched-tilt` the recorded size; state c:
built (9,105 jobs), and `compact-tilt` has exactly the recorded size. `results/exports-4.35.sha256` holds the digests of these re-exports.

For publication, the bisection files and their declarations were renamed from an internal label to
the prefix `Tlt`/`tlt_`, of the same length (`TltScratch`, `TltDiag*`, `tlt_th4`, …). The 20 rows
that use them were rebuilt and re-exported with the new names: 13 of the 20 have exactly the recorded size, and 7 differ by 1 to 8 bytes. For one of the 7
(`dFac`) we exported both versions from the same tree: the old-name export has the recorded digest,
and after replacing the old names by the new ones the two exports differ in only 8 lines, each a
numeric name component (`results/rename-check-dFac.txt`). We infer that these numbers are derived
from the module or declaration names, so the renamed exports are the same up to renaming. Their digests in
`results/exports-4.35.sha256` are those of the renamed exports.

Per row (all THP on, default stack, no flags; "state" refers to a, b, c above):

| row | state | module | declaration | cap (GiB) | timeout (s) | stopped by us |
|---|---|---|---|---|---|---|
| `orig` | a | `Lib.PadicComparison.Primitive.PeriodCoefficients` | `New.Variety.tiltTheory` | 64 | 2700 | no (OOM) |
| `vU` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryU` | 32 | 5400 | no (OOM) |
| `vC` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryC` | 32 | 5400 | yes, at 20 min |
| `a-tiltTheoryR._proof_9` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryR._proof_9` | 10 | 1200 | no |
| `a-tiltTheory_suppU` | a | `Lib.TltScratch` | `New.Variety.tiltTheory_suppU` | 10 | 1200 | no |
| `a-tiltTheoryU._proof_2` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryU._proof_2` | 10 | 1200 | no |
| `a-tiltTheoryU._proof_3` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryU._proof_3` | 10 | 1200 | no |
| `a-tiltTheoryR._proof_14` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryR._proof_14` | 10 | 1200 | no |
| `a-tiltTheoryC._proof_1` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryC._proof_1` | 10 | 1200 | no |
| `a-tiltTheoryC._proof_2` | a | `Lib.TltScratch` | `New.Variety.tiltTheoryC._proof_2` | 10 | 1200 | no (OOM) |
| `dS` | a | `Lib.TltDiag` | `New.Variety.tlt_smul` | 24 | 3600 | no |
| `dZ` | a | `Lib.TltDiag` | `New.Variety.tlt_zariski` | 24 | 3600 | no |
| `dPerf` | a | `Lib.TltDiag2` | `New.Variety.tlt_perf` | 10 | 1800 | no |
| `dAc` | a | `Lib.TltDiag2` | `New.Variety.tlt_ac` | 10 | 1800 | no |
| `dMem` | a | `Lib.TltDiag3` | `New.Variety.tlt_mem` | 10 | 1800 | no |
| `dFac` | a | `Lib.TltDiag3` | `New.Variety.tlt_fac` | 10 | 1800 | no |
| `dTC` | a | `Lib.TltDiag4` | `New.Variety.tlt_tc` | 10 | 1800 | no |
| `dTH` | a | `Lib.TltDiag4` | `New.Variety.tlt_th` | 10 | 1800 | no |
| `dTH2` | a | `Lib.TltDiag4` | `New.Variety.tlt_th2` | 10 | 1200 | no |
| `dTH3` | a | `Lib.TltDiag4` | `New.Variety.tlt_th3` | 10 | 1200 | no |
| `dTH4` | a | `Lib.TltDiag4` | `New.Variety.tlt_th4` | 10 | 1200 | yes, at 6 min 31 s |
| `patched-tilt` | b | `Lib.PadicComparison.Primitive.PeriodCoefficients` | `New.Variety.tiltTheory` | 10 | 1800 | no |
| `patched-full` | b | `Main` | the solution-export list (state b) | 32 | 10800 | no |
| `compact-tilt` | c | `Lib.PadicComparison.Primitive.TiltedTheory` | `tiltTheory` | 16 | 3600 | no |

Notes:
- `lean4lean-capped.sh` passes `LEAN_STACK_SIZE_KB` (worker-thread stack) and `LEAN4LEAN_FLAGS` (extra
  lean4lean flags, for example `--config:recDepth=N`) to the checker. It writes `<log>.meta`
  (settings, result, wall time, max RSS) and `<log>.mem` (cgroup memory every 30 s).
- `python3 -I code/scripts/nothp.py <command>` runs a command with THP disabled for it and its children.
  On our host under compaction stress, an export that had stalled without it ran normally with it.
- The checkouts must be writable for `git apply` but are mounted read-only inside the sandbox.

## Files

- `review/DEFENSE-R1.md`, `review/DEFENSE-R2.md`, `review/DEFENSE-R3.md`: answers to the review rounds;
  `review/DEFENSE-RELEASE.md`: changes from the final release review of the repository.
- `code/patches/main-8c828eda.patch`: the change on `main`.
- `code/patches/grh-lean-72fead10-*.patch`: the v4.35.0 variants: `full` (#5666 + this change, the one
  measured), `plus-pr5666-followup` (only this change, on top of #5666), `pr5666-only`,
  `compact-port` (does not fix it).
- `code/scripts/`: `sandbox.sh`, `build.sh`, `export.sh`, `lean4lean-capped.sh`, `nothp.py` (THP off),
  `count-decls.py`, `list-names.py`, `decl-set-diff.py`, `verify-numbers.py` (checks every reported
  number against the records).
- `code/checks/Fidelity.lean`: the definitional-equality check.
- `code/wrapper/` (for `main`) and `code/wrapper-4.35/` (for grh-lean 72fead10): trusted Mathlib wrapper
  projects with their `lake-manifest.json`.
- `code/bisection/`: the Lean files for the variants and the bisection (v4.35.0 tree).
- `code/repro/`: the minimal reproducers `ReproA.lean`, `ReproB.lean` and their variants, with a
  README (commands, expected outcomes) and copies of the run scripts (`code/repro/scripts/`).
- `results/repro/`: the record of every reproducer run (`.meta`, `.mem`, `.log`, `.info`), export
  digests (`exports.sha256`) and tool digests (`tool-hashes.txt`).
- `results/external/upstream-items.txt`: the upstream issues and pull requests cited, read through
  the GitHub API on 2026-11-28 (state, dates, quoted sentences, body digests), and the searches for
  earlier reports of the `ReproA` blow-up.
- `results/`: the number check (`verify-numbers.out`, `verify-selftest.out`, `verify-exempt.tsv`),
  build summaries (`logs/builds.txt`), declaration counts (`decl-counts.txt`), tool digests
  (`tool-hashes.txt`), the cited page excerpt (`external/`), tables (`main-4.37.tsv`,
  `targeted-lean4lean-4.35.tsv`, `full-lean4lean-4.35.tsv`),
  axiom outputs, the `Fidelity.lean` output, the declaration-set diffs, export digests
  (`export-hashes.sha256` for `main`; `exports-4.35.sha256` for the round-2 v4.35.0 re-exports, of
  which only `patched-full` was also hashed at measurement time, the other 23 being tied to the
  measured exports by size only; full sha256), the v4.35.0 recipe build times (`logs/build-435-*`),
  and the `.meta` and `.mem`
  file of each run in `results/logs/`.

## How this was made

An LLM agent (Claude, in Claude Code) ran the builds, exports and checker runs, designed the
bisection, and wrote the text, on a host owned by the package's author, with its runs sandboxed as
described. The agent checked the numbers in the tables against the run logs in `results/logs/`.
Review: three LLM reviewers (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) in rounds 1 to 3
(`review/DEFENSE-R1.md` to `review/DEFENSE-R3.md`). The authoring model never reviewed the work. One
reviewer seat (Claude Fable 5.2) is an Anthropic model, as is the authoring agent. No
human has refereed the work. Every reported number is checked mechanically against the run records
(next section). The 2026-11-28 addendum (reproducers, upstream credit) was written by the same kind of
agent from the reproducer runs of 2026-11-27, and checked by the AI committee and by an outside model
(`review/ADDENDUM-2026-11-28.md`).

### Mechanical check of the numbers

`python3 -I code/scripts/verify-numbers.py` (run from this folder) checks every reported number
against the run records and prints one line per number: OK, EXEMPT, MISMATCH or NO-SOURCE. It exits
nonzero on any MISMATCH or NO-SOURCE.

- **Reproducer records** (`results/repro/`): a line of a document that names a reproducer run in
  backticks (for example `` `l4l-reproA` ``) must match that run's record: its wall time or start
  to end, its cgroup `memory.peak`, its 15-s memory samples, its cap, its stack setting, its
  checker line and its export size. `code/repro/README.md` is checked like this README.
- **Result tables** (`results/main-4.37.tsv`, `results/targeted-lean4lean-4.35.tsv`,
  `results/full-lean4lean-4.35.tsv`), row by row: every time, memory figure (GB, GiB, KiB),
  declaration count, export size and digest must equal a value derived from that row's own record
  (`results/logs/[main-]l4l-<run>.log.meta` and `.mem`); rows citing Sutherland's page are checked
  against `results/external/sutherland-page-excerpt.txt`.
- **This README and `paper/paper.tex`** (outside code blocks): every number with a unit of time,
  memory, declarations, bytes or build jobs, and every sha256 digest (full or elided), must equal a
  value derived from a shipped record, after rounding to the precision written. If the line names a
  run (for example `` `m-before` ``), the value must come from that run's record. Otherwise any
  record of the same kind counts, which is a weaker check.
- **Derived values:** GNU `time`'s elapsed time and maximum RSS (KiB × 1,024; GB = 10^9 bytes),
  start and end times, each 30-s memory sample and its time offset, caps, stack settings, checker
  lines, declaration-line counts, export sizes, the systemd lines quoted in `.meta` notes, build
  summaries (`results/logs/builds.txt`, `results/logs/build-435-*.time`), declaration counts
  (`results/decl-counts.txt`), tool and export digests (`results/*.sha256`, `results/tool-hashes.txt`,
  `results/repro/*.sha256`, `results/repro/tool-hashes.txt`), the page excerpt, and the numbers
  quoted from upstream items (`results/external/upstream-items.txt`).
- **Exempt:** numbers that are not measurements, each with its reason in `results/verify-exempt.tsv`:
  the memory-sampling intervals, the host's RAM, the disk estimate, one difference of two recorded
  counts, and the self-test's three deliberately wrong values.
- **Scope:** the check compares numbers with records, not meanings: a correct number in a wrong
  statement passes, and exit codes and stack settings written without a unit are not checked.
- **Result:** 490 numbers OK, 10 exempt, 0 mismatches, 0 without a source (`results/verify-numbers.out`).
- **Self-test:** `python3 -I code/scripts/verify-numbers.py --self-test` copies the texts, changes
  one table peak (1.85 → 1.95 GB), one README time (3 min 39 s → 3 min 29 s) and one reproducer time
  (1 min 14 s → 1 min 24 s), one at a time, and confirms that each change makes the check fail
  (`results/verify-selftest.out`).
- **Digests:** `awk '{print length($1)}' results/*.sha256 | sort | uniq -c` gives 31 lines of 64 hex.
