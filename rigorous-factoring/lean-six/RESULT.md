# Estimate (6) in Lean, by the route of Appendix A

**Status.** Lean proves estimate (6) of §8.1, by the route of Appendix A, from three named premises: ordinary RH (Mathlib's `RiemannHypothesis`), the Weil explicit formula (`SixA1.WeilExplicitFormula`) and a unit-window zero count (`SixA1.ZeroWindowCount`). The project has no `sorry` and no new `axiom`. `#print axioms` on every top theorem lists only `propext`, `Classical.choice` and `Quot.sound`. [Axiom report](AXIOMS.txt) · [Premises](SORRIES.md) · [Build](BUILD.md)

The premises are `Prop`s that the top theorems take as arguments. Lean does not prove them here.

## Top theorems ([Six.lean](Six.lean))

| Theorem | Conclusion | Paper |
|---|---|---|
| `Six.appendixA rh weil zwc` | `AppendixCount`: Appendix A's local lower bound for the number of products of `k` odd primes in `(y^{1−ε}, y]` near every `n ∈ [X, 2X]`, outside one exceptional set of size `≤ X^{1−θ+ε}` that does not depend on λ or ε | Appendix A, main statement |
| `Six.theoremSix rh weil zwc l hl` | `EstimateSix l` for every rational `l > 0` | estimate (6), §8.1 |
| `Six.h01_of_rh rh weil zwc` | `Step2.Hyp.SmoothOrders (Ledger.scalar : ℝ)`, the exact type of hypothesis H01 of the r09 interface in [../lean-step2/](../lean-step2/) | H01 = estimate (6) at `l = Ledger.scalar` |
| `Six.h01_r44_of_rh rh weil zwc` | `Six.R44.SmoothOrders ((R44.scalar : ℚ) : ℝ)`, a byte-for-byte restatement of hypothesis H01 of the r44 interface in [../lean-step3/](../lean-step3/), at `l = .707107` | H01 = estimate (6) at `l = Round44.scalar` |

## What the proof contains

* **(A.1)** ([A1Explicit.lean](A1Explicit.lean), [AnalysisSix.lean](AnalysisSix.lean)). `Six.smoothedExplicitFormula` proves the bound (A.1) on every compact λ-interval from RH and the two premises. Lean proves the parameter asymptotics, the change of variables, the removal of prime powers `p^j` with `j ≥ 2`, the L¹ bounds of the test and its second derivative, the oscillation bound (from Mathlib's Fourier decay), and the sum over zeros `Σ_ρ m_ρ/(1+(γ−t)²) ≪ log(|t|+2)` from the window count.
* **(A.2) and the low-frequency step** (`cycleMiddleBound`, `lowFrequencyL1`, AnalysisSix.lean; [Repeat.lean](Repeat.lean), [Asymp.lean](Asymp.lean)). Both take (A.1) as a premise. The signed cycle expansion and its norm bound are in [Cycle.lean](Cycle.lean) and [CycleBound.lean](CycleBound.lean).
* **Main term and tails** (`referenceAndTail`, `mainTermAndTails`, [Centre.lean](Centre.lean)). The density floor `1/(8w√k)` within radius 3 is `SixFloor.floor_of_good` in [Floor.lean](Floor.lean). It formalises the proof in [../review/six-density-floor/PROOF.md](../review/six-density-floor/PROOF.md). Kernel inversion uses Mathlib's Fourier inversion for Schwartz functions.
* **Counting** (`singleTupleBound`, [Count.lean](Count.lean); [Multiplicity.lean](Multiplicity.lean), [ScaleCosts.lean](ScaleCosts.lean), [Conversion.lean](Conversion.lean)). Exactly `k!` ordered tuples give each product. The Chebyshev step converts the exceptional measure to integer centres.
* **Bridge to (6) and H01** ([Bridge.lean](Bridge.lean)). At θ = 1/2 one prime set serves every overlapping cell. At most `O(X^{5/6})` of its primes lie in `(X, 2X]`.

## How the project was built

Four working copies proved different parts of one skeleton. This folder merges them, and adds [R44H01.lean](R44H01.lean) (release 2.1.0). The statement of every declaration of the skeleton is unchanged, byte for byte, except that five theorems take the two premises as new arguments: `smoothedExplicitFormula`, `a1_on_interval`, `appendixA`, `theoremSix` and `h01_of_rh`. Their conclusions are unchanged. One duplicate lemma (`norm_phase`, same statement in two files) was removed from Centre.lean.

## The two premises and their sources

* `ZeroWindowCount` states `N(T+1) − N(T−1) ≪ log(|T|+2)` with multiplicity, for every real `T`. It is proved in Levent Alpöge's Lean development as `GlobalTheory.ZeroWindow.count_zeros_window` (file `FinsumMemLeOfSubset.lean`), which rests on `GlobalTheory.ZetaWide.main` (`ImportsMore.lean`). The archive (SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`; Lean 4.33.1, Mathlib `0df444a3`) has no licence. So this folder contains none of its code. The statement here is our own formulation. In an unpublished copy we derived it in Lean from a port of `GlobalTheory.ZetaWide.main` (about 770 lines) to this Lean and Mathlib pin.
* `WeilExplicitFormula` is the unconditional explicit formula for a real C² test with compact support in `[1, ∞)`. It is a variant of Iwaniec–Kowalski's Theorem 5.12, which is stated there in a symmetric form. It is not taken from Alpöge's development; no statement in this form was found there.

The docstrings in A1Explicit.lean give the exact statements and sources.

## Statement checks

A locally hosted open-weight model compared each new helper statement with the text of Appendix A, as a cheap first pass. It found no real mismatch. It flagged `SixFloor.conv_symUnimodal` (a counterexample that does not satisfy the hypotheses) and the absence of `w ≥ 24M` from `Good` (that condition is a hypothesis of `floor_of_good`). A Lean proof checks truth, not fidelity. The statements a reviewer must read against the paper are the definitions `A1Bound`, `A2`, `Low`, `AppendixCount`, `EstimateSix` and the two premises.

## Not covered

* §8.1's own proof of (6) (Younis's theorem, bound (7)) has no Lean replay. This project follows Appendix A.
* RH is a premise. The project does not use the pinned grh-lean proof.
* The r44 interface's H01 is restated in R44H01.lean, not imported: lean-step3 and this project cannot import each other, because each depends on a different module named `Ledger`. The restatement is a byte-for-byte copy of `Step3.Hyp.SmoothOrders` (with `tX` and `IsSmooth`); Lean does not check that the copies agree.
