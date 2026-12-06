module

public import GrhConsequences.PrimRoot.Analytic

@[expose] public section

/-!
# The primitive-root theorem with the analytic gap split into Step A and Steps B/C

The two `Prop`s `GRHtoLogDerivBound` (Step A) and `LogDerivToSmoothed` (Steps B and C) are
defined in `GrhConsequences/CharSum.lean`. The plan for proving them is below.

The route needs no zero counting and no explicit formula over zeros (from a survey of
grh-lean `Lib/Analytic` and Mathlib at the pinned commits):

* **Step A (first missing lemma)** `LogDerivBound C`: under GRH, for `χ ≠ 1`,
  `‖L'/L(s, χ)‖ ≤ (C / ε²) · log (N (‖s‖ + 2))` on `1/2 + ε ≤ Re s ≤ 2`; and the same for
  `(s − 1) L(s, χ₀)`.  Ingredients present: grh-lean `norm_regularL_le_linear`
  (polynomial growth on `Re s ≥ 1/2`), Mathlib `borelCaratheodory`,
  `DifferentiableOn.isExactOn_ball` (holomorphic logarithm), `LSeries.mul_mu_eq_one`
  (lower bound at `Re s = 2`), `norm_deriv_le_of_forall_mem_sphere_norm_le` (Cauchy).
* **Step B/C (second missing piece; its intended proof uses no GRH)** `LogDerivToSmoothed`:
  Perron for the kernel `x^{s+1}/(s(s+1))` from Mathlib `mellinInv_mellin_eq`, then a shift
  of the line from `Re s = 2` to `Re s = 1/2 + 1/log x` with
  `integral_boundary_rect_eq_zero_of_differentiableOn`; gives `SmoothedPsiBoundWeak`.

Both are stated as `Prop`s; the composition with the group theorem, the factoring step and the
proved parts of the nonresidue bound is proved below.
-/

namespace PrimRoot

open CharSum

/-- **Composed theorem with the analytic gap split into its two missing pieces.** -/
theorem deterministic_primRoot_of_skeleton
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hStepA : GRHtoLogDerivBound) (hStepBC : LogDerivToSmoothed) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 :=
  deterministic_primRoot_weak hGRH (fun h => hStepBC (hStepA h))

end PrimRoot
