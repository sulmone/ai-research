import GrhBridge.Statement
import GrhConsequences.Miller.Analytic

/-!
# Small Miller witnesses on grh-lean

GRH comes from grh-lean (`GrhBridge.grh`). One analytic hypothesis remains, in either form.
-/

namespace GrhBridge

open Miller CharSum

/-- **Miller-witness bound, explicit constant 2.** Remaining hypothesis: "GRH ⇒ every proper
subgroup of `(ZMod n)ˣ` omits some `a ≤ 2 (log n)²`" (Bach 1990, as reported). -/
theorem miller_witness_grhLean (hBach : BachFromGRH 2) (n : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) :=
  miller_witness_of_grh grh hBach n hn hodd hnp

/-- **Miller-witness bound from the smoothed hypothesis.** Remaining hypothesis:
"GRH ⇒ ∃ C, SmoothedPsiBound C". -/
theorem miller_witness_grhLean_smoothed
    (hAn : CharSum.DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBound C) :
    ∃ C : ℝ, ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log n ^ 2 + 1 ∧
        IsMillerWitness n (a : ZMod n) :=
  miller_witness_of_grh_smoothed grh hAn

end GrhBridge
