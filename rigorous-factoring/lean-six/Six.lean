import Count
import Bridge
import R44H01

namespace Six

/-- Appendix A's full local lower bound, under ordinary RH. -/
theorem appendixA (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) : AppendixCount := by
  apply appendixCount_of_realExceptions defaultPhi defaultPsi
  intro θ hθ0 hθ1 lo hi hlo hrange
  have one := a1_on_interval rh weil zwc defaultPhi hlo hrange
  have two := cycleMiddleBound defaultPhi hlo hrange one
  have low := lowFrequencyL1 defaultPhi defaultPsi hlo hrange hθ0 hθ1 one
  have middle := middlePlancherel defaultPhi defaultPsi hlo hrange hθ0 hθ1 two
  exact chebyshevMeasure _ _ (mainTermAndTails _ _ hlo hrange hθ0 hθ1 one low) middle

/-- Estimate (6) of §8.1 for every fixed positive rational scalar. -/
theorem theoremSix (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) (l : ℚ) (hl : 0 < l) : EstimateSix l :=
  estimateSix_of_appendixCount (appendixA rh weil zwc) l hl

/-- The precise H01 field type in the r09 bundle. -/
theorem h01_of_rh (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) : Step2.Hyp.SmoothOrders (Ledger.scalar : ℝ) :=
  theoremSix_to_H01 (theoremSix rh weil zwc _ (by norm_num [Ledger.scalar]))

/-- The precise H01 field type in the r44 bundle (restated in R44H01.lean; release 2.1.0). -/
theorem h01_r44_of_rh (rh : RiemannHypothesis) (weil : SixA1.WeilExplicitFormula)
    (zwc : SixA1.ZeroWindowCount) : R44.SmoothOrders ((R44.scalar : ℚ) : ℝ) :=
  theoremSix_to_R44H01 (theoremSix rh weil zwc _ (by norm_num [R44.scalar]))

#print axioms SixCycle.cycleExpansion
#print axioms SixCycle.norm_distinctSum_le
#print axioms primeCycleExpansion
#print axioms primeCycleNormBound
#print axioms middleBandEnergy
#print axioms middlePlancherel
#print axioms primeProductMultiplicity
#print axioms primeProductWeight_le
#print axioms factorialAndScale
#print axioms chebyshevLogCentre
#print axioms badIntegerCount
#print axioms chebyshevMeasure
#print axioms singleTupleBound
#print axioms cycleMiddleBound
#print axioms lowFrequencyL1
#print axioms SixFloor.floor_of_good
#print axioms referenceAndTail
#print axioms mainTermAndTails
#print axioms estimateSix_of_appendixCount
#print axioms theoremSix_to_H01
#print axioms smoothedExplicitFormula
#print axioms SixA1.a1_generic
#print axioms SixA1.explicitFormulaRH
#print axioms SixA1.zeroSumBound
#print axioms SixA1.osc_bound
#print axioms SixA1.bump_norms
#print axioms SixA1.primePowers_bound
#print axioms SixA1.params_eventually
#print axioms appendixA
#print axioms theoremSix
#print axioms h01_of_rh
#print axioms theoremSix_to_R44H01
#print axioms h01_r44_of_rh

end Six
