import Ledger

namespace Round10
open Ledger

-- Round 10 explicitly keeps the prior fine grid.
theorem inheritedMaximum : IsGreatest (Set.range realCharge) (21546302153/10^10) :=
  fineLedger.maximum

theorem inheritedRunnerUp : rawNear < shapeDraws ∧
    ∀ j, j ≠ .rawNear → j ≠ .shapeDraws → charge j < rawNear := fineLedger.nextTwo

theorem inheritedMargin : (21546302153/10^10 : ℚ) - shapeDraws = τ*step := fineLedger.drawGap

#print axioms inheritedMaximum
#print axioms inheritedRunnerUp
#print axioms inheritedMargin
end Round10
