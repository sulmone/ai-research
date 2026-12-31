/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleProductionObservedCm
public import Wave3GConcreteG1OpeningCm
public import NumericPrivateOversampleEntryCm
import all NumericPrivateOversampleEntryCm
import all CappedPrivateFirstBandCm
import all CofinalCappedSuccessfulMainCm
import all CompactSourceTemplateCm
import all PrivateRadixCompletionCm
import all TenScreenScheduledSlotCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePrivateSourceCm

open BitTape
open CofinalOversampleProductionObservedCm

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

theorem source_x_eq (privateRates : FixedCofinalParametersCm.Parameters) (k : ℕ)
    (pos : 0 < u * v) :
    (CofinalOversampleProductionObservedCm.source privateRates k pos) .x =
      BitTape.Compact.bin (u * v) := by
  rfl

theorem privateOut_not_found (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    PrivateEarlyDispatchCm.found
      (BitTape.peek (CofinalOversampleProductionObservedCm.privateOut
        column privateRates margin k pos seed h)) = false := by
  unfold CofinalOversampleProductionObservedCm.privateOut
  unfold NumericPrivateOversamplePaidHistoryCm.result
  unfold NumericPrivateOversampleEntryCm.output
  unfold NumericPrivateOversampleEntryCm.archiveBank
  unfold NumericPrivateEntryCm.bank
  unfold PrivateStationMountCm.bank
  unfold PrivatePlanMountCm.bank
  unfold Pair.setup
  unfold PrivateEarlyDispatchCm.found
  cases h.last <;> rfl

theorem privateOut_completed (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    NumericPrivateEntryCm.completed
      (BitTape.peek (CofinalOversampleProductionObservedCm.privateOut
        column privateRates margin k pos seed h)) = true := by
  unfold CofinalOversampleProductionObservedCm.privateOut
  unfold NumericPrivateOversamplePaidHistoryCm.result
  unfold NumericPrivateOversampleEntryCm.output
  unfold NumericPrivateOversampleEntryCm.archiveBank
  unfold NumericPrivateEntryCm.bank
  unfold PrivateStationMountCm.bank
  unfold PrivatePlanMountCm.bank
  unfold Pair.setup
  unfold NumericPrivateEntryCm.completed
  cases h.last <;> rfl

theorem privateOut_compact (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    ∀ i, (CofinalOversampleProductionObservedCm.privateOut
        column privateRates margin k pos seed h) (PlannedPrivateEntryCm.compactPort i) =
      (CofinalOversampleProductionObservedCm.source privateRates k pos) i := by
  intro i
  rfl

theorem privateOut_bank_ready (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    PrivateThenSetupCm.ready
      (BitTape.peek (PrivateThenSetupCm.bank
        (CofinalOversampleProductionObservedCm.privateOut
          column privateRates margin k pos seed h) (fun _ => []))) = true :=
  Wave3GConcreteG1OpeningCm.bank_ready
    (privateOut_not_found column privateRates margin k pos seed h)
    (privateOut_completed column privateRates margin k pos seed h)

end Wave3GConcretePrivateSourceCm

#print axioms Wave3GConcretePrivateSourceCm.source_x_eq
#print axioms Wave3GConcretePrivateSourceCm.privateOut_not_found
#print axioms Wave3GConcretePrivateSourceCm.privateOut_completed
#print axioms Wave3GConcretePrivateSourceCm.privateOut_compact
#print axioms Wave3GConcretePrivateSourceCm.privateOut_bank_ready
