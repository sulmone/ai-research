/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTSelectedDepositCm
public import CofinalCRTSelectedRationalUnitsCm
public import CofinalCRTActualMultiReceiptsCm
public import Wave3GEndToEndTraceCm

@[expose] public section

/-! Bridge the narrow CRT selected deposit root and square fields to the
`pub`, `root`, and `square` fields consumed by
`Wave3GEndToEndTraceCm.fibreWitness_to_FibrePackage`. -/
noncomputable section
namespace Wave3GConcreteCRTDepositCm

open BitTape BitXCode KalaiCompositeHalving
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalWinningDriverCm (Tape receipt)
open CofinalOversampledWideFirstCoreCm (candidate afterMain continued)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open KalaiCompositeRow (Classes classEquiv canonical)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (publicResult)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GStage1OpeningBridgeCm (OpeningTrace)
open Wave3GStage5FibreBridgeCm (MemberWitness)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore actualStore_of_early)
open RamifiedTranslation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- The `pub`, `root`, and `square` fields required by
`Wave3GEndToEndTraceCm.fibreWitness_to_FibrePackage`, extracted from a
`ReachedNarrowCRTSelectedDepositCm.Root`. -/
theorem deposit_root_and_square
    (column privateRates : Parameters) (margin : ℚ) (k kFam : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (budget : ℕ)
    (start : Classes u v)
    (ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool)
    (address : ℕ → ℕ)
    (reference : PrivateMixedDriverTailCm.Ledger (u * v))
    (anchor : Fibre start ends)
    (original : Aligned start anchor address reference)
    (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates))))
    (presents : ∀ r ∈ reference.origins, ∃ i ∈ visited, i.val = address r.index)
    (F : NativeMixedLedger.Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor).isSome = true)
    (pub : A u v)
    (root : ReachedNarrowCRTSelectedDepositCm.Root F reference caps slots budget
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor) (0 : ZMod (u * v)) pub) :
    (ReachedNarrowCRTPublicCm.publicResult reference caps F budget
        (ResidentRecipeRecoveryMountCm.ready slots)
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor) = .row pub) ∧
      (pub ^ 2 =
        ((SelectedRationalRootsCm.chosen reference.retained
          (DescendantExpandedSparseCm.sparseAnswer reference.records
            (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)).map
          (fun r => (r.source.row.original.endpoint.a : RamifiedTranslation.A u v))).prod) := by
  refine ⟨?_, ?_⟩
  · exact root.output
  · exact ReachedNarrowCRTSelectedDepositCm.square q positive quota fair cursor accepted root

end Wave3GConcreteCRTDepositCm

#print axioms Wave3GConcreteCRTDepositCm.deposit_root_and_square
