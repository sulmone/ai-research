/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GStage1OpeningBridgeCm
public import Wave3GStage2PostMainBridgeCm
public import Wave3GStage3WideNarrowBridgeCm
public import Wave3GStage5FibreBridgeCm
public import Wave3GRealizedCRTViewCm
public import Wave3GActualStoreCm

@[expose] public section

/-! End-to-end composition from `OpeningTrace` + post-Main continuation to
`candidate.Exec`, and from per-member `MemberWitness`es to
`Wave3GRealizedCRTViewCm.FibrePackage`. -/
noncomputable section
namespace Wave3GEndToEndTraceCm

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

/-- Compose `OpeningTrace` + receipt mount + `CofinalWideFirstMainFactorMountCm.block`
into `candidate.Exec` outputting `Compact.output N answer`. -/
theorem trace_to_candidate
    {start : Store Compact.Stack Cell} {N : ℕ} {answer : Option ℕ}
    (openTr : OpeningTrace start)
    {mRec mEnd : Store Tape Cell}
    {cPost : List Bool} {wRec wPost : ℕ}
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      openTr.outStore mRec wRec)
    (hMainMount :
      (CofinalWideFirstMainFactorMountCm.block
        ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
          (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block))).Exec
        mRec mEnd cPost wPost)
    (hPub : ∀ i, mEnd (.inl i) = Compact.output N answer i) :
    (candidate CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      start (Compact.output N answer)
      (openTr.cPriv ++ (openTr.cFirst ++ openTr.cGrouped ++ openTr.cPrelude ++ openTr.cMain ++ cPost))
      (2 * (openTr.work + 1 + ((wRec + 1 + wPost) + 2)) + 2) := by
  have hAfter : (afterMain CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      openTr.outStore mEnd cPost (wRec + 1 + wPost) := by
    simpa only [afterMain, List.nil_append] using hRec.draw.seq hMainMount
  have hCand := continued CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    openTr.exec openTr.cont hAfter hPub
  simpa only [OpeningTrace.bits, List.append_assoc] using hCand

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- Assemble a `Wave3GRealizedCRTViewCm.FibrePackage` on `checked` and `actualStore`
from shared CRT certificate data and per-member `MemberWitness`es. -/
def fibreWitness_to_FibrePackage
    (column privateRates : Parameters) (margin : ℚ) (k kFam : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (budget : ℕ)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop)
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
    (root : publicResult reference caps F budget
      (ResidentRecipeRecoveryMountCm.ready slots)
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor) = .row pub)
    (square : pub ^ 2 =
      ((SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)).map
        (fun r => (r.source.row.original.endpoint.a : A u v))).prod)
    (early : Fibre start ends → Prop)
    (earlyIsEarly : ∀ t, early t →
      ∃ after, (screens rh grh (classEquiv.symm start)
        (fun i => classEquiv.symm (t i).val) empty).read a = some (.early true, after))
    (visitedEndpoint : ∀ t, ¬ early t → ∀ i ∈ visited,
      ∃ r : ReachedCRTCompactCm.Captured start t, r.slot = i)
    (memberOf : ∀ t, ¬ early t →
      MemberWitness column privateRates margin k kFam pos rh grh start ends a t
        address reference F body caps budget q positive slots fair cursor)
    (admitAll : ∀ t : Fibre start ends, admitOn start (fun i => (t i).val) a) :
    FibrePackage checked privateRates (publicBudget k (u * v)) budget
      (actualStore column privateRates margin k pos rh grh) admitOn start ends a where
  kFam := kFam
  address := address
  reference := reference
  anchor := anchor
  original := original
  unit := unit
  visited := visited
  presents := presents
  F := F
  body := body
  caps := caps
  q := q
  positive := positive
  quota := quota
  slots := slots
  fair := fair
  cursor := cursor
  accepted := accepted
  pub := pub
  root := root
  square := square
  land := fun t =>
    CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm start)
        (if h : early t then empty else (memberOf t h).h))
  word := fun t =>
    if h : early t then [] else (memberOf t h).after
  early := early
  earlyReturn := fun t ht => by
    obtain ⟨after, hearly⟩ := earlyIsEarly t ht
    exact actualStore_of_early column privateRates margin k pos rh grh start
      (fun i => (t i).val) a after hearly
  visitedEndpoint := visitedEndpoint
  ran := fun t ht => by
    have hh : (if h : early t then empty else (memberOf t h).h) = (memberOf t ht).h :=
      dite_eq_right ht
    have hw : (if h : early t then [] else (memberOf t h).after) = (memberOf t ht).after :=
      dite_eq_right ht
    rw [hh, hw]
    exact (memberOf t ht).toMember
  admitAll := admitAll

end Wave3GEndToEndTraceCm

#print axioms Wave3GEndToEndTraceCm.trace_to_candidate
#print axioms Wave3GEndToEndTraceCm.fibreWitness_to_FibrePackage
