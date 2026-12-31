/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRealizedCRTViewCm
public import Wave3GActualStoreCm
public import Wave3GGoldenWholeRunCm
public import CofinalRealizedNativeCRTReceiptCm
public import ReachedNarrowDriverCm

@[expose] public section

/-! Assemble `Wave3GRealizedCRTViewCm.FibrePackage` on `checked` and
`Wave3GActualStoreCm.actualStore` from per-member golden runs and the
shared CRT public certificate data. -/
noncomputable section
namespace Wave3GStage5FibreBridgeCm

open BitTape BitXCode KalaiCompositeHalving
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalRealizedNativeCRTReceiptCm (Member)
open KalaiCompositeRow (Classes classEquiv canonical)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (Common publicResult)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateChronological (canonPair)
open RamifiedTranslation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- Per-member golden-run witness on a non-early fibre element `t`. -/
structure MemberWitness
    (column privateRates : Parameters) (margin : ℚ) (k kFam : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (start : Classes u v)
    (ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool) (t : Fibre start ends)
    (address : ℕ → ℕ)
    (reference : PrivateMixedDriverTailCm.Ledger (u * v))
    (F : NativeMixedLedger.Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ) where
  h : History
  after : List Bool
  privateCoins : List Bool
  suffixBits : List Bool
  tail : List Bool
  privateWork : ℕ
  candidateWork : ℕ
  ledger : PrivateMixedDriverTailCm.Ledger (u * v)
  fair : Stream
  cursor : ℕ
  answer : Option ℕ
  hcomp : (screens rh grh (classEquiv.symm start)
    (fun i => classEquiv.symm (t i).val) empty).read a = some (.complete h, after)
  hcut : after = suffixBits ++ tail
  hsrc_x : (source privateRates k pos) .x = Compact.bin (u * v)
  privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
    (OriginalScheduledPrivateCm.blank (source privateRates k pos))
    (privateOut column privateRates margin k pos (classEquiv.symm start) h)
    privateCoins privateWork
  candRun : (CofinalOversampledWideFirstCoreCm.candidate
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
    (source privateRates k pos) (Compact.output (u * v) answer)
    (privateCoins ++ suffixBits) candidateWork
  safe : ∀ d, answer = some d → BitXHeap.Safe (u * v) d
  fits : CompactCandidateGuardBillCm.bill (u * v) (Compact.output (u * v) answer) candidateWork ≤
    publicBudget k (u * v)
  original : Aligned start t address ledger
  common : Common reference ledger
  publicCoins : Draw.Covers fair cursor
    (DescendantExpandedSparseCm.sparseCoins reference.records reference.count commonFair commonCursor)
  answerEq : answer =
    (PrivateMixedDriverTailCm.chosen ledger caps budget q positive
      ((canonPair start).a : A u v) slots fair cursor).answer

/-- Convert a `MemberWitness` into a `CofinalRealizedNativeCRTReceiptCm.Member`
against `Wave3GActualStoreCm.actualStore`. -/
theorem MemberWitness.toMember
    {column privateRates : Parameters} {margin : ℚ} {k kFam : ℕ} {pos : 0 < u * v}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {start : Classes u v}
    {ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates))}
    {a : List Bool} {t : Fibre start ends}
    {address : ℕ → ℕ}
    {reference : PrivateMixedDriverTailCm.Ledger (u * v)}
    {F : NativeMixedLedger.Family (u * v) kFam}
    {body : T} {caps : PrivateMixedRationalTailCm.Caps}
    {budget q : ℕ} {positive : 0 < q}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body)}
    {commonFair : Stream} {commonCursor : ℕ}
    (w : MemberWitness column privateRates margin k kFam pos rh grh start ends a t
      address reference F body caps budget q positive slots commonFair commonCursor) :
    Nonempty (Member checked
      (CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm start) w.h))
      (publicBudget k (u * v)) w.after start t address reference F body caps
      budget q positive slots commonFair commonCursor
      (Wave3GActualStoreCm.actualStore column privateRates margin k pos rh grh start
        (fun i => (t i).val) a)) := by
  obtain ⟨sw, hsw, hran, hact⟩ :=
    Wave3GGoldenWholeRunCm.landing_to_actualStore column privateRates margin k pos rh grh
      start (fun i => (t i).val) a w.h w.after w.privateCoins w.suffixBits w.tail
      w.privateWork w.candidateWork w.answer w.hcomp w.hcut w.hsrc_x w.privateRun
      w.candRun w.safe w.fits
  refine ⟨{
    ledger := w.ledger
    original := w.original
    common := w.common
    fair := w.fair
    cursor := w.cursor
    publicCoins := w.publicCoins
    state := Block.fill checked.raw.Aux (Compact.output (u * v) w.answer)
    used := w.suffixBits
    tail := w.tail
    work := sw
    consumed := w.hcut
    fits := hsw
    ran := hran
    observed := fun i => by rw [hact]; rfl
    written := fun i => by
      rw [hact]
      exact congrArg (fun o => Compact.output (u * v) o i) w.answerEq
  }⟩

end Wave3GStage5FibreBridgeCm

#print axioms Wave3GStage5FibreBridgeCm.MemberWitness.toMember
