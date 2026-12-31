/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalWideFirstMixedCm
public import CofinalOversampleProductionObservedCm
public import CofinalRealizedNativeCRTReceiptCm

@[expose] public section

/-! Golden-path execution bridge for the oversampled Wide-first core:
packages `Draw.Runs` from `CofinalOversampledWideFirstCoreCm.landing` into
`CofinalRealizedNativeCRTReceiptCm.Member` and bridges `Member` directly to
`CofinalOversampleProductionObservedCm.returnedWinner`. -/
noncomputable section
namespace Wave3GGoldenPathExecCm

open BitTape BitXCode KalaiCompositeHalving
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPublicWinningTailCm (Landing Full)
open CofinalOversampleProductionObservedCm (checked source privateOut returnedWinner)
open CofinalRealizedNativeCRTReceiptCm (Member)
open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateChronological (canonPair)
open RamifiedTranslation

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000

variable {u v k : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- Any realized `Member` on the production landing whose Compact flag is `true`
yields `CofinalOversampleProductionObservedCm.returnedWinner`. -/
theorem member_to_returnedWinner
    (column privateRates : Parameters) (margin : ℚ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel}
    {ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v}
    {t : Fibre x.1 ends} {address : ℕ → ℕ}
    {reference : PrivateMixedDriverTailCm.Ledger (u * v)}
    {F : NativeMixedLedger.Family (u * v) k} {body : T}
    {p : PrivateMixedRationalTailCm.Caps} {budget q : ℕ} {positive : 0 < q}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) k F body)}
    {commonFair : Stream} {commonCursor : ℕ}
    {out : Store Compact.Stack Cell}
    {h : History} {after : List Bool}
    (seenPrivate :
      (screens rh grh (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read
        (List.ofFn x.2.2) = some (.complete h, after))
    (m : Member checked
      (CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) h))
      (publicBudget k (u * v)) after x.1 t address reference F body p budget q positive
      slots commonFair commonCursor out)
    (hwin : out Compact.Stack.flag = [Cell.bit true]) :
    returnedWinner column privateRates margin k pos rh grh x :=
  ⟨h, after, m.used, m.tail, m.state, m.work, seenPrivate, m.consumed, m.fits,
    (m.observed Compact.Stack.flag).trans hwin, m.ran⟩

end Wave3GGoldenPathExecCm

#print axioms Wave3GGoldenPathExecCm.member_to_returnedWinner
