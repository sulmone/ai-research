/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteTapePostMainCm
public import CofinalPublicReceiptCostCm
public import CofinalWideFirstMainFactorMountCm
public import CofinalOversampleMainTrimCm
public import CofinalPrepareReceiptsCm
public import CofinalWideFirstHistoryCm
public import CofinalOddNarrowReachedClockCm

@[expose] public section

/-! Concrete execution connectors for the post-Main receipt, the oversample
Main trim, the receipt preparation and the Wide-first / Odd-Narrow body,
packaged into `Wave3GConcreteTapePostMainCm.postMain_of_stages`. -/
noncomputable section
namespace Wave3GConcreteG2PostMainCm

open BitTape
open CofinalWinningDriverCm (Tape receipt)
open CofinalOversampledWideFirstCoreCm (candidate)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- The trim block followed by the prepare draw, executed on the receipt
store, with the trim coins prepended to the prepare coins. -/
theorem trim_and_prepare_exec
    {mRec mTrim mPrep : Store Tape Cell} {wTrim wPrep : ℕ}
    (hTrim : CofinalOversampleMainTrimCm.block.Exec mRec mTrim [] wTrim)
    (hPrep : CofinalPrepareReceiptsCm.block.Exec mTrim mPrep wPrep) :
    (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep [] (wTrim + 1 + wPrep) := by
  have h := hTrim.seq hPrep.draw
  simpa only [List.nil_append] using h

/-- The Wide-first body coins of a `WideNarrowTrace`. -/
def wideNarrowCoins {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) : List Bool :=
  wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes

/-- The Wide-first body work of a `WideNarrowTrace`. -/
def wideNarrowWork {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) : ℕ :=
  (wnTr.wWide + 1 + wnTr.wScan1) + 1 +
    ((((wnTr.wMir + 1 + wnTr.wInst) + 1 + CofinalOddNarrowReachedClockCm.work wnTr.narrow) + 1 +
      (wnTr.wScan2 + 1 + ((wnTr.wMix + 1 + wnTr.wRes) + 2))) + 2)

/-- The Wide-first body execution extracted from a `WideNarrowTrace`. -/
theorem wideNarrow_body_exec {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) :
    (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec mStart mEnd
      (wideNarrowCoins wnTr) (wideNarrowWork wnTr) :=
  wnTr.body_exec

/-- The no-early-Main-factor mount, fed with the trim coins `[]`, the prepare
coins and the Wide-first body coins, yields the composed post-Main execution. -/
theorem wide_first_postMain_candidate
    {start : Store Compact.Stack Cell} {N : ℕ} {answer : Option ℕ}
    (openTr : Wave3GStage1OpeningBridgeCm.OpeningTrace start)
    {mRec mTrim mPrep mEnd : Store Tape Cell}
    {wRec wTrim wPrep : ℕ}
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      openTr.outStore mRec wRec)
    (hTrim : CofinalOversampleMainTrimCm.block.Exec mRec mTrim [] wTrim)
    (hPrep : CofinalPrepareReceiptsCm.block.Exec mTrim mPrep wPrep)
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mPrep mEnd)
    (hNoFactor :
      (CofinalWideFirstMainFactorMountCm.block
        ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
          (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block))).Exec
        mRec mEnd
        ([] ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))
        (wTrim + 1 + (wPrep + 1 +
          ((wnTr.wWide + 1 + wnTr.wScan1) + 1 +
            ((((wnTr.wMir + 1 + wnTr.wInst) + 1 +
              CofinalOddNarrowReachedClockCm.work wnTr.narrow) + 1 +
              (wnTr.wScan2 + 1 + ((wnTr.wMix + 1 + wnTr.wRes) + 2))) + 2)))))
    (hPub : ∀ i, mEnd (.inl i) = BitTape.Compact.output N answer i) :
    (candidate CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      start (BitTape.Compact.output N answer)
      (openTr.cPriv ++ (openTr.cFirst ++ openTr.cGrouped ++ openTr.cPrelude ++
        openTr.cMain ++
        ([] ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))))
      (2 * (openTr.work + 1 +
        ((wRec + 1 + (wTrim + 1 + (wPrep + 1 + wideNarrowWork wnTr))) + 2)) + 2) := by
  have hBody : (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec
      mPrep mEnd (wideNarrowCoins wnTr) (wideNarrowWork wnTr) :=
    wideNarrow_body_exec wnTr
  have hPost : (CofinalWideFirstMainFactorMountCm.block
      ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
        (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block))).Exec
      mRec mEnd
      ([] ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))
      (wTrim + 1 + (wPrep + 1 + wideNarrowWork wnTr)) := by
    simpa only [wideNarrowCoins, wideNarrowWork, List.append_assoc] using hNoFactor
  exact Wave3GConcreteTapePostMainCm.postMain_of_stages openTr hRec hTrim hPrep wnTr hPost hPub

end Wave3GConcreteG2PostMainCm

#print axioms Wave3GConcreteG2PostMainCm.trim_and_prepare_exec
#print axioms Wave3GConcreteG2PostMainCm.wide_first_postMain_candidate
