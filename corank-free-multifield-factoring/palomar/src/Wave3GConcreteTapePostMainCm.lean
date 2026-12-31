/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GEndToEndTraceCm
public import Wave3GStage2PostMainBridgeCm
public import Wave3GStage3WideNarrowBridgeCm
public import CofinalWideFirstMainFactorMountCm
public import CofinalOversampleMainTrimCm
public import CofinalPrepareReceiptsCm

@[expose] public section

/-! Compose the opening trace, the receipt mount, the no-early-Main-factor
mount, the oversample Main trim, the receipt preparation and the
Wide-first / Narrow trace into a single `candidate.Exec`. -/
noncomputable section
namespace Wave3GConcreteTapePostMainCm

open BitTape
open CofinalWinningDriverCm (Tape receipt)
open CofinalOversampledWideFirstCoreCm (candidate)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- The composed post-Main work expression of the concrete tape stage. -/
def postMainWork (wRec wTrim wPrep wBody : ℕ) : ℕ :=
  wRec + 1 + (wTrim + 1 + (wPrep + 1 + wBody))

/-- The Wide-first body work of a `WideNarrowTrace`. -/
def wideNarrowWork {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) : ℕ :=
  (wnTr.wWide + 1 + wnTr.wScan1) + 1 +
    ((((wnTr.wMir + 1 + wnTr.wInst) + 1 + CofinalOddNarrowReachedClockCm.work wnTr.narrow) + 1 +
      (wnTr.wScan2 + 1 + ((wnTr.wMix + 1 + wnTr.wRes) + 2))) + 2)

/-- The Wide-first body coins of a `WideNarrowTrace`. -/
def wideNarrowCoins {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) : List Bool :=
  wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes

/-- The Wide-first body execution extracted from a `WideNarrowTrace`. -/
theorem wideNarrow_body_exec {mStart mEnd : Store Tape Cell}
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) :
    (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec mStart mEnd
      (wideNarrowCoins wnTr) (wideNarrowWork wnTr) :=
  wnTr.body_exec

/-- The composed post-Main stage: receipt mount, no-early-Main-factor mount,
trim, prepare and the Wide-first body. -/
theorem postMain_of_stages
    {start : Store Compact.Stack Cell} {N : ℕ} {answer : Option ℕ}
    (openTr : Wave3GStage1OpeningBridgeCm.OpeningTrace start)
    {mRec mTrim mPrep mEnd : Store Tape Cell}
    {wRec wTrim wPrep : ℕ} {cTrim : List Bool}
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      openTr.outStore mRec wRec)
    (hTrim : CofinalOversampleMainTrimCm.block.Exec mRec mTrim cTrim wTrim)
    (hPrep : CofinalPrepareReceiptsCm.block.Exec mTrim mPrep wPrep)
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mPrep mEnd)
    (hNoFactor :
      (CofinalWideFirstMainFactorMountCm.block
        ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
          (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block))).Exec
        mRec mEnd
        (cTrim ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))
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
        (cTrim ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))))
      (2 * (openTr.work + 1 +
        ((wRec + 1 + (wTrim + 1 + (wPrep + 1 + wideNarrowWork wnTr))) + 2)) + 2) := by
  have hBody : (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec
      mPrep mEnd (wideNarrowCoins wnTr) (wideNarrowWork wnTr) :=
    wideNarrow_body_exec wnTr
  have hPost : (CofinalWideFirstMainFactorMountCm.block
      ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
        (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block))).Exec
      mRec mEnd
      (cTrim ++ (wnTr.cWide ++ (wnTr.narrow.front ++ wnTr.narrow.tail) ++ wnTr.cRes))
      (wTrim + 1 + (wPrep + 1 + wideNarrowWork wnTr)) := by
    simpa only [wideNarrowCoins, wideNarrowWork, List.append_assoc] using hNoFactor
  exact Wave3GEndToEndTraceCm.trace_to_candidate openTr hRec hPost hPub

end Wave3GConcreteTapePostMainCm

#print axioms Wave3GConcreteTapePostMainCm.postMain_of_stages
#print axioms Wave3GConcreteTapePostMainCm.wideNarrow_body_exec
