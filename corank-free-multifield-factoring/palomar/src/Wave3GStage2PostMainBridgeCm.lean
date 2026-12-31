/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalWideFirstMainFactorMountCm
public import CofinalOversampleMainTrimCm
public import CofinalPrepareReceiptsCm
public import Wave3GOpeningExecCm

@[expose] public section

/-! Compose the post-Main receipt mount, the Main factor mount (no early
Main factor), the oversample Main trim and the receipt preparation into a
single execution lemma feeding `Wave3GOpeningExecCm.afterMain_exec` and
`CofinalOversampledWideFirstCoreCm.afterMain`. -/
noncomputable section
namespace Wave3GStage2PostMainBridgeCm

open BitTape
open CofinalWinningDriverCm (Tape receipt)
open CofinalOversampledWideFirstCoreCm (afterMain)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- The exact work expression of the composed post-Main stage. -/
def postMainWork (wRec wTrim wPrep wBody : ℕ) : ℕ :=
  wRec + 1 + (wTrim + 1 + (wPrep + 1 + wBody))

/-- The composed post-Main stage: receipt mount, factor mount with no early
Main factor, trim, prepare, and the Wide-first body. -/
theorem postMain_body_exec (narrow trim : Draw.Block Tape)
    {m0 m1 m2 m3 m4 mEnd : Store Tape Cell}
    {wRec wTrim wPrep wBody : ℕ}
    {cTrim cBody : List Bool}
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec m0 m1 wRec)
    (hNoFactor :
      (CofinalWideFirstMainFactorMountCm.block
        ((trim.seq CofinalPrepareReceiptsCm.block.draw).seq
          (CofinalWideFirstMixedCm.body narrow))).Exec
        m1 mEnd (cTrim ++ cBody) (wTrim + 1 + (wPrep + 1 + wBody)))
    (hTrim : trim.Exec m2 m3 cTrim wTrim)
    (hPrep : CofinalPrepareReceiptsCm.block.Exec m3 m4 wPrep)
    (hBody : (CofinalWideFirstMixedCm.body narrow).Exec m4 mEnd cBody wBody) :
    (afterMain narrow trim).Exec m0 mEnd (cTrim ++ cBody)
      (postMainWork wRec wTrim wPrep wBody) := by
  simpa only [afterMain, List.nil_append, postMainWork] using hRec.draw.seq hNoFactor

/-- The trim/prepare/body work is exactly the sum of the three stage costs
plus the two sequence transitions. -/
theorem trim_prepare_body_work (wTrim wPrep wBody : ℕ) :
    wTrim + 1 + (wPrep + 1 + wBody) = wTrim + wPrep + wBody + 2 := by
  omega

/-- The composed post-Main work is bounded by the sum of the four stage
costs plus the three sequence transitions. -/
theorem postMainWork_eq (wRec wTrim wPrep wBody : ℕ) :
    postMainWork wRec wTrim wPrep wBody = wRec + wTrim + wPrep + wBody + 3 := by
  unfold postMainWork
  omega

/-- Clean `Nat` arithmetic upper bound relating the post-Main work to the
four stage costs plus a slack of `32`. -/
theorem receipt_and_trim_bill_bound (wRec wTrim wPrep wBody : ℕ) :
    postMainWork wRec wTrim wPrep wBody ≤ wRec + wTrim + wPrep + wBody + 32 := by
  unfold postMainWork
  omega

/-- The same bound stated directly for the composed execution cost. -/
theorem receipt_and_trim_bill_bound' (wRec wTrim wPrep wBody : ℕ) :
    wRec + 1 + (wTrim + 1 + (wPrep + 1 + wBody)) ≤
      wRec + wTrim + wPrep + wBody + 32 := by
  omega

end Wave3GStage2PostMainBridgeCm

#print axioms Wave3GStage2PostMainBridgeCm.postMain_body_exec
#print axioms Wave3GStage2PostMainBridgeCm.receipt_and_trim_bill_bound
