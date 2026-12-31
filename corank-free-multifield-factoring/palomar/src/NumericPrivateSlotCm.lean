/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateClassCallCm
public import BitTapePrivateCaptureSlotRun
import all BitTapePrivateCaptureSlotRun

@[expose] public section

/-! A physical slot uses the actual array horizon carried in its
resident context when it chooses the class precision. -/
noncomputable section
namespace NumericPrivateSlotCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open BitTape.Private.Capture.Slot (classPrepare classCommit bootBand model picked class_prepare class_commit)
open TreeIO (state)

def block := Suspend.step classPrepare classCommit NumericPrivateClassCallCm.block

theorem run {raw N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx = num raw)
    (I J : Reduced N) (cap : Caps) (h b : ℕ) (c : Counts) (eligible : c.rows < cap.rows)
    {bits tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (hit : NumericPrivateDrawCm.cursor rh grh raw N bits = (some J, tail)) :
    let x := model N ctx (.ofAccepted I) cap (h+1) b c
    let y := picked x (BitTape.Private.Endpoint.result I J)
    ∃ used work, bits = used ++ tail ∧ block.Exec (state x true) (state y true) used work := by
  intro x y
  have get := class_prepare raw N ctx (.ofAccepted I) cap (h+1) b c key
  rw [BitTape.Private.Capture.Slot.openSlots, ite_eq_right (Nat.not_le.mpr eligible), ite_eq_right (Nat.succ_ne_zero h)] at get
  have set := class_commit installed ctx I J cap (h+1) b c
  obtain ⟨used, eq, go⟩ := NumericPrivateClassCallCm.run rh grh odd margin hit
  exact ⟨used, _, eq, Suspend.go get go set⟩

end NumericPrivateSlotCm

#print axioms NumericPrivateSlotCm.run
