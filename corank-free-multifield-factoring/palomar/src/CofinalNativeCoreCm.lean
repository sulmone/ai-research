/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainResidentFeedCm
public import CofinalWinningDriverCm
public import RetimedMainPlannedSetupCm

@[expose] public section

/-! The corrected candidate uses this unchanged native Main opening. -/
noncomputable section
namespace CofinalNativeCoreCm

open BitTape
open CofinalWinningDriverCm (Tape)

set_option maxRecDepth 40000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 170000

def opening : Draw.Block Tape :=
  CofinalWinningDriverCm.opening RetimedMainPlannedSetupCm.block CofinalMainResidentFeedCm.block

private def idle := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw

end CofinalNativeCoreCm
