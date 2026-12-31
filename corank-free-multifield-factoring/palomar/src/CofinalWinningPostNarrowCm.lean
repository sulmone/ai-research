/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningDriverCm
public import WideEnumeratedReachedPrefixCm
public import Batteries.Tactic.OpenPrivate
public import CofinalNarrowWideStageCm
import all CofinalNarrowWideStageCm
public import NarrowWideDirectRecoveryCm

public section

/-! Mount the same Wide prefix on the corrected driver. -/
noncomputable section
namespace CofinalWinningPostNarrowCm

open BitTape
open CofinalWinningDriverCm (Tape finish)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 175000

open private recovery from CofinalNarrowWideStageCm in
private def driverLink := recovery

open NarrowWideDirectRecoveryCm (wide) in
private def wideStage := wide.drawSub WideEnumeratedReachedPrefixCm.block

def wideRun : Draw.Block Tape := finish.drawSub (driverLink.drawSub wideStage)
end CofinalWinningPostNarrowCm
