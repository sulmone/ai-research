/- SPDX-License-Identifier: Apache-2.0 -/
import CofinalWinningDriverCm
import Batteries.Tactic.OpenPrivate

/-! Address the original Wide factor test and recovery continuations. -/
noncomputable section
namespace CofinalWinningMixedDriverCm

open BitTape
open CofinalWinningDriverCm (Tape finish finishPort)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 175000

open private recovery from CofinalNarrowWideStageCm in
private def driverLink := recovery
open private recovery from NarrowWideDirectRecoveryCm in
private def factorLink := recovery
open private recover from NarrowWideFactorMountCm in
private def resume := finish.drawSub (driverLink.drawSub (factorLink.drawSub recover))

def factorAt (p : NarrowWideFactorMountCm.Tape) : Tape := finishPort (.inr (.inl p))
def found (v : View Tape Cell) := NarrowWideFactorMountCm.found (fun p=>v (factorAt p))
def scan := finish.subcall (driverLink.subcall (factorLink.subcall NarrowWideFactorMountCm.scan))

end CofinalWinningMixedDriverCm
