/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningDriverCm
public import Batteries.Tactic.OpenPrivate
public import CofinalNarrowWideStageCm
import all CofinalNarrowWideStageCm
public import NarrowWideDirectRecoveryCm
public import NarrowWideFactorMountCm

public section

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
open NarrowWideDirectRecoveryCm (recovery) in
private def factorLink := recovery
open NarrowWideFactorMountCm (recover) in
def resume := finish.drawSub (driverLink.drawSub (factorLink.drawSub recover))

@[expose] def factorAt (p : NarrowWideFactorMountCm.Tape) : Tape := finishPort (.inr (.inl p))
@[expose] def found (v : View Tape Cell) := NarrowWideFactorMountCm.found (fun p=>v (factorAt p))
def scan := finish.subcall (driverLink.subcall (factorLink.subcall NarrowWideFactorMountCm.scan))

end CofinalWinningMixedDriverCm
