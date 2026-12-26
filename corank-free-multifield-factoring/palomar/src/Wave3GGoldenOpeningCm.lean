/- SPDX-License-Identifier: Apache-2.0 -/
import CofinalOversampleNativeOpeningCm
import Batteries.Tactic.OpenPrivate

/-! Five-stage execution composition for `CofinalOversampleNativeOpeningCm.scheduled`
from an arbitrary `start : Store Compact.Stack Cell`, mirroring
`PrivateThenSetupCm.continued`, `GroupedAuxAfterMainCm.reached`,
`CofinalGroupedAndWideCm.reached`, and `CofinalMainSignedSchedulerCm.reached`
with `ScheduledPrivateOversampleEntryCm.block` in place of `PlannedPrivateEntryCm.block`. -/
noncomputable section
namespace Wave3GGoldenOpeningCm

open BitTape
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at)
open CofinalWinningDriverCm (Tape Aux)
open CofinalOversampleNativeOpeningCm (opening scheduled)
open private privateLink setupLink from PrivateThenSetupCm
open private front aux from GroupedAuxAfterMainCm
open private oldLink wide from CofinalGroupedAndWideCm
open private link from CofinalMainSignedSchedulerCm
open private searchStart mainStart preludeStart groupedStart firstStart privateStart
  firstRest groupedRest preludeRest mainRest from CofinalNativePrivateLandingCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- Compose the five nested stages of `CofinalOversampleNativeOpeningCm.scheduled`
into a single `scheduled.Exec` from `Block.fill Aux start`. -/
theorem scheduled_exec
    (start : Store Compact.Stack Cell)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cPriv cFirst cGrouped cPrelude cMain : List Bool}
    {wPriv wFirst wGrouped wPrelude wMain : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec
      (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec
      (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec
      (overlay link (mainStart start) outPrelude) outMain cMain wMain) :
    scheduled.Exec (Block.fill Aux start)
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
      (cPriv ++ cFirst ++ cGrouped ++ cPrelude ++ cMain)
      ((((wPriv + 1 + wFirst) + 1 + wGrouped) + 1 + wPrelude) + 1 + wMain) := by
  have hPriv' : ScheduledPrivateOversampleEntryCm.block.Exec
      (privateStart start) outPriv cPriv wPriv := by
    rw [CofinalNativePrivateLandingCm.private_start]
    exact hPriv
  have ePriv := drawSub privateLink (fun i => .inl i) (fun _ => rfl) (m := firstStart start) hPriv'
    (fun _ => rfl)
  have eFirst := ePriv.seq hFirst
  have eGroupedFront := drawSub front GroupedAuxAfterMainCm.mainPort (fun _ => rfl)
    (m := groupedStart start) eFirst (fun _ => rfl)
  have eGrouped := eGroupedFront.seq hGrouped
  have ePreludeFront := drawSub oldLink Sum.inl (fun _ => rfl)
    (m := preludeStart start) eGrouped (fun _ => rfl)
  have ePrelude := ePreludeFront.seq hPrelude
  have eMainFront := drawSub link CofinalMainSignedSchedulerCm.preludePort (fun _ => rfl)
    (m := mainStart start) ePrelude (fun _ => rfl)
  have eMain := eMainFront.seq hMain
  have eTop := drawSub CofinalWinningDriverCm.main CofinalWinningDriverCm.mainPort (fun _ => rfl)
    (m := searchStart start) eMain (fun _ => rfl)
  simpa only [scheduled, opening, searchStart, List.append_assoc] using eTop

end Wave3GGoldenOpeningCm

#print axioms Wave3GGoldenOpeningCm.scheduled_exec
