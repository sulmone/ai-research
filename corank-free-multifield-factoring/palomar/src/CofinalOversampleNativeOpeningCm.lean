/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativePrivateLandingCm
public import ScheduledPrivateOversampleEntryCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
import all CofinalNativePrivateLandingCm
import all PrivateThenSetupCm
import all GroupedAuxAfterMainCm
import all CofinalGroupedAndWideCm
import all CofinalMainSignedSchedulerCm
import all CofinalWinningDriverCm

public section

/-! Mount the same native Main opening on the scheduled oversample
entry and expose its physical private cut. -/
noncomputable section
namespace CofinalOversampleNativeOpeningCm

open BitTape
open CofinalWinningDriverCm (Tape)
open CofinalNativePrivateLandingCm (Cut private_start)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest mainRest)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8600000

@[expose] def opening (entry : Draw.Block PlannedPrivateEntryCm.Tape) : Draw.Block Tape :=
  let first := (privateLink.drawSub entry).seq firstRest
  let grouped := (front.drawSub first).seq groupedRest
  let prelude := (oldLink.drawSub grouped).seq preludeRest
  let main := (link.drawSub prelude).seq mainRest
  CofinalWinningDriverCm.main.drawSub main

theorem original : opening PlannedPrivateEntryCm.block=CofinalNativeCoreCm.opening := by rfl

@[expose] def scheduled := opening ScheduledPrivateOversampleEntryCm.block

@[expose] def cut (entry : Draw.Block PlannedPrivateEntryCm.Tape)
    (start : Store Compact.Stack Cell) (out : Store PlannedPrivateEntryCm.Tape Cell) :
    Cut (opening entry) :=
  let collected := Cut.final entry out
  let first := (collected.sub privateLink (firstStart start)).left firstRest
  let grouped := (first.sub front (groupedStart start)).left groupedRest
  let prelude := (grouped.sub oldLink (preludeStart start)).left preludeRest
  let mainCut := (prelude.sub link (mainStart start)).left mainRest
  mainCut.sub CofinalWinningDriverCm.main (searchStart start)

theorem reached {entry : Draw.Block PlannedPrivateEntryCm.Tape}
    {start : Store Compact.Stack Cell} {out : Store PlannedPrivateEntryCm.Tape Cell}
    {coins : List Bool} {work : ℕ}
    (ran : entry.Exec (OriginalScheduledPrivateCm.blank start) out coins work) :
    (cut entry start out).reached (searchStart start) coins work := by
  have selected : (Cut.final entry out).reached (privateStart start) coins work := by
    rw [private_start]
    exact ran
  have first := Cut.reached_left (D:=firstRest) (Cut.reached_sub privateLink (firstStart start) selected)
  have grouped := Cut.reached_left (D:=groupedRest) (Cut.reached_sub front (groupedStart start) first)
  have prelude := Cut.reached_left (D:=preludeRest) (Cut.reached_sub oldLink (preludeStart start) grouped)
  have mainCut := Cut.reached_left (D:=mainRest) (Cut.reached_sub link (mainStart start) prelude)
  exact Cut.reached_sub CofinalWinningDriverCm.main (searchStart start) mainCut

end CofinalOversampleNativeOpeningCm

#print axioms CofinalOversampleNativeOpeningCm.original
#print axioms CofinalOversampleNativeOpeningCm.reached
