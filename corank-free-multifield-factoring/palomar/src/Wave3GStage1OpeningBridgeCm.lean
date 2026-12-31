/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GGoldenOpeningCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
import all CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all CofinalNativePrivateLandingCm
import all PrivateThenSetupCm
import all CofinalGroupedAndWideCm
import all CofinalGroupedAuxCm
import all CofinalMainResidentFeedCm
import all CofinalMainSignedContextCm

public section

/-! Package the five-stage opening execution of
`CofinalOversampleNativeOpeningCm.scheduled` into one structure, plus the four
`choose_yes` helpers for each stage. -/
noncomputable section
namespace Wave3GStage1OpeningBridgeCm

open BitTape
open ExpandedRadixRecoveryCm (overlay drawSub)
open CofinalWinningDriverCm (Tape Aux)
open CofinalOversampleNativeOpeningCm (scheduled)
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open private idle from CofinalMainSignedSchedulerCm
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest mainRest)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- The five nested stage outputs, coins, work counts and continuation
witness of the opening execution from an arbitrary `start`. -/
structure OpeningTrace (start : Store Compact.Stack Cell) where
  outPriv : Store PlannedPrivateEntryCm.Tape Cell
  outFirst : Store PrivateThenSetupCm.Tape Cell
  outGrouped : Store GroupedAuxAfterMainCm.Tape Cell
  outPrelude : Store CofinalGroupedAndWideCm.Tape Cell
  outMain : Store CofinalMainSignedSchedulerCm.Tape Cell
  cPriv : List Bool
  cFirst : List Bool
  cGrouped : List Bool
  cPrelude : List Bool
  cMain : List Bool
  wPriv : ℕ
  wFirst : ℕ
  wGrouped : ℕ
  wPrelude : ℕ
  wMain : ℕ
  hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
    (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv
  hFirst : firstRest.Exec
    (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst
  hGrouped : groupedRest.Exec
    (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped
  hPrelude : preludeRest.Exec
    (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude
  hMain : mainRest.Exec
    (overlay link (mainStart start) outPrelude) outMain cMain wMain
  cont : CofinalWinningDriverCm.canContinue
    (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true

@[expose] def OpeningTrace.outStore {start : Store Compact.Stack Cell} (tr : OpeningTrace start) :
    Store Tape Cell :=
  overlay CofinalWinningDriverCm.main (searchStart start) tr.outMain

@[expose] def OpeningTrace.bits {start : Store Compact.Stack Cell} (tr : OpeningTrace start) : List Bool :=
  tr.cPriv ++ tr.cFirst ++ tr.cGrouped ++ tr.cPrelude ++ tr.cMain

@[expose] def OpeningTrace.work {start : Store Compact.Stack Cell} (tr : OpeningTrace start) : ℕ :=
  ((((tr.wPriv + 1 + tr.wFirst) + 1 + tr.wGrouped) + 1 + tr.wPrelude) + 1 + tr.wMain)

theorem OpeningTrace.exec {start : Store Compact.Stack Cell} (tr : OpeningTrace start) :
    scheduled.Exec (Block.fill Aux start) tr.outStore tr.bits tr.work :=
  Wave3GGoldenOpeningCm.scheduled_exec start tr.hPriv tr.hFirst tr.hGrouped tr.hPrelude tr.hMain

theorem private_choose_yes {m : Store PrivateThenSetupCm.Tape Cell}
    {outSetup : Store PrivateThenSetupCm.Setup Cell}
    {cSetup : List Bool} {wSetup : ℕ}
    (ready : PrivateThenSetupCm.ready (peek m) = true)
    (hSetup : RetimedMainPlannedSetupCm.block.Exec (setupLink.get m) outSetup cSetup wSetup) :
    firstRest.Exec m (overlay setupLink m outSetup) cSetup (wSetup + 2) := by
  have hOpen := drawSub setupLink PrivateThenSetupCm.setupPort (fun _ => rfl)
    (m := m) hSetup (fun _ => rfl)
  exact Draw.Block.choose_yes (D := PrivateThenSetupCm.failed) (cond := PrivateThenSetupCm.ready)
    ready hOpen

theorem grouped_choose_yes {m : Store GroupedAuxAfterMainCm.Tape Cell}
    {outAux : Store GroupedAuxAfterMainCm.Aux Cell}
    {cAux : List Bool} {wAux : ℕ}
    (admitted : GroupedAuxAfterMainCm.admitted (peek m) = true)
    (hAux : CofinalGroupedAuxCm.block.Exec (aux.get m) outAux cAux wAux) :
    groupedRest.Exec m (overlay aux m outAux) cAux (wAux + 2) := by
  have hOpen := drawSub aux GroupedAuxAfterMainCm.entryPort (fun _ => rfl)
    (m := m) hAux (fun _ => rfl)
  exact Draw.Block.choose_yes (D := stopped) (cond := GroupedAuxAfterMainCm.admitted)
    admitted hOpen

theorem prelude_choose_yes {m : Store CofinalGroupedAndWideCm.Tape Cell}
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell}
    {cWide : List Bool} {wWide : ℕ}
    (admitted : CofinalGroupedAndWideCm.admitted (peek m) = true)
    (hWide : CofinalWideSetupCm.block.Exec (wide.get m) outWide cWide wWide) :
    preludeRest.Exec m (overlay wide m outWide) cWide (wWide + 2) := by
  have hOpen := drawSub wide CofinalGroupedAndWideCm.widePort (fun _ => rfl)
    (m := m) hWide (fun _ => rfl)
  exact Draw.Block.choose_yes (cond := CofinalGroupedAndWideCm.admitted) admitted hOpen

theorem main_choose_yes {m outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cMain : List Bool} {wMain : ℕ}
    (admitted : CofinalMainSignedSchedulerCm.admitted (peek m) = true)
    (hMain : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      m outMain cMain wMain) :
    mainRest.Exec m outMain cMain (wMain + 2) :=
  Draw.Block.choose_yes (D := idle) (cond := CofinalMainSignedSchedulerCm.admitted) admitted hMain

end Wave3GStage1OpeningBridgeCm

#print axioms Wave3GStage1OpeningBridgeCm.OpeningTrace.exec
#print axioms Wave3GStage1OpeningBridgeCm.private_choose_yes
#print axioms Wave3GStage1OpeningBridgeCm.grouped_choose_yes
#print axioms Wave3GStage1OpeningBridgeCm.prelude_choose_yes
#print axioms Wave3GStage1OpeningBridgeCm.main_choose_yes
