/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GStage1OpeningBridgeCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm

public section

/-! Package the concrete five-stage opening witness into
`Wave3GStage1OpeningBridgeCm.OpeningTrace start`. -/
noncomputable section
namespace Wave3GConcreteTapeOpeningCm

open BitTape
open ExpandedRadixRecoveryCm (overlay)
open CofinalWinningDriverCm (Tape Aux)
open Wave3GStage1OpeningBridgeCm (OpeningTrace private_choose_yes grouped_choose_yes prelude_choose_yes main_choose_yes)
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- Assemble the five nested stage executions into an `OpeningTrace`. -/
@[expose] def opening_of_stages (start : Store Compact.Stack Cell)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outSetup : Store PrivateThenSetupCm.Setup Cell}
    {outAux : Store GroupedAuxAfterMainCm.Aux Cell}
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cPriv cSetup cAux cWide cMain : List Bool}
    {wPriv wSetup wAux wWide wMain : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hReady : PrivateThenSetupCm.ready
      (peek (overlay privateLink (firstStart start) outPriv)) = true)
    (hSetup : RetimedMainPlannedSetupCm.block.Exec
      (setupLink.get (overlay privateLink (firstStart start) outPriv))
      outSetup cSetup wSetup)
    (hGrpAdm : GroupedAuxAfterMainCm.admitted
      (peek (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))) = true)
    (hGrp : CofinalGroupedAuxCm.block.Exec
      (aux.get (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup)))
      outAux cAux wAux)
    (hWideAdm : CofinalGroupedAndWideCm.admitted
      (peek (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux))) = true)
    (hWide : CofinalWideSetupCm.block.Exec
      (wide.get (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux)))
      outWide cWide wWide)
    (hMainAdm : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))) = true)
    (hMain : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))
      outMain cMain wMain)
    (hCont : CofinalWinningDriverCm.canContinue
      (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true) :
    OpeningTrace start :=
  { outPriv := outPriv
    outFirst := overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup
    outGrouped := overlay aux (overlay front (groupedStart start)
      (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup)) outAux
    outPrelude := overlay wide (overlay oldLink (preludeStart start)
      (overlay aux (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
        outAux)) outWide
    outMain := outMain
    cPriv := cPriv
    cFirst := cSetup
    cGrouped := cAux
    cPrelude := cWide
    cMain := cMain
    wPriv := wPriv
    wFirst := wSetup + 2
    wGrouped := wAux + 2
    wPrelude := wWide + 2
    wMain := wMain + 2
    hPriv := hPriv
    hFirst := private_choose_yes hReady hSetup
    hGrouped := grouped_choose_yes hGrpAdm hGrp
    hPrelude := prelude_choose_yes hWideAdm hWide
    hMain := main_choose_yes hMainAdm hMain
    cont := hCont }

theorem opening_of_stages_outStore (start : Store Compact.Stack Cell)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outSetup : Store PrivateThenSetupCm.Setup Cell}
    {outAux : Store GroupedAuxAfterMainCm.Aux Cell}
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cPriv cSetup cAux cWide cMain : List Bool}
    {wPriv wSetup wAux wWide wMain : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hReady : PrivateThenSetupCm.ready
      (peek (overlay privateLink (firstStart start) outPriv)) = true)
    (hSetup : RetimedMainPlannedSetupCm.block.Exec
      (setupLink.get (overlay privateLink (firstStart start) outPriv))
      outSetup cSetup wSetup)
    (hGrpAdm : GroupedAuxAfterMainCm.admitted
      (peek (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))) = true)
    (hGrp : CofinalGroupedAuxCm.block.Exec
      (aux.get (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup)))
      outAux cAux wAux)
    (hWideAdm : CofinalGroupedAndWideCm.admitted
      (peek (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux))) = true)
    (hWide : CofinalWideSetupCm.block.Exec
      (wide.get (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux)))
      outWide cWide wWide)
    (hMainAdm : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))) = true)
    (hMain : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))
      outMain cMain wMain)
    (hCont : CofinalWinningDriverCm.canContinue
      (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true) :
    (opening_of_stages start hPriv hReady hSetup hGrpAdm hGrp hWideAdm hWide
      hMainAdm hMain hCont).outStore
      = overlay CofinalWinningDriverCm.main (searchStart start) outMain := by rfl

theorem opening_of_stages_bits (start : Store Compact.Stack Cell)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outSetup : Store PrivateThenSetupCm.Setup Cell}
    {outAux : Store GroupedAuxAfterMainCm.Aux Cell}
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cPriv cSetup cAux cWide cMain : List Bool}
    {wPriv wSetup wAux wWide wMain : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hReady : PrivateThenSetupCm.ready
      (peek (overlay privateLink (firstStart start) outPriv)) = true)
    (hSetup : RetimedMainPlannedSetupCm.block.Exec
      (setupLink.get (overlay privateLink (firstStart start) outPriv))
      outSetup cSetup wSetup)
    (hGrpAdm : GroupedAuxAfterMainCm.admitted
      (peek (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))) = true)
    (hGrp : CofinalGroupedAuxCm.block.Exec
      (aux.get (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup)))
      outAux cAux wAux)
    (hWideAdm : CofinalGroupedAndWideCm.admitted
      (peek (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux))) = true)
    (hWide : CofinalWideSetupCm.block.Exec
      (wide.get (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux)))
      outWide cWide wWide)
    (hMainAdm : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))) = true)
    (hMain : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))
      outMain cMain wMain)
    (hCont : CofinalWinningDriverCm.canContinue
      (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true) :
    (opening_of_stages start hPriv hReady hSetup hGrpAdm hGrp hWideAdm hWide
      hMainAdm hMain hCont).bits
      = cPriv ++ cSetup ++ cAux ++ cWide ++ cMain := by rfl

theorem opening_of_stages_work (start : Store Compact.Stack Cell)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outSetup : Store PrivateThenSetupCm.Setup Cell}
    {outAux : Store GroupedAuxAfterMainCm.Aux Cell}
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {cPriv cSetup cAux cWide cMain : List Bool}
    {wPriv wSetup wAux wWide wMain : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hReady : PrivateThenSetupCm.ready
      (peek (overlay privateLink (firstStart start) outPriv)) = true)
    (hSetup : RetimedMainPlannedSetupCm.block.Exec
      (setupLink.get (overlay privateLink (firstStart start) outPriv))
      outSetup cSetup wSetup)
    (hGrpAdm : GroupedAuxAfterMainCm.admitted
      (peek (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))) = true)
    (hGrp : CofinalGroupedAuxCm.block.Exec
      (aux.get (overlay front (groupedStart start)
        (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup)))
      outAux cAux wAux)
    (hWideAdm : CofinalGroupedAndWideCm.admitted
      (peek (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux))) = true)
    (hWide : CofinalWideSetupCm.block.Exec
      (wide.get (overlay oldLink (preludeStart start)
        (overlay aux (overlay front (groupedStart start)
          (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
          outAux)))
      outWide cWide wWide)
    (hMainAdm : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))) = true)
    (hMain : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start)
        (overlay wide (overlay oldLink (preludeStart start)
          (overlay aux (overlay front (groupedStart start)
            (overlay setupLink (overlay privateLink (firstStart start) outPriv) outSetup))
            outAux)) outWide))
      outMain cMain wMain)
    (hCont : CofinalWinningDriverCm.canContinue
      (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true) :
    (opening_of_stages start hPriv hReady hSetup hGrpAdm hGrp hWideAdm hWide
      hMainAdm hMain hCont).work
      = ((((wPriv + 1 + (wSetup + 2)) + 1 + (wAux + 2)) + 1 + (wWide + 2)) + 1
          + (wMain + 2)) := by rfl

end Wave3GConcreteTapeOpeningCm

#print axioms Wave3GConcreteTapeOpeningCm.opening_of_stages
#print axioms Wave3GConcreteTapeOpeningCm.opening_of_stages_outStore
#print axioms Wave3GConcreteTapeOpeningCm.opening_of_stages_bits
#print axioms Wave3GConcreteTapeOpeningCm.opening_of_stages_work
