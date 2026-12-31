/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteRunsFromLandingCm
public import Wave3GStage1OpeningBridgeCm
public import CofinalWideFirstMainFactorMountCm
public import CofinalWideFirstMixedCm
public import CofinalOversampledWideFirstCoreCm
public import CofinalPrivateEarlyPreludeCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWideFirstMixedCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
import all CofinalGroupedAndWideCm
import all CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all CofinalNativeCoreCm
import all CofinalOversampledWideFirstCoreCm
import all CofinalNativePrivateLandingCm
import all CofinalWinningDriverCm
import all CofinalDriverLayoutCm
import all CofinalMainResidentFeedCm
import all CofinalMainSignedContextCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteEarlyShortcutCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (overlay overlay_at)
open CofinalWinningDriverCm (Tape Aux canContinue mainPort mainCompact inputPort)
open CofinalMainSignedSchedulerCm (preludePort)
open CofinalPrivateEarlyPreludeCm (compactAt)
open CofinalNativePrivateLandingCm (Cut)
open CofinalPublicWinningTailCm (Landing Full)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 178000

/-! ### 0. Scoped `idle` / `stopped` helpers -/

section WideStop
open private stopped from CofinalGroupedAndWideCm

private theorem prelude_rest_stop (pOut : Store CofinalGroupedAndWideCm.Tape Cell)
    (halted : CofinalGroupedAndWideCm.admitted (peek pOut) = false) :
    preludeRest.Exec pOut pOut [] (1 + 2) := by
  have pStay : stopped.Exec pOut pOut [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := wide.drawSub CofinalWideSetupCm.block)
    (cond := CofinalGroupedAndWideCm.admitted) halted pStay

end WideStop

section MainIdle
open private idle from CofinalMainSignedSchedulerCm

private theorem main_rest_stop (mainStop : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (main_gate : CofinalMainSignedSchedulerCm.admitted (peek mainStop) = false) :
    mainRest.Exec mainStop mainStop [] (1 + 2) := by
  have noop : idle.Exec mainStop mainStop [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no
    (P := CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block)
    (cond := CofinalMainSignedSchedulerCm.admitted) main_gate noop

end MainIdle

section CoreIdle
open private idle from CofinalNativeCoreCm

private theorem core_rest_stop (narrow trim : Draw.Block Tape) (mS : Store Tape Cell)
    (hSStop : canContinue (peek mS) = false) :
    (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS mS [] (1 + 2) := by
  have hIdleS : idle.Exec mS mS [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := CofinalOversampledWideFirstCoreCm.afterMain narrow trim)
    (cond := canContinue) hSStop hIdleS

private theorem core_rest_go (narrow trim : Draw.Block Tape) {mS mEnd : Store Tape Cell}
    {cRest : List Bool} {wRest : ℕ}
    (hCont : canContinue (peek mS) = true)
    (hAfter : (CofinalOversampledWideFirstCoreCm.afterMain narrow trim).Exec mS mEnd cRest wRest) :
    (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS mEnd cRest (wRest + 2) :=
  Draw.Block.choose_yes (D := idle) (cond := canContinue) hCont hAfter

end CoreIdle

section MixedIdle
open private idle from CofinalWideFirstMixedCm

private theorem body_scan1_stop (narrow : Draw.Block Tape)
    {mPrep mWide mScan1 : Store Tape Cell} {cWide : List Bool} {wWide wScan1 : ℕ}
    (hWide : CofinalWinningPostNarrowCm.wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : CofinalWinningMixedDriverCm.scan.Exec mWide mScan1 wScan1)
    (hFound1 : CofinalWinningMixedDriverCm.found (peek mScan1) = true) :
    (CofinalWideFirstMixedCm.body narrow).Exec mPrep mScan1 cWide
      ((wWide + 1 + wScan1) + 1 + (1 + 2)) := by
  have hStay : idle.Exec mScan1 mScan1 [] 1 :=
    (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have chosen := Draw.Block.choose_yes
    (D := CofinalWideFirstMixedCm.normal narrow)
    (cond := CofinalWinningMixedDriverCm.found) hFound1 hStay
  have ran := (hWide.seq hScan1.draw).seq chosen
  simpa only [CofinalWideFirstMixedCm.body, List.append_nil] using ran

private theorem body_scan2_stop (narrow : Draw.Block Tape)
    {mPrep mWide mScan1 mNar mScan2 : Store Tape Cell}
    {cWide cNar : List Bool} {wWide wScan1 wNar wScan2 : ℕ}
    (hWide : CofinalWinningPostNarrowCm.wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : CofinalWinningMixedDriverCm.scan.Exec mWide mScan1 wScan1)
    (hFound1 : CofinalWinningMixedDriverCm.found (peek mScan1) = false)
    (hNar : (CofinalWideFirstMixedCm.installDemand.draw.seq narrow).Exec mScan1 mNar cNar wNar)
    (hScan2 : CofinalWinningMixedDriverCm.scan.Exec mNar mScan2 wScan2)
    (hFound2 : CofinalWinningMixedDriverCm.found (peek mScan2) = true) :
    (CofinalWideFirstMixedCm.body narrow).Exec mPrep mScan2 (cWide ++ cNar)
      ((wWide + 1 + wScan1) + 1 + ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2)) := by
  have hStay : idle.Exec mScan2 mScan2 [] 1 :=
    (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have chosen2 := Draw.Block.choose_yes
    (D := CofinalWideFirstMixedCm.tail)
    (cond := CofinalWinningMixedDriverCm.found) hFound2 hStay
  have hRecov : CofinalWideFirstMixedCm.recover.Exec mNar mScan2 []
      (wScan2 + 1 + (1 + 2)) := by
    simpa only [CofinalWideFirstMixedCm.recover, List.nil_append] using
      hScan2.draw.seq chosen2
  have hNorm : (CofinalWideFirstMixedCm.normal narrow).Exec mScan1 mScan2 cNar
      (wNar + 1 + (wScan2 + 1 + (1 + 2))) := by
    simpa only [CofinalWideFirstMixedCm.normal, List.append_nil] using
      hNar.seq hRecov
  have chosen1 := Draw.Block.choose_no
    (P := idle)
    (cond := CofinalWinningMixedDriverCm.found) hFound1 hNorm
  have ran := (hWide.seq hScan1.draw).seq chosen1
  simpa only [CofinalWideFirstMixedCm.body, List.append_nil] using ran

end MixedIdle

/-! ### 1. Stage 1: `groupedRest` stops, so the remaining stages are idle -/

theorem stage1_stopped_runs
    (narrow trim : Draw.Block Tape)
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {cFirst : List Bool} {wFirst N d : ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrpStop : GroupedAuxAfterMainCm.admitted
      (peek (overlay front (groupedStart start) outFirst)) = false)
    (hOut : ∀ i, outFirst (FreshAuxAfterMainCm.original i) = Compact.output N (some d) i) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start outPriv
    ∃ (state : Store (Full C) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv) (wFirst + 12) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d) i) ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done state cFirst sw := by
  intro C land
  let mG := overlay front (groupedStart start) outFirst
  have hStayG : stopped.Exec mG mG [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have hGrouped : groupedRest.Exec mG mG [] (1 + 2) :=
    Draw.Block.choose_no (P := aux.drawSub CofinalGroupedAuxCm.block)
      (cond := GroupedAuxAfterMainCm.admitted) hGrpStop hStayG
  let mP := overlay oldLink (preludeStart start) mG
  have hPStop : CofinalGroupedAndWideCm.admitted (peek mP) = false := by
    unfold CofinalGroupedAndWideCm.admitted
    have hpeek : (fun p => peek mP (.inl p)) = peek mG := by
      funext p
      exact congrArg List.head? (overlay_at oldLink (preludeStart start) mG (i := p) rfl)
    rw [hpeek]
    exact hGrpStop
  have hPrelude : preludeRest.Exec mP mP [] (1 + 2) := prelude_rest_stop mP hPStop
  let mM := overlay link (mainStart start) mP
  have hMStop : CofinalMainSignedSchedulerCm.admitted (peek mM) = false := by
    unfold CofinalMainSignedSchedulerCm.admitted
    have hpeek : (fun p => peek mM (preludePort p)) = peek mP := by
      funext p
      exact congrArg List.head? (overlay_at link (mainStart start) mP (i := p) rfl)
    rw [hpeek]
    exact hPStop
  have hMain : mainRest.Exec mM mM [] (1 + 2) := main_rest_stop mM hMStop
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) mM
  have hSStop : canContinue (peek mS) = false := by
    unfold CofinalWinningDriverCm.canContinue
    have hpeek : (fun p => peek mS (mainPort p)) = peek mM := by
      funext p
      exact congrArg List.head?
        (overlay_at CofinalWinningDriverCm.main (searchStart start) mM (i := p) rfl)
    rw [hpeek]
    exact hMStop
  have hRest : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS mS [] (1 + 2) :=
    core_rest_stop narrow trim mS hSStop
  have hPub : ∀ i, mS (Sum.inl i) = Compact.output N (some d) i := by
    intro i
    have h1 : mS (Sum.inl i) = mM (mainCompact i) := by
      rw [← inputPort i]
      exact overlay_at CofinalWinningDriverCm.main (searchStart start) mM (i := mainCompact i) rfl
    have h2 : mM (preludePort (compactAt i)) = mP (compactAt i) :=
      overlay_at link (mainStart start) mP (i := compactAt i) rfl
    have h3 : mP (compactAt i) = mG (.inl (.inl (FreshAuxAfterMainCm.original i))) :=
      overlay_at oldLink (preludeStart start) mG
        (i := .inl (.inl (FreshAuxAfterMainCm.original i))) rfl
    have h4 : mG (.inl (.inl (FreshAuxAfterMainCm.original i))) =
        outFirst (FreshAuxAfterMainCm.original i) :=
      overlay_at front (groupedStart start) outFirst (i := FreshAuxAfterMainCm.original i) rfl
    exact h1.trans (h2.trans (h3.trans (h4.trans (hOut i))))
  obtain ⟨state, sw, hsw, hst, hran⟩ :=
    Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages narrow trim start outPriv
      hsrc_x (fun e he => by cases he; exact safe) hFirst hGrouped hPrelude hMain hRest hPub
  refine ⟨state, sw, ?_, hst, ?_⟩
  · simpa only [Nat.add_assoc] using hsw
  · simpa only [List.append_nil] using hran

/-! ### 2. Stage 2: Main factor scan finds a proper factor -/

theorem stage2_main_factor_runs
    (narrow trim : Draw.Block Tape)
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain : List Bool}
    {wFirst wGrouped wPrelude wMain wRec N : ℕ}
    {d : MainFactorPickCm.Proper N}
    (hsrc_x : start .x = Compact.bin N)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (CofinalWinningDriverCm.receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (BitTape.Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (input : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin N) j f clock [] [])
    (found : MainFactorPickCm.first rows = some d) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start outPriv
    ∃ (state : Store (Full C) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 +
              (ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((TreeIO.tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d.val) i) ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain) sw := by
  intro C land
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let next := (trim.seq CofinalPrepareReceiptsCm.block.draw).seq
    (CofinalWideFirstMixedCm.body narrow)
  obtain ⟨factorRun, output⟩ :=
    CofinalWideFirstMainFactorMountCm.factor next mRec j f clock lo hi M rows fits read input d found
  have mounted := hRec.draw.seq factorRun
  rw [List.nil_append] at mounted
  have hRest : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS
      (CofinalWideFirstMainFactorMountCm.returned mRec (Compact.output N (some d.val)))
      []
      ((wRec + 1 +
        ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 +
          (ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val + 2))) + 1 +
          ((1 + 2) + 1 + ((TreeIO.tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2) :=
    core_rest_go narrow trim hCont mounted
  obtain ⟨state, sw, hsw, hst, hran⟩ :=
    Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages narrow trim start outPriv
      hsrc_x (fun e he => by cases he; exact d.property) hFirst hGrouped hPrelude hMain hRest output
  refine ⟨state, sw, hsw, hst, ?_⟩
  simpa only [List.append_nil] using hran

/-! ### 3. Stage 3: `scan1` / `scan2` find a proper factor -/

theorem stage3_scan1_factor_runs
    (narrow trim : Draw.Block Tape)
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep cWide : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 N d : ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (CofinalWinningDriverCm.receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (BitTape.Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (trim.seq CofinalPrepareReceiptsCm.block.draw).Exec mRec mPrep cPrep wPrep)
    (hWide : CofinalWinningPostNarrowCm.wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : CofinalWinningMixedDriverCm.scan.Exec mWide mScan1 wScan1)
    (hFound1 : CofinalWinningMixedDriverCm.found (peek mScan1) = true)
    (hPub : ∀ i, mScan1 (Sum.inl i) = Compact.output N (some d) i) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start outPriv
    ∃ (state : Store (Full C) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
                ((TreeIO.tape T.nil).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d) i) ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ cWide)) sw := by
  intro C land
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let next := (trim.seq CofinalPrepareReceiptsCm.block.draw).seq
    (CofinalWideFirstMixedCm.body narrow)
  have hBody := body_scan1_stop narrow hWide hScan1 hFound1
  have hNext : next.Exec mRec mScan1 (cPrep ++ cWide)
      (wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) := hPrep.seq hBody
  have hNone := CofinalWideFirstMainFactorMountCm.none next mRec mScan1 lo hi M rows fits read absent hNext
  have mounted := hRec.draw.seq hNone
  rw [List.nil_append] at mounted
  have hRest : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS mScan1
      (cPrep ++ cWide)
      ((wRec + 1 +
        ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
          (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
            ((TreeIO.tape T.nil).length + 2)))) + 2) :=
    core_rest_go narrow trim hCont mounted
  exact Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages narrow trim start outPriv
    hsrc_x (fun e he => by cases he; exact safe) hFirst hGrouped hPrelude hMain hRest hPub

theorem stage3_scan2_factor_runs
    (narrow trim : Draw.Block Tape)
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 mNar mScan2 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep cWide cNar : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 wNar wScan2 N d : ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (CofinalWinningDriverCm.receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (BitTape.Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (trim.seq CofinalPrepareReceiptsCm.block.draw).Exec mRec mPrep cPrep wPrep)
    (hWide : CofinalWinningPostNarrowCm.wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : CofinalWinningMixedDriverCm.scan.Exec mWide mScan1 wScan1)
    (hFound1 : CofinalWinningMixedDriverCm.found (peek mScan1) = false)
    (hNar : (CofinalWideFirstMixedCm.installDemand.draw.seq narrow).Exec mScan1 mNar cNar wNar)
    (hScan2 : CofinalWinningMixedDriverCm.scan.Exec mNar mScan2 wScan2)
    (hFound2 : CofinalWinningMixedDriverCm.found (peek mScan2) = true)
    (hPub : ∀ i, mScan2 (Sum.inl i) = Compact.output N (some d) i) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start outPriv
    ∃ (state : Store (Full C) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 +
                ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2))) + 2) + 1 +
                ((TreeIO.tape T.nil).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d) i) ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ (cWide ++ cNar))) sw := by
  intro C land
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let next := (trim.seq CofinalPrepareReceiptsCm.block.draw).seq
    (CofinalWideFirstMixedCm.body narrow)
  have hBody := body_scan2_stop narrow hWide hScan1 hFound1 hNar hScan2 hFound2
  have hNext : next.Exec mRec mScan2 (cPrep ++ (cWide ++ cNar))
      (wPrep + 1 + ((wWide + 1 + wScan1) + 1 + ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2))) :=
    hPrep.seq hBody
  have hNone := CofinalWideFirstMainFactorMountCm.none next mRec mScan2 lo hi M rows fits read absent hNext
  have mounted := hRec.draw.seq hNone
  rw [List.nil_append] at mounted
  have hRest : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec mS mScan2
      (cPrep ++ (cWide ++ cNar))
      ((wRec + 1 +
        ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
          (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 +
            ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2))) + 2) + 1 +
            ((TreeIO.tape T.nil).length + 2)))) + 2) :=
    core_rest_go narrow trim hCont mounted
  exact Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages narrow trim start outPriv
    hsrc_x (fun e he => by cases he; exact safe) hFirst hGrouped hPrelude hMain hRest hPub

/-! ### 4. Early-factor `Draw.Runs` contradicts `nativeFault` -/

theorem contradict_of_factor_runs
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : FixedCofinalParametersCm.Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) (CofinalPrivateSizeRatesCm.B privateRates)
        (CofinalPrivateSizeRatesCm.ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA suffixBits tail : List Bool)
    (state : Store (Full checked) Cell) (sw d : ℕ)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
          some (.complete hA, afterA))
    (hcut : afterA = suffixBits ++ tail)
    (hfits : sw ≤ CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (hPub : ∀ i, state (Sum.inl i) = Compact.output (u * v) (some d) i)
    (hran :
      let land := CofinalOversampledWideFirstCoreCm.landing CofinalOddNarrowRunCm.block
        CofinalOversampleMainTrimCm.block (source privateRates k pos)
        (privateOut column privateRates margin k pos (KalaiCompositeRow.classEquiv.symm x.1) hA)
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state suffixBits sw) :
    False :=
  Wave3GConcreteRunsFromLandingCm.landing_early_factor_contradicts_nativeFault
    odd pos s x hfault hA afterA suffixBits tail state sw hcomp hcut hfits hran
    (hPub Compact.Stack.flag)

end Wave3GConcreteEarlyShortcutCm

#print axioms Wave3GConcreteEarlyShortcutCm.stage1_stopped_runs
#print axioms Wave3GConcreteEarlyShortcutCm.stage2_main_factor_runs
#print axioms Wave3GConcreteEarlyShortcutCm.stage3_scan1_factor_runs
#print axioms Wave3GConcreteEarlyShortcutCm.stage3_scan2_factor_runs
#print axioms Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs
