/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstMainFactorMountCm
public import CompactCandidateGuardBillCm
public import CofinalNativePrivateLandingCm
public import CofinalPrepareReceiptsCm
public import CofinalClockedGuardCm
public import BitTapeDrawSweep
public import Batteries.Tactic.OpenPrivate
import all BitTapeDrawSweep
public import CompactCandidateGuardCm
import all CompactCandidateGuardCm
public import CofinalGuardedCandidateCm
import all CofinalGuardedCandidateCm
public import CofinalNativeCoreCm
import all CofinalNativeCoreCm
import all CofinalClockedGuardCm
import all CompactCandidateBitsCm
import all CompactCheckedEpilogueCm
import all CompactFinalCheckCm

public section

/-! Preserve the original private landing and check Main factors
before preparing the Wide-first continuation. -/
noncomputable section
namespace CofinalWideFirstCoreCm

open BitTape
open CofinalWinningDriverCm (Tape Aux canContinue keepPublic)
open CofinalNativePrivateLandingCm (Cut openingCut opening_reached prefixFee)
open CofinalPublicWinningTailCm (Landing)
open private main remember from CompactCandidateGuardCm
open private remembered from CofinalGuardedCandidateCm
open private idle from CofinalNativeCoreCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 178000

@[expose] def afterMain (narrow : Draw.Block Tape) :=
  CofinalWideFirstMainFactorMountCm.continuation CofinalPrepareReceiptsCm.block narrow

def rest (narrow : Draw.Block Tape) := Draw.Block.choose canContinue (afterMain narrow) idle
@[expose] def beforeSweep (narrow : Draw.Block Tape) := CofinalNativeCoreCm.opening.seq (rest narrow)
@[expose] def inside (narrow : Draw.Block Tape) := (beforeSweep narrow).seq (Sweep.program keepPublic).draw
@[expose] def candidate (narrow : Draw.Block Tape) := BitTape.Private.hide (inside narrow)
@[expose] def checked (narrow : Draw.Block Tape) := CofinalClockedGuardCm.checked (candidate narrow)

def candidateCut (narrow : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (out : Store PlannedPrivateEntryCm.Tape Cell) : Cut (candidate narrow) :=
  (((openingCut start out).left (rest narrow)).left (Sweep.program keepPublic).draw).hide

theorem candidate_reached (narrow : Draw.Block Tape) {start : Store Compact.Stack Cell}
    {out : Store PlannedPrivateEntryCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (ran : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank start) out coins work) :
    (candidateCut narrow start out).reached start coins work :=
  Cut.reached_hide (Cut.reached_left (D:=(Sweep.program keepPublic).draw)
    (Cut.reached_left (D:=rest narrow) (opening_reached ran)))

private def savedStart (start : Store Compact.Stack Cell) := CompactCandidateGuardCm.bank start (start .x)

def rawCut (narrow : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (out : Store PlannedPrivateEntryCm.Tape Cell) : Cut (checked narrow).raw :=
  let mainCut := (candidateCut narrow start out).sub main (savedStart start)
  let kept := mainCut.right remember.draw
  let guarded := (kept.left CompactCandidateGuardCm.restore.draw).hide
  (guarded.left CompactCandidateBitsCm.block.draw).left CompactFinalCheckCm.block.draw

def landing (narrow : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (out : Store PlannedPrivateEntryCm.Tape Cell) : Landing (checked narrow) :=
  ⟨(rawCut narrow start out).pc,(rawCut narrow start out).store⟩

theorem raw_reached (narrow : Draw.Block Tape) {start : Store Compact.Stack Cell}
    {out : Store PlannedPrivateEntryCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (ran : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank start) out coins work) :
    (rawCut narrow start out).reached start coins (prefixFee start work) := by
  have initial : main.get (savedStart start)=start := by
    funext i
    rfl
  have selected := candidate_reached narrow ran
  have mounted : ((candidateCut narrow start out).sub main (savedStart start)).reached (savedStart start) coins work := by
    apply Cut.reached_sub
    rw [initial]
    exact selected
  have blank : CompactCandidateGuardCm.bank start []=Block.fill Unit start := by
    funext i
    cases i <;> rfl
  have saved : remember.draw.Exec (Block.fill Unit start) (savedStart start) [] (3*(start .x).length+4) := by
    simpa only [blank,savedStart] using (remembered start).draw
  have joined := Cut.reached_right saved mounted
  rw [List.nil_append] at joined
  have guarded := Cut.reached_hide (Cut.reached_left (D:=CompactCandidateGuardCm.restore.draw) joined)
  exact Cut.reached_left (D:=CompactFinalCheckCm.block.draw)
    (Cut.reached_left (D:=CompactCandidateBitsCm.block.draw) guarded)

theorem winning (narrow : Draw.Block Tape) {start endState : Store Compact.Stack Cell} {out : Store Tape Cell}
    {coins : List Bool} {work : ℕ}
    (ran : (beforeSweep narrow).Exec (Block.fill Aux start) out coins work)
    (publicStore : ∀ i,out (.inl i)=endState i) :
    (candidate narrow).Exec start endState coins (2*work+2) := by
  have keep : Sweep.retain keepPublic out=Block.fill Aux endState := by
    funext i
    rcases i with p|p
    · exact publicStore p
    · rfl
  have clean := ran.sweep keepPublic (b:=0) (by
    rintro (p|p) removed
    · cases removed
    · rfl) keep
  have exactRun : (inside narrow).Exec (Block.fill Aux start) (Block.fill Aux endState) coins (2*work+2) := by
    simpa only [inside,Nat.add_zero] using clean
  exact BitTape.Private.hide_exec (P:=inside narrow) exactRun

theorem continued (narrow : Draw.Block Tape) {start endState : Store Compact.Stack Cell} {m out : Store Tape Cell}
    {front back : List Bool} {a b : ℕ}
    (first : CofinalNativeCoreCm.opening.Exec (Block.fill Aux start) m front a)
    (ready : canContinue (peek m)=true)
    (second : (afterMain narrow).Exec m out back b)
    (publicStore : ∀ i,out (.inl i)=endState i) :
    (candidate narrow).Exec start endState (front++back) (2*(a+1+(b+2))+2) :=
  winning narrow (first.seq (Draw.Block.choose_yes (D:=idle) (cond:=canContinue) ready second)) publicStore

theorem shortcut (narrow : Draw.Block Tape) {start endState : Store Compact.Stack Cell} {m : Store Tape Cell}
    {coins : List Bool} {work : ℕ}
    (first : CofinalNativeCoreCm.opening.Exec (Block.fill Aux start) m coins work)
    (finished : canContinue (peek m)=false)
    (publicStore : ∀ i,m (.inl i)=endState i) :
    (candidate narrow).Exec start endState coins (2*(work+1+(1+2))+2) := by
  have stay : idle.Exec m m [] 1 := (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  have ran := first.seq (Draw.Block.choose_no (P:=afterMain narrow) (cond:=canContinue) finished stay)
  rw [List.append_nil] at ran
  exact winning narrow ran publicStore

theorem checked_main_factor (narrow : Draw.Block Tape) (N index cutoff : ℕ)
    {m receiptOut : Store Tape Cell} {coins : List Bool} {openCost receiptCost : ℕ}
    (opened : CofinalNativeCoreCm.opening.Exec
      (Block.fill Aux (Compact.source N index cutoff)) m coins openCost)
    (ready : canContinue (peek m)=true)
    (published : (CofinalWinningDriverCm.receipt.subcall CofinalMainReceiptMountCm.block).Exec m receiptOut receiptCost)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : receiptOut CofinalWideFirstMainFactorMountCm.historyAt =
      (BitTape.Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (input : CofinalWideFirstMainFactorMountCm.compactProjection receiptOut =
      Compact.setup (Compact.bin N) j f clock [] [])
    (d : MainFactorPickCm.Proper N) (found : MainFactorPickCm.first rows=some d) :
    ∃ paid, (checked narrow).raw.Exec (Compact.source N index cutoff)
      (Compact.output N (some d.val)) coins paid := by
  obtain ⟨paid,out,mounted,output⟩ :=
    CofinalWideFirstMainFactorMountCm.continuation_factor CofinalPrepareReceiptsCm.block narrow
      published j f clock lo hi M rows fits read input d found
  have ran := continued narrow opened ready mounted output
  rw [List.append_nil] at ran
  have checkedRun := CompactCandidateGuardBillCm.winner (N := N) (d := d.val)
    (initial := Compact.source N index cutoff) (candidate := Compact.output N (some d.val))
    rfl ran rfl d.property
  exact ⟨_,by simpa only [checked,CofinalClockedGuardCm.checked,CofinalClockedGuardCm.raw,
    CofinalGuardedCandidateCm.beforeCheck,CompactCandidateGuardCm.block] using checkedRun⟩

end CofinalWideFirstCoreCm

#print axioms CofinalWideFirstCoreCm.candidate_reached
#print axioms CofinalWideFirstCoreCm.raw_reached

#print axioms CofinalWideFirstCoreCm.shortcut

#print axioms CofinalWideFirstCoreCm.checked_main_factor
