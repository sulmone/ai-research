/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedShellScanCm
public import BandShellLabelQueueCm
public import Batteries.Tactic.OpenPrivate
import all CompactIndexedShellScanCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm

public section

/-! The same runtime field-index attempt, now trying the complete
released shell queue until a bulk archive is accepted. -/
noncomputable section
namespace CompactIndexedShellAllLabelsCm

open BitTape BitXCode
open TreeIO (state tape)
open CompactSourcePlanCm (bank Tape)
open CompactSourceTemplateCm (Window Field)
open CompactIndexedSourceScanCm (start)
open private pairLink from CompactSourcePlanCm
open private enabled erase finish finish_exec erased from CompactIndexedShellScanCm

@[expose] def shell := BandShellLabelQueueCm.cascade CompactIndexedShellScanCm.source CompactSourceTemplateCm.entry

def attempt : Draw.Block Tape :=
  CompactIndexedSourcePlanCm.block.draw.seq
    (Draw.Block.choose enabled ((pairLink.drawSub shell).seq finish.draw) erase.draw)

def block := CompactIndexedSourceScanCm.block attempt

theorem tried (s : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window)
    {f : Field} {out : T} {coins : List Bool} {planWork shellWork : ℕ}
    (plan : CompactIndexedSourcePlanCm.block.Exec (start s i w)
      (bank s (tape (CompactIndexedArchivePlanCm.packet i f)) [] [] [.bit true]) planWork)
    (ran : shell.Exec (state (CompactIndexedArchivePlanCm.packet i f) true)
      (state out false) coins shellWork) :
    ∃ work, attempt.Exec (start s i w) (bank s (CompactIndexedShellScanCm.payload out) [] [] []) coins work := by
  let ready := bank s (tape (CompactIndexedArchivePlanCm.packet i f)) [] [] [.bit true]
  have onTapes := pairLink.drawRun ran (m := ready) (s := bank s (tape out) [] [] [])
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  obtain ⟨_, completed⟩ := finish_exec s out
  have routed := Draw.Block.choose_yes (D := erase.draw) (show enabled (peek ready) = true from rfl)
    (onTapes.seq completed.draw)
  exact ⟨_, by simpa only [attempt, List.append_nil, List.nil_append] using plan.draw.seq routed⟩

theorem rejected (s : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window)
    {xs : List Cell} {planWork : ℕ}
    (plan : CompactIndexedSourcePlanCm.block.Exec (start s i w)
      (bank s xs [] [] []) planWork) :
    ∃ work, attempt.Exec (start s i w) (bank s [] [] [] []) [] work := by
  have skipped := Draw.Block.choose_no (P := (pairLink.drawSub shell).seq finish.draw)
    (show enabled (peek (bank s xs [] [] [])) = false from rfl) (erased s xs).draw
  exact ⟨_, plan.draw.seq skipped⟩

end CompactIndexedShellAllLabelsCm

#print axioms CompactIndexedShellAllLabelsCm.tried
#print axioms CompactIndexedShellAllLabelsCm.rejected
