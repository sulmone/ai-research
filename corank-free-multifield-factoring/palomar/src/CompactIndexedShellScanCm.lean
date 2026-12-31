/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedSourceScanCm
public import BandShellBulkRoundCm
public import Batteries.Tactic.OpenPrivate
public import CompactSourcePlanCm
import all CompactSourcePlanCm

public section

/-! Use the mounted planner and the physical source/shell round as one
occurrence attempt. Clear the output on a declined plan or empty source
or bulk reply, so the scan can continue to the next saved occurrence. -/
noncomputable section
namespace CompactIndexedShellScanCm

open BitTape BitXCode BitYCost
open TreeIO (state tape)
open CompactSourcePlanCm (bank Tape)
open CompactSourceTemplateCm (Window Field)
open CompactIndexedSourceScanCm (start)
open private arm pairLink from CompactSourcePlanCm

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

local instance : DecidableEq Tape := Classical.decEq _

def source := BandCandidateArchiveCm.block CompactSourceTemplateCm.entry false
def shell := BandShellBulkRoundCm.cascade source CompactSourceTemplateCm.entry

private def enabled (view : View Tape Cell) := (view (.inr .second)).isSome
private def xNil (view : View Tape Cell) := view (.inr .x) == some (.bit true)
private def erase := Block.clear (.inr .x : Tape)
private def idle := Order.Control.one (fun (_ : View Tape Cell) _ => .stay)

private def trim : T := .pair (.branch T.arg.fst
    (.literal (.pair .nil (.bit false))) (.mk T.arg (.literal (.bit false)))) .nil

@[expose] def received : T → Bool
  | .pair (.pair _ _) _ => true
  | _ => false

@[expose] def payload (out : T) : List Cell := if received out then tape out else []

private theorem trim_call (out : T) :
    Call trim out (.pair (if received out then out else .nil) (.bit false)) 10 := by
  apply Call.body
  have a : Within .arg (TreeIO.frame trim.left out .nil) out 2 := Within.arg
  cases out with
  | nil => exact (a.fst.no Within.literal).mono (by decide)
  | pair x y =>
    cases x with
    | nil => exact (a.left.no Within.literal).mono (by decide)
    | pair z k => exact (a.left.yes (a.mk Within.literal)).mono (by decide)

private def finish := (arm.seq (pairLink.subcall (TreeIO.body trim))).seq
  (Rational.Branch.choose xNil erase idle)

private theorem erased (s : Store FreshSetupEntryCm.Tape Cell) (xs : List Cell) :
    erase.Exec (bank s xs [] [] []) (bank s [] [] [] []) (xs.length + 2) :=
  Block.clear_exec (.inr .x : Tape) (m := bank s xs [] [] []) (s := bank s [] [] [] [])
    (a := xs) rfl rfl (by
      rintro (_ | i) diff
      · rfl
      · cases i <;> first | rfl | exact (diff rfl).elim)

private theorem finish_exec (s : Store FreshSetupEntryCm.Tape Cell) (out : T) :
    ∃ work, finish.Exec (bank s (tape out) [] [] []) (bank s (payload out) [] [] []) work := by
  let y := if received out then out else .nil
  have armed : arm.Exec (bank s (tape out) [] [] []) (bank s (tape out) [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | i)
    · rfl
    · cases i <;> rfl
  have ran := pairLink.subrun (TreeIO.one (trim_call out))
    (m := bank s (tape out) [] [] [.bit true]) (s := bank s (tape y) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  by_cases hit : received out = true
  · have nonempty : xNil (peek (bank s (tape y) [] [] [])) = false := by
      simp only [y, hit, ite_true]
      cases out with
      | nil => contradiction
      | pair x b => rfl
    have keep : idle.Exec (bank s (tape y) [] [] []) (bank s (payload out) [] [] []) 1 := by
      have same : tape y = payload out := by simp only [y, payload, hit, ite_true]
      rw [← same]
      apply Order.Control.exec
      intro i
      rfl
    exact ⟨_, (armed.seq ran).seq (Rational.Branch.choose_no (P := erase) nonempty keep)⟩
  · have empty : y = .nil := ite_eq_right hit
    have test : xNil (peek (bank s (tape y) [] [] [])) = true := by rw [empty]; rfl
    have miss : payload out = [] := ite_eq_right hit
    have clear : erase.Exec (bank s (tape y) [] [] []) (bank s (payload out) [] [] []) 3 := by
      rw [empty, miss]
      exact erased s (tape .nil)
    exact ⟨_, (armed.seq ran).seq (Rational.Branch.choose_yes (D := idle) test clear)⟩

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
    ∃ work, attempt.Exec (start s i w) (bank s (payload out) [] [] []) coins work := by
  let ready := bank s (tape (CompactIndexedArchivePlanCm.packet i f)) [] [] [.bit true]
  have onTapes := pairLink.drawRun ran (m := ready) (s := bank s (tape out) [] [] [])
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  obtain ⟨_, finishRun⟩ := finish_exec s out
  have selected := Draw.Block.choose_yes (D := erase.draw) (show enabled (peek ready) = true from rfl)
    (onTapes.seq finishRun.draw)
  exact ⟨_, by simpa only [attempt, List.append_nil, List.nil_append] using plan.draw.seq selected⟩

theorem rejected (s : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window)
    {xs : List Cell} {planWork : ℕ}
    (plan : CompactIndexedSourcePlanCm.block.Exec (start s i w)
      (bank s xs [] [] []) planWork) :
    ∃ work, attempt.Exec (start s i w) (bank s [] [] [] []) [] work := by
  have skipped := Draw.Block.choose_no (P := (pairLink.drawSub shell).seq finish.draw)
    (show enabled (peek (bank s xs [] [] [])) = false from rfl) (erased s xs).draw
  exact ⟨_, plan.draw.seq skipped⟩

end CompactIndexedShellScanCm

#print axioms CompactIndexedShellScanCm.tried
#print axioms CompactIndexedShellScanCm.rejected
