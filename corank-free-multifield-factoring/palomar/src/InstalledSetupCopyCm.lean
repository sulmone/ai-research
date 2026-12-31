/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshSetupEntryCm
public import BitTapeOrderControl
import all BitTapeOrderControl

public section

/-! Copy the finite installed setup bank once, keeping the original
book and archive tapes in place for the runtime reader. -/
noncomputable section
namespace InstalledSetupCopyCm

open BitTape

abbrev Setup := FreshSetupEntryCm.Tape
abbrev Port := Setup ⊕ Setup

local instance : DecidableEq Setup := Classical.decEq _

@[expose] def bank (s t : Store Setup Cell) : Store Port Cell := Sum.elim s t

private def idle := Order.Control.one (fun (_ : View Port Cell) _ => .stay)

private def copy (i : Setup) := Block.copy (Sum.inl i : Port) (.inr i) Sum.inl_ne_inr

private def runList : List Setup → Block Port
  | [] => idle
  | i :: rest => (copy i).seq (runList rest)

private def filled (s : Store Setup Cell) (copied : List Setup) : Store Setup Cell :=
  fun i => if i ∈ copied then s i else []

private def feeList (s : Store Setup Cell) : List Setup → ℕ
  | [] => 1
  | i :: rest => (3 * (s i).length + 4) + 1 + feeList s rest

private theorem copied (s : Store Setup Cell) (todo done : List Setup) (distinct : todo.Nodup)
    (fresh : ∀ i ∈ todo, i ∉ done) :
    (runList todo).Exec (bank s (filled s done)) (bank s (filled s (todo ++ done))) (feeList s todo) := by
  induction todo generalizing done with
  | nil =>
    apply Order.Control.exec
    intro i
    rfl
  | cons i rest ih =>
    have nonmember := fresh i List.mem_cons_self
    have ready : (filled s done) i = [] := by simp [filled, nonmember]
    have written : (filled s (i :: done)) i = s i := by simp [filled]
    have moved := Block.copy_exec (Sum.inl i : Port) (.inr i) Sum.inl_ne_inr
      (m := bank s (filled s done)) (s := bank s (filled s (i :: done))) (a := s i) rfl ready written (by
        rintro (_ | j) h
        · rfl
        · have different : j ≠ i := fun e => h (congrArg Sum.inr e)
          simp [bank, filled, different])
    have next := ih (i :: done) (List.nodup_cons.mp distinct).2 (by
      intro j mem
      have different : j ≠ i := fun same => (List.nodup_cons.mp distinct).1 (same ▸ mem)
      simp only [List.mem_cons, not_or]
      exact ⟨different, fresh _ (List.mem_cons_of_mem _ mem)⟩)
    have equal : filled s (rest ++ i :: done) = filled s ((i :: rest) ++ done) := by
      funext j
      simp only [filled, List.mem_append, List.mem_cons, List.cons_append]
      simp only [or_left_comm]
    rw [equal] at next
    exact moved.seq next

private def all : List Setup := (Finset.univ : Finset Setup).toList

def block := runList all

def fee (s : Store Setup Cell) := feeList s all

theorem run (s : Store Setup Cell) : block.Exec (bank s (fun _ => [])) (bank s s) (fee s) := by
  have empty : filled s [] = fun _ => [] := by funext i; simp [filled]
  have full : filled s (all ++ []) = s := by funext i; simp [filled, all]
  simpa only [block, fee, empty, full] using copied s all [] (Finset.nodup_toList _) (by simp)

end InstalledSetupCopyCm

#print axioms InstalledSetupCopyCm.run
