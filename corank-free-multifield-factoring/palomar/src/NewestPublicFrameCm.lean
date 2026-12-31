/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedArchiveLedgerAppendCm

public section

/-! Copy just the newest complete frame from a reverse public ledger.
Restore it on the original tape and leave every older cell in place. -/
noncomputable section
namespace NewestPublicFrameCm

open BitTape BitXCode
open TreeIO (tape width word)

set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

inductive Port where | ledger | store | frame
  deriving DecidableEq

@[expose] instance : Fintype Port := ⟨{.ledger, .store, .frame}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (ledger store frame : A) : Port → A
  | .ledger => ledger
  | .store => store
  | .frame => frame

inductive PC where | start | take | back | done
  deriving DecidableEq

instance : Fintype PC := ⟨{.start, .take, .back, .done}, by intro i; cases i <;> simp⟩

def rule : Rule Port Cell PC
  | .start, v => match v .ledger with
    | some .last => (.take, bank .pop (.push .last) .stay)
    | _ => (.done, fun _ => .stay)
  | .take, v => match v .ledger with
    | some (.bit b) => (.take, bank .pop (.push (.bit b)) (.push (.bit b)))
    | _ => (.back, fun _ => .stay)
  | .back, v => match v .store with
    | some x => (.back, bank (.push x) .pop .stay)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Port).call rule .start .done stopped

private theorem take (bs : List Bool) (tail stored framed : List Cell) :
    Runs rule .take (bank (bits bs ++ tail) stored framed) .take
      (bank tail (bits bs.reverse ++ stored) (bits bs.reverse ++ framed)) bs.length := by
  induction bs generalizing stored framed with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have a : Runs rule .take (bank (.bit b :: (bits bs ++ tail)) stored framed) .take
        (bank (bits bs ++ tail) (.bit b :: stored) (.bit b :: framed)) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.map_append, List.map_nil,
      List.nil_append, List.append_assoc, List.singleton_append, List.length_cons, Nat.add_comm] using
      a.trans (ih (.bit b :: stored) (.bit b :: framed))

private theorem restored (stored ledger framed : List Cell) :
    Runs rule .back (bank ledger stored framed) .done
      (bank (stored.reverse ++ ledger) [] framed) (stored.length + 1) := by
  induction stored generalizing ledger with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x xs ih =>
    have a : Runs rule .back (bank ledger (x :: xs) framed) .back
        (bank (x :: ledger) xs framed) 1 := .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using a.trans (ih (x :: ledger))

@[expose] def fee (x : T) := 2 * width x + 4

theorem copied (x : T) (old : List Cell)
    (boundary : ∀ b, old.head? ≠ some (.bit b)) :
    block.Exec (bank ((Packing.segment x).reverse ++ old) [] [])
      (bank ((Packing.segment x).reverse ++ old) [] (tape x)) (fee x) := by
  let reverse := (tape x).reverse
  have start : Runs rule .start (bank ((Packing.segment x).reverse ++ old) [] []) .take
      (bank (reverse ++ old) [.last] []) 1 := by
    simp only [Packing.segment, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact .one rfl (by intro i; cases i <;> rfl)
  have took := take (word x).reverse old [.last] []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at took
  have entry : reverse = bits (word x).reverse := by simp [reverse, tape, bits, List.map_reverse]
  rw [← entry] at took
  have turn : Runs rule .take (bank old (tape x ++ [.last]) (tape x)) .back
      (bank old (tape x ++ [.last]) (tape x)) 1 := by
    have okay : rule .take (peek (bank old (tape x ++ [.last]) (tape x))) = (.back, fun _ => .stay) := by
      change (match old.head? with
        | some (Cell.bit b) => (PC.take, bank Cmd.pop (Cmd.push (Cell.bit b)) (Cmd.push (Cell.bit b)))
        | _ => (PC.back, fun _ => Cmd.stay)) = _
      cases h : old.head? with
      | none => rfl
      | some c =>
        cases c <;> first | rfl | exact (boundary _ h).elim
    exact .one (congrArg Prod.fst okay) (by rw [okay]; intro i; rfl)
  have back := restored (Packing.segment x) old (tape x)
  have joined := ((start.trans took).trans turn).trans back
  have paid : 1 + width x + 1 + ((Packing.segment x).length + 1) ≤ fee x := by
    simp [Packing.segment, fee]
    omega
  exact (Sweep.identity Port).invoke stopped (joined.mono paid) (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases h)

end NewestPublicFrameCm

#print axioms NewestPublicFrameCm.copied
