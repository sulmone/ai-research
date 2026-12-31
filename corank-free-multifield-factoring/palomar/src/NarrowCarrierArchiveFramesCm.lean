/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FieldArchiveDecodeCm
public import BitTapePackReader
import all BitTapePackReader

public section

/-! Add frame terminators to the census archive in one sequential pass. -/
namespace NarrowCarrierArchiveFramesCm

open BitTape BitXCode BitTape.Packing
open FieldArchiveDecodeCm (Tape PC bank archive)

private def rule : Rule Tape Cell PC
  | .next, v =>
    if (v .source).isSome then (.read,bank .stay (.push .mark) .stay .stay)
    else (.rewind,fun _=>.stay)
  | .read, v =>
    if (v .pending).isNone then (.next,bank .stay .stay (.push .last) .stay)
    else FieldArchiveDecodeCm.rule .read v
  | phase, v => FieldArchiveDecodeCm.rule phase v

private theorem stops : Stopped rule .done := fun _=>rfl

private theorem readTree (x : T) (tail prior : List Cell) (pending : ℕ) :
    Runs rule .read
      (bank (TreeIO.tape x++tail) (Arena.tally (pending+1)) prior []) .read
      (bank tail (Arena.tally pending) ((TreeIO.tape x).reverse++prior) []) (TreeIO.width x) := by
  induction x generalizing tail prior pending with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | pair l r il ir =>
    let rest := TreeIO.tape l++TreeIO.tape r++tail
    have root : Runs rule .read
        (bank (.bit false::rest) (Arena.tally (pending+1)) prior []) .read
        (bank rest (Arena.tally (pending+1+1)) (.bit false::prior) []) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have left := il (TreeIO.tape r++tail) (.bit false::prior) (pending+1)
    have right := ir tail ((TreeIO.tape l).reverse++ .bit false::prior) pending
    have chain := (root.trans (by simpa only [rest,List.append_assoc] using left)).trans right
    simpa only [TreeIO.tape,TreeIO.word,bits,List.map_cons,List.map_append,List.reverse_cons,
      List.reverse_append,List.nil_append,List.append_assoc,List.singleton_append,List.cons_append,
      TreeIO.pair_width,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,rest] using chain

private theorem one (x : T) (xs : List T) (prior : List Cell) :
    Runs rule .next (bank (archive (x::xs)) [] prior []) .next
      (bank (archive xs) [] ((Packing.segment x).reverse++prior) []) (TreeIO.width x+2) := by
  have begins : (archive (x::xs)).head?.isSome=true := by cases x <;> rfl
  have begin : Runs rule .next (bank (archive (x::xs)) [] prior []) .read
      (bank (archive (x::xs)) (Arena.tally 1) prior []) 1 := by
    apply Runs.one
    · simp only [rule,peek,bank,begins,ite_true]
    · intro i
      cases i <;> simp only [rule,peek,bank,begins,ite_true,Cmd.act,Arena.tally,
        List.replicate_succ,List.replicate_zero]
  have finish : Runs rule .read (bank (archive xs) [] ((TreeIO.tape x).reverse++prior) [])
      .next (bank (archive xs) [] (.last::((TreeIO.tape x).reverse++prior)) []) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have seen := (begin.trans (readTree x (archive xs) prior 0)).trans finish
  rw [show 1+TreeIO.width x+1=TreeIO.width x+2 by omega] at seen
  simpa [Packing.segment,List.reverse_append,List.append_assoc] using seen

private theorem collect (xs : List T) (prior : List Cell) :
    Runs rule .next (bank (archive xs) [] prior []) .rewind
      (bank [] [] ((batch id xs).reverse++prior) [])
      ((batch id xs).length+xs.length+1) := by
  induction xs generalizing prior with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x xs ih =>
    have step := (one x xs prior).trans (ih ((Packing.segment x).reverse++prior))
    have equal : (batch id (x::xs)).length=(batch id xs).length+TreeIO.width x+1 := by
      simp [batch,Packing.segment]
      omega
    rw [equal,List.length_cons]
    convert step using 1
    · simp [batch,List.reverse_append,List.append_assoc]
    · omega

private theorem rewind (rev data : List Cell) :
    Runs rule .rewind (bank [] [] rev data) .done (bank [] [] [] (rev.reverse++data))
      (rev.length+1) := by
  induction rev generalizing data with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c cs ih =>
    have cut : Runs rule .rewind (bank [] [] (c::cs) data) .rewind (bank [] [] cs (c::data)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using cut.trans (ih (c::data))

def block := (Sweep.identity Tape).call rule .next .done stops

theorem reached (xs : List T) :
    block.Exec (bank (archive xs) [] [] []) (bank [] [] [] (batch id xs))
      (2*(batch id xs).length+xs.length+2) := by
  have first := collect xs []
  rw [List.append_nil] at first
  have copy := rewind (batch id xs).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at copy
  exact (Sweep.identity Tape).invoke stops ((first.trans copy).mono (by omega))
    (fun _=>rfl) (fun _=>rfl) (by intro j h; cases j <;> cases h)

end NarrowCarrierArchiveFramesCm

#print axioms NarrowCarrierArchiveFramesCm.reached
