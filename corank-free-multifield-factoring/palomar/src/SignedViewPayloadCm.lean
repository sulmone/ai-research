/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LedgerSelectedRowsCm
public import BitTapeSweep
import all BitTapeSweep

public section

/-! Encode each reached row payload into the native three-bit pick
archive. A row with no atoms still writes its two archive delimiters. -/
noncomputable section
namespace SignedViewPayloadCm

open BitTape

inductive PC where
  | begin | read | middle (b c : Bool) | last (b : Bool) | done
  deriving DecidableEq

@[expose] instance : Fintype PC :=
  ⟨{.begin, .read, .middle false false, .middle false true, .middle true false, .middle true true,
    .last false, .last true, .done}, by
      intro i
      cases i with
      | middle b c => cases b <;> cases c <;> simp
      | last b => cases b <;> simp
      | begin | read | done => simp⟩

@[expose] def bank {A : Type} (source reverse : A) : Bool → A
  | false => source
  | true => reverse

private def triple : Cell → Bool × Bool × Bool
  | .bit b => (false,false,b)
  | .mark => (false,true,false)
  | .sep => (false,true,true)
  | .last => (true,false,false)

def rule : Rule Bool Cell PC
  | .begin, _ => (.read, bank .stay (.push .mark))
  | .read, v =>
    match v false with
    | none => (.done, bank .stay (.push .last))
    | some c => let (a,b,d) := triple c
                (.middle b d, bank .pop (.push (.bit a)))
  | .middle b c, _ => (.last c, bank .stay (.push (.bit b)))
  | .last b, _ => (.read, bank .stay (.push (.bit b)))
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Bool).call rule .begin .done stopped

@[expose] def frame (input : List Cell) := Pick.record 0 none (MaterializedLedgerDecode.encodePayload input)

private theorem cell (c : Cell) (tail prior : List Cell) :
    Runs rule .read (bank (c::tail) prior) .read
      (bank tail ((bits (MaterializedLedgerDecode.encodeCell c)).reverse++prior)) 3 := by
  let a := (triple c).1
  let b := (triple c).2.1
  let d := (triple c).2.2
  have first : Runs rule .read (bank (c::tail) prior) (.middle b d)
      (bank tail (.bit a::prior)) 1 := by
    cases c <;> exact .one rfl (fun i => by cases i <;> rfl)
  have second : Runs rule (.middle b d) (bank tail (.bit a::prior)) (.last d)
      (bank tail (.bit b::.bit a::prior)) 1 := .one rfl (fun i => by cases i <;> rfl)
  have last : Runs rule (.last d) (bank tail (.bit b::.bit a::prior)) .read
      (bank tail (.bit d::.bit b::.bit a::prior)) 1 := .one rfl (fun i => by cases i <;> rfl)
  have all := (first.trans second).trans last
  cases c with
  | bit digit => cases digit <;> exact all
  | mark | sep | last => exact all

private theorem payload (input prior : List Cell) :
    Runs rule .read (bank input prior) .done
      (bank [] (.last::((bits (MaterializedLedgerDecode.encodePayload input)).reverse++prior)))
      (3*input.length+1) := by
  induction input generalizing prior with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have all := (cell c cs prior).trans (ih ((bits (MaterializedLedgerDecode.encodeCell c)).reverse++prior))
    simpa only [MaterializedLedgerDecode.encodePayload, List.flatMap_cons, bits, List.map_append,
      List.reverse_append, List.append_assoc, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using all

theorem exec (input prior : List Cell) :
    block.Exec (bank input prior) (bank [] ((frame input).reverse ++ prior)) (3*input.length+2) := by
  have first : Runs rule .begin (bank input prior) .read (bank input (.mark::prior)) 1 :=
    .one rfl (fun i => by cases i <;> rfl)
  have all := first.trans (payload input (.mark::prior))
  have shape : (frame input).reverse ++ prior =
      .last::((bits (MaterializedLedgerDecode.encodePayload input)).reverse++.mark::prior) := by
    simp [frame, Pick.record, Pick.header, ScaleRun.maskRow, List.append_assoc]
  rw [shape]
  exact (Sweep.identity Bool).invoke stopped (all.mono (by omega))
    (fun _ => rfl) (fun _ => rfl) (by intro _ no; cases no)

theorem archive (views : List (List Cell)) :
    LedgerSelectedRowsCm.source views = views.flatMap frame := by
  unfold LedgerSelectedRowsCm.source frame
  rfl

end SignedViewPayloadCm

#print axioms SignedViewPayloadCm.exec
