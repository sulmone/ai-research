/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeRecord
public import PrivateRowChronologyCm
public import BitTapeMove
import all BitTapeRecord
import all BitTapeMove

public section

/-! Read one native Brown reply body. Its fixed-width ticket is
discarded and its payload is either moved verbatim or skipped. -/
noncomputable section
namespace BulkMatchedPayloadCm

open BitTape

set_option maxRecDepth 29500
set_option maxHeartbeats 3300000

inductive Tape where
  | source | scratch | output
  deriving DecidableEq

@[expose] instance : Fintype Tape := ⟨{.source,.scratch,.output},by intro i; cases i <;> simp⟩

@[expose] def bank (s rev out : List Cell) : Store Tape Cell
  | .source=>s
  | .scratch=>rev
  | .output=>out

private inductive PC
  | start | header | data | done
  deriving DecidableEq

private instance : Fintype PC := ⟨{.start,.header,.data,.done},by intro i; cases i <;> simp⟩

private def write (s r : Cmd Cell) : Tape → Cmd Cell
  | .source=>s
  | .scratch=>r
  | .output=>.stay

private def rule (retain : Bool) : Rule Tape Cell PC
  | .start,v => if v .source = some .mark then (.header,write .pop .stay) else (.done,write .stay .stay)
  | .header,v =>
    match v .source with
    | some (.bit _) => (.header,write .pop .stay)
    | some .sep => (.data,write .pop .stay)
    | _ => (.done,write .stay .stay)
  | .data,v =>
    match v .source with
    | some (.bit b) => (.data,write .pop (if retain then .push (.bit b) else .stay))
    | some .last => (.done,write .pop .stay)
    | _ => (.done,write .stay .stay)
  | .done,_ => (.done,fun _=>.stay)

private theorem header (retain : Bool) (bs : List Bool) (rest rev out : List Cell) :
    Runs (rule retain) .header (bank (bits bs++ .sep::rest) rev out)
      .data (bank rest rev out) (bs.length+1) := by
  induction bs with
  | nil => exact .one rfl (fun i=>by cases i <;> rfl)
  | cons z zs ih =>
    have a : Runs (rule retain) .header (bank (bits (z::zs)++ .sep::rest) rev out)
        .header (bank (bits zs++ .sep::rest) rev out) 1 := .one rfl (fun i=>by cases i <;> rfl)
    exact (a.trans ih).mono (by simp; omega)

private theorem payload (retain : Bool) (bs : List Bool) (rest rev out : List Cell) :
    Runs (rule retain) .data (bank (bits bs++ .last::rest) rev out)
      .done (bank rest ((if retain then (bits bs).reverse else [])++rev) out) (bs.length+1) := by
  induction bs generalizing rev with
  | nil =>
    cases retain <;> exact .one rfl (by intro i; cases i <;> rfl)
  | cons z zs ih =>
    have a : Runs (rule retain) .data (bank (bits (z::zs)++ .last::rest) rev out)
        .data (bank (bits zs++ .last::rest) (if retain then .bit z::rev else rev) out) 1 :=
      .one rfl (by intro i; cases i <;> cases retain <;> rfl)
    have b := ih (if retain then .bit z::rev else rev)
    cases retain <;> simpa [bits,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using a.trans b

private def take (retain : Bool) := (Sweep.identity Tape).call (rule retain) .start .done (fun _=>rfl)

private def turn : Link Bool Tape where
  toSlot | false=>some .scratch | true=>some .output
  fromSlot | .scratch=>some false | .output=>some true | _=>none
  forward := by intro p _ h; cases p <;> cases h <;> rfl
  backward := by intro p _ h; cases p <;> cases h <;> rfl

def block (retain : Bool) := (take retain).seq (turn.subcall PrivateRowChronologyCm.flush)
@[expose] def fee (retain : Bool) (w : ℕ) (bs : List Bool) := w+bs.length+5+(if retain then bs.length else 0)

theorem reached (retain : Bool) (w i : ℕ) (bs : List Bool) (rest out : List Cell) :
    (block retain).Exec (bank (BitTape.ready w (i,bs)++rest) [] out)
      (bank rest [] ((if retain then bits bs else [])++out)) (fee retain w bs) := by
  let pre := bits (high i w) ++ .sep::(bits bs++ .last::rest)
  have start : Runs (rule retain) .start (bank (.mark::pre) [] out)
      .header (bank pre [] out) 1 := .one rfl (fun i=>by cases i <;> rfl)
  have a := header retain (high i w) (bits bs++ .last::rest) [] out
  have b := payload retain bs rest [] out
  let output := if retain then bits bs else []
  have reverse : ((if retain then (bits bs).reverse else [])++[])=output.reverse := by
    cases retain <;> simp [output]
  rw [reverse] at b
  have native : BitTape.ready w (i,bs)++rest=.mark::pre := by
    simp [pre,BitTape.ready,BitTape.stage,BitTape.pack,List.append_assoc,digits,bits]
  have parsed := (Sweep.identity Tape).invoke (fun _=>rfl) ((start.trans a).trans b)
    (m:=bank (BitTape.ready w (i,bs)++rest) [] out) (s:=bank rest output.reverse out)
    (by rw [native]; intro _; rfl) (fun _=>rfl) (by intro _ h; cases h)
  have done := turn.subrun (PrivateRowChronologyCm.flush_exec output out) (m:=bank rest output.reverse out)
    (s:=bank rest [] (output++out))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i h; cases i <;> first | rfl | cases h)
  have size : output.length=if retain then bs.length else 0 := by cases retain <;> simp [output,bits]
  have width : (high i w).length=w := by simp [high,low]
  exact (parsed.seq done).mono (by unfold fee; rw [size,width]; omega)

end BulkMatchedPayloadCm

#print axioms BulkMatchedPayloadCm.reached
