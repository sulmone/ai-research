/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePackWire
public import BitTapeOrderWord
public import ExpandedRadixRecoveryCm
import all BitTapePackWire
import all BitTapeOrderWord

public section

/-! Load one framed group and leave the next address separator unread. -/
namespace NarrowGroupSliceCm

open BitTape BitXCode BitTape.Packing
open BitTape.Order
open TreeIO (tape width)
open ExpandedRadixRecoveryCm (injection)

inductive Tape where
  | pending | header | jobs | scratch
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.pending,.header,.jobs,.scratch},by intro i; cases i <;> simp⟩

inductive PC where
  | push | rewind | done
  deriving DecidableEq

instance : Fintype PC := ⟨{.push,.rewind,.done},by intro i; cases i <;> simp⟩

@[expose] def bank {α : Type} (pending header jobs scratch : α) : Tape→α
  | .pending=>pending
  | .header=>header
  | .jobs=>jobs
  | .scratch=>scratch

private def rule : Rule Tape Cell PC
  | .push, v =>
    match v .pending with
    | none | some .sep=> (.rewind,fun _=>.stay)
    | some c=> (.push,bank .pop .stay .stay (.push c))
  | .rewind,v =>
    match v .scratch with
    | none=> (.done,fun _=>.stay)
    | some c=> (.rewind,bank .stay .stay (.push c) .pop)
  | .done,_ => (.done,fun _=>.stay)

private theorem stopped : Stopped rule .done := fun _=>rfl

private def cut := (Sweep.identity Tape).call rule .push .done stopped

private def opening := Order.Control.one (fun (_ : View Tape Cell) i=>
  if i=.pending then .pop else .stay)

private def seedPort : Add.Port → Tape
  | .x=>.pending
  | .y=>.header
  | .out=>.scratch

private noncomputable def seed := injection seedPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private noncomputable def read := seed.subcall (Stream.Shift.action (.read false))

noncomputable def block := (opening.seq read).seq cut

private theorem copyPrefix (xs suffix h rev : List Cell) (clean : Cell.sep∉xs)
    (stop : suffix.head?=none ∨ suffix.head?=some .sep) :
    Runs rule .push (bank (xs++suffix) h [] rev) .rewind (bank suffix h [] (xs.reverse++rev)) (xs.length+1) := by
  induction xs generalizing rev with
  | nil =>
    have go : rule .push (peek (bank suffix h [] rev))=(.rewind,fun _=>.stay) := by
      rcases stop with none|sep
      · simp [rule,peek,bank,none]
      · simp [rule,peek,bank,sep]
    exact Runs.one (by simp only [List.nil_append,go]) (by
      intro i
      simp only [List.nil_append,List.reverse_nil,go,Cmd.act])
  | cons c xs ih =>
    have ok : c≠.sep := fun same=>clean (same ▸ List.mem_cons_self)
    have hᵢ : Runs rule .push (bank ((c::xs)++suffix) h [] rev) .push
        (bank (xs++suffix) h [] (c::rev)) 1 := by
      cases c <;> first | exact Runs.one rfl (by intro i;cases i <;> rfl) | exact (ok rfl).elim
    have rest := ih (c::rev) (fun h=>clean (List.mem_cons_of_mem _ h))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hᵢ.trans rest

private theorem rewind (rev suffix h out : List Cell) :
    Runs rule .rewind (bank suffix h out rev) .done (bank suffix h (rev.reverse++out) []) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c rev ih =>
    have step : Runs rule .rewind (bank suffix h out (c::rev)) .rewind
        (bank suffix h (c::out) rev) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step.trans (ih (c::out))

private theorem readHeader (h : T) (later : List Cell) :
    (Stream.Shift.action (.read false)).Exec (Add.bank (Packing.segment h++later) [] [])
      (Add.bank later (tape h) []) (2*width h+2) := by
  let bs := TreeIO.word h
  have down := Stream.Shift.read false bs later [] []
  simp only [Stream.Shift.saving,Bool.false_eq_true,ite_false,List.append_nil] at down
  have up := Stream.Shift.back later [] [] ((bits bs).reverse)
  have both := down.trans up
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map,bits] at both
  have size : bs.length=width h := by simpa only [TreeIO.tape,bits,List.length_map,bs] using TreeIO.tape_len h
  have shape : Packing.segment h++later=bits bs++ .last::later := by
    simp only [Packing.segment,TreeIO.tape,bs,List.append_assoc,List.singleton_append]
  rw [shape,←size]
  exact (Stream.Shift.act both).mono (by omega)

@[expose] def stream (h : T) (fields : List T) (tail : List Cell) :=
  .sep::(Packing.segment h++batch id fields++tail)

@[expose] def cost (h : T) (fields : List T) := 1+1+(2*width h+2)+1+(2*(batch id fields).length+2)

theorem reached (h : T) (fields : List T) (tail : List Cell)
    (stop : tail.head?=none ∨ tail.head?=some .sep) :
    block.Exec (bank (stream h fields tail) [] [] [])
      (bank tail (tape h) (batch id fields) []) (cost h fields) := by
  let xs := batch id fields
  let later := xs++tail
  have clean : Cell.sep∉xs := by
    intro mem
    obtain ⟨z,_,seen⟩ := List.mem_flatMap.mp mem
    simp [Packing.segment,TreeIO.tape,bits] at seen
  let taken := bank (Packing.segment h++later) [] [] []
  let prepared := bank later (tape h) [] []
  have arm : opening.Exec (bank (stream h fields tail) [] [] []) taken 1 := by
    apply Order.Control.exec
    intro i
    cases i
    · change (if Tape.pending=Tape.pending then Cmd.pop else Cmd.stay).act
        (.sep :: (Packing.segment h ++ xs ++ tail)) = Packing.segment h ++ (xs++tail)
      rw [ite_eq_left (show Tape.pending=Tape.pending from rfl)]
      exact List.append_assoc _ _ _
    · rfl
    · rfl
    · rfl
  have header := seed.subrun (readHeader h later) (m:=taken) (s:=prepared)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      intro i absent
      cases i <;> try rfl
      · have bad := absent.symm.trans (seed.forward .x .pending rfl)
        cases bad
      · have bad := absent.symm.trans (seed.forward .y .header rfl)
        cases bad)
  have run := copyPrefix xs tail (tape h) [] clean stop
  rw [List.append_nil] at run
  have after := rewind xs.reverse tail (tape h) []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at after
  have out := (Sweep.identity Tape).invoke stopped (run.trans after) (m:=prepared)
    (s:=bank tail (tape h) xs []) (fun _=>rfl) (fun _=>rfl) (by intro i h; cases h)
  have eq : xs.length+1+(xs.length+1)=2*xs.length+2 := by omega
  rw [eq] at out
  exact (arm.seq header).seq out

end NarrowGroupSliceCm

#print axioms NarrowGroupSliceCm.reached
