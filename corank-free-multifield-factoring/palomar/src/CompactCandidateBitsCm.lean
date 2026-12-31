/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeCompact
import all BitTapeCompact

public section

/-! Give the final verifier a binary candidate tape on every completed run. -/
namespace CompactCandidateBitsCm

open BitTape

set_option maxRecDepth 25000
set_option maxHeartbeats 4400000

inductive PC where
  | read | rewind | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.read,.rewind,.done},by intro i; cases i <;> simp⟩

@[expose] def bank {α : Type} (source scratch : α) : Bool → α
  | false=>source
  | true=>scratch

@[expose] def digit (c : Cell) : Bool := c == .bit true

def rule : Rule Bool Cell PC
  | .read,v => match v false with
    | none=>(.rewind,fun _=>.stay)
    | some c=>(.read,bank .pop (.push (.bit (digit c))))
  | .rewind,v => match v true with
    | none=>(.done,fun _=>.stay)
    | some c=>(.rewind,bank (.push c) .pop)
  | .done,_ => (.done,fun _=>.stay)

private theorem stop : Stopped rule .done := fun _=>rfl

private theorem read (s acc : List Cell) :
    Runs rule .read (bank s acc) .rewind (bank [] ((bits (s.map digit)).reverse++acc)) (s.length+1) := by
  induction s generalizing acc with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c cs ih =>
    have head : Runs rule .read (bank (c::cs) acc) .read (bank cs (.bit (digit c)::acc)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simpa only [List.length_cons,List.map_cons,bits,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using head.trans (ih (.bit (digit c)::acc))

private theorem rewind (scratch output : List Cell) :
    Runs rule .rewind (bank output scratch) .done (bank (scratch.reverse++output) []) (scratch.length+1) := by
  induction scratch generalizing output with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c cs ih =>
    have head : Runs rule .rewind (bank output (c::cs)) .rewind (bank (c::output) cs) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using head.trans (ih (c::output))

private def port : Link Bool Compact.Stack where
  toSlot | false=>some .d | true=>none
  fromSlot | .d=>some false | _=>none
  forward := by intro i slot h;cases i <;> cases h; rfl
  backward := by intro slot i h;cases slot <;> cases h; rfl

def block := port.call rule .read .done stop
@[expose] def result (m : Store Compact.Stack Cell) : Store Compact.Stack Cell
  | .d=>bits ((m .d).map digit)
  | p=>m p

theorem unchanged (ds : List Bool) : bits ((bits ds).map digit)=bits ds := by
  induction ds with
  | nil=>rfl
  | cons b ds ih=>
    change Cell.bit (digit (Cell.bit b))::bits ((bits ds).map digit)=Cell.bit b::bits ds
    rw [ih]
    cases b <;> rfl

theorem reached (m : Store Compact.Stack Cell) :
    block.Exec m (result m) (2*(m .d).length+2) := by
  have a := read (m .d) []
  rw [List.append_nil] at a
  have b := rewind (bits ((m .d).map digit)).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have length : (bits ((m .d).map digit)).length=(m .d).length := by simp [bits]
  rw [length] at b
  have cost : (m .d).length+1+((m .d).length+1)=2*(m .d).length+2 := by omega
  have joined := a.trans b
  rw [cost] at joined
  apply port.invoke stop joined
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i off
    cases i <;> first | rfl | cases off

end CompactCandidateBitsCm

#print axioms CompactCandidateBitsCm.reached
