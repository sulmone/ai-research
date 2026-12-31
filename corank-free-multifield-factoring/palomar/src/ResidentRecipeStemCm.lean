/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentRecipeReadCm
public import BitTapePackWire
import all BitTapePackWire

public section

/-! Assemble the native packet stem from the actual recipe registers
and the order initializer's reached one word. -/
noncomputable section
namespace ResidentRecipeStemCm

open BitTape BitTape.Order BitTape.Packing
open ReachedResidentRecipeWireCm (Request)

set_option maxRecDepth 27500
set_option maxHeartbeats 4600000

abbrev Source := ResidentRecipeReadCm.Tape
abbrev Tape := Source ⊕ Bool

@[expose] def bank (source : Store Source Cell) (temp stem : List Cell) : Store Tape Cell
  | .inl i => source i
  | .inr false => temp
  | .inr true => stem

@[expose] def stemAt : Tape := .inr true
private def tempAt : Tape := .inr false

private def cat : Link Once.Port Tape where
  toSlot | .x => some tempAt | .out => some stemAt
  fromSlot | .inr false => some .x | .inr true => some .out | _ => none
  forward := by rintro (_|_) j h <;> cases h <;> rfl
  backward := by rintro (_|b) j h; cases h; cases b <;> cases h <;> rfl

private def mark (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr true => .push .sep
  | _ => .stay

def prepend (i : Lift.Slot) :=
  ((Block.copy (.inl (ResidentRecipeReadCm.configPort i) : Tape) tempAt (by nofun)).seq
    (cat.subcall Wire.Cat.block)).seq (Order.Control.one mark)

@[expose] def fee (s : Store Source Cell) (i : Lift.Slot) :=
  5*(ResidentRecipeReadCm.configSource i s).length+9

theorem prepended (s : Store Source Cell) (i : Lift.Slot) (old : List Cell) :
    (prepend i).Exec (bank s [] old)
      (bank s [] (.sep :: ResidentRecipeReadCm.configSource i s ++ old)) (fee s i) := by
  let x := ResidentRecipeReadCm.configSource i s
  have a := Block.copy_exec (.inl (ResidentRecipeReadCm.configPort i) : Tape) tempAt (by nofun)
    (m:=bank s [] old) (s:=bank s x old) rfl rfl rfl (by
      rintro (_|b) h
      · rfl
      · cases b
        · exact (h rfl).elim
        · rfl)
  have b := cat.subrun (Wire.Cat.exec x old) (m:=bank s x old) (s:=bank s [] (x++old))
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl) (by rintro (_|b) h; rfl; cases b <;> cases h)
  have c : (Order.Control.one mark).Exec (bank s [] (x++old)) (bank s [] (.sep::x++old)) 1 := by
    apply Order.Control.exec
    rintro (_|b)
    · rfl
    · cases b <;> rfl
  exact ((a.seq b).seq c).mono (by
    change 3*x.length+4+1+(2*x.length+2)+1+1 ≤ 5*x.length+9
    omega)

def block := (((prepend 3).seq (prepend 0)).seq (prepend 1)).seq (prepend 2)

@[expose] def cells (s : Store Source Cell) :=
  .sep :: (ResidentRecipeReadCm.configSource 2 s ++
    .sep :: (ResidentRecipeReadCm.configSource 1 s ++
    .sep :: (ResidentRecipeReadCm.configSource 0 s ++
    .sep :: ResidentRecipeReadCm.configSource 3 s)))

@[expose] def price (s : Store Source Cell) := fee s 3+1+fee s 0+1+fee s 1+1+fee s 2

theorem reached (s : Store Source Cell) :
    block.Exec (bank s [] []) (bank s [] (cells s)) (price s) := by
  have a := prepended s 3 []
  have b := prepended s 0 (.sep :: ResidentRecipeReadCm.configSource 3 s ++ [])
  have c := prepended s 1 (.sep :: ResidentRecipeReadCm.configSource 0 s ++
    .sep :: ResidentRecipeReadCm.configSource 3 s ++ [])
  have d := prepended s 2 (.sep :: ResidentRecipeReadCm.configSource 1 s ++
    .sep :: ResidentRecipeReadCm.configSource 0 s ++ .sep :: ResidentRecipeReadCm.configSource 3 s ++ [])
  simp only [List.append_assoc,List.cons_append,List.append_nil] at a b c d
  simpa only [block,price,cells,List.append_nil] using (((a.seq b).seq c).seq d)

theorem exact (q : Request) (rest store : List Cell) (rows : List SelectedExpandedFieldCm.SignedRow)
    (reply : Pick.Answer) :
    cells (ResidentRecipeReadCm.ready q rest store) = (SignedFieldPacketWriterCm.stem (q.r.packet rows reply)).reverse := by
  have h0 : ResidentRecipeReadCm.cfg q 0 = Height.nat q.N := rfl
  have h1 : ResidentRecipeReadCm.cfg q 1 = Evaluate.enc (q.r.packet rows reply).root := rfl
  have h2 : ResidentRecipeReadCm.cfg q 2 = Stream.word (q.r.packet rows reply).modulus := rfl
  have h3 : ResidentRecipeReadCm.cfg q 3 = Stream.word (q.r.packet rows reply).initial := rfl
  simp [cells,SignedFieldPacketWriterCm.stem,List.append_assoc,ResidentRecipeReadCm.configuration,h0,h1,h2,h3]

end ResidentRecipeStemCm

#print axioms ResidentRecipeStemCm.reached
#print axioms ResidentRecipeStemCm.exact
