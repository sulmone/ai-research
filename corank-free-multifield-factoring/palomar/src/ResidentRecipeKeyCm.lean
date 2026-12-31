/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentRecipeReadCm
public import BitTapeOrderExpandRead
public import PrivateRowChronologyCm
import all BitTapeOrderExpandRead

public section

/-! Convert the field ID's native descriptor digits to the number
tree read by the signed picker. The parsed descriptor remains on tape. -/
noncomputable section
namespace ResidentRecipeKeyCm

open BitTape BitXCode
open TreeIO (tape)

set_option maxRecDepth 25500
set_option maxHeartbeats 4200000

inductive PC
  | tag | digit | lowEnd | highPair | highFirst | highEnd | done | malformed
  deriving DecidableEq

@[expose] instance : Fintype PC := ⟨{.tag,.digit,.lowEnd,.highPair,.highFirst,.highEnd,.done,.malformed},
  by intro p; cases p <;> simp⟩

private def commands (src dst : Cmd Cell) : Bool → Cmd Cell
  | false => src
  | true => dst

def rule : Rule Bool Cell PC
  | .tag, view =>
      match view false with
      | some (.bit true) => (.digit, commands .pop .stay)
      | some (.bit false) => (.done, commands .pop (.push (.bit true)))
      | _ => (.malformed, fun _=>.stay)
  | .digit, view =>
      match view false with
      | some (.bit b) =>
          (if b then .highPair else .lowEnd, commands .pop (.push (.bit false)))
      | _ => (.malformed, fun _=>.stay)
  | .lowEnd, _ => (.tag, commands .stay (.push (.bit true)))
  | .highPair, _ => (.highFirst, commands .stay (.push (.bit false)))
  | .highFirst, _ => (.highEnd, commands .stay (.push (.bit true)))
  | .highEnd, _ => (.tag, commands .stay (.push (.bit true)))
  | .done, _ => (.done, fun _=>.stay)
  | .malformed, _ => (.malformed, fun _=>.stay)

def reverse := (Sweep.identity Bool).call rule .tag .done (fun _=>rfl)

@[expose] def work : List Bool → ℕ
  | [] => 1
  | b::bs => 2+(if b then 3 else 1)+work bs

private theorem digits (bs : List Bool) (rest prior : List Cell) :
    Runs rule .tag
      (PrivateRowChronologyCm.bank (bits (Order.Expand.rawSeq bs)++rest) prior) .done
      (PrivateRowChronologyCm.bank rest ((tape (T.bits bs)).reverse++prior)) (work bs) := by
  induction bs generalizing prior with
  | nil => exact .one rfl (fun i=>by cases i <;> rfl)
  | cons b bs ih =>
    let left := bits (Order.Expand.rawSeq bs)++rest
    have first : Runs rule .tag (PrivateRowChronologyCm.bank (bits (Order.Expand.rawSeq (b::bs))++rest) prior) .digit
        (PrivateRowChronologyCm.bank (.bit b::left) prior) 1 :=
      .one rfl (fun i=>by cases i <;> rfl)
    cases b
    · have second : Runs rule .digit (PrivateRowChronologyCm.bank (.bit false::left) prior) .lowEnd
          (PrivateRowChronologyCm.bank left (.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      have third : Runs rule .lowEnd (PrivateRowChronologyCm.bank left (.bit false::prior)) .tag
          (PrivateRowChronologyCm.bank left (.bit true::.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      simpa [work,tape,TreeIO.word,T.bits,T.bit,bits,List.reverse_append,List.append_assoc,Nat.add_assoc]
        using ((first.trans second).trans third).trans (ih (.bit true::.bit false::prior))
    · have second : Runs rule .digit (PrivateRowChronologyCm.bank (.bit true::left) prior) .highPair
          (PrivateRowChronologyCm.bank left (.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      have third : Runs rule .highPair (PrivateRowChronologyCm.bank left (.bit false::prior)) .highFirst
          (PrivateRowChronologyCm.bank left (.bit false::.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      have fourth : Runs rule .highFirst (PrivateRowChronologyCm.bank left (.bit false::.bit false::prior)) .highEnd
          (PrivateRowChronologyCm.bank left (.bit true::.bit false::.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      have fifth : Runs rule .highEnd (PrivateRowChronologyCm.bank left (.bit true::.bit false::.bit false::prior)) .tag
          (PrivateRowChronologyCm.bank left (.bit true::.bit true::.bit false::.bit false::prior)) 1 :=
        .one rfl (fun i=>by cases i <;> rfl)
      simpa [work,tape,TreeIO.word,T.bits,T.bit,bits,List.reverse_append,List.append_assoc,Nat.add_assoc]
        using ((((first.trans second).trans third).trans fourth).trans fifth).trans
          (ih (.bit true::.bit true::.bit false::.bit false::prior))

theorem read (n : ℕ) (rest prior : List Cell) :
    reverse.Exec (PrivateRowChronologyCm.bank (bits (Pick.Content.nat.put n)++rest) prior)
      (PrivateRowChronologyCm.bank rest ((tape (num n)).reverse++prior))
      (work (BitXHeap.encode n.size n)) := by
  have parsed := digits (BitXHeap.encode n.size n) rest prior
  rw [←Order.Expand.number_eq] at parsed
  exact (Sweep.identity Bool).invoke (fun _=>rfl) parsed
    (fun _=>rfl) (fun _=>rfl) (by intro _ h; cases h)

end ResidentRecipeKeyCm

#print axioms ResidentRecipeKeyCm.read
