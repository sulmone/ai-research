/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPostNarrowRulesCm
public import CofinalRecipeSlotFramesCm
public import NarrowCarrierArchiveFramesCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm

public section

/-! Publish Main, wide and accepted narrow slot keys on the existing
native recipe source. The retained grouped archive is never consumed. -/
noncomputable section
namespace CofinalPostNarrowRecipeSlotsCm

open BitTape BitXCode BitTape.Packing
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open ExpandedRadixRecoveryCm (injection)
open CofinalWidePortsMountCm (write)
open CofinalPrepareReceiptsCm (recoveryAt)
open CofinalRecipeSlotFramesCm (slots leading)
open private recipeAt from PrivateMixedRecoveryTailCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 165000

abbrev Tape := CofinalPrepareReceiptsCm.Tape
abbrev Scratch := FieldArchiveDecodeCm.Tape ⊕ Walk.Port
abbrev Full := Tape ⊕ Scratch
local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _

@[expose] def groupedArchive : Tape := CofinalHistoryResidentMountCm.source CompactSourcePlanCm.archivePort

def atRecipe (p : ResidentRecipeRecoveryMountCm.Port) : Tape := recoveryAt (.inr (.inr (.inl (recipeAt p))))
def recipeSource : Tape := atRecipe (.inl .src)
def recipeContext : Tape := atRecipe (.inl .ctx)

private def framePort : FieldArchiveDecodeCm.Tape→Full
  | .output=>.inl recipeSource
  | p=>.inr (.inl p)
private def walkPort : Walk.Port→Full
  | .src=>.inl recipeSource
  | p=>.inr (.inr p)
private def frameLink := injection framePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def walkLink := injection walkPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)

private def counter : Full := .inr (.inr .ctx)
private def copy := Block.copy (.inl groupedArchive : Full) (framePort .source) (by nofun)
private def frame := frameLink.subcall NarrowCarrierArchiveFramesCm.block
private def pushCounter (c : Cell) := Order.Control.one (fun (_ : View Full Cell) i=>
  if i=counter then .push c else .stay)
private def writeCounter : List Cell → Block Full
  | []=>Order.Control.one (fun _ _=>.stay)
  | c::cs=>(writeCounter cs).seq (pushCounter c)
private def one := writeCounter (TreeIO.tape (num 1))
private def number := walkLink.subcall CofinalRecipeSlotFramesCm.block
private def clear := Block.clear counter

private def push (c : Cell) := Order.Control.one (fun (_ : View Full Cell) i=>
  if i=(.inl recipeSource : Full) then .push c else .stay)
private def prepend : List Cell → Block Full
  | []=>Order.Control.one (fun _ _=>.stay)
  | c::cs=>(prepend cs).seq (push c)

private def inside := (((((copy.seq frame).seq one).seq number).seq (prepend leading)).seq clear)
def block : Block Tape := BitTape.Mod.Mount.hide inside

@[expose] def recipeTokens (count : ℕ) := leading++slots 1 count

private def store (m : Store Tape Cell) (src cursor : List Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim (FieldArchiveDecodeCm.bank src [] [] []) (Walk.bank [] cursor [] [] []))

private theorem prepended (m : Store Tape Cell) (pre cursor : List Cell) (xs : List Cell) :
    (prepend pre).Exec (store (write m recipeSource xs) [] cursor)
      (store (write m recipeSource (pre++xs)) [] cursor) (2*pre.length+1) := by
  induction pre with
  | nil=>exact Order.Control.exec _ _ _ (fun _=>rfl)
  | cons c cs ih=>
    have a : (push c).Exec (store (write m recipeSource (cs++xs)) [] cursor)
        (store (write m recipeSource ((c::cs)++xs)) [] cursor) 1 := by
      apply Order.Control.exec
      rintro (p|p)
      · by_cases hit : p=recipeSource
        · subst p
          simp [store,write,Cmd.act]
        · simp [store,write,hit,Cmd.act]
      · simp [store,Cmd.act]
    exact (ih.seq a).mono (by simp only [List.length_cons]; omega)

private theorem counterWritten (m : Store Tape Cell) (pre : List Cell) :
    (writeCounter pre).Exec (store m [] []) (store m [] pre) (2*pre.length+1) := by
  induction pre with
  | nil=>exact Order.Control.exec _ _ _ (fun _=>rfl)
  | cons c cs ih=>
    have a : (pushCounter c).Exec (store m [] cs) (store m [] (c::cs)) 1 := by
      apply Order.Control.exec
      rintro (p|(q|r))
      · simp [store,counter,Cmd.act]
      · cases q <;> simp [store,counter,Cmd.act]
      · cases r <;> simp [store,counter,Cmd.act,Walk.bank]
    exact (ih.seq a).mono (by simp only [List.length_cons]; omega)

theorem reached {N n : ℕ} (m : Store Tape Cell) (M : ℕ)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (seen : m groupedArchive=FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (blank : m recipeSource=[]) (wide : ∀ r∈rows,TreeIO.width (NarrowAcceptedOrdinalCm.raw r) ≤ M)
    (fits : ∀ j,1 ≤ j → j≤1+(AcceptedFieldArchiveCm.accepted outs).length → CofinalRecipeSlotFramesCm.numeric M j) :
    let count := (AcceptedFieldArchiveCm.accepted outs).length
    ∃ work,block.Exec m (write m recipeSource (recipeTokens count)) work := by
  intro count
  let archive := FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw)
  let framed := batch NarrowAcceptedOrdinalCm.raw rows
  let emitted := slots 1 count
  let old := write m recipeSource framed
  let ready := write m recipeSource emitted
  let done := write m recipeSource (recipeTokens count)
  let finalCount := TreeIO.tape (num (1+count))
  have a : copy.Exec (Block.fill Scratch m) (store m archive []) (3*archive.length+4) :=
    Block.copy_exec _ _ _ seen rfl rfl (by
      rintro (_|(p|q)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases q <;> simp [Block.fill, store, Walk.bank])
  have raw := NarrowCarrierArchiveFramesCm.reached (rows.map NarrowAcceptedOrdinalCm.raw)
  have shape : (batch id (rows.map NarrowAcceptedOrdinalCm.raw))=framed := by
    simp only [framed,batch,List.flatMap_map,id_eq]
  rw [shape] at raw
  have b := frameLink.subrun raw (m:=store m archive []) (s:=store old [] [])
    (by intro p; cases p <;> first | rfl | exact blank.symm)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm) (by
    rintro (p|(i|_)) off
    · have apart : p≠recipeSource := by
        intro eq
        subst p
        cases (off.symm.trans (frameLink.forward .output (.inl recipeSource) rfl))
      exact (ite_eq_right apart).symm
    · cases i <;> first | rfl | cases (off.symm.trans (frameLink.forward .source (framePort .source) rfl))
    · rfl)
  have c := counterWritten old (TreeIO.tape (num 1))
  have d := walkLink.subrun (CofinalRecipeSlotFramesCm.numbered valid 1 M wide fits)
    (m:=store old [] (TreeIO.tape (num 1))) (s:=store ready [] finalCount)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm) (by
    rintro (p|(_|i)) off
    · have apart : p≠recipeSource := by
        intro eq
        subst p
        cases (off.symm.trans (walkLink.forward .src (.inl recipeSource) rfl))
      exact (ite_eq_right apart).trans (ite_eq_right apart).symm
    · rfl
    · cases i <;> first | rfl | cases (off.symm.trans (walkLink.forward .ctx counter rfl)))
  have e := prepended m leading finalCount emitted
  have f : clear.Exec (store done [] finalCount) (Block.fill Scratch done) (finalCount.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (_|(q|p)) off
      · rfl
      · cases q <;> simp [Block.fill, store, FieldArchiveDecodeCm.bank]
      · cases p <;> first | rfl | exact (off rfl).elim)
  exact ⟨_,BitTape.Mod.Mount.hide_exec (((((a.seq b).seq c).seq d).seq e).seq f)⟩

end CofinalPostNarrowRecipeSlotsCm

#print axioms CofinalPostNarrowRecipeSlotsCm.reached
