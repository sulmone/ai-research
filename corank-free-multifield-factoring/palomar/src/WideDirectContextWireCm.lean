/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectContextBlockCm
public import CofinalWideSetupCm
public import BitTapePackWire
import all BitTapePackWire

public section

/-! Read the retained wide setup payload and the exact preserved
singleton field frame. Build the queue's physical context without
using the probe book as a coefficient source. -/
noncomputable section
namespace WideDirectContextWireCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape state)
abbrev Input := WideReachedContextCodecCm.Input
open WideAuxNumericScheduleCm (Rates)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 34500
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 135000

abbrev Wide := CofinalFreshAuxCm.Tape
abbrev Port := Wide ⊕ (Pair.Port ⊕ Bool)
local instance : DecidableEq Port := Classical.decEq _

@[expose] def geometryAt : Wide := .inl CofinalFreshAuxCm.geometry
@[expose] def rowsAt : Wide := CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort (.inl (.inr none)))
@[expose] def contextAt : Port := .inr (.inl .x)
@[expose] def stampAt : Port := .inr (.inr true)
private def scratchAt : Port := .inr (.inr false)
private def flagAt : Port := .inr (.inl .second)

@[expose] def bank (wide : Store Wide Cell) (pair : Store Pair.Port Cell) (scratch stamps : List Cell) : Store Port Cell
  | .inl i => wide i
  | .inr (.inl i) => pair i
  | .inr (.inr false) => scratch
  | .inr (.inr true) => stamps

private def catPort : Once.Port→Port
  | .x => scratchAt
  | .out => contextAt

private def catLink := injection catPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def pairLink := injection (J:=Port) (fun i=>.inr (.inl i))
  (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))

private def copyStamp := Block.copy stampAt contextAt (by nofun)
private def copyRow := Block.copy (.inl rowsAt) scratchAt (by nofun)
private def copyGeometry := Block.copy (.inl geometryAt) scratchAt (by nofun)
private def cat := catLink.subcall Wire.Cat.block
private def pairMark (_ : View Port Cell) (i : Port) : Cmd Cell :=
  if i=contextAt then .push (.bit false) else .stay
private def startMark (_ : View Port Cell) (i : Port) : Cmd Cell :=
  if i=flagAt then .push (.bit true) else pairMark (fun _=>none) i
private def inner := Order.Control.one pairMark
private def outer := Order.Control.one startMark

def pack := (((((copyStamp.seq copyRow).seq cat).seq inner).seq copyGeometry).seq cat).seq outer
def block (r : Rates) := pack.seq (pairLink.subcall (WideDirectContextBlockCm.block r))

@[expose] def start (w : Store Wide Cell) (stamp : List Cell) := bank w (Pair.setup [] [] [] []) [] stamp
@[expose] def done (r : Rates) (w : Store Wide Cell) (x : Input) :=
  bank w (state (WideReachedContextCodecCm.output r x) true) [] (tape (WideReachedResidentRowCm.stamps x.row))

@[expose] def packFee (x : Input) (u : T) :=
  let s := (tape (WideReachedResidentRowCm.stamps x.row)).length
  let a := (tape (WideReachedResidentRowCm.entry x.row)).length
  let g := (tape (WideDirectContextBlockCm.payload x u)).length
  3*s+4+1+(3*a+4)+1+(2*a+2)+1+1+1+(3*g+4)+1+(2*g+2)+1+1

theorem packed (w : Store Wide Cell) (x : Input) (u : T)
    (geometry : w geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : w rowsAt=tape (WideReachedResidentRowCm.entry x.row)) :
    pack.Exec (start w (tape (WideReachedResidentRowCm.stamps x.row)))
      (bank w (state (WideDirectContextBlockCm.input x u) true) [] (tape (WideReachedResidentRowCm.stamps x.row))) (packFee x u) := by
  let stamps := tape (WideReachedResidentRowCm.stamps x.row)
  let rows := tape (WideReachedResidentRowCm.entry x.row)
  let geo := tape (WideDirectContextBlockCm.payload x u)
  let slotState (main spare : List Cell) := bank w (Pair.setup main [] [] []) spare stamps
  have a := Block.copy_exec stampAt contextAt (by nofun)
    (m:=slotState [] []) (s:=slotState stamps []) rfl rfl rfl (by
      rintro (_|(i|b)) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases b <;> rfl)
  have b := Block.copy_exec (.inl rowsAt : Port) scratchAt (by nofun)
    (m:=slotState stamps []) (s:=slotState stamps rows) archive rfl rfl (by
      rintro (_|(_|b)) off
      · rfl
      · rfl
      · cases b <;> first | rfl | exact (off rfl).elim)
  have catRun (x y : List Cell) : cat.Exec (slotState y x) (slotState (x++y) []) (2*x.length+2) := by
    apply catLink.subrun (Wire.Cat.exec x y)
      (m:=slotState y x) (s:=slotState (x++y) []) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    rintro (_|(i|b)) off
    · rfl
    · cases i <;> first | rfl | cases (off.symm.trans (catLink.forward .out contextAt rfl))
    · cases b <;> first | rfl | cases (off.symm.trans (catLink.forward .x scratchAt rfl))
  have d : inner.Exec (slotState (rows++stamps) []) (slotState (Cell.bit false::(rows++stamps)) []) 1 := by
    apply Order.Control.exec
    rintro (_|(i|b))
    · simp [pairMark,contextAt,slotState,bank,Cmd.act]
    · cases i <;> simp [pairMark,contextAt,slotState,bank,Pair.setup,Cmd.act]
    · cases b <;> simp [pairMark,contextAt,slotState,bank,Cmd.act]
  let rhs := Cell.bit false::(rows++stamps)
  have e := Block.copy_exec (.inl geometryAt : Port) scratchAt (by nofun)
    (m:=slotState rhs []) (s:=slotState rhs geo) geometry rfl rfl (by
      rintro (_|(_|b)) off
      · rfl
      · rfl
      · cases b <;> first | rfl | exact (off rfl).elim)
  have whole : tape (WideDirectContextBlockCm.input x u)=Cell.bit false::(geo++rhs) := by
    simp [WideDirectContextBlockCm.input,tape,TreeIO.word,bits,geo,rows,rhs,stamps,List.map_append]
  have f : outer.Exec (slotState (geo++rhs) [])
      (bank w (state (WideDirectContextBlockCm.input x u) true) [] stamps) 1 := by
    apply Order.Control.exec
    rintro (_|(i|b))
    · simp [startMark,pairMark,flagAt,contextAt,slotState,bank,Cmd.act]
    · cases i <;> simp [startMark,pairMark,flagAt,contextAt,slotState,bank,state,Pair.setup,whole,Cmd.act]; rfl
    · cases b <;> simp [startMark,pairMark,flagAt,contextAt,slotState,bank,Cmd.act]
  have first := (a.seq b).seq (catRun rows stamps)
  have second := (first.seq d).seq e
  exact (second.seq (catRun geo rhs)).seq f

theorem reached (r : Rates) (w : Store Wide Cell) (x : Input) (u : T)
    (geometry : w geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : w rowsAt=tape (WideReachedResidentRowCm.entry x.row)) :
    (block r).Exec (start w (tape (WideReachedResidentRowCm.stamps x.row))) (done r w x)
      (packFee x u+1+WideDirectContextBlockCm.fee r x u) := by
  have prepared := packed w x u geometry archive
  have coded := pairLink.subrun (WideDirectContextBlockCm.reached r x u)
    (m:=bank w (state (WideDirectContextBlockCm.input x u) true) [] (tape (WideReachedResidentRowCm.stamps x.row)))
    (s:=done r w x)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|b)) off
      · rfl
      · cases (off.symm.trans (pairLink.forward i (.inr (.inl i)) rfl))
      · cases b <;> rfl)
  exact prepared.seq coded

end WideDirectContextWireCm

#print axioms WideDirectContextWireCm.reached
