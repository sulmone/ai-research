/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedContextCodecCm
public import WideDirectContextWireCm
public import Batteries.Tactic.OpenPrivate
import all WideDirectContextWireCm
import all WideReachedResidentRowCm
import all WideEnumeratedContextCodecCm

public section

/-! Read the preserved enumerated plan on a separate tape and join
its numerical wide table to the exact reached resident row. -/
noncomputable section
namespace WideEnumeratedContextWireCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape state)
open ExpandedRadixRecoveryCm (injection)
open WideAuxNumericScheduleCm (Rates)
open WideEnumeratedContextPlanCm (attach table)
open private pairLink from WideDirectContextWireCm

abbrev Old := WideDirectContextWireCm.Port
abbrev Port := Old ⊕ Bool
abbrev Input := WideReachedContextCodecCm.Input
abbrev Wide := WideDirectContextWireCm.Wide

set_option maxRecDepth 38500
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 160000

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (old : Store Old Cell) (saved scratch : List Cell) : Store Port Cell
  | .inl p => old p
  | .inr false => saved
  | .inr true => scratch

@[expose] def planAt : Port := .inr false
@[expose] def contextAt : Port := .inl WideDirectContextWireCm.contextAt
private def dataAt : Port := .inr true

private def oldLink : Link Old Port := injection Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def planPort : Pair.Port→Port
  | .x => dataAt
  | p => .inl (.inr (.inl p))

private def planLink := injection planPort (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)
private def catPort : Once.Port→Port
  | .x => contextAt
  | .out => dataAt
private def catLink := injection catPort (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

private def prepareRow :=
  (WideDirectContextWireCm.pack.seq (pairLink.subcall (TreeIO.body WideDirectContextBlockCm.normalize))).seq
    (pairLink.subcall WideReachedResidentRowCm.block)
private def copyPlan := Block.copy planAt dataAt (by nofun)
private def select := planLink.subcall WideEnumeratedContextPlanCm.get
private def join := catLink.subcall Wire.Cat.block
private def move := Block.move dataAt contextAt (by nofun)
private def pairMark (_ : View Port Cell) (i : Port) : Cmd Cell :=
  if i=contextAt then .push (.bit false) else .stay
private def pair := Order.Control.one pairMark
private def compile := oldLink.subcall (pairLink.subcall WideEnumeratedContextCodecCm.block)

def block :=
  ((((((oldLink.subcall prepareRow).seq copyPlan).seq select).seq join).seq move).seq pair).seq compile

@[expose] def saved (q : ProbePlanNumbersCm.Query) (r : Rates) := tape (ProbePlanNumbersCm.saved (attach q r))

@[expose] def start (wide : Store Wide Cell) (x : Input) (plan : List Cell) :=
  bank (WideDirectContextWireCm.start wide (tape (WideReachedResidentRowCm.stamps x.row))) plan []

@[expose] def done (r : Rates) (wide : Store Wide Cell) (x : Input) (plan : List Cell) :=
  bank (WideDirectContextWireCm.done r wide x) plan []

@[expose] def rowFee (x : Input) (u : T) :=
  WideDirectContextWireCm.packFee x u+1+
    TreeIO.bill WideDirectContextBlockCm.normalize (WideDirectContextBlockCm.input x u)
      (WideReachedResidentRowCm.input x.row) true 50+1+
    TreeIO.bill WideReachedResidentRowCm.program (WideReachedResidentRowCm.input x.row)
      (WideReachedContextCodecCm.input x) true (WideReachedResidentRowCm.fee x.row)

private theorem row_prepared (wide : Store Wide Cell) (x : Input) (u : T)
    (geometry : wide WideDirectContextWireCm.geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt=tape (WideReachedResidentRowCm.entry x.row)) :
    prepareRow.Exec
      (WideDirectContextWireCm.start wide (tape (WideReachedResidentRowCm.stamps x.row)))
      (WideDirectContextWireCm.bank wide (state (WideReachedContextCodecCm.input x) true)
        [] (tape (WideReachedResidentRowCm.stamps x.row))) (rowFee x u) := by
  let stamps := tape (WideReachedResidentRowCm.stamps x.row)
  let a := WideDirectContextWireCm.bank wide (state (WideDirectContextBlockCm.input x u) true) [] stamps
  let b := WideDirectContextWireCm.bank wide (state (WideReachedResidentRowCm.input x.row) true) [] stamps
  let c := WideDirectContextWireCm.bank wide (state (WideReachedContextCodecCm.input x) true) [] stamps
  have mounted := WideDirectContextWireCm.packed wide x u geometry archive
  have normalize := pairLink.subrun (TreeIO.one (WideDirectContextBlockCm.normalized x u)) (m:=a) (s:=b)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|b)) off
      · rfl
      · cases (off.symm.trans (pairLink.forward i (.inr (.inl i)) rfl))
      · cases b <;> rfl)
  have resident := pairLink.subrun (TreeIO.one (WideReachedResidentRowCm.counted x.rh x.grh x.row))
    (m:=b) (s:=c) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|b)) off
      · rfl
      · cases (off.symm.trans (pairLink.forward i (.inr (.inl i)) rfl))
      · cases b <;> rfl)
  exact (mounted.seq normalize).seq resident

@[expose] def fee (r : Rates) (q : ProbePlanNumbersCm.Query) (x : Input) (u : T) :=
  let descriptor := table r
  let data : WideEnumeratedContextCodecCm.Input := ⟨x,r⟩
  let old := tape (WideReachedContextCodecCm.input x)
  let tail := tape descriptor.tree
  rowFee x u+1+(3*(saved q r).length+4)+1+
    TreeIO.bill WideEnumeratedContextPlanCm.getProgram (ProbePlanNumbersCm.saved (attach q r)) descriptor.tree true 12+1+
    (2*old.length+2)+1+(4*(old++tail).length+7)+1+1+1+
    TreeIO.bill WideEnumeratedContextCodecCm.program (WideEnumeratedContextCodecCm.input data)
      (WideEnumeratedContextCodecCm.output data) true (WideEnumeratedContextCodecCm.fare data)

theorem reached (r : Rates) (q : ProbePlanNumbersCm.Query) (wide : Store Wide Cell)
    (x : Input) (u : T)
    (geometry : wide WideDirectContextWireCm.geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt=tape (WideReachedResidentRowCm.entry x.row)) :
    block.Exec (start wide x (saved q r)) (done r wide x (saved q r)) (fee r q x u) := by
  let plan := saved q r
  let stamps := tape (WideReachedResidentRowCm.stamps x.row)
  let old := tape (WideReachedContextCodecCm.input x)
  let coefficients := tape (table r).tree
  let data : WideEnumeratedContextCodecCm.Input := ⟨x,r⟩
  let oldState (value : List Cell) :=
    WideDirectContextWireCm.bank wide (Pair.setup value [] [] [.bit true]) [] stamps
  let placed (value table : List Cell) := bank (oldState value) plan table
  have a := oldLink.subrun (row_prepared wide x u geometry archive)
    (m:=start wide x plan) (s:=placed old [])
    (fun _=>rfl) (fun _=>rfl)
    (by rintro (i|b) off; cases (off.symm.trans (oldLink.forward i (.inl i) rfl)); cases b <;> rfl)
  have b := Block.copy_exec planAt dataAt (by nofun)
    (m:=placed old []) (s:=placed old plan) rfl rfl rfl (by
      rintro (_|b) off
      · rfl
      · cases b <;> first | rfl | exact (off rfl).elim)
  have c := planLink.subrun (WideEnumeratedContextPlanCm.read_plan q r)
    (m:=placed old plan) (s:=placed old coefficients) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by
      rintro (_|b) off
      · rfl
      · cases b
        · rfl
        · cases (off.symm.trans (planLink.forward .x dataAt rfl)))
  have d := catLink.subrun (Wire.Cat.exec old coefficients)
    (m:=placed old coefficients) (s:=placed [] (old++coefficients))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (i|b) off
        · rcases i with (_|(j|stamp))
          · rfl
          · cases j <;> first | rfl | cases (off.symm.trans (catLink.forward .x contextAt rfl))
          · cases stamp <;> rfl
        · cases b <;> first | rfl | cases (off.symm.trans (catLink.forward .out dataAt rfl)))
  have e := Block.move_exec dataAt contextAt (by nofun)
    (m:=placed [] (old++coefficients)) (s:=placed (old++coefficients) []) rfl rfl rfl rfl (by
      rintro (i|b) off skip
      · rcases i with (_|(j|stamp))
        · rfl
        · cases j <;> first | rfl | exact (skip rfl).elim
        · cases stamp <;> rfl
      · cases b <;> first | rfl | exact (off rfl).elim)
  have pack : tape (WideEnumeratedContextCodecCm.input data)=Cell.bit false::(old++coefficients) := by
    simp [WideEnumeratedContextCodecCm.input,data,tape,TreeIO.word,bits,old,coefficients,List.map_append]
  have f : pair.Exec (placed (old++coefficients) [])
      (placed (tape (WideEnumeratedContextCodecCm.input data)) []) 1 := by
    apply Order.Control.exec
    intro i
    by_cases hit : i=contextAt
    · subst i
      change (if contextAt=contextAt then Cmd.push (.bit false) else .stay).act
        (old++coefficients)=tape (WideEnumeratedContextCodecCm.input data)
      rw [ite_eq_left (Eq.refl contextAt)] ; exact pack.symm
    · have preserved : placed (old++coefficients) [] i=
          placed (tape (WideEnumeratedContextCodecCm.input data)) [] i := by
        rcases i with ((_|(j|stamp))|b)
        · rfl
        · cases j <;> first | rfl | exact (hit rfl).elim
        · cases stamp <;> rfl
        · cases b <;> rfl
      simpa only [pairMark,ite_eq_right hit,Cmd.act] using preserved
  have typed := pairLink.subrun (WideEnumeratedContextCodecCm.reached data)
    (m:=oldState (tape (WideEnumeratedContextCodecCm.input data)))
    (s:=WideDirectContextWireCm.done r wide x)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|b)) off
      · rfl
      · cases (off.symm.trans (pairLink.forward i (.inr (.inl i)) rfl))
      · cases b <;> rfl)
  have g := oldLink.subrun typed
    (m:=placed (tape (WideEnumeratedContextCodecCm.input data)) []) (s:=done r wide x plan)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|b) off
      · cases (off.symm.trans (oldLink.forward i (.inl i) rfl))
      · cases b <;> rfl)
  have first := ((a.seq b).seq c).seq d
  have second := ((first.seq e).seq f).seq g
  exact second

end WideEnumeratedContextWireCm

#print axioms WideEnumeratedContextWireCm.reached
