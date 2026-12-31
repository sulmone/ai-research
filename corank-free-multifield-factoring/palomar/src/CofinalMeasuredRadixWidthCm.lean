/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePackArchive
public import BitTapePackDecoder
public import BitTapePackBefore
public import BitTapeTicketsCore
public import BitYRatio
import all BitTapePackArchive
import all BitTapePackDecoder
import all BitTapePackBefore
import all BitTapeTicketsCore
import all BitYRatio

public section

/-! Read the maximum serialized request width directly from the
measured survey header. Keep at least the input modulus bit width. -/
noncomputable section
namespace CofinalMeasuredRadixWidthCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (tape width state)

set_option autoImplicit false
set_option maxRecDepth 33500
set_option maxHeartbeats 6200000

structure Input where
  survey : Survey.Before.Info
  modulusWidth : ℕ

@[expose] def input (x : Input) : T := .pair x.survey.h (num x.modulusWidth)
@[expose] def chosen (x : Input) : ℕ := max x.survey.d x.modulusWidth

@[expose] def zeros (x : Input) : List Cell := List.replicate (chosen x) (.bit false)
@[expose] def output (x : Input) : T := .pair (Walk.cells (zeros x)) (num (chosen x))
@[expose] def room (x : Input) := width (input x)+chosen x

theorem covers (x : Input) : x.survey.d ≤ chosen x ∧ x.modulusWidth ≤ chosen x :=
  ⟨le_max_left _ _,le_max_right _ _⟩

private theorem fast : Fast input room output := by
  have source : Fast input room input := Fast.input
  have fits : Small room (fun x=>width (input x)) := Small.scale.mono (fun x=>Nat.le_add_right _ _)
  have data : Num input room (fun x=>x.survey.d) := by_width source.left.right.left (fitL (fitR (fitL fits)))
  have floor : Num input room Input.modulusWidth := by_width source.right (fitR fits)
  have d : Small room chosen := Small.scale.mono (fun x=>Nat.le_add_left _ _)
  have value : Num input room chosen := BitYSeed.maximum data floor
  have ready := Packing.fill (.bit false) value d (a:=fun _=>[]) (.const .nil)
  have pad : Fast input room (fun x=>Walk.cells (zeros x)) := by
    simpa only [zeros,List.append_nil] using ready
  exact pad.pair value.fast

def program : T := .pair ((BitYSeed.body fast).mk (.literal (.bit false))) .nil

def bill (x : Input) := TreeIO.bill program (input x) (output x) false ((room x+2)^BitYSeed.exp fast+2)

theorem measured (x : Input) :
    (TreeIO.body program).Exec (state (input x) true) (state (output x) false) (bill x) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast x program).mk Within.literal))

theorem template (x : Input) : zeros x=Tickets.template (chosen x) := by
  simp [zeros,Tickets.template,bits,List.map_replicate]

theorem decoded (x : Input) :
    Walk.emit.Exec (Walk.place [] (output x) []) (Walk.place [] (num (chosen x)) (zeros x)) (10*(chosen x)+2) := by
  simpa only [output,zeros,List.reverse_replicate,List.append_nil,List.length_replicate] using
    Walk.emit_exec (zeros x) [] [] (num (chosen x))

end CofinalMeasuredRadixWidthCm

#print axioms CofinalMeasuredRadixWidthCm.measured
#print axioms CofinalMeasuredRadixWidthCm.decoded
