/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusCapsWireCm
public import BandTargetWindowFramesCm
public import ResidentTreeProjectionCm
import all CompactSourceTemplateCm
import all RuntimeBandJobFramesCm

public section

/-! Derive the shell bounds and the ordinary bulk window from the
resident numerical band suffix. -/
noncomputable section
namespace NarrowBandContextWireCm

open BitTape BitXCode BitYCost BitTape.Packing
open CompactSourceTemplateCm (Window)
open TreeIO (tape)

@[expose] def limits (w : Window) := BandLowerDependenciesCm.bounds w.lower w.upper
@[expose] def bulk (w : Window) := BandTargetWindowFramesCm.atKey w 2

private def boundBody : T :=
  let cut := T.arg.snd.snd.snd.snd
  (cut.fst.mk cut.snd.fst).mk (.literal (.bit false))

def boundProgram : T := .pair boundBody .nil
def boundBlock := TreeIO.body boundProgram

theorem bound_call (w : Window) :
    Call boundProgram w.tree.right (.pair (limits w) (.bit false)) 40 := by
  apply Call.body
  let env := TreeIO.frame boundBody w.tree.right .nil
  have arg : Within .arg env w.tree.right 2 := .arg
  have read := arg.right.right.right.right
  exact ((read.left.mk read.right.left).mk (Within.literal (y:=T.bit false))).mono (by decide)

theorem bounds (w : Window) :
    boundBlock.Exec (TreeIO.state w.tree.right true) (TreeIO.state (limits w) false)
      (TreeIO.bill boundProgram w.tree.right (limits w) false 40) :=
  TreeIO.one (bound_call w)

@[expose] def readN := ResidentTreeProjectionCm.block [true,true,true,false]

theorem original (N n Q r : ℕ) (seed : T) :
    RunBandPlanCm.follow [true,true,true,false] (CompactSourceArchivePlanCm.savedHeader N n Q r seed)=num N := by rfl

theorem bulk_frame (w : Window) :
    segment (bulk w).tree = (.bit false :: tape (num 2)) ++ BandTargetWindowFramesCm.suffix w ++ [.last] := by
  simp only [Packing.segment,bulk,BandTargetWindowFramesCm.atKey,BandTargetWindowFramesCm.suffix,
    CompactSourceTemplateCm.Window.tree,T.right,tape,TreeIO.word,bits,List.map_cons,List.map_append,List.cons_append]

end NarrowBandContextWireCm

#print axioms NarrowBandContextWireCm.bounds
#print axioms NarrowBandContextWireCm.bulk_frame
