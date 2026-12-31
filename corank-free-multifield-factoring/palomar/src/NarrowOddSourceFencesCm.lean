/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceRepliesFencesCm
public import Batteries.Tactic.OpenPrivate
import all NarrowSourceRepliesFencesCm

@[expose] public section

/-! Preserve the source's actual lower and upper shell bounds on the
same exclusive ticket fence used by the all-hit scan. -/
noncomputable section
namespace NarrowOddSourceFencesCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandShellRequestsCm (Request labels)
open NarrowSourceRepliesFencesCm (lastTicket span Job input context endContext environment boundedJobs room)
open private endFast widthFast from NarrowSourceRepliesFencesCm

set_option maxRecDepth 32000
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 90000

def fence (_w start : ℕ) (r : Request) : Row := (lastTicket start r, TreeIO.word (BandShellRequestsCm.input r))

def fences (w : ℕ) : ℕ → List Request → List Row
  | _,[] => []
  | i,r::rs => fence w i r :: fences w (lastTicket i r) rs

def fullRoom (j : Job) := room j + TreeIO.width (input j)

def output (j : Job) := BitTape.ready j.width (fence j.width j.start j.source)

private theorem sourceBits : Fast environment fullRoom (fun j=>cells (TreeIO.tape (input j))) := by
  have h : Fast environment fullRoom input := Fast.input.left
  obtain ⟨p,g,pg,hp⟩ := h
  refine ⟨T.app (.literal (.pair TreeIO.write .nil)) (p.mk (.literal .nil)),
    fun j=>g j+40*TreeIO.width (input j)+5,
    (pg.add ((Small.const 40).mul (Small.scale.mono (fun j=>by unfold fullRoom room; omega)))).add (.const 5),?_⟩
  intro j z
  have ran := TreeIO.writes (input j) [] .nil
  rw [List.append_nil] at ran
  simp only [TreeIO.tape,Walk.cells_bits]
  exact (Within.app Within.literal ((hp j z).mk Within.literal) ran).mono (by omega)

theorem emitter : Emits input context fullRoom output endContext := by
  have envelope : Small fullRoom room := Small.scale.mono (fun j=>by unfold fullRoom; omega)
  have endCode := BitYFlag.enlarge endFast.fast envelope
  have widthCode := BitYFlag.enlarge widthFast.fast envelope
  have endSize := Small.scale.mono (w:=fullRoom) (fun j=>(Nat.size_le.mpr j.fits).trans
    (by unfold fullRoom room; omega))
  have widthSize := Small.scale.mono (w:=fullRoom) (fun j=>(BitYSparse.self_size j.width).trans
    (by unfold fullRoom room; omega))
  have start := Packing.low_fast (show Num environment fullRoom _ from ⟨endSize,endCode⟩)
    (show Num environment fullRoom Job.width from ⟨widthSize,widthCode⟩)
    (Small.scale.mono (fun j=>by unfold fullRoom room; omega)) Job.fits
  have tail := Packing.cons .sep (Packing.append (a:=fun j : Job=>TreeIO.tape (input j))
    (Small.scale.mono (fun j=>by rw [TreeIO.tape_len]; unfold fullRoom room; omega))
    sourceBits (Fast.const (cells [.last])))
  have key := Packing.rev_append (a:=fun j : Job=>bits (low (lastTicket j.start j.source) j.width))
    (Small.scale.mono (fun j=>by simp [bits,low]; unfold fullRoom room; omega)) start tail
  have full := Packing.cons .mark key
  have native : Fast environment fullRoom (fun j=>cells (output j)) := by
    apply full.output_eq
    intro j
    simp [output,fence,BitTape.ready,BitTape.stage,BitTape.pack,high,TreeIO.tape,digits,bits,NarrowSourceRepliesFencesCm.input]
  exact native.pair (endCode.pair widthCode)

def block := Walk.block emitter.code

theorem reached (w start M : ℕ) (rs : List Request) (fit : start+span rs<2^w)
    (bounds : ∀ j∈boundedJobs w start rs fit, fullRoom j≤M ∧ TreeIO.width (input j)≤M ∧
      TreeIO.width (context j)≤M ∧ TreeIO.width (endContext j)≤M ∧ (output j).length≤M) :
    block.Exec (Walk.place (batch BandShellRequestsCm.input rs) (.pair (num start) (num w)) [])
      (Walk.place (BitTape.output w (fences w start rs)) (.pair (num (start+span rs)) (num w)) [])
      (Walk.price emitter.code (emitter.fee M) rs.length) := by
  apply Walk.Rounds.exec
  induction rs generalizing start with
  | nil => exact .stop _
  | cons r rs ih =>
    have next : lastTicket start r+span rs<2^w := by
      simpa only [span,lastTicket,List.map_cons,List.sum_cons,Nat.add_assoc] using fit
    let j : Job := ⟨r,start,w,(Nat.le_add_right _ _).trans_lt next⟩
    have localBounds := bounds j List.mem_cons_self
    have a := emitter.step j localBounds.1 localBounds.2.1 localBounds.2.2.1 localBounds.2.2.2.1 localBounds.2.2.2.2
    have b := ih (lastTicket start r) next (fun k inTail=>bounds k (List.mem_cons_of_mem _ inTail))
    have ran := Walk.Rounds.step a b
    simpa only [NarrowSourceRepliesFencesCm.input,j,context,endContext,output,batch,fences,BitTape.output,BitTape.block,BitTape.ready,List.flatMap_cons,
      List.length_cons,span,List.map_cons,List.sum_cons,lastTicket,Nat.add_assoc] using ran

end NarrowOddSourceFencesCm

#print axioms NarrowOddSourceFencesCm.reached
