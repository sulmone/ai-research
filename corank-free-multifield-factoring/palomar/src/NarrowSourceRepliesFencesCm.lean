/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandShellRequestsCm
public import BitYFlagBlock
public import BitYFeasibleNat
public import BitTapePackFast
public import Batteries.Tactic.OpenPrivate
import all BandShellRequestsCm
import all BitYFlagBlock
import all BitYFeasibleNat
import all BitTapePackFast

@[expose] public section

/-! Emit one Brown fence record per reached source. Its key is the
exclusive next label ticket, read from the same exact shell release. -/
noncomputable section
namespace NarrowSourceRepliesFencesCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandShellRequestsCm (Request labels)
open private selectedSeq from BandShellRequestsCm

set_option maxRecDepth 32000
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 90000

def lastTicket (start : ℕ) (r : Request) := start+(labels r).length
def fence (_w start : ℕ) (r : Request) : Row := (lastTicket start r, TreeIO.word r.archive.tree)

def fences (w : ℕ) : ℕ→List Request→List Row
  | _,[]=>[]
  | i,r::rs=>fence w i r :: fences w (lastTicket i r) rs

def span (rs : List Request) : ℕ := (rs.map (fun r=>(labels r).length)).sum

structure Job where
  source : Request
  start : ℕ
  width : ℕ
  fits : lastTicket start source<2^width

def input (j : Job) := BandShellRequestsCm.input j.source
def context (j : Job) := T.pair (num j.start) (num j.width)
def endContext (j : Job) := T.pair (num (lastTicket j.start j.source)) (num j.width)
def environment (j : Job) := T.pair (input j) (context j)

def room (j : Job) :=
  BandShellRequestsCm.room j.source + TreeIO.width j.source.archive.tree +
    j.width + j.start.size + (labels j.source).length + 50

def output (j : Job) := BitTape.ready j.width (fence j.width j.start j.source)

private theorem sizeHint (j : Job) : (labels j.source).length.size≤room j := by
  exact (BitYSparse.self_size _).trans (by unfold room; omega)

private theorem labelsFast : Num environment room (fun j=>(labels j.source).length) := by
  have counted := selectedSeq.length.fast
  have proj : Fast environment (fun j : Job => BandShellRequestsCm.room j.source)
      (fun j=>BandShellRequestsCm.input j.source) := Fast.input.left
  have read := Fast.bind Job.source proj counted
  have raised := BitYFlag.enlarge read
    (Small.scale.mono (w:=room) (fun j=>by unfold room; omega))
  exact ⟨Small.scale.mono sizeHint,by simpa only [labels,List.length_map] using raised⟩

private theorem startFast : Num environment room Job.start :=
  ⟨Small.scale.mono (fun j=>by unfold room; omega),Fast.input.right.left⟩

private theorem widthFast : Num environment room Job.width :=
  ⟨Small.scale.mono (fun j=>(BitYSparse.self_size _).trans (by unfold room; omega)),Fast.input.right.right⟩

private theorem endFast : Num environment room (fun j=>lastTicket j.start j.source) :=
  startFast.add labelsFast

private theorem sourceBits : Fast environment room (fun j=>cells (TreeIO.tape j.source.archive.tree)) := by
  have h : Fast environment room (fun j=>j.source.archive.tree) := Fast.input.left.right
  obtain ⟨p,g,pg,hp⟩ := h
  refine ⟨T.app (.literal (.pair TreeIO.write .nil)) (p.mk (.literal .nil)),
    fun j=>g j+40*TreeIO.width j.source.archive.tree+5,
    (pg.add ((Small.const 40).mul (Small.scale.mono (fun j=>by unfold room; omega)))).add (.const 5),?_⟩
  intro j z
  have ran := TreeIO.writes j.source.archive.tree [] .nil
  rw [List.append_nil] at ran
  simp only [TreeIO.tape,Walk.cells_bits]
  exact (Within.app Within.literal ((hp j z).mk Within.literal) ran).mono (by omega)

theorem emitter : Emits input context room output endContext := by
  have start := Packing.low_fast endFast widthFast
    (Small.scale.mono (fun j=>by unfold room; omega)) Job.fits
  have tail := Packing.cons .sep (Packing.append (a:=fun j : Job=>TreeIO.tape j.source.archive.tree)
    (Small.scale.mono (fun j=>by rw [TreeIO.tape_len]; unfold room; omega))
    sourceBits (Fast.const (cells [.last])))
  have key := Packing.rev_append (a:=fun j : Job=>bits (low (lastTicket j.start j.source) j.width))
    (Small.scale.mono (fun j=>by simp [bits,low]; unfold room; omega)) start tail
  have full := Packing.cons .mark key
  have native : Fast environment room (fun j=>cells (output j)) := by
    apply full.output_eq
    intro j
    simp [output,fence,BitTape.ready,BitTape.stage,BitTape.pack,high,TreeIO.tape,digits,bits]
  exact native.pair (endFast.fast.pair widthFast.fast)

def block := Walk.block emitter.code

theorem one (j : Job) (M : ℕ) (next prior : List Cell)
    (fit : room j≤M) (data : TreeIO.width (input j)≤M)
    (ctx : TreeIO.width (context j)≤M) (after : TreeIO.width (endContext j)≤M)
    (out : (output j).length≤M) :
    (Walk.once emitter.code).Exec (Walk.place (segment (input j)++next) (context j) prior)
      (Walk.place next (endContext j) ((output j).reverse++prior)) (Walk.unit emitter.code (emitter.fee M)) :=
  Walk.once_run (emitter.step j fit data ctx after out) next prior

def boundedJobs (w : ℕ) : (start : ℕ)→(rs : List Request)→start+span rs<2^w→List Job
  | _,[],_=>[]
  | i,r::rs,h=>
    have next : lastTicket i r+span rs<2^w := by
      simpa only [span,lastTicket,List.map_cons,List.sum_cons,Nat.add_assoc] using h
    ⟨r,i,w,(Nat.le_add_right _ _).trans_lt next⟩ :: boundedJobs w (lastTicket i r) rs next

theorem reached (w start M : ℕ) (rs : List Request) (fit : start+span rs<2^w)
    (bounds : ∀ j∈boundedJobs w start rs fit, room j≤M ∧ TreeIO.width (input j)≤M ∧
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
    simpa only [input,j,context,endContext,output,batch,fences,BitTape.output,BitTape.block,BitTape.ready,List.flatMap_cons,
      List.length_cons,span,List.map_cons,List.sum_cons,lastTicket,Nat.add_assoc] using ran

end NarrowSourceRepliesFencesCm

#print axioms NarrowSourceRepliesFencesCm.reached
