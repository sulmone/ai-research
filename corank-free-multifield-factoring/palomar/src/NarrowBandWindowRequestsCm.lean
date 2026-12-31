/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandDemandTargetMountCm
public import BitTapeLookupTickets
public import BitTapePackFast
import all BitTapeLookupTickets
import all BitTapePackFast
import all CompactSourceTemplateCm

public section

/-! Translate chronological window frames to the actual Brown lookup
request wire. Each call reads one window and advances its ticket. -/
noncomputable section
namespace NarrowBandWindowRequestsCm

open BitTape BitXCode BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open CompactSourceTemplateCm (Window)
open BandDemandTargetMountCm (keys)

set_option maxRecDepth 35000
set_option maxHeartbeats 5400000

structure Job where
  target : Window
  index : ℕ
  width : ℕ
  primeFit : target.prime < 2^width
  indexFit : index < 2^width

@[expose] def input (j : Job) := j.target.tree
@[expose] def context (w i : ℕ) : T := .pair (num i) (num w)
def env (j : Job) := T.pair (input j) (context j.width j.index)
def room (j : Job) := j.target.prime.size+j.index.size+j.width+32
def output (j : Job) := Lookup.requests j.width [(j.target.prime,j.index)]

private theorem prime : Num env room (fun j=>j.target.prime) :=
  ⟨Small.scale.mono (fun j=>by unfold room; omega),Fast.input.left.left⟩

private theorem index : Num env room Job.index :=
  ⟨Small.scale.mono (fun j=>by unfold room; omega),Fast.input.right.left⟩

private theorem width : Num env room Job.width :=
  ⟨Small.scale.mono (fun j=>(BitYSparse.self_size _).trans (by unfold room; omega)),Fast.input.right.right⟩

private theorem emitter : Emits input (fun j=>context j.width j.index) room output
    (fun j=>context j.width (j.index+1)) := by
  have primeBits := Packing.low_fast prime width
    (Small.scale.mono (fun j=>by unfold room; omega)) Job.primeFit
  have indexBits := Packing.low_fast index width
    (Small.scale.mono (fun j=>by unfold room; omega)) Job.indexFit
  have bound : Small room (fun j : Job=>(bits (low j.index j.width)).length) := by
    simpa only [bits,low,List.length_map,digits_length] using
      (Small.scale.mono (fun j : Job=>show j.width≤room j by unfold room; omega))
  have suffix := Packing.append bound indexBits (Fast.const (cells [.last]))
  have boundKey : Small room (fun j : Job=>(bits (low j.target.prime j.width)).length) := by
    simpa only [bits,low,List.length_map,digits_length] using
      (Small.scale.mono (fun j : Job=>show j.width≤room j by unfold room; omega))
  have full := Packing.append boundKey primeBits (Packing.cons .mark (Packing.cons .sep suffix))
  have payload : Fast env room (fun j=>cells (output j)) := by
    apply full.output_eq
    intro j
    simp [output,Lookup.requests,Sparse.payloads,BitTape.input,BitTape.block,BitTape.stage,BitTape.pack,high,low,digits,bits]
  exact payload.pair ((index.add (.const 1)).fast.pair width.fast)

def block := Walk.block emitter.code
def price (M n : ℕ) := Walk.price emitter.code (emitter.fee M) n

def jobs (w : ℕ) : (i : ℕ) → (ts : List Window) →
    i+ts.length≤2^w → (∀ t∈ts,t.prime<2^w) → List Job
  | _,[],_,_ => []
  | i,t::ts,fit,keys =>
    have next : i+1+ts.length≤2^w := by simp only [List.length_cons] at fit; omega
    ⟨t,i,w,keys t List.mem_cons_self,by omega⟩ ::
      jobs w (i+1) ts next (fun t h=>keys t (List.mem_cons_of_mem _ h))

theorem reached (w i M : ℕ) (ts : List Window)
    (fit : i+ts.length≤2^w) (keysFit : ∀ t∈ts,t.prime<2^w)
    (bounds : ∀ j∈jobs w i ts fit keysFit, room j≤M ∧ TreeIO.width (input j)≤M ∧
      TreeIO.width (context w j.index)≤M ∧ TreeIO.width (context w (j.index+1))≤M ∧ (output j).length≤M) :
    block.Exec (Walk.place (batch Window.tree ts) (context w i) [])
      (Walk.place (Lookup.requests w ((ts.map Window.prime).zipIdx i)) (context w (i+ts.length)) [])
      (price M ts.length) := by
  apply Walk.Rounds.exec
  induction ts generalizing i with
  | nil => exact .stop _
  | cons t ts ih =>
    have next : i+1+ts.length≤2^w := by simp only [List.length_cons] at fit; omega
    let j : Job := ⟨t,i,w,keysFit t List.mem_cons_self,by omega⟩
    have fitting := bounds j List.mem_cons_self
    have a := emitter.step j fitting.1 fitting.2.1 fitting.2.2.1 fitting.2.2.2.1 fitting.2.2.2.2
    have b := ih (i+1) next (fun t h=>keysFit t (List.mem_cons_of_mem _ h))
      (fun k h=>bounds k (List.mem_cons_of_mem _ h))
    simpa only [input,output,j,Lookup.requests,List.zipIdx_cons,Sparse.payloads,List.map_cons,
      BitTape.input,BitTape.block,List.flatMap_cons,List.length_cons,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc,batch,List.map_nil,List.flatMap_nil,List.nil_append,List.append_nil] using Walk.Rounds.step a b

theorem window_keys (band : Window) (ps : List ℕ) :
    (BandTargetWindowFramesCm.windows band ps).map Window.prime=ps := by
  simp only [BandTargetWindowFramesCm.windows,List.map_map]
  exact List.map_id _

theorem demand_fits (requests : List (List ℕ)) :
    (keys requests).length < 2^(AnchorBandBody.codeWidth requests) ∧
      ∀ p∈keys requests,p<2^(AnchorBandBody.codeWidth requests) := by
  have n := Rank.order_le (Emit.fits requests)
  rw [Rank.order,Emit.pairs_snd] at n
  have fit := Emit.room requests
  change (keys requests).length≤(Emit.pairs requests 0).length at n
  change requests.length+(Emit.pairs requests 0).length<2^(AnchorBandBody.codeWidth requests) at fit
  exact ⟨by omega,Demand.Dictionary.keys_fit requests⟩

end NarrowBandWindowRequestsCm

#print axioms NarrowBandWindowRequestsCm.reached
#print axioms NarrowBandWindowRequestsCm.demand_fits
