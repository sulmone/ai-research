/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandWindowRequestMountCm
import all CorrectedBandTargetQueueCm
import all NarrowBandWindowRequestsCm

public section

/-! Compose the actual history window materializer with the physical
target request emitter without rereading the demand dictionary. -/
noncomputable section
namespace NarrowBandHistoryRequestCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open CompactSourceTemplateCm (Window)
open BandTargetWindowFramesCm (windows suffix)
open BandDemandTargetMountCm (keys)
open NarrowBandWindowRequestsCm (jobs context)
open NarrowBandWindowRequestMountCm
  (History Pair Tape bank start request pending windowAt widthAt bandTargets bandWidth)

set_option maxRecDepth 37500
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 100000

private def historyLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

def block := (historyLink.subcall HistoryBandTargetsCm.block).seq NarrowBandWindowRequestMountCm.block

@[expose] def queue (band : Window) (requests : List (List ℕ)) (c : Store BandDemandTargetMountCm.Cascade Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (indices : List ℕ) (ledger : List Cell) :
    Store BandDemandTargetMountCm.Port Cell :=
  BandDemandTargetMountCm.bank c
    (CorrectedBandTargetQueueCm.input s indices (windows band (keys requests)) ledger) (suffix band) [] []

@[expose] def fits (band : Window) (requests : List (List ℕ)) (M : ℕ) : Prop :=
  let w := AnchorBandBody.codeWidth requests
  let ts := windows band (keys requests)
  let width := NarrowBandWindowRequestsCm.demand_fits requests
  let count : 0+ts.length≤2^w := by simpa only [ts,w,windows,List.length_map,Nat.zero_add] using width.1.le
  let keysFit : ∀ t∈ts,t.prime<2^w := by
    intro t ht
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp ht
    exact width.2 p mem
  ∀ j∈jobs w 0 ts count keysFit,
    NarrowBandWindowRequestsCm.room j≤M ∧ TreeIO.width (NarrowBandWindowRequestsCm.input j)≤M ∧
    TreeIO.width (context w j.index)≤M ∧ TreeIO.width (context w (j.index+1))≤M ∧
    (NarrowBandWindowRequestsCm.output j).length≤M

theorem reached (before reachedSurvey : Store History Cell) (bulk : Store BulkMatchedOrdinaryCm.Tape Cell)
    (band : Window) (requests : List (List ℕ)) (c : Store BandDemandTargetMountCm.Cascade Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (indices : List ℕ) (ledger : List Cell) (M paid : ℕ)
    (physical : HistoryBandTargetsCm.block.Exec before
      (HistoryBandTargetsCm.withQueue reachedSurvey (queue band requests c s indices ledger)) paid)
    (mountedWidth : c CascadeTerminalWireCm.resultWidth=TreeIO.tape (num (AnchorBandBody.codeWidth requests)))
    (bounds : fits band requests M) :
    let w := AnchorBandBody.codeWidth requests
    let ps := keys requests
    let state := pending bulk w ps
    let reachedHistory := HistoryBandTargetsCm.withQueue reachedSurvey (queue band requests c s indices ledger)
    block.Exec (start before (request state []))
      (bank reachedHistory state (Walk.place [] (context w ps.length) []))
      (paid+1+NarrowBandWindowRequestMountCm.price w M (windows band ps)) := by
  intro w ps state reachedHistory
  have history := historyLink.subrun physical
    (m:=start before (request state [])) (s:=start reachedHistory (request state []))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|_) off
      · rw [historyLink.forward p (.inl p) rfl] at off
        cases off
      · rfl)
  have ports := NarrowBandWindowRequestMountCm.exact_history reachedSurvey (queue band requests c s indices ledger)
  have windowsActual : reachedHistory windowAt=CorrectedBandTargetQueueCm.queue (windows band ps) := ports.1
  have widthActual : reachedHistory widthAt=TreeIO.tape (num w) := ports.2.trans mountedWidth
  have mounted := NarrowBandWindowRequestMountCm.demand reachedHistory bulk band requests M
    windowsActual widthActual bounds
  simpa only [block,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using history.seq mounted

theorem affine (w M frameWidth : ℕ) (ts : List Window)
    (fit : ∀ t∈ts,TreeIO.width t.tree≤frameWidth) :
    NarrowBandWindowRequestMountCm.price w M ts ≤
      3*(ts.length*(frameWidth+1))+4+1+3*(TreeIO.tape (num w)).length+4+1+3+1+
        NarrowBandWindowRequestsCm.price M ts.length+1+4*(ts.length*(2*w+3))+7 := by
  have source := Packing.batch_length Window.tree ts fit
  have sourceCount := Nat.mul_le_mul_left 3 source
  unfold NarrowBandWindowRequestMountCm.price CorrectedBandTargetQueueCm.queue
  rw [Lookup.requests_length,List.length_zipIdx,List.length_map]
  omega

end NarrowBandHistoryRequestCm

#print axioms NarrowBandHistoryRequestCm.reached
#print axioms NarrowBandHistoryRequestCm.affine
