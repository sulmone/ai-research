/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandWindowRequestsCm
public import HistoryBandTargetsCm
public import NarrowBandPairSupplyReadyCm
import all CorrectedBandTargetQueueCm

public section

/-! Read the installed history windows and the same mounted numerical
width, leaving the originals available to the source producer. -/
noncomputable section
namespace NarrowBandWindowRequestMountCm

open BitTape BitXCode BitTape.Packing
open CompactSourceTemplateCm (Window)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)
open ExpandedRadixRecoveryCm (injection)
open NarrowBandWindowRequestsCm (context jobs)

set_option maxRecDepth 37000
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 100000

abbrev History := HistoryDemandLiveInputCm.Port
abbrev Pair := NarrowBandPairSupplyReadyCm.Tape
abbrev Tape := History ⊕ (Pair ⊕ Walk.Port)

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (history : Store History Cell) (pair : Store Pair Cell) (work : Store Walk.Port Cell) : Store Tape Cell :=
  Sum.elim history (Sum.elim pair work)

@[expose] def bandTargets : BandDemandTargetMountCm.Port := .inr (.inl (.inr .targets))
@[expose] def bandWidth : BandDemandTargetMountCm.Port := .inl CascadeTerminalWireCm.resultWidth

@[expose] def fromQueue (p : BandDemandTargetMountCm.Port) : History :=
  .inl (.inl (.inr (.inl (.inr (.inl p)))))

@[expose] def windowAt : History := fromQueue bandTargets
@[expose] def widthAt : History := fromQueue bandWidth
@[expose] def queryAt : Pair := .inl NarrowBandPairSupplyReadyCm.queryAt

@[expose] def request (pair : Store Pair Cell) (fresh : List Cell) : Store Pair Cell :=
  fun p=> if p=queryAt then fresh else pair p

@[expose] def start (history : Store History Cell) (pair : Store Pair Cell) : Store Tape Cell :=
  bank history pair (Walk.bank [] [] [] [] [])

@[expose] def done (history : Store History Cell) (pair : Store Pair Cell) (w : ℕ) (ps : List ℕ) : Store Tape Cell :=
  bank history (request pair (Lookup.requests w ps.zipIdx)) (Walk.place [] (context w ps.length) [])

private def windowCopy := Block.copy (.inl windowAt : Tape) (.inr (.inr .src)) (by nofun)
private def widthCopy := Block.copy (.inl widthAt : Tape) (.inr (.inr .ctx)) (by nofun)
private def moveResult := Block.move (.inr (.inr .src) : Tape) (.inr (.inl queryAt)) (by nofun)
private def pushContext (b : Bool) := Order.Control.one (fun (_ : View Tape Cell) p =>
  if p=(.inr (.inr .ctx) : Tape) then .push (.bit b) else .stay)
private def arm := (pushContext true).seq (pushContext false)
private def walk := injection (fun p : Walk.Port => (.inr (.inr p) : Tape)) (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))
def block := ((((windowCopy.seq widthCopy).seq arm).seq
  (walk.subcall NarrowBandWindowRequestsCm.block)).seq moveResult)

@[expose] def price (w M : ℕ) (ts : List Window) :=
  3*(CorrectedBandTargetQueueCm.queue ts).length+4+1+3*(TreeIO.tape (num w)).length+4+
    1+3+1+NarrowBandWindowRequestsCm.price M ts.length+1+
    4*(Lookup.requests w (ts.map Window.prime).zipIdx).length+7

theorem reached (history : Store History Cell) (pair : Store Pair Cell) (w M : ℕ) (ts : List Window)
    (readWindows : history windowAt=CorrectedBandTargetQueueCm.queue ts)
    (readWidth : history widthAt=TreeIO.tape (num w)) (blank : pair queryAt=[])
    (count : ts.length≤2^w) (keysFit : ∀ t∈ts,t.prime<2^w)
    (bounds : ∀ j∈jobs w 0 ts (by simpa only [Nat.zero_add] using count) keysFit,
      NarrowBandWindowRequestsCm.room j≤M ∧ TreeIO.width (NarrowBandWindowRequestsCm.input j)≤M ∧
      TreeIO.width (context w j.index)≤M ∧ TreeIO.width (context w (j.index+1))≤M ∧
      (NarrowBandWindowRequestsCm.output j).length≤M) :
    block.Exec (start history pair) (done history pair w (ts.map Window.prime)) (price w M ts) := by
  let src := CorrectedBandTargetQueueCm.queue ts
  let len := TreeIO.tape (num w)
  let ps := ts.map Window.prime
  let stage (rows ctx : List Cell) := bank history pair (Walk.bank rows ctx [] [] [])
  have a : windowCopy.Exec (start history pair) (stage src []) (3*src.length+4) := by
    apply Block.copy_exec
    · exact readWindows
    · rfl
    · rfl
    · rintro (_|(_|p)) outside
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (outside rfl).elim
  have b : widthCopy.Exec (stage src []) (stage src len) (3*len.length+4) := by
    apply Block.copy_exec
    · exact readWidth
    · rfl
    · rfl
    · rintro (_|(_|p)) outside
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (outside rfl).elim
  have push (x : Bool) (old : List Cell) :
      (pushContext x).Exec (stage src old) (stage src (.bit x::old)) 1 := by
    apply Order.Control.exec
    rintro (_|(_|p))
    · simp [stage,bank,Cmd.act]
    · simp [stage,bank,Cmd.act]
    · cases p <;> simp [stage,bank,Walk.bank,Cmd.act]
  have ctx : TreeIO.tape (context w 0)=.bit false::.bit true::len := rfl
  have armed : arm.Exec (stage src len) (stage src (TreeIO.tape (context w 0))) 3 := by
    rw [ctx]
    exact (push true len).seq (push false (.bit true::len))
  have ready := NarrowBandWindowRequestsCm.reached w 0 M ts (by simpa only [Nat.zero_add] using count) keysFit bounds
  let data := Lookup.requests w ps.zipIdx
  have length : 0+ts.length=ps.length := by simp [ps]
  rw [length] at ready
  have encode := walk.subrun ready (m:=stage src (TreeIO.tape (context w 0)))
    (s:=stage data (TreeIO.tape (context w ps.length)))
    (fun _=>rfl) (fun _=>rfl)
    (by
      rintro (p|(q|r)) off
      · rfl
      · rfl
      · rw [walk.forward r (.inr (.inr r)) rfl] at off
        cases off)
  have move : moveResult.Exec (stage data (TreeIO.tape (context w ps.length))) (done history pair w ps)
      (4*data.length+7) := by
    apply Block.move_exec
    · rfl
    · exact blank
    · rfl
    · change request pair data queryAt=data
      simp [request]
    · rintro (_|(p|r)) n m
      · rfl
      · by_cases eq : p=queryAt
        · subst p
          exact (m rfl).elim
        · simp [stage,done,bank,request,eq]
      · cases r <;> first | rfl | exact (n rfl).elim
  simpa only [block,price,src,len,ps,data,Nat.add_assoc] using (((a.seq b).seq armed).seq encode).seq move

@[expose] def pending (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (ps : List ℕ) : Store Pair Cell :=
  NarrowBandPairSupplyReadyCm.bank (NarrowBandPairSupplyReadyCm.pending bulk w ps)

theorem demand (history : Store History Cell) (bulk : Store BulkMatchedOrdinaryCm.Tape Cell)
    (band : Window) (requests : List (List ℕ)) (M : ℕ)
    (readWindows : history windowAt=CorrectedBandTargetQueueCm.queue (windows band (keys requests)))
    (readWidth : history widthAt=TreeIO.tape (num (AnchorBandBody.codeWidth requests)))
    (bounds : let w := AnchorBandBody.codeWidth requests
      let ts := windows band (keys requests)
      let fit := NarrowBandWindowRequestsCm.demand_fits requests
      let count : 0+ts.length≤2^w := by simpa only [ts,w,windows,List.length_map,Nat.zero_add] using fit.1.le
      let keysFit : ∀ t∈ts,t.prime<2^w := by
        intro t ht
        obtain ⟨p,member,rfl⟩ := List.mem_map.mp ht
        exact fit.2 p member
      ∀ j∈jobs w 0 ts count keysFit,
        NarrowBandWindowRequestsCm.room j≤M ∧ TreeIO.width (NarrowBandWindowRequestsCm.input j)≤M ∧
        TreeIO.width (context w j.index)≤M ∧ TreeIO.width (context w (j.index+1))≤M ∧
        (NarrowBandWindowRequestsCm.output j).length≤M) :
    let w := AnchorBandBody.codeWidth requests
    let ps := keys requests
    let pair := pending bulk w ps
    block.Exec (start history (request pair []))
      (bank history pair (Walk.place [] (context w ps.length) []))
      (price w M (windows band ps)) := by
  intro w ps pair
  let ts := windows band ps
  have fit := NarrowBandWindowRequestsCm.demand_fits requests
  have count : ts.length≤2^w := by simpa only [ts,w,ps,windows,List.length_map] using fit.1.le
  have keysFit : ∀ t∈ts,t.prime<2^w := by
    intro t ht
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp ht
    exact fit.2 p member
  have blank : request pair [] queryAt=[] := by simp [request]
  have ran := reached history (request pair []) w M ts readWindows readWidth blank count keysFit bounds
  rw [NarrowBandWindowRequestsCm.window_keys] at ran
  have restore : request (request pair []) (Lookup.requests w ps.zipIdx)=pair := by
    funext i
    by_cases same : i=queryAt
    · subst i
      have exactWire : pair queryAt=Lookup.requests w ps.zipIdx := rfl
      simp [request,exactWire]
    · simp [request,same]
  simp only [done,restore] at ran
  exact ran

theorem exact_history (m : Store History Cell) (q : Store BandDemandTargetMountCm.Port Cell) :
    HistoryBandTargetsCm.withQueue m q windowAt=q bandTargets ∧
    HistoryBandTargetsCm.withQueue m q widthAt=q bandWidth := ⟨rfl,rfl⟩

end NarrowBandWindowRequestMountCm

#print axioms NarrowBandWindowRequestMountCm.reached
#print axioms NarrowBandWindowRequestMountCm.demand
#print axioms NarrowBandWindowRequestMountCm.exact_history
