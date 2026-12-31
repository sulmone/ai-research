/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandPairSupplyCm
public import NarrowBandTargetDenseCm

public section

/-! Use the actual ticketed lookup output as the densifier input and
retain the original band carrier alongside the dense pair stream. -/
noncomputable section
namespace NarrowBandTargetDenseMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item archive)
open NarrowBandTargetRowsCm (Job rows)
open NarrowBandTargetLookupCm (first replies)
open NarrowBandTargetDenseCm (fences sparse stream)

set_option maxRecDepth 36000
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 100000

@[expose] def slots (items : List Item) (targets : List ℕ) : List (Option T) :=
  targets.map (fun p=>(first p items).map Item.reply)

private theorem numbered (items : List Item) (targets : List ℕ) (i : ℕ) :
    sparse i (slots items targets) = (targets.zipIdx i).filterMap
      (fun t=>(first t.1 items).map (fun s=>(t.2,TreeIO.word s.reply))) := by
  induction targets generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [slots,List.map_cons,sparse,List.zipIdx_cons,List.filterMap_cons]
    rw [←ih]
    cases h : first p items <;> rfl

theorem ticketStream (w : ℕ) (items : List Item) (targets : List ℕ) :
    sparse 0 (slots items targets)=replies w items targets :=
  (numbered items targets 0).trans (NarrowBandTargetLookupCm.exact_replies w items targets).symm

@[expose] def targetFences (w : ℕ) (targets : List ℕ) :=
  BitTape.output w (fences 0 (targets.map (fun _=>none)))

private theorem sameFences (items : List Item) (targets : List ℕ) (i : ℕ) :
    fences i (slots items targets)=fences i (targets.map (fun _=>none)) := by
  induction targets generalizing i with
  | nil => rfl
  | cons p ps ih =>
    simp only [slots,List.map_cons,fences]
    exact congrArg (List.cons (i+1,[])) (ih (i+1))

abbrev Supply := NarrowBandPairSupplyCm.Tape
abbrev Dense := NarrowBandTargetDenseCm.Tape
abbrev Tape := Supply ⊕ Dense

@[expose] def bank (supply : Store Supply Cell) (dense : Store Dense Cell) : Store Tape Cell := Sum.elim supply dense
@[expose] def resultAt : Tape := .inr NarrowBandTargetDenseCm.resultAt

private def group := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def fillPort (p : Dense) : Tape :=
  if p=NarrowBandTargetDenseCm.hitsAt then .inl NarrowBandPairSupplyCm.resultAt else .inr p
private def fill := injection fillPort (by intro a b h; unfold fillPort at h; split_ifs at h <;> simp_all)
def block := (group.subcall NarrowBandPairSupplyCm.block).seq (fill.subcall NarrowBandTargetDenseCm.block)

@[expose] def drained (supply : Store Supply Cell) : Store Supply Cell :=
  fun p=>if p=NarrowBandPairSupplyCm.resultAt then [] else supply p

@[expose] def standby (w : ℕ) (targets : List ℕ) : Store Dense Cell :=
  NarrowBandTargetDenseCm.bank (targetFences w targets) [] [] [] [] [] []

@[expose] def start (bulk : Store NarrowBandPairSupplyCm.Bulk Cell) (w : ℕ) (targets : List ℕ) : Store Tape Cell :=
  bank (NarrowBandPairSupplyCm.start bulk w targets) (standby w targets)

@[expose] def done (bulk : Store NarrowBandPairSupplyCm.Bulk Cell) (w : ℕ) (items : List Item) (targets : List ℕ)
    : Store Tape Cell :=
  bank (drained (NarrowBandPairSupplyCm.done bulk w items targets)) (NarrowBandTargetDenseCm.done (slots items targets))

@[expose] def price (w b M : ℕ) (items : List Item) (targets : List ℕ) :=
  NarrowBandPairSupplyCm.price w b M items targets+1+NarrowBandTargetDenseCm.price w b (slots items targets)

private theorem absent (p : Tape) (off : fill.fromSlot p=none) (i : Dense) (here : fillPort i=p) : False := by
  rw [fill.forward i p (congrArg some here)] at off
  cases off

theorem reached (bulk : Store NarrowBandPairSupplyCm.Bulk Cell) (w b M : ℕ)
    (jobs : List Job) (targets : List ℕ)
    (actual : bulk BulkMatchedOrdinaryCm.resultAt=(archive (jobs.map Job.item)).reverse)
    (fit : ∀ j∈jobs, j.width=w ∧ NarrowBandTargetRowsCm.room j≤M ∧ TreeIO.width (NarrowBandTargetRowsCm.input j)≤M ∧
      TreeIO.width (NarrowBandTargetRowsCm.context j)≤M ∧ (NarrowBandTargetRowsCm.output j).length≤M)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length<2^w)
    (entryFit : ∀ r∈rows (jobs.map Job.item),r.1<2^w ∧ r.2.length≤b)
    (denseFit : ∀ t∈slots (jobs.map Job.item) targets,TreeIO.width (t.getD .nil)≤b) :
    block.Exec (start bulk w targets) (done bulk w (jobs.map Job.item) targets)
      (price w b M (jobs.map Job.item) targets) := by
  let items := jobs.map Job.item
  let grouped := NarrowBandPairSupplyCm.done bulk w items targets
  let mid := bank grouped (standby w targets)
  have selected := group.subrun
    (NarrowBandPairSupplyCm.reached bulk w b M jobs targets actual fit queryFit count.le entryFit)
    (m:=start bulk w targets) (s:=mid) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · rw [group.forward i (.inl i) rfl] at h
        cases h
      · rfl)
  have count' : 0+(slots items targets).length<2^w := by simpa only [slots,List.length_map,Nat.zero_add] using count
  have dense := NarrowBandTargetDenseCm.reached w 0 b (slots items targets) count' denseFit
  have wire : grouped NarrowBandPairSupplyCm.resultAt=
      BitTape.output w (sparse 0 (slots items targets)) := by
    rw [ticketStream]
    exact NarrowBandPairSupplyCm.result bulk w items targets
  have fenceWire : targetFences w targets=BitTape.output w (fences 0 (slots items targets)) := by
    rw [sameFences]
    rfl
  have normalized := fill.subrun dense (m:=mid) (s:=done bulk w items targets)
    (by
      rintro ((p|b)|b)
      · cases p with
        | values => exact wire.symm
        | edges => exact fenceWire.symm
        | oldEdges | oldValues | buffer | result => rfl
      · cases b <;> rfl
      · cases b <;> rfl)
    (by
      rintro ((p|b)|b)
      · cases p <;> rfl
      · cases b <;> rfl
      · cases b <;> rfl)
    (by
      rintro (s|d) outside
      · by_cases h : s=NarrowBandPairSupplyCm.resultAt
        · subst s
          exact (absent _ outside NarrowBandTargetDenseCm.hitsAt (by simp [fillPort])).elim
        · simp [mid,done,bank,drained,grouped,h]
      · by_cases h : d=NarrowBandTargetDenseCm.hitsAt
        · subst d
          rfl
        · exact (absent _ outside d (by simp [fillPort,h])).elim)
  simpa only [block,price,items,Nat.add_assoc] using selected.seq normalized

theorem result (bulk : Store NarrowBandPairSupplyCm.Bulk Cell) (w : ℕ) (items : List Item) (targets : List ℕ) :
    done bulk w items targets resultAt=stream (slots items targets) := by rfl

end NarrowBandTargetDenseMountCm

#print axioms NarrowBandTargetDenseMountCm.ticketStream
#print axioms NarrowBandTargetDenseMountCm.reached
#print axioms NarrowBandTargetDenseMountCm.result
