/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetDenseMountCm
import all NarrowBandTargetRowsCm

public section

/-! Run the bulk dictionary once on the complete band and feed its
reached pair log through one target lookup and densification. -/
noncomputable section
namespace NarrowBandPairSupplyJoinedCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item archive)
open NarrowBandTargetRowsCm (Job rows)
open NarrowBandTargetDenseMountCm (Tape slots)

set_option maxRecDepth 36500
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 100000

private def bulkLink := injection (fun p : BulkMatchedOrdinaryCm.Tape=>(.inl (.inl p) : Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))

def block := (bulkLink.subcall BulkMatchedOrdinaryCm.block).seq NarrowBandTargetDenseMountCm.block

theorem joined {before after : Store BulkMatchedOrdinaryCm.Tape Cell} {bulkFee : ℕ}
    (bulk : BulkMatchedOrdinaryCm.block.Exec before after bulkFee)
    (w b M : ℕ) (jobs : List Job) (targets : List ℕ)
    (actual : after BulkMatchedOrdinaryCm.resultAt=(archive (jobs.map Job.item)).reverse)
    (fit : ∀ j∈jobs, j.width=w ∧ NarrowBandTargetRowsCm.room j≤M ∧ TreeIO.width (NarrowBandTargetRowsCm.input j)≤M ∧
      TreeIO.width (NarrowBandTargetRowsCm.context j)≤M ∧ (NarrowBandTargetRowsCm.output j).length≤M)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length<2^w)
    (entryFit : ∀ r∈rows (jobs.map Job.item),r.1<2^w ∧ r.2.length≤b)
    (denseFit : ∀ t∈slots (jobs.map Job.item) targets,TreeIO.width (t.getD .nil)≤b) :
    block.Exec (NarrowBandTargetDenseMountCm.start before w targets)
      (NarrowBandTargetDenseMountCm.done after w (jobs.map Job.item) targets)
      (bulkFee+1+NarrowBandTargetDenseMountCm.price w b M (jobs.map Job.item) targets) := by
  have produced := bulkLink.subrun bulk
    (m:=NarrowBandTargetDenseMountCm.start before w targets)
    (s:=NarrowBandTargetDenseMountCm.start after w targets)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ((p|p)|p) off
      · rw [bulkLink.forward p (.inl (.inl p)) rfl] at off
        cases off
      · rfl
      · rfl)
  have targetsReady := NarrowBandTargetDenseMountCm.reached after w b M jobs targets
    actual fit queryFit count entryFit denseFit
  simpa only [block,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using produced.seq targetsReady

theorem framed (after : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (items : List Item) (targets : List ℕ) :
    NarrowBandTargetDenseMountCm.done after w items targets NarrowBandTargetDenseMountCm.resultAt =
      batch id ((slots items targets).map (fun t=>t.getD .nil)) := by
  simp only [NarrowBandTargetDenseMountCm.result,NarrowBandTargetDenseCm.stream,batch,List.flatMap_map,id_eq]

/-- Charge the new grouping phase by item count and target count with
the actual record, numeric and payload bounds left visible. -/
theorem linear (w b M : ℕ) (items : List Item) (targets : List ℕ)
    (sourceWidth : ∀ i∈items, TreeIO.width i.reply≤M)
    (tableWidth : ∀ r∈rows items,r.2.length≤b)
    (denseWidth : ∀ t∈slots items targets,TreeIO.width (t.getD .nil)≤b) :
    NarrowBandTargetDenseMountCm.price w b M items targets ≤
      items.length*(M+1)+3+NarrowBandTargetRowsCm.price M items.length+
      (w*(3*(items.length*(w+b+3))+3)+2+Lookup.price w b targets.length items.length)+1+
      (targets.length*(BulkMatchedSelectCm.fee w b 1+BulkMatchedPayloadCm.fee false w []+8+b+2)+
        1+1+(targets.length*(b+1)+1)) := by
  have raw := Packing.batch_length Item.reply items sourceWidth
  have lengthRows : (rows items).length ≤ items.length := List.length_filterMap_le _ _
  have encoded (rs : List Row) (each : ∀ r∈rs,r.2.length≤b) :
      (BitTape.input w rs).length ≤ rs.length*(w+b+3) := by
    induction rs with
    | nil => simp [BitTape.input,BitTape.block]
    | cons r rs ih =>
      have head := each r List.mem_cons_self
      have tail := ih (fun s h=>each s (List.mem_cons_of_mem _ h))
      simp only [BitTape.input,BitTape.block,List.flatMap_cons,List.length_append,
        BitTape.length_stage,List.length_cons,Nat.succ_mul] at tail ⊢
      omega
  have cells := (encoded (rows items) tableWidth).trans (Nat.mul_le_mul_right (w+b+3) lengthRows)
  have passes := Nat.mul_le_mul_left w (Nat.add_le_add_right (Nat.mul_le_mul_left 3 cells) 3)
  have compareCount := Nat.mul_le_mul_right (10*(w+b)+30)
    (Nat.add_le_add_right (Nat.add_le_add_left lengthRows targets.length) 1)
  have lookupBound : Lookup.price w b targets.length (rows items).length ≤ Lookup.price w b targets.length items.length := by
    unfold Lookup.price
    omega
  have dense := Packing.batch_length (fun t : Option T=>t.getD .nil) (slots items targets) denseWidth
  have targetCount : (slots items targets).length=targets.length := by simp only [NarrowBandTargetDenseMountCm.slots,List.length_map]
  unfold NarrowBandTargetDenseMountCm.price NarrowBandPairSupplyCm.price NarrowBandTargetDenseCm.price
    NarrowBandTargetLookupCm.price NarrowBandTargetDenseCm.stream
  rw [targetCount]
  rw [targetCount] at dense
  change (archive items).length ≤ items.length*(M+1) at raw
  omega

end NarrowBandPairSupplyJoinedCm

#print axioms NarrowBandPairSupplyJoinedCm.joined
#print axioms NarrowBandPairSupplyJoinedCm.framed
#print axioms NarrowBandPairSupplyJoinedCm.linear
