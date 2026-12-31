/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowIndexedSourcePlanCm
public import Wave3GCompactProbeMount
public import BitTapeTreeCubic
import all BitTapeTreeCubic

@[expose] public section

/-! The complete compact book and raw accepted archive have the field
count rate. Their repeated remapping costs a cubic per indexed call;
they are never treated as one subexponential field record. -/
noncomputable section
namespace NarrowAggregateFieldWidthCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width tape)
open CompactSourcePlanCm (prepareFee decodeFee archivePort headerPort bookPort)
open CompactIndexedArchivePlanCm (indexWindow scanPrice)
open CompactSourceTemplateCm (Window Field visits)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

variable {X : ℕ → Type}

theorem archived_length (rows : List T) (bound : ℕ) (fits : ∀ y∈rows,width y ≤ bound) :
    (FieldArchiveDecodeCm.archive (rows.map fun y=>.pair y .nil)).length ≤ rows.length*(bound+2) := by
  induction rows with
  | nil=>simp [FieldArchiveDecodeCm.archive]
  | cons y ys ih=>
    have first := fits y List.mem_cons_self
    have rest := ih (fun a h=>fits a (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,FieldArchiveDecodeCm.archive,List.flatMap_cons,List.length_append,TreeIO.tape_len,
      TreeIO.pair_width,TreeIO.nil_width,List.length_cons,Nat.succ_mul] at rest ⊢
    omega

theorem decoded_length (xs : List T) :
    width (FieldArchiveDecodeCm.listTree xs)=(FieldArchiveDecodeCm.archive xs).length+xs.length+1 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change width (.pair x (FieldArchiveDecodeCm.listTree xs))=
      (FieldArchiveDecodeCm.archive (x::xs)).length+(x::xs).length+1
    simp only [TreeIO.pair_width,FieldArchiveDecodeCm.archive,List.flatMap_cons,List.length_append,
      TreeIO.tape_len,List.length_cons] at ih ⊢
    omega

theorem archive_rates {η : ℝ} (rows : ∀ N,X N→List T) (bound : Cost X)
    (count : Rate η (fun N x=>(rows N x).length)) (room : Rate 0 bound)
    (frames : ∀ᶠ N : ℕ in atTop,∀ x,∀ y∈rows N x,width y ≤ bound N x) :
    Rate η (fun N x=>(FieldArchiveDecodeCm.archive ((rows N x).map fun y=>.pair y .nil)).length) ∧
    Rate η (fun N x=>width (FieldArchiveDecodeCm.listTree ((rows N x).map fun y=>.pair y .nil))) := by
  have archive := (count.right (room.add (Rate.c 2))).mono
    (frames.mono fun N bounded x=>archived_length (rows N x) (bound N x) (bounded x))
  refine ⟨archive,?_⟩
  simpa only [decoded_length,List.length_map] using (archive.add count).add ((Rate.c 1).widen count.sign)

theorem book_rate {η : ℝ} (fields : Cost X) (count : Rate η fields) :
    Rate η (fun N x=>Wave3GCompactProbeMount.limitWidth N (fields N x)) := by
  let c := Rate.c (X:=X)
  have key := ((((Rate.bits (X:=X)).pow 7).pow 8).add (c 1))
  have digit := ((c 8).left key).add (c 7)
  have span := (((Rate.bits (X:=X)).pow 8).left (((c (width BitTape.Probe.Cache.dispatch)).add digit).add (c 2))).add (c 1)
  have bankWidth := (count.right (((c (width BitTape.Probe.Cache.dispatch)).add span).add (c 2))).add ((c 1).widen count.sign)
  have header := (((c (width BitTape.Probe.Cache.choose)).add span).widen count.sign).add bankWidth
  exact (header.add ((c 2).widen count.sign)).add ((c 4).widen count.sign)

theorem resident_book_rate {η : ℝ} (fields : Cost X) (book : ∀ N,X N→T) (count : Rate η fields)
    (actual : ∀ᶠ N : ℕ in atTop,∀ x,width (book N x) ≤ Wave3GCompactProbeMount.limitWidth N (fields N x)) :
    Rate η (fun N x=>width (book N x)) := (book_rate fields count).mono actual

private theorem slot_cost (i : ℕ) : CompactProbeSlotGuardCm.walkPrice i ≤ i*(15*i.size+80)+30 := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have mono : i.size ≤ (i+1).size := Nat.size_le_size (Nat.le_succ i)
    have later : i*(15*i.size+80) ≤ i*(15*(i+1).size+80) :=
      Nat.mul_le_mul_left i (by omega)
    have step : (i+1)*(15*(i+1).size+80) = i*(15*(i+1).size+80) + (15*(i+1).size+80) := by
      rw [Nat.succ_mul]
    have extra : 15*(i+1).size+80 ≤ 15*(i+1).size+80 := le_rfl
    rw [CompactProbeSlotGuardCm.walkPrice]
    omega

def projectVisits (rows cap i : ℕ) (field : Field) :=
  scanPrice rows cap i+2*BitYProbeCount.access i+100+visits field

theorem visits_rate {η : ℝ} (rows cap i : Cost X) (field : ∀ N,X N→Field)
    (rowCount : Rate η rows) (capCount : Rate η cap) (ordinal : Rate η i)
    (templateFee : Rate 0 (fun N x=>visits (field N x))) : Rate η (fun N x=>projectVisits (rows N x) (cap N x) (i N x) (field N x)) := by
  let c (n : ℕ) := (Rate.c (X:=X) n).widen rowCount.sign
  have access : Rate η (fun N x=>BitYProbeCount.access (i N x)) := ordinal.right (((Rate.c 15).left ordinal.size).add (Rate.c 30))
  have slot : Rate η (fun N x=>CompactProbeSlotGuardCm.walkPrice (i N x)) :=
    ((ordinal.right (((Rate.c 15).left ordinal.size).add (Rate.c 80))).add (c 30)).mono
      (Eventually.of_forall fun N x=>slot_cost (i N x))
  have scan := rowCount.right (((Rate.c 15).left capCount.size).add (Rate.c 75))
  have paid := (((scan.add ((Rate.c 3).left access)).add slot).add (((Rate.c 53).left ordinal.size).widen rowCount.sign)).add
    ((templateFee.widen rowCount.sign).add (c 870))
  apply paid.mono
  exact Eventually.of_forall fun N x=>by
    unfold projectVisits scanPrice CompactProbeSlotGuardCm.fee AcceptedFieldArchiveCm.lapFee
    omega

theorem indexed_eval_rate {η : ℝ} (program : T) (input output : ∀ N,X N→T) (visits : Cost X)
    (widthIn : Rate η (fun N x=>width (input N x))) (widthOut : Rate η (fun N x=>width (output N x)))
    (time : Rate η visits) (accepted : ∀ N,X N→Bool) :
    Rate (3*η) (fun N x=>TreeIO.bill program (input N x) (output N x) (accepted N x) (visits N x)) := by
  have area : Rate η (fun N x=>TreeIO.visits (input N x) (output N x) (visits N x)) :=
    ((((Rate.c 40).left widthIn).add ((Rate.c 40).left widthOut)).add time).add ((Rate.c 40).widen time.sign)
  have cubic := TreeIO.cubic_rate program area
  rw [show η+(η+η)=3*η by ring] at cubic
  exact cubic.mono (Eventually.of_forall fun N x=>TreeIO.cubic_bound _ _ _ _ _ _ le_rfl)

theorem budget {η B : ℝ} (targets fields localCost : Cost X) (work : Cost X)
    (demand : Rate B targets) (accepted : Rate η fields) (ordinal : Rate (3*η) localCost)
    (paid : ∀ᶠ N : ℕ in atTop,∀ x,work N x ≤ targets N x*(fields N x*localCost N x)) :
    Rate (B+4*η) work := by
  have envelope := demand.mul (accepted.mul ordinal)
  rw [show η+3*η=4*η by ring] at envelope
  exact envelope.mono paid

end NarrowAggregateFieldWidthCm

#print axioms NarrowAggregateFieldWidthCm.archive_rates
#print axioms NarrowAggregateFieldWidthCm.book_rate
#print axioms NarrowAggregateFieldWidthCm.indexed_eval_rate
#print axioms NarrowAggregateFieldWidthCm.budget
