/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandPairSupplyJoinedCm
public import NarrowBandTargetFencesCm

public section

/-! The same live target request tape supplies the successor fences and
the ticketed lookup. The ordinary bulk dictionary is invoked once. -/
noncomputable section
namespace NarrowBandPairSupplyReadyCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item archive)
open NarrowBandTargetRowsCm (Job rows)
open NarrowBandTargetDenseMountCm (slots)

set_option maxRecDepth 37500
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 100000

abbrev Joined := NarrowBandTargetDenseMountCm.Tape
abbrev Fence := NarrowBandTargetFencesCm.Port
abbrev Tape := Joined ⊕ Fence

@[expose] def bank (main : Store Joined Cell) : Store Tape Cell := Sum.elim main (fun _=>[])

@[expose] def queryAt : Joined := .inl (.inr (.inr (.inl .edges)))
@[expose] def fenceAt : Joined := .inr NarrowBandTargetDenseCm.fenceAt
@[expose] def resultAt : Tape := .inl NarrowBandTargetDenseMountCm.resultAt

@[expose] def pending (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (targets : List ℕ) : Store Joined Cell :=
  NarrowBandTargetDenseMountCm.bank (NarrowBandPairSupplyCm.start bulk w targets)
    (NarrowBandTargetDenseCm.bank [] [] [] [] [] [] [])

private def preparePort : Fence→Tape
  | .requests=>.inl queryAt
  | .output=>.inl fenceAt
  | p=>.inr p

def prepare := injection preparePort (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)
private def joined := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
def block := (prepare.subcall NarrowBandTargetFencesCm.block).seq (joined.subcall NarrowBandPairSupplyJoinedCm.block)

private theorem unmapped (p : Tape) (absent : prepare.fromSlot p=none) (i : Fence)
    (on : preparePort i=p) : False := by
  rw [prepare.forward i p (congrArg some on)] at absent
  cases absent

theorem prepared (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (targets : List ℕ) :
    (prepare.subcall NarrowBandTargetFencesCm.block).Exec (bank (pending bulk w targets))
      (bank (NarrowBandTargetDenseMountCm.start bulk w targets))
      (NarrowBandTargetFencesCm.price w targets) := by
  apply prepare.subrun (NarrowBandTargetFencesCm.reached w targets)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|p) off
    · by_cases a : i=queryAt
      · subst i
        exact (unmapped _ off .requests rfl).elim
      · by_cases b : i=fenceAt
        · subst i
          exact (unmapped _ off .output rfl).elim
        · change pending bulk w targets i=NarrowBandTargetDenseMountCm.start bulk w targets i
          rcases i with i|((i|i)|b')
          · rfl
          · cases i <;> first | rfl | exact (b rfl).elim
          · cases i <;> rfl
          · cases b' <;> rfl
    · rfl

theorem reached {before after : Store BulkMatchedOrdinaryCm.Tape Cell} {bulkFee : ℕ}
    (bulk : BulkMatchedOrdinaryCm.block.Exec before after bulkFee)
    (w b M : ℕ) (jobs : List Job) (targets : List ℕ)
    (actual : after BulkMatchedOrdinaryCm.resultAt=(archive (jobs.map Job.item)).reverse)
    (fit : ∀ j∈jobs, j.width=w ∧ NarrowBandTargetRowsCm.room j≤M ∧ TreeIO.width (NarrowBandTargetRowsCm.input j)≤M ∧
      TreeIO.width (NarrowBandTargetRowsCm.context j)≤M ∧ (NarrowBandTargetRowsCm.output j).length≤M)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length<2^w)
    (entryFit : ∀ r∈rows (jobs.map Job.item),r.1<2^w ∧ r.2.length≤b)
    (denseFit : ∀ t∈slots (jobs.map Job.item) targets,TreeIO.width (t.getD .nil)≤b) :
    block.Exec (bank (pending before w targets))
      (bank (NarrowBandTargetDenseMountCm.done after w (jobs.map Job.item) targets))
      (NarrowBandTargetFencesCm.price w targets+1+bulkFee+1+
        NarrowBandTargetDenseMountCm.price w b M (jobs.map Job.item) targets) := by
  have h := joined.subrun (NarrowBandPairSupplyJoinedCm.joined bulk w b M jobs targets
    actual fit queryFit count entryFit denseFit)
    (m:=bank (NarrowBandTargetDenseMountCm.start before w targets))
    (s:=bank (NarrowBandTargetDenseMountCm.done after w (jobs.map Job.item) targets))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|_) off
      · rw [joined.forward p (.inl p) rfl] at off
        cases off
      · rfl)
  simpa only [block,Nat.add_assoc] using (prepared before w targets).seq h

theorem framed (after : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (items : List Item) (targets : List ℕ) :
    bank (NarrowBandTargetDenseMountCm.done after w items targets) resultAt =
      batch id ((slots items targets).map (fun t=>t.getD .nil)) :=
  NarrowBandPairSupplyJoinedCm.framed after w items targets

end NarrowBandPairSupplyReadyCm

#print axioms NarrowBandPairSupplyReadyCm.reached
#print axioms NarrowBandPairSupplyReadyCm.framed
