/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddShellParityCm
public import BulkMarkedBatchJoinCm

@[expose] public section

/-! Read every required odd shell key from the same physically sorted
bulk dictionary. Colliding archive records are safe because every
candidate at an identical field, prime and slope meets the same gate. -/
noncomputable section
namespace NarrowOddBulkDictionaryCm

open BitTape
open BandShellRequestsCm (Request address labels)
open BulkMarkedReportBatchCm (Report)
open BulkMarkedRadixCm (Entry rows table)
open BulkMarkedDictionaryCm (key)
open BulkMarkedBatchJoinCm (entries)
open SparseSequentialJoin (lookup)
open FifthSourceIncidence (pointSlope)
open NarrowOddShellParityCm (odd Attachments)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8400000
set_option synthInstance.maxSize 165000

private theorem entry_origin (reports : List Report) {e : Entry}
    (found : e∈entries reports) :
    ∃ r∈reports,
      e.tag.slope=RetainedColumnCodes.residue e.tag.prime (pointSlope e.tag.prime e.witness.point) ∧
      (∀ p∈e.witness.algebraic.factors,p.1≤r.shell.lower) := by
  obtain ⟨r,member,stored⟩ := List.mem_flatMap.mp found
  change e∈((BulkMarkedReportBatchCm.jobs r).filter BulkMarkedRadixEmitCm.Job.good).map
    BulkMarkedBatchJoinCm.entry at stored
  obtain ⟨j,seen,identity⟩ := List.mem_map.mp stored
  obtain ⟨made,good⟩ := List.mem_filter.mp seen
  change j∈(labels r.shell).attach.map (fun a=>BulkMarkedReportBatchCm.item r a.1 a.2) at made
  obtain ⟨l,_,processed⟩ := List.mem_map.mp made
  subst j
  subst e
  obtain ⟨p,_,tagged⟩ := List.mem_map.mp l.2
  refine ⟨r,member,?_,?_⟩
  · change l.1.slope=RetainedColumnCodes.residue l.1.prime (pointSlope l.1.prime r.shell.archive.point)
    rw [←tagged]
    rfl
  · exact (BulkReportCutoffCm.bounded_iff _ _).mp good

structure Chosen (w lower : ℕ) (reports : List Report) (s : Request) (p : ℕ) where
  entry : Entry
  present : entry∈entries reports
  requested : entry.tag=address s p
  returned : lookup (key (address s p)) (table w (entries reports))=some (TreeIO.word entry.witness.tree)
  slope : pointSlope p entry.witness.point=pointSlope p s.archive.point
  bounded : ∀ pe∈entry.witness.algebraic.factors,pe.1≤lower

theorem picked (w lower : ℕ) (reports : List Report) (s : Request) (p : ℕ)
    (sameCut : ∀ r∈reports,r.shell.lower≤lower)
    (available : ∃ e∈entries reports,e.tag=address s p) :
    Nonempty (Chosen w lower reports s p) := by
  obtain ⟨e,member,tagged⟩ := available
  have inserted : (key (address s p),TreeIO.word e.witness.tree)∈table w (entries reports) := by
    apply (radix_perm w (rows (entries reports))).symm.subset
    exact List.mem_map.mpr ⟨e,member,by simp [Entry.record,tagged]⟩
  obtain ⟨payload,loaded⟩ := BulkMarkedRadixCm.some_of_tag _ _ ⟨_,inserted⟩
  obtain ⟨actual,mem,keyEq,body⟩ := BulkMarkedRadixCm.found loaded
  obtain ⟨r,atReports,root,cut⟩ := entry_origin reports mem
  have slope : pointSlope p actual.witness.point=pointSlope p s.archive.point := by
    rw [←keyEq] at root
    exact (RetainedColumnCodes.residue_injective p root).symm
  exact ⟨⟨actual,mem,keyEq.symm,body ▸ loaded,slope,
    fun pe peMem=>(cut pe peMem).trans (sameCut r atReports)⟩⟩

/-- Even if several reached reports carry one key, use the same exact
lookup as the old radix table and attach its chosen payload once. -/
theorem all (w lower : ℕ) (reports : List Report) (s : Request)
    (sameCut : ∀ r∈reports,r.shell.lower≤lower)
    (available : ∀ p∈odd lower s.archive,∃ e∈entries reports,e.tag=address s p) :
    ∃ (selected : (q : odd lower s.archive)→Chosen w lower reports s q.val)
      (bulk : Attachments lower s.archive),
      ∀ q,(bulk.atPrime q)=(selected q).entry.witness := by
  classical
  let answer (q : odd lower s.archive) : Chosen w lower reports s q.val :=
    Classical.choice (picked w lower reports s q.val sameCut (available q.val q.property))
  let bulk : Attachments lower s.archive := {
    atPrime := fun q=>(answer q).entry.witness
    field := fun q=>(answer q).entry.field.trans (congrArg BandShellRequestsCm.Label.field (answer q).requested)
    mark := fun q=>(answer q).entry.mode
    parent := fun q=>(answer q).entry.parent.trans (congrArg BandShellRequestsCm.Label.prime (answer q).requested)
    slope := fun q=>(answer q).slope
    bounded := fun q=>(answer q).bounded }
  exact ⟨answer,bulk,fun _=>rfl⟩

end NarrowOddBulkDictionaryCm

#print axioms NarrowOddBulkDictionaryCm.picked
#print axioms NarrowOddBulkDictionaryCm.all
