/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedReportBatchCm

public section

/-! Join the emitted bulk copies to source labels on the actual
record tape. Keep original label tickets in the reply. -/
noncomputable section
namespace BulkMarkedBatchJoinCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open BulkMarkedRadixCm (Entry)
open BulkMarkedReportBatchCm (Report)
open BulkMarkedRadixEmitCm (Job)
open BandShellRequestsCm (Label)
open SparseSequentialJoin (attach)

set_option maxRecDepth 33000
set_option maxHeartbeats 5100000

@[expose] def entry (j : Job) : Entry := ⟨j.tag,j.marked,rfl,rfl,rfl,rfl⟩
@[expose] def active (js : List Job) := (js.filter Job.good).map entry
@[expose] def entries (rs : List Report) := rs.flatMap (fun r=>active (BulkMarkedReportBatchCm.jobs r))

private theorem encoded (js : List Job) (w : ℕ) (fits : ∀ j∈js,j.width=w) :
    js.flatMap BulkMarkedRadixEmitCm.output = BitTape.input w (BulkMarkedRadixCm.rows (active js)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun j m=>fits j (List.mem_cons_of_mem _ m))
    have same := fits j List.mem_cons_self
    rw [List.flatMap_cons,tail]
    cases good : j.good <;>
      simp [active,BulkMarkedRadixCm.rows,BulkMarkedRadixCm.Entry.record,entry,
        BulkMarkedRadixEmitCm.output,good,same,BitTape.input,BitTape.block]

theorem records (rs : List Report) (w : ℕ) (fits : ∀ r∈rs,r.width=w) :
    rs.flatMap BulkMarkedReportBatchCm.output = BitTape.input w (BulkMarkedRadixCm.rows (entries rs)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head : ∀ j∈BulkMarkedReportBatchCm.jobs r,j.width=w := by
      intro j h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact fits r List.mem_cons_self
    rw [List.flatMap_cons,BulkMarkedReportBatchCm.output,encoded _ _ head,
      ih (fun r m=>fits r (List.mem_cons_of_mem _ m))]
    simp only [entries,List.flatMap_cons,BulkMarkedRadixCm.rows,List.map_append,
      BitTape.input,BitTape.block,List.flatMap_append]

abbrev Tape := Walk.Port ⊕ BulkMarkedRadixCm.Tape

@[expose] def bank (a : Store Walk.Port Cell) (b : Store BulkMarkedRadixCm.Tape Cell) : Store Tape Cell :=
  Sum.elim a b

private def emit := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

@[expose] def joinPort : BulkMarkedRadixCm.Tape → Tape
  | .inl .values => .inl .src
  | i => .inr i

private def restore : Tape → Option BulkMarkedRadixCm.Tape
  | .inl .src => some (.inl .values)
  | .inr i => some i
  | _ => none

private theorem inverts (i : BulkMarkedRadixCm.Tape) : restore (joinPort i)=some i := by
  cases i with
  | inl i => cases i <;> rfl
  | inr i => rfl

private def join := injection joinPort (fun i j eq=>Option.some.inj ((inverts i).symm.trans
  ((congrArg restore eq).trans (inverts j))))

def block := (emit.subcall BulkMarkedReportBatchCm.block).seq (join.subcall BulkMarkedRadixCm.block)

@[expose] def valuePort : Tape := .inl .src
@[expose] def requestPort : Tape := .inr (.inl .edges)
@[expose] def resultPort : Tape := .inr (.inl .result)

private def ledger (w : ℕ) (ls : List Label) : Store BulkMarkedRadixCm.Tape Cell :=
  BulkMarkedRadixCm.bank (Lookup.store (Lookup.requests w (BulkMarkedRadixCm.keys ls).zipIdx) [] []) [] []

def start (w : ℕ) (rs : List Report) (ls : List Label) : Store Tape Cell :=
  bank (Walk.place (batch BulkMarkedReportBatchCm.input rs) (num w) []) (ledger w ls)

@[expose] def done (w : ℕ) (rs : List Report) (ls : List Label) : Store Tape Cell :=
  bank (Walk.place (BitTape.output w (BulkMarkedRadixCm.table w (entries rs))) (num w) [])
    (fun i=>if i=.inl .values then [] else BulkMarkedRadixCm.done w (entries rs) ls i)

theorem reached (w b M : ℕ) (rs : List Report) (ls : List Label)
    (fits : ∀ r∈rs, r.width=w ∧ BulkMarkedReportBatchCm.visits r≤M ∧
      TreeIO.width (BulkMarkedReportBatchCm.input r)≤M ∧ TreeIO.width (num w)≤M ∧
      (BulkMarkedReportBatchCm.output r).length≤M)
    (queryFit : ∀ l∈ls, BulkMarkedDictionaryCm.key l<2^w) (count : ls.length≤2^w)
    (entryFit : ∀ e∈entries rs, BulkMarkedDictionaryCm.key e.tag<2^w ∧
      (TreeIO.word e.witness.tree).length≤b) :
    block.Exec (start w rs ls) (done w rs ls)
      (BulkMarkedReportBatchCm.price M rs.length+1+BulkMarkedRadixCm.price w b (entries rs) ls) ∧
    done w rs ls resultPort =
      BitTape.output w (attach (BulkMarkedRadixCm.keys ls).zipIdx
        (BulkMarkedRadixCm.table w (entries rs))) := by
  let mid := bank (Walk.place (BitTape.input w (BulkMarkedRadixCm.rows (entries rs))) (num w) []) (ledger w ls)
  have emitted := BulkMarkedReportBatchCm.reached rs w M fits
  rw [records rs w (fun r mem=>(fits r mem).1)] at emitted
  have first := emit.subrun emitted (m:=start w rs ls) (s:=mid) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · have bad := off.symm.trans (emit.forward i (.inl i) rfl)
      cases bad
    · rfl)
  have second := join.subrun (BulkMarkedRadixCm.reached w b (entries rs) ls queryFit count entryFit)
    (m:=mid) (s:=done w rs ls)
    (by rintro (i|_) ; cases i <;> rfl; rfl)
    (by rintro (i|_) ; cases i <;> rfl; rfl) (by
      rintro (i|(j|j)) off
      · cases i <;> try rfl
        have bad := off.symm.trans (join.forward (.inl .values) (.inl .src) rfl)
        cases bad
      · cases j <;> try rfl
        · have bad := off.symm.trans (join.forward (.inl .edges) (.inr (.inl .edges)) rfl)
          cases bad
        · have bad := off.symm.trans (join.forward (.inl .result) (.inr (.inl .result)) rfl)
          cases bad
      · rfl)
  exact ⟨first.seq second,rfl⟩

end BulkMarkedBatchJoinCm

#print axioms BulkMarkedBatchJoinCm.reached
