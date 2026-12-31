/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddIndexedColumnRunCm
public import NarrowOddActualSourceCoverageCm
public import Batteries.Tactic.OpenPrivate
import all NarrowOddBulkDictionaryCm
import all NarrowOddCertificateCommitCm
import all NarrowOddHitSelectCm

@[expose] public section

/-! Use the actual dictionary reply witnesses in the ordered hit trace.
The physical first-hit-per-odd-key selector yields exactly the attachment
receipt needed by the indexed sparse column cancellation. -/
noncomputable section
namespace CofinalOddSelectedArchiveReceiptCm

open BitTape
open TreeIO (word)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request labels address)
open BulkMarkedReportBatchCm (Report)
open BulkMarkedBatchJoinCm (entries)
open BulkMarkedRadixCm (Entry)
open NarrowSourceRepliesCm (localReplies)
open NarrowOddLiveCommitCm (chosen found wanted start)
open ReachedNarrowMultiRuleFramesCm (Multi)
open CofinalOddIndexedColumnRunCm (Raw Match)
open FifthSourceIncidence (pointSlope)
open NarrowOddShellParityCm (odd)
open private entry_origin from NarrowOddBulkDictionaryCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 173000

structure Seen (rs : List Report) (src : Request) (row : BitTape.Row) (a : Archive) : Prop where
  witness : ∃ e∈entries rs,e.tag∈labels src ∧ e.witness=a ∧ row.2=word a.tree

def ordered (rs : List Report) (src : Request) (tickets : List BitTape.Row) (as : List Archive) :=
  List.Forall₂ (Seen rs src) tickets as

theorem actual (w i : ℕ) (rs : List Report) (src : Request) :
    ∃ as,ordered rs src (localReplies w (entries rs) i src) as := by
  let tickets := localReplies w (entries rs) i src
  have build (t : List BitTape.Row) (found : ∀ x∈t,x∈tickets) :
      ∃ as,ordered rs src t as := by
    induction t with
    | nil => exact ⟨[],.nil⟩
    | cons x xs ih =>
      obtain ⟨e,read,tag,payload,_⟩ :=
        NarrowSourceRepliesCm.reply_entry (found x List.mem_cons_self)
      obtain ⟨as,associated⟩ := ih (fun v h=>found v (List.mem_cons_of_mem _ h))
      exact ⟨e.witness::as,.cons ⟨e,read,tag,rfl,payload⟩ associated⟩
  exact build tickets (fun _ h=>h)

theorem words {rs : List Report} {src : Request} {tickets : List BitTape.Row} {as : List Archive}
    (hit : ordered rs src tickets as) :
    tickets.map Prod.snd=as.map (word ∘ Archive.tree) := by
  induction hit with
  | nil => rfl
  | cons h tail ih =>
    obtain ⟨e,seen,label,exactTree,wordHit⟩ := h.witness
    exact congrArg₂ List.cons wordHit ih

private theorem exact_match {rs : List Report} {src : Request} {tickets : List BitTape.Row} {as : List Archive}
    (hit : ordered rs src tickets as) (sameCut : ∀ r∈rs,r.shell.lower ≤ src.lower) :
    ∀ a∈as,Match src.lower src.archive a := by
  induction hit with
  | nil => simp
  | cons h rest ih =>
    intro a member
    rcases List.mem_cons.mp member with rfl|later
    · obtain ⟨e,inside,label,rfl,_⟩ := h.witness
      obtain ⟨r,provided,root,cut⟩ := entry_origin rs inside
      obtain ⟨p,_,named⟩ := List.mem_map.mp label
      have field : e.witness.field=src.archive.field :=
        e.field.trans (congrArg BandShellRequestsCm.Label.field named.symm)
      have parent : e.witness.parent=p := e.parent.trans (congrArg BandShellRequestsCm.Label.prime named.symm)
      have slope : pointSlope e.witness.parent e.witness.point=pointSlope e.witness.parent src.archive.point := by
        rw [parent]
        rw [←named] at root
        exact (RetainedColumnCodes.residue_injective p root).symm
      exact ⟨e.mode,field,slope,fun pe seen=>(cut pe seen).trans (sameCut r provided)⟩
    · exact ih a later

private theorem selected_members (s : NarrowOddHitSelectCm.Context) (as : List Archive) :
    ∀ a∈NarrowOddHitSelectCm.keepList s as,a∈as := by
  induction as generalizing s with
  | nil => intro a h; cases h
  | cons a rest ih =>
    intro b h
    by_cases needed : NarrowOddHitSelectCm.required s a.parent
    · rw [NarrowOddHitSelectCm.keepList,ite_eq_left needed] at h
      rcases List.mem_cons.mp h with rfl|later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ later)
    · rw [NarrowOddHitSelectCm.keepList,ite_eq_right needed] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem raw {w i : ℕ} {rs : List Report} {src : Request} {as : List Archive}
    (hit : ordered rs src (localReplies w (entries rs) i src) as)
    (sameCut : ∀ r∈rs,r.shell.lower ≤ src.lower)
    (sourceBound : ∀ pe∈src.archive.algebraic.factors,pe.1 ≤ src.upper)
    (required : ∀ p∈odd src.lower src.archive,address src p∈labels src ∧
      ∃ e∈entries rs,e.tag=address src p) :
    let m : Multi := ⟨src.archive,chosen src as⟩
    Raw src.lower m ∧ NarrowOddHistoryEvidenceCm.proposal src as=some m.certificate := by
  intro m
  obtain ⟨complete,exactTags⟩ := NarrowOddActualSourceCoverageCm.complete (words hit) sourceBound required
  exact ⟨⟨src.source,fun a mem=>exact_match hit sameCut a (selected_members (start src) as a mem),
    NarrowOddHitSelectCm.unique (start src) as,exactTags⟩,complete⟩

end CofinalOddSelectedArchiveReceiptCm

#print axioms CofinalOddSelectedArchiveReceiptCm.actual
#print axioms CofinalOddSelectedArchiveReceiptCm.raw
