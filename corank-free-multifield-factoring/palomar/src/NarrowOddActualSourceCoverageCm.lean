/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryEvidenceCm
public import NarrowOddShellWitnessCm
public import BitYLocalAccess
import all BitYLocalAccess
import all NarrowOddCertificateCommitCm

@[expose] public section

/-! The clean-hit proof supplies every odd tag on a reached source.
Use the actual ordered lookup words to show that the source commits
and that the dense target has a complete certificate. -/
noncomputable section
namespace NarrowOddActualSourceCoverageCm

open BitTape BitXCode BitTape.Packing
open TreeIO (word)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request labels address)
open BulkMarkedRadixCm (Entry table rows keys)
open BulkMarkedDictionaryCm (key)
open NarrowSourceRepliesCm (localReplies)
open NarrowOddShellParityCm (odd)
open NarrowOddLiveCommitCm (wanted found chosen)
open NarrowOddHistoryEvidenceCm (proposal options)
open PrivateCompletionMaskCm (Certificate)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8600000
set_option synthInstance.maxSize 165000

private theorem word_inj : Function.Injective word := by
  intro a b same
  have left := TreeIO.reads a [] .nil
  have right := TreeIO.reads b [] .nil
  rw [same] at left
  exact (T.pair.inj (BitYLocal.unique left right.value)).1

private theorem parent_eq {a b : Archive} (same : word a.tree=word b.tree) : a.parent=b.parent := by
  have parents := congrArg (fun x : T=>x.left.right.right.right.left) (word_inj same)
  exact BitYLocal.num_inj parents

theorem present {w i p : ℕ} {s : Request} {es : List Entry} {hs : List Archive}
    (actual : (localReplies w es i s).map Prod.snd=hs.map (word ∘ Archive.tree))
    (requested : address s p∈labels s) (available : ∃ e∈es,e.tag=address s p) :
    p∈hs.map Archive.parent := by
  obtain ⟨e,member,tag⟩ := available
  have indexed : (key (address s p),word e.witness.tree)∈table w es := by
    apply (radix_perm w (rows es)).symm.subset
    exact List.mem_map.mpr ⟨e,member,by simp [Entry.record,tag]⟩
  obtain ⟨payload,loaded⟩ := BulkMarkedRadixCm.some_of_tag _ _ ⟨_,indexed⟩
  have issued : key (address s p)∈keys (labels s) := List.mem_map_of_mem requested
  obtain ⟨pos,hpos⟩ := List.mem_iff_getElem?.mp issued
  have exactTicket : (key (address s p),i+pos)∈(keys (labels s)).zipIdx i :=
    List.mem_iff_getElem?.mpr ⟨pos,by simp [List.getElem?_zipIdx,hpos]⟩
  have reached : (i+pos,payload)∈localReplies w es i s :=
    Lookup.reply_iff.mpr ⟨_,exactTicket,loaded⟩
  have observed : payload∈(localReplies w es i s).map Prod.snd :=
    List.mem_map_of_mem reached
  rw [actual] at observed
  obtain ⟨a,seen,body⟩ := List.mem_map.mp observed
  obtain ⟨b,_,rightTag,wordB⟩ := BulkMarkedRadixCm.found loaded
  have same : a.parent=b.witness.parent := parent_eq (body.trans wordB)
  exact List.mem_map.mpr ⟨a,seen,same.trans
    (b.parent.trans (congrArg BandShellRequestsCm.Label.prime rightTag.symm))⟩

theorem complete {w i : ℕ} {s : Request} {es : List Entry} {hs : List Archive}
    (actual : (localReplies w es i s).map Prod.snd=hs.map (word ∘ Archive.tree))
    (bounded : ∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper)
    (available : ∀ p∈odd s.lower s.archive,address s p∈labels s ∧ ∃ e∈es,e.tag=address s p) :
    proposal s hs=some (NarrowOddCertificateCommitCm.certificate s.archive (chosen s hs)) ∧
      ((chosen s hs).map Archive.parent).toFinset=odd s.lower s.archive := by
  have cover : ∀ p∈odd s.lower s.archive,p∈hs.map Archive.parent :=
    fun p needs=>present actual (available p needs).1 (available p needs).2
  obtain ⟨same,count⟩ := NarrowOddLiveCommitCm.covered s hs bounded cover
  exact ⟨by simp [proposal,count],same⟩

theorem supplied {w b M W D B i work q : ℕ} {es : List Entry} {ss : List Request} {hss : List (List Archive)}
    (trace : NarrowOddSourceQueueCm.Trace w b M W D B es i ss hss work)
    (bounded : ∀ s∈ss,∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper)
    (cover : ∃ s∈ss,s.archive.parent=q ∧ ∀ p∈odd s.lower s.archive,
      address s p∈labels s ∧ ∃ e∈es,e.tag=address s p) :
    ∃ c,some c∈options ss hss ∧ c.1=q := by
  induction trace with
  | stop i => obtain ⟨s,absent,_⟩ := cover; cases absent
  | @step i s ss hs hss later actual _ tail ih =>
    obtain ⟨a,seen,parent,available⟩ := cover
    rcases List.mem_cons.mp seen with here|rest
    · subst a
      obtain ⟨yes,_⟩ := complete actual (bounded s List.mem_cons_self) available
      refine ⟨NarrowOddCertificateCommitCm.certificate s.archive (chosen s hs),?_,parent⟩
      rw [options,yes]
      exact List.mem_cons_self
    · obtain ⟨c,member,same⟩ := ih (fun s h=>bounded s (List.mem_cons_of_mem _ h))
        ⟨a,rest,parent,available⟩
      exact ⟨c,List.mem_cons_of_mem _ member,same⟩

private theorem first_exists (q : ℕ) (cs : List Certificate)
    (has : ∃ c∈cs,c.1=q) :
    ∃ c,cs.find? (fun c=>c.1==q)=some c := by
  induction cs with
  | nil => obtain ⟨c,h,_⟩ := has; cases h
  | cons c cs ih =>
    by_cases hits : c.1=q
    · exact ⟨c,by simp [hits]⟩
    · obtain ⟨v,h,same⟩ := has
      rcases List.mem_cons.mp h with rfl|seen
      · exact (hits same).elim
      · obtain ⟨t,found⟩ := ih ⟨v,seen,same⟩
        exact ⟨t,by simp [hits,found]⟩

theorem target_present {w b M W D B i work q : ℕ} {es : List Entry} {ss : List Request}
    {hss : List (List Archive)}
    (trace : NarrowOddSourceQueueCm.Trace w b M W D B es i ss hss work)
    (bounded : ∀ s∈ss,∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper)
    (cover : ∃ s∈ss,s.archive.parent=q ∧ ∀ p∈odd s.lower s.archive,
      address s p∈labels s ∧ ∃ e∈es,e.tag=address s p) :
    ∃ c,NarrowOddTargetLookupCm.first q (options ss hss)=some c := by
  obtain ⟨c,member,parent⟩ := supplied trace bounded cover
  have seen : c ∈ (options ss hss).filterMap id := by
    rw [List.mem_filterMap]
    exact ⟨some c,member,rfl⟩
  exact first_exists q _ ⟨c,seen,parent⟩

end NarrowOddActualSourceCoverageCm

#print axioms NarrowOddActualSourceCoverageCm.complete
#print axioms NarrowOddActualSourceCoverageCm.target_present
