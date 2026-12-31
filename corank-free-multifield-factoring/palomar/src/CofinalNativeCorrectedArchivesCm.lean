/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeCommitOrdinalCm
public import CofinalTypedTerminalAtomCm
public import Batteries.Tactic.OpenPrivate
import all CofinalNativeCommitOrdinalCm
import all ReachedNarrowCRTCommitRulesCm
import all CofinalTypedTerminalAtomCm

@[expose] public section

/-! Recover the exact construction of every corrected public archive
from the same deterministic native dense commit. -/
noncomputable section
namespace CofinalNativeCorrectedArchivesCm

open BitTape BitXCode BitTape.Packing
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetLookupCm (first)
open NarrowTargetBandCommitCm (Evidence)
open NarrowBandCommitQueueCm (Trace)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandArchiveRationalParityCm (Archive)
open ReachedNarrowPairRuleFramesCm (Pair certificates)
open ReachedNarrowCRTCommitRulesCm (Selected replies kept)
open PairedBandOrdinalCm (archiveAt)
open CofinalNativeCommitOrdinalCm (archives archives_append same_output)
open private log_exact from ReachedNarrowCRTCommitRulesCm
open private views_equal from CofinalNativeCommitOrdinalCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

def good : Public→Prop
  | .archive req _ _=>∃ w : CorrectedArchiveFrameCm.Request,req=CorrectedArchiveFrameCm.request w
  | .terminal _ _ _=>True

def GoodRows (xs : List Public) := ∀ row∈xs,good row

theorem append {a b : List Public} (left : GoodRows a) (right : GoodRows b) : GoodRows (a++b) := by
  intro row hm
  exact (List.mem_append.mp hm).elim (left row) (right row)

theorem resident (c : MixedExpandedFlagsCm.Resident) (native : GoodRows c.archive) :
    CofinalTypedTerminalAtomCm.Corrected c := by
  intro i r B fit saved
  exact native (.archive r B fit) (List.mem_iff_getElem?.mpr ⟨i,saved⟩)

private theorem evidence {s : Store FreshSetupEntryCm.Tape Cell} {source bulk : Archive}
    (e : Evidence s source bulk) : GoodRows e.rows := by
  intro row mem
  rcases List.mem_cons.mp mem with rfl|second
  · exact ⟨e.src,rfl⟩
  · have same := List.mem_singleton.mp second
    subst row
    exact ⟨e.dst,rfl⟩

/-- Follow the reached dense lookup in target order. Every hit emits
one certificate and exactly two public archives in the same step. -/
private theorem committed (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (valid : ∀ t∈items,t.good)
    (ready : ∀ t∈items,∀ bulk∈t.bulk.toList,Nonempty (Evidence s t.source.archive bulk))
    (old : List Public) (keys : List Cell) (prior : GoodRows old) :
    ∃ (found : List (Selected items)) (new : List Public) (paid : ℕ),
      Trace s (replies items targets) (stream old).reverse (stream new).reverse keys
        ((certificates (found.map Selected.archives)).reverse++keys) (kept items targets) paid ∧
      new.map archiveAt=old.map archiveAt++archives (found.map Selected.archives) ∧
      (found.map Selected.target).Sublist targets ∧ GoodRows new := by
  induction targets generalizing old keys with
  | nil => exact ⟨[],old,0,Trace.done _ _,by simp [archives],.slnil,prior⟩
  | cons p ps ih =>
    cases picked : first p items with
    | none =>
      obtain ⟨found,new,_,later,delta,order,proof⟩ := ih old keys prior
      have missed := Trace.next (r:=T.nil) (retained:=false)
        (NarrowPairedLedgerCommitCm.missed_counted s (stream old).reverse keys) later
      exact ⟨found,new,_,by simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,
        picked,Option.map_none,Option.getD_none,Option.isSome_none] using missed,delta,.cons p order,proof⟩
    | some item =>
      have read := List.find?_some (show items.find? _=some item from picked)
      have member := List.mem_of_find?_eq_some (show items.find? _=some item from picked)
      have hit := (Bool.and_eq_true_iff.mp read).2
      cases h : item.bulk with
      | none=>simp [h] at hit
      | some bulk=>
        have matched := valid item member bulk (by simp [h])
        let selected : Selected items := ⟨item,bulk,member,h,p,picked,matched⟩
        obtain ⟨e⟩ := ready item member bulk (by simp [h])
        let mid := old++e.rows
        let appendKey := (segment (PairedBandKeyCm.record e.src e.dst)).reverse++keys
        have packet : item.reply=PairedBandShellCm.pairReply e.src.archive.tree e.dst.archive.tree .nil := by
          simp [Item.reply,NarrowSourceRepliesPairCm.reply,h,e.sameSource,e.sameBulk]
        have one := NarrowPairedLedgerCommitCm.accepted_counted s e.src e.dst old e.srcBound e.dstBound keys
          e.srcFit e.dstFit e.sourceBook e.bulkBook
        rw [←packet] at one
        obtain ⟨found,next,tail,later,delta,order,proof⟩ := ih mid appendKey (append prior (evidence e))
        have step := Trace.next (r:=item.reply) (retained:=true) one later
        have shape : (certificates ((selected::found).map Selected.archives)).reverse++keys =
            (certificates (found.map Selected.archives)).reverse++appendKey := by
          rw [show appendKey=(segment selected.archives.raw).reverse++keys by
            unfold appendKey
            rw [log_exact selected e]]
          simp only [certificates,PrivateCompletionDictionaryCm.frames,batch,List.map_cons,List.flatMap_cons,
            List.reverse_append,List.append_assoc,Pair.raw]
        refine ⟨selected::found,next,NarrowBandCommitQueueCm.fee item.reply true
          (PairedBandKeyCm.fee e.src e.dst .nil+1+PairedBandLedgerCm.fee s e.src e.dst .nil+2)+2+tail,?_,?_,?_,proof⟩
        · rw [shape]
          simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,picked,Option.map_some,
            Option.getD_some,Option.isSome_some] using step
        · rw [delta,show mid=old++e.rows from rfl,List.map_append,views_equal selected e]
          rw [List.map_cons,show selected.archives::found.map Selected.archives=[selected.archives]++found.map Selected.archives from rfl,
            archives_append,List.append_assoc]
        · exact .cons_cons p order

theorem actual (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (valid : ∀ t∈items,t.good)
    (ready : ∀ t∈items,∀ bulk∈t.bulk.toList,Nonempty (Evidence s t.source.archive bulk))
    (old : List Public) (keys actualRows actualKeys : List Cell) (prior : GoodRows old)
    {flags : List Bool} {work : ℕ}
    (ran : Trace s (replies items targets) (stream old).reverse actualRows keys actualKeys flags work) :
    ∃ (found : List (Selected items)) (new : List Public),
      actualRows=(stream new).reverse ∧ actualKeys=(certificates (found.map Selected.archives)).reverse++keys ∧
      new.map archiveAt=old.map archiveAt++archives (found.map Selected.archives) ∧
      (found.map Selected.target).Sublist targets ∧ GoodRows new := by
  obtain ⟨found,new,_,model,delta,order,proof⟩ := committed s items targets valid ready old keys prior
  have eq := same_output (NarrowBandCommitQueueCm.reached ran false false)
    (NarrowBandCommitQueueCm.reached model false false)
  exact ⟨found,new,congrArg (fun v=>v (.inl (.inl (.inl (.inr ()))))) eq,
    congrArg (fun v=>v (.inl (.inr ()))) eq,delta,order,proof⟩

end CofinalNativeCorrectedArchivesCm

#print axioms CofinalNativeCorrectedArchivesCm.resident
#print axioms CofinalNativeCorrectedArchivesCm.actual
