/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowPairRuleFramesCm
public import NarrowTargetBandCommitCm
public import NarrowBandTargetDenseMountCm
public import NarrowBandCommitQueueCm

@[expose] public section

/-! Keep the actual selected pairs in exact native commit order and
identify the full set of certificate frames used by signed peeling. -/
noncomputable section
namespace ReachedNarrowCRTCommitRulesCm

open BitTape BitXCode BitTape.Packing
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetLookupCm (first)
open NarrowTargetBandCommitCm (Evidence)
open NarrowBandCommitQueueCm (Trace)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandArchiveRationalParityCm (Archive)
open ReachedNarrowPairRuleFramesCm (Pair certificates)
open scoped Classical

set_option maxRecDepth 39500
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 130000

structure Selected (items : List Item) where
  item : Item
  bulk : Archive
  member : item∈items
  hit : item.bulk=some bulk
  target : ℕ
  ordered : first target items=some item
  matched : PairedBandShellCm.Match item.source bulk

def Selected.archives {items : List Item} (p : Selected items) : Pair := ⟨p.item.source.archive,p.bulk⟩

private theorem log_exact {s : Store FreshSetupEntryCm.Tape Cell} {items : List Item}
    (p : Selected items) (e : Evidence s p.item.source.archive p.bulk) :
    PairedBandKeyCm.record e.src e.dst=p.archives.raw := by
  unfold PairedBandKeyCm.record PairedBandLedgerCm.certificate Pair.raw Pair.record Selected.archives
  rw [e.sameSource,e.sameBulk]

def replies (items : List Item) (targets : List ℕ) :=
  (NarrowBandTargetDenseMountCm.slots items targets).map (fun t=>t.getD .nil)

def kept (items : List Item) (targets : List ℕ) :=
  (NarrowBandTargetDenseMountCm.slots items targets).map Option.isSome

/-- Each successful native dense reply contributes one certificate, in
the original target order, to the exact reverse append log. -/
theorem committed (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (good : ∀ i∈items,i.good)
    (ready : ∀ i∈items,∀ bulk∈i.bulk.toList,Nonempty (Evidence s i.source.archive bulk))
    (old : List Public) (keys : List Cell) :
    ∃ (found : List (Selected items)) (new : List Public) (paid : ℕ),
      Trace s (replies items targets) (stream old).reverse (stream new).reverse keys
        ((certificates (found.map Selected.archives)).reverse++keys) (kept items targets) paid := by
  induction targets generalizing old keys with
  | nil => exact ⟨[],old,0,Trace.done _ _⟩
  | cons p ps ih =>
    cases actual : first p items with
    | none =>
      obtain ⟨found,new,tail,later⟩ := ih old keys
      have missed := Trace.next (r:=T.nil) (retained:=false)
        (NarrowPairedLedgerCommitCm.missed_counted s (stream old).reverse keys) later
      exact ⟨found,new,_,by simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,
        actual,Option.map_none,Option.getD_none,Option.isSome_none] using missed⟩
    | some item =>
      have read := List.find?_some (show items.find? _=some item from actual)
      have member := List.mem_of_find?_eq_some (show items.find? _=some item from actual)
      have live := (Bool.and_eq_true_iff.mp read).2
      cases hit : item.bulk with
      | none => simp [hit] at live
      | some b =>
        have matched := good item member b (by simp [hit])
        let p₀ : Selected items := ⟨item,b,member,hit,p,actual,matched⟩
        obtain ⟨e⟩ := ready item member b (by simp [hit])
        let mid := old++e.rows
        let appended := (Packing.segment (PairedBandKeyCm.record e.src e.dst)).reverse++keys
        have packet : item.reply=PairedBandShellCm.pairReply e.src.archive.tree e.dst.archive.tree .nil := by
          simp [Item.reply,NarrowSourceRepliesPairCm.reply,hit,e.sameSource,e.sameBulk]
        have one := NarrowPairedLedgerCommitCm.accepted_counted s e.src e.dst old e.srcBound
          e.dstBound keys e.srcFit e.dstFit e.sourceBook e.bulkBook
        rw [←packet] at one
        obtain ⟨found,next,tail,later⟩ := ih mid appended
        have step := Trace.next (r:=item.reply) (retained:=true) one later
        have shape : (certificates ((p₀::found).map Selected.archives)).reverse++keys =
            (certificates (found.map Selected.archives)).reverse++appended := by
          rw [show appended=(Packing.segment p₀.archives.raw).reverse++keys by
            unfold appended
            rw [log_exact p₀ e]]
          simp only [certificates,PrivateCompletionDictionaryCm.frames,
            batch,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,Pair.raw]
        refine ⟨p₀::found,next,
          NarrowBandCommitQueueCm.fee item.reply true
            (PairedBandKeyCm.fee e.src e.dst .nil+1+PairedBandLedgerCm.fee s e.src e.dst .nil+2)+2+tail,?_⟩
        rw [shape]
        simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,actual,Option.map_some,
          Option.getD_some,Option.isSome_some] using step

end ReachedNarrowCRTCommitRulesCm

#print axioms ReachedNarrowCRTCommitRulesCm.committed
