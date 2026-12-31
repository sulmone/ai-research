/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTargetBandCommitCm
public import NarrowBandDenseCommitCm

@[expose] public section

/-! Build the native commit trace from the actual selected pair or
empty reply at each deduplicated target ticket. -/
noncomputable section
namespace NarrowBandCommitTraceCm

open BitTape BitXCode BitTape.Packing
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetLookupCm (first)
open NarrowTargetBandCommitCm (Evidence)
open NarrowBandCommitQueueCm (Trace)

set_option maxRecDepth 33500
set_option maxHeartbeats 5200000

def replies (items : List Item) (targets : List ℕ) := (NarrowBandTargetDenseMountCm.slots items targets).map (fun x=>x.getD .nil)

def kept (items : List Item) (targets : List ℕ) := (NarrowBandTargetDenseMountCm.slots items targets).map Option.isSome

theorem traced (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (ready : ∀ i∈items,∀ bulk∈i.bulk.toList, Nonempty (Evidence s i.source.archive bulk))
    (old : List Public) (keys : List Cell) :
    ∃ new nextKeys work, Trace s (replies items targets) (stream old).reverse
      (stream new).reverse keys nextKeys (kept items targets) work := by
  induction targets generalizing old keys with
  | nil => exact ⟨old,keys,0,Trace.done _ _⟩
  | cons p ps ih =>
    cases actual : first p items with
    | none =>
      obtain ⟨new,log,tail,other⟩ := ih old keys
      have missed := Trace.next (r:=T.nil) (retained:=false)
        (NarrowPairedLedgerCommitCm.missed_counted s (stream old).reverse keys) other
      exact ⟨new,log,_,by simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,actual,Option.map_none,Option.getD_none,
        Option.isSome_none] using missed⟩
    | some item =>
      have j := List.find?_some (show items.find? _=some item from actual)
      have member := List.mem_of_find?_eq_some (show items.find? _=some item from actual)
      have live := (Bool.and_eq_true_iff.mp j).2
      cases used : item.bulk with
      | none => simp [used] at live
      | some bulk =>
        obtain ⟨r⟩ := ready item member bulk (by simp [used])
        let mid := old++r.rows
        let logged := (Packing.segment (PairedBandKeyCm.record r.src r.dst)).reverse++keys
        have chosen : item.reply=PairedBandShellCm.pairReply r.src.archive.tree r.dst.archive.tree .nil := by
          simp [Item.reply,NarrowSourceRepliesPairCm.reply,used,r.sameSource,r.sameBulk]
        have accepted := NarrowPairedLedgerCommitCm.accepted_counted s r.src r.dst old r.srcBound
          r.dstBound keys r.srcFit r.dstFit r.sourceBook r.bulkBook
        rw [←chosen] at accepted
        obtain ⟨new,log,tail,later⟩ := ih mid logged
        have step := Trace.next (r:=item.reply) (retained:=true) accepted later
        exact ⟨new,log,_,by simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,actual,
          Option.map_some,Option.getD_some,Option.isSome_some] using step⟩

end NarrowBandCommitTraceCm

#print axioms NarrowBandCommitTraceCm.traced
