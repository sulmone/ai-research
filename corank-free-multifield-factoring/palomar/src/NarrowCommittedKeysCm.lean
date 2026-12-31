/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTCommitRulesCm
public import WideReachedQueueCoverageCm
public import Batteries.Tactic.OpenPrivate
import all ReachedNarrowCRTCommitRulesCm

@[expose] public section

/-! Each successful native target ticket contributes its own key to
the exact physically appended narrow certificate stream. -/
noncomputable section
namespace NarrowCommittedKeysCm

open BitTape BitXCode BitTape.Packing
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetLookupCm (first)
open NarrowTargetBandCommitCm (Evidence)
open NarrowBandCommitQueueCm (Trace)
open ReachedNarrowCRTCommitRulesCm (Selected replies kept)
open ReachedNarrowPairRuleFramesCm (Pair certificates)
open private log_exact from ReachedNarrowCRTCommitRulesCm

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 130000

theorem committed (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (good : ∀ i∈items,i.good)
    (ready : ∀ i∈items,∀ bulk∈i.bulk.toList,Nonempty (Evidence s i.source.archive bulk))
    (old : List Public) (keys : List Cell) :
    ∃ (found : List (Selected items)) (new : List Public) (paid : ℕ),
      Trace s (replies items targets) (stream old).reverse (stream new).reverse keys
        ((certificates (found.map Selected.archives)).reverse++keys) (kept items targets) paid ∧
      ∀ p ∈ targets, (first p items).isSome = true →
        ∃ chosen ∈ found, chosen.target = p ∧ chosen.item.source.archive.parent = p := by
  induction targets generalizing old keys with
  | nil =>
    exact ⟨[],old,0,Trace.done _ _,fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | cons p ps ih =>
    cases actual : first p items with
    | none =>
      obtain ⟨found,new,tail,later,covered⟩ := ih old keys
      have missed := Trace.next (r:=T.nil) (retained:=false)
        (NarrowPairedLedgerCommitCm.missed_counted s (stream old).reverse keys) later
      refine ⟨found,new,NarrowBandCommitQueueCm.fee T.nil false 5 + 2 + tail,?_,?_⟩
      · simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,
          actual,Option.map_none,Option.getD_none,Option.isSome_none] using missed
      · intro q mem hit
        rcases List.mem_cons.mp mem with eq|after
        · subst q
          rw [actual] at hit
          cases hit
        · exact covered q after hit
    | some item =>
      have read := List.find?_some (show items.find? _=some item from actual)
      have member := List.mem_of_find?_eq_some (show items.find? _=some item from actual)
      have both := Bool.and_eq_true_iff.mp read
      have key : item.source.archive.parent = p := beq_iff_eq.mp both.1
      cases hit : item.bulk with
      | none =>
        have impossible := both.2
        simp [hit] at impossible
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
        obtain ⟨found,new,tail,later,covered⟩ := ih mid appended
        have step := Trace.next (r:=item.reply) (retained:=true) one later
        have shape : (certificates ((p₀::found).map Selected.archives)).reverse++keys =
            (certificates (found.map Selected.archives)).reverse++appended := by
          rw [show appended=(Packing.segment p₀.archives.raw).reverse++keys by
            unfold appended
            rw [log_exact p₀ e]]
          simp only [certificates,PrivateCompletionDictionaryCm.frames,
            batch,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,Pair.raw]
        refine ⟨p₀::found,new,
          NarrowBandCommitQueueCm.fee item.reply true
            (PairedBandKeyCm.fee e.src e.dst .nil+1+PairedBandLedgerCm.fee s e.src e.dst .nil+2)+2+tail,
          ?_,?_⟩
        · rw [shape]
          simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,actual,Option.map_some,
            Option.getD_some,Option.isSome_some] using step
        · intro q mem hitTarget
          rcases List.mem_cons.mp mem with eq|after
          · subst q
            exact ⟨p₀,List.mem_cons_self,rfl,key⟩
          · obtain ⟨chosen,live,target,parent⟩ := covered q after hitTarget
            exact ⟨chosen,List.mem_cons_of_mem _ live,target,parent⟩

theorem covered {items : List Item} {targets : List ℕ} {found : List (Selected items)}
    (proof : ∀ p ∈ targets, (first p items).isSome = true →
      ∃ chosen ∈ found, chosen.target = p ∧ chosen.item.source.archive.parent = p)
    (clear : ∀ b ∈ kept items targets, b = true) :
    ∀ p ∈ targets, PrivateCompletionMaskCm.covered ((found.map Selected.archives).map Pair.record) p = true := by
  intro p mem
  have marked : ((first p items).map Item.reply).isSome ∈ kept items targets :=
    List.mem_map.mpr ⟨(first p items).map Item.reply,
      List.mem_map_of_mem (f := fun q => (first q items).map Item.reply) mem, rfl⟩
  have hit : (first p items).isSome = true := by
    have present := clear _ marked
    cases h : first p items <;> simp [h] at present ⊢
  obtain ⟨chosen, inside, _, parent⟩ := proof p mem hit
  exact WideReachedQueueCoverageCm.covered_of_record
    ⟨chosen.archives.record,
      List.mem_map_of_mem (f := Pair.record) (List.mem_map_of_mem (f := Selected.archives) inside),
      parent⟩

end NarrowCommittedKeysCm

#print axioms NarrowCommittedKeysCm.committed
#print axioms NarrowCommittedKeysCm.covered
