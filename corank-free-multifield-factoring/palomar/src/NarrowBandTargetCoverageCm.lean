/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetDenseMountCm

@[expose] public section

/-! One actual source with one supplied shell label is sufficient for
the original target ticket to carry a nonempty reached pair. -/
noncomputable section
namespace NarrowBandTargetCoverageCm

open BitTape BitXCode
open NarrowSourceRepliesCm (Item exactHits)
open BandShellRequestsCm (Request labels)
open BulkMarkedRadixCm (Entry)
open NarrowBandTargetLookupCm (first replies)
open NarrowBandTargetDenseMountCm (slots)
open NarrowSourceRepliesFencesCm (lastTicket)
open BandArchiveRationalParityCm (Archive)

set_option maxRecDepth 34000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 100000

theorem itemHit {w i : ℕ} {es : List Entry} {items : List Item}
    (actual : exactHits w es i items) {item : Item} (member : item∈items)
    (covered : ∃ l∈labels item.source,∃ e∈es,e.tag=l) :
    item.bulk.isSome=true := by
  induction items generalizing i with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with eq|pending
    · subst head
      have hit := NarrowSourceRepliesCm.hasReply (w:=w) (start:=i) covered
      cases h : item.bulk with
      | none => exact (hit (actual.2.2.1.mp h)).elim
      | some b => rfl
    · exact ih (i:=lastTicket i head.source) actual.2.2.2 pending

/-- Grouped shell success for one reached source supplies the exact
original target ticket, even with unrelated misses anywhere in the
same band. -/
theorem live {wBulk wTarget i p : ℕ} {es : List Entry} {items : List Item}
    {source : List Request} {targets : List ℕ}
    (origins : items.map Item.source=source)
    (actual : exactHits wBulk es 0 items)
    (matched : ∀ s∈items,s.good)
    (requested : targets[i]?=some p)
    (covered : ∃ r∈source,r.archive.parent=p ∧ ∃ l∈labels r,∃ e∈es,e.tag=l) :
    ∃ s∈items, ∃ b : Archive, s.source.archive.parent=p ∧ s.bulk=some b ∧
      first p items=some s ∧ PairedBandShellCm.Match s.source b ∧
      (slots items targets)[i]?=some (some (PairedBandShellCm.pairReply s.source.archive.tree b.tree .nil)) := by
  obtain ⟨r,member,parent,hit⟩ := covered
  rw [←origins] at member
  obtain ⟨s,found,eq⟩ := List.mem_map.mp member
  have loaded := itemHit actual found (by simpa only [eq] using hit)
  obtain ⟨v,entered⟩ := (NarrowBandTargetLookupCm.ticket (w:=wTarget) requested).mpr
    ⟨s,found,eq ▸ parent,loaded⟩
  obtain ⟨selected,here,b,parent,bulk,picked,same,_⟩ :=
    NarrowBandTargetLookupCm.paired requested entered matched
  refine ⟨selected,here,b,parent,bulk,picked,same,?_⟩
  simp only [slots,List.getElem?_map,requested,Option.map_some,picked,Item.reply,bulk,NarrowSourceRepliesPairCm.reply]

end NarrowBandTargetCoverageCm

#print axioms NarrowBandTargetCoverageCm.live
