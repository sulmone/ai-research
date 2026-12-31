/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTargetChoiceCm
public import BulkMatchedOrdinaryCm

@[expose] public section

/-! One clean source with a complete bulk ancestor supplies a
successful target. Other source replies may be empty. -/
noncomputable section
namespace NarrowJoinedWitnessCm

open BitTape BitXCode
open BandShellRequestsCm (Label labels)
open BulkMarkedReportBatchCm (Report)
open BulkMarkedBatchJoinCm (entry entries)
open NarrowSourceRepliesCm (Item exactHits)
open scoped Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

theorem supplied (reports : List Report) (r : Report) (present : r ∈ reports) (l : Label)
    (emitted : l ∈ labels r.shell) (prime : l.prime.Prime) {hi value : ℕ}
    (full : FifthPrintedGateWiring.accepts hi value r.shell.archive.algebraic.factors)
    (hit : ScalarPopulations.hit r.shell.lower l.prime value) :
    ∃ e ∈ entries reports, e.tag=l ∧ e.witness=BulkMarkedArchiveCm.marked r.shell.archive l := by
  let j := BulkMarkedReportBatchCm.item r l emitted
  have inJobs : j ∈ BulkMarkedReportBatchCm.jobs r := by
    apply List.mem_map.mpr
    exact ⟨⟨l,emitted⟩,List.mem_attach _ _,rfl⟩
  have keep : j.good=true := BulkReportCutoffCm.complete prime r.shell.archive l rfl full hit
  refine ⟨entry j,?_,rfl,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,present,List.mem_map.mpr ?_⟩
  exact ⟨j,List.mem_filter.mpr ⟨inJobs,keep⟩,rfl⟩

theorem item_hit {w start : ℕ} {es : List BulkMarkedRadixCm.Entry} {items : List Item}
    (exact : exactHits w es start items) {x : Item} (member : x∈items)
    (coverage : ∃ l∈labels x.source, ∃ e∈es,e.tag=l) :
    x.bulk.isSome=true := by
  induction items generalizing start with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with eq|later
    · subst x
      have found := NarrowSourceRepliesCm.hasReply (w:=w) (start:=start) coverage
      cases e : head.bulk with
      | none => exact (found (exact.2.2.1.mp e)).elim
      | some _ => rfl
    · exact ih exact.2.2.2 later

theorem selected {w start : ℕ} {es : List BulkMarkedRadixCm.Entry} {items : List Item}
    (exact : exactHits w es start items)
    (matchReceipt : ∀ x∈items,x.good)
    (existsClean : ∃ x∈items,∃ l∈labels x.source,∃ e∈es,e.tag=l) :
    ∃ x∈items, ∃ b, x.bulk=some b ∧
      NarrowTargetChoiceCm.first items .nil=PairedBandShellCm.pairReply x.source.archive.tree b.tree .nil ∧
      PairedBandShellCm.Match x.source b := by
  obtain ⟨clean,present,ancestor⟩ := existsClean
  have good := item_hit exact present ancestor
  have has : NarrowTargetChoiceCm.first items .nil≠.nil := by
    intro h
    have rejected := (NarrowTargetChoiceCm.misses items).mp h clean present
    cases cover : clean.bulk with
    | none => simp [cover] at good
    | some _ => simp [Item.reply,NarrowSourceRepliesPairCm.reply,cover,PairedBandShellCm.pairReply] at rejected
  obtain ⟨x,mem,found⟩ := (NarrowTargetChoiceCm.member items .nil).resolve_left has
  cases seen : x.bulk with
  | none =>
    have absent : x.reply=.nil := by simp [Item.reply,NarrowSourceRepliesPairCm.reply,seen]
    exact (has (found.trans absent)).elim
  | some b =>
    exact ⟨x,mem,b,seen,by simpa [Item.reply,NarrowSourceRepliesPairCm.reply,seen] using found,
      matchReceipt x mem b (by simp [seen])⟩

end NarrowJoinedWitnessCm

#print axioms NarrowJoinedWitnessCm.supplied
#print axioms NarrowJoinedWitnessCm.selected
