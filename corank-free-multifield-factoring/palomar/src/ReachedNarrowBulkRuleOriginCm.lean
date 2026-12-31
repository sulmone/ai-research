/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedOrdinaryCm
public import BitYLocalAccess
import all BitYLocalAccess

@[expose] public section

/-! Identify the original ordinary report behind a selected reached bulk tree. -/
noncomputable section
namespace ReachedNarrowBulkRuleOriginCm

open BitTape BitXCode
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request Label)
open NarrowSourceRepliesCm (Item exactHits localReplies reply_entry)
open BulkMarkedRadixCm (Entry)
open BulkMarkedReportBatchCm (Report)
open BulkMarkedBatchJoinCm (entries active entry)
open NarrowSourceRepliesFencesCm (lastTicket)

set_option maxRecDepth 37500
set_option maxHeartbeats 6900000
set_option synthInstance.maxSize 125000

private theorem tape_inj : Function.Injective TreeIO.tape := by
  intro a b tape
  have words : TreeIO.word a=TreeIO.word b :=
    List.map_injective_iff.mpr (show Function.Injective Cell.bit from fun _ _ h=>Cell.bit.inj h) tape
  have left := TreeIO.reads a [] .nil
  have right := TreeIO.reads b [] .nil
  rw [words] at left
  exact (T.pair.inj (BitYLocal.unique left right.value)).1

theorem selected_entry {w i : ℕ} {es : List Entry} {items : List Item}
    (actual : exactHits w es i items) {item : Item} (seen : item∈items)
    {bulk : Archive} (hit : item.bulk=some bulk) :
    ∃ e∈es,e.tag∈BandShellRequestsCm.labels item.source ∧ e.witness.tree=bulk.tree := by
  induction items generalizing i with
  | nil => cases seen
  | cons a rest ih =>
    rcases List.mem_cons.mp seen with here|pending
    · subst a
      cases reachedRows : localReplies w es i item.source with
      | nil =>
        have none := actual.2.2.1.mpr reachedRows
        rw [none] at hit
        cases hit
      | cons row rs =>
        have paired : row∈localReplies w es i item.source := reachedRows.symm ▸ List.mem_cons_self
        obtain ⟨e,mem,tag,data,_⟩ := reply_entry paired
        have native := actual.2.1
        rw [reachedRows,hit] at native
        change bits row.2=TreeIO.tape bulk.tree at native
        rw [data] at native
        exact ⟨e,mem,tag,tape_inj native⟩
    · exact ih (i:=lastTicket i a.source) actual.2.2.2 pending

theorem ordinary_entry (reports : List Report) (e : Entry) (mem : e∈entries reports) :
    ∃ r∈reports,∃ l∈BandShellRequestsCm.labels r.shell,
      e.tag=l ∧ e.witness=BulkMarkedArchiveCm.marked r.shell.archive l := by
  obtain ⟨r,here,chosen⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,live,same⟩ := List.mem_map.mp chosen
  have existsJob := (List.mem_filter.mp live).1
  obtain ⟨l,_,found⟩ := List.mem_map.mp existsJob
  subst j
  subst e
  exact ⟨r,here,l.val,l.property,rfl,rfl⟩

theorem origin {w i : ℕ} {reports : List Report} {items : List Item}
    (matched : exactHits w (entries reports) i items) {item : Item} (seen : item∈items)
    {bulk : Archive} (hit : item.bulk=some bulk) :
    ∃ r∈reports,∃ l∈BandShellRequestsCm.labels r.shell,
      l∈BandShellRequestsCm.labels item.source ∧
      bulk.tree=(BulkMarkedArchiveCm.marked r.shell.archive l).tree := by
  obtain ⟨e,mem,tag,wire⟩ := selected_entry matched seen hit
  obtain ⟨r,here,l,found,lk,shape⟩ := ordinary_entry reports e mem
  exact ⟨r,here,l,found,lk ▸ tag,wire.symm.trans (congrArg BandArchiveRationalParityCm.Archive.tree shape)⟩

end ReachedNarrowBulkRuleOriginCm

#print axioms ReachedNarrowBulkRuleOriginCm.origin
