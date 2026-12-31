/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandShellLabelQueueCm
import all BandShellLabelQueueCm
import all BandShellBulkRoundCm

public section

/-! Keep the reached source archive resident while its actual shell
labels drive the bulk trials. A success carries both archives and
the unread labels. -/
noncomputable section
namespace PairedBandShellCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BandShellRequestsCm (Request Label labels)
open BandArchiveRationalParityCm (Archive)
open BitYProbeCount (packList)

set_option maxHeartbeats 2900000
set_option maxRecDepth 26000

private def openArgs : T := .pair (.mk T.arg (.literal (.bit true))) .nil

private def refused : T := .literal (.pair .nil (.bit false))

private def savePair : T :=
  let reply := T.arg.fst
  let prior := T.arg.snd
  let source := prior.fst.snd
  let paired := T.mk (.mk source reply.fst) reply.snd
  .pair (.branch reply.fst refused (.mk paired (.literal (.bit false)))) .nil

def dispatch (entry : T) := Suspend.step openArgs savePair (BandShellLabelQueueCm.dispatch entry)

def block (source : Draw.Block Pair.Port) (entry : T) :=
  (BandShellBulkRoundCm.collectSource source).seq ((dispatch entry).again .second)

@[expose] def pairReply (source bulk unread : T) : T := .pair (.pair source bulk) unread

/-- Identify the released algebraic key that the marked bulk archive
uses. The source archive retains the original rational target. -/
structure Match (r : Request) (bulk : Archive) : Prop where
  mode : bulk.bulk = true
  key : ∃ l ∈ labels r, bulk.field = l.field ∧ bulk.parent = l.prime ∧ bulk.slope = l.slope

theorem matched_field {r : Request} {bulk : Archive} (h : Match r bulk) :
    bulk.field = r.archive.field := by
  obtain ⟨l, member, same, _, _⟩ := h.key
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
  exact same

private theorem dispatch_pair {entry template bulk : T} (r : Request) (unread : List Label)
    (nonempty : bulk ≠ .nil) {coins : List Bool} {work : ℕ}
    (reached : BandShellLabelQueueCm.Reached entry template (labels r) (BandShellLabelQueueCm.result bulk unread)
      coins work) :
    ∃ cost, (dispatch entry).Exec (state (.pair (BandShellRequestsCm.input r) template) true)
      (state (pairReply r.archive.tree bulk (packList (unread.map Label.tree))) false) coins cost := by
  let old := T.pair (BandShellRequestsCm.input r) template
  let reply := BandShellLabelQueueCm.result bulk unread
  have start : Call openArgs old (.pair old (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  obtain ⟨_, ready⟩ := BandShellBulkRoundCm.released r template
  have searched := ready.seq (BandShellLabelQueueCm.reached reached)
  rw [List.nil_append] at searched
  have kept : Call savePair (.pair reply old)
      (.pair (pairReply r.archive.tree bulk (packList (unread.map Label.tree))) (.bit false)) 30 := by
    apply Call.body
    let env := TreeIO.frame savePair.left (.pair reply old) .nil
    have a : Within .arg env (.pair reply old) 2 := Within.arg
    have formed := ((a.right.left.right.mk a.left.left).mk a.left.right).mk
      (Within.literal (y := .bit false))
    cases hb : bulk with
    | nil => exact (nonempty hb).elim
    | pair x y =>
      have present : Within T.arg.fst.fst env (.pair x y) 4 := by
        have first := a.left.left
        change Within T.arg.fst.fst env bulk 4 at first
        rwa [hb] at first
      change Within _ env (.pair (pairReply r.archive.tree bulk (packList (unread.map Label.tree)))
        (.bit false)) _ at formed
      rw [hb] at formed
      change Within savePair.left env (.pair (pairReply r.archive.tree (.pair x y)
        (packList (unread.map Label.tree))) (.bit false)) 30
      exact (present.yes (a := refused) formed).mono (j := 30) (by decide)
  exact ⟨_, Suspend.go start searched kept⟩

/-- Preserve exactly the source and bulk trees that were reached on
the two consecutive coin prefixes. Dispatch reads the emitted labels. -/
theorem reached {source : Draw.Block Pair.Port} {entry origin template bulk : T}
    (r : Request) (unread : List Label) (nonempty : bulk ≠ .nil)
    {sourceCoins bulkCoins : List Bool} {sourceWork bulkWork : ℕ}
    (opened : source.Exec (state origin true) (state r.archive.tree false) sourceCoins sourceWork)
    (found : BandShellLabelQueueCm.Reached entry template (labels r) (BandShellLabelQueueCm.result bulk unread)
      bulkCoins bulkWork) :
    ∃ cost, (block source entry).Exec
      (state (.pair origin (BandShellBulkRoundCm.config r template)) true)
      (state (pairReply r.archive.tree bulk (packList (unread.map Label.tree))) false)
      (sourceCoins ++ bulkCoins) cost := by
  obtain ⟨_, collected⟩ := BandShellBulkRoundCm.collect_hit r template opened
  obtain ⟨_, routed⟩ := dispatch_pair r unread nonempty found
  exact ⟨_, collected.seq (Suspend.once routed)⟩

theorem source_missed {source : Draw.Block Pair.Port} {entry origin template : T}
    (r : Request) {coins : List Bool} {work : ℕ}
    (ran : source.Exec (state origin true) (state .nil false) coins work) :
    ∃ price, (block source entry).Exec (state (.pair origin (BandShellBulkRoundCm.config r template)) true)
      (state .nil false) coins price := by
  obtain ⟨_, noSource⟩ := BandShellBulkRoundCm.collect_miss r template ran
  exact ⟨_, by simpa only [block, List.append_nil] using
    noSource.seq (Suspend.bypass (P := dispatch entry) (y := .nil))⟩

theorem bulk_missed {source : Draw.Block Pair.Port} {entry origin template : T} (r : Request)
    {sourceCoins bulkCoins : List Bool} {sourceWork bulkWork : ℕ}
    (opened : source.Exec (state origin true) (state r.archive.tree false) sourceCoins sourceWork)
    (found : BandShellLabelQueueCm.Reached entry template (labels r) .nil bulkCoins bulkWork) :
    ∃ price, (block source entry).Exec (state (.pair origin (BandShellBulkRoundCm.config r template)) true)
      (state .nil false) (sourceCoins ++ bulkCoins) price := by
  let old := T.pair (BandShellRequestsCm.input r) template
  obtain ⟨_, first⟩ := BandShellBulkRoundCm.collect_hit r template opened
  obtain ⟨_, queue⟩ := BandShellBulkRoundCm.released r template
  have searched := queue.seq (BandShellLabelQueueCm.reached found)
  rw [List.nil_append] at searched
  have opening : Call openArgs old (.pair old (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  have closing : Call savePair (.pair .nil old) (.pair .nil (.bit false)) 30 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame savePair.left (.pair .nil old) .nil) (.pair .nil old) 2 := Within.arg
    exact (a.left.fst.no Within.literal).mono (by decide)
  have done := Suspend.go opening searched closing
  exact ⟨_, first.seq (Suspend.once done)⟩

end PairedBandShellCm

#print axioms PairedBandShellCm.reached
#print axioms PairedBandShellCm.bulk_missed
