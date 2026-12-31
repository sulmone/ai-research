/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandShellBulkRoundCm

public section

/-! Follow the already emitted field-tagged shell labels until one
bulk job accepts or the queue is exhausted. Keep the original bulk
template available for the next label after a rejection. -/
noncomputable section
namespace BandShellLabelQueueCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BandShellRequestsCm (Label labels)
open BandShellBulkRoundCm (pending)
open BitYProbeCount (packList)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

private def openNext : T := .pair (.mk T.arg (.literal (.bit true))) .nil

private def settle : T :=
  let reply := T.arg.fst
  let old := T.arg.snd
  let rejected := .branch reply.snd (.literal (.pair .nil (.bit false)))
    (.mk (.mk old.fst reply.snd) (.literal (.bit true)))
  .pair (.branch reply.fst rejected (.mk reply (.literal (.bit false)))) .nil

def lap (entry : T) := Suspend.step openNext settle (BandShellBulkRoundCm.next entry)

def block (entry : T) := (lap entry).again .second

@[expose] def result (row : T) (unread : List Label) : T :=
  .pair row (packList (unread.map Label.tree))

theorem empty (entry template : T) :
    ∃ cost, (lap entry).Exec (state (pending template []) true) (state .nil false) [] cost := by
  let q := pending template []
  let reply := T.pair .nil .nil
  have start : Call openNext q (.pair q (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  obtain ⟨_, next⟩ := BandShellBulkRoundCm.empty_exec entry template
  have saved : Call settle (.pair reply q) (.pair .nil (.bit false)) 40 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame settle.left (.pair reply q) .nil) (.pair reply q) 2 := Within.arg
    exact (a.left.left.no (a.left.right.no Within.literal)).mono (by decide)
  exact ⟨_, Suspend.go start next saved⟩

theorem accepted {entry template row : T} {label : Label} (tail : List Label)
    (hasRow : row ≠ .nil) {coins : List Bool} {work : ℕ}
    (ran : (BandBulkRequestCm.block entry).Exec (state (.pair template label.tree) true)
      (state row false) coins work) :
    ∃ cost, (lap entry).Exec (state (pending template (label :: tail)) true)
      (state (result row tail) false) coins cost := by
  let q := pending template (label :: tail)
  let reply := result row tail
  have start : Call openNext q (.pair q (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  obtain ⟨_, next⟩ := BandShellBulkRoundCm.next_exec tail ran
  have saved : Call settle (.pair reply q) (.pair reply (.bit false)) 40 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame settle.left (.pair reply q) .nil) (.pair reply q) 2 := Within.arg
    cases e : row with
    | nil => exact (hasRow e).elim
    | pair x y =>
      have first : Within T.arg.fst.fst
          (TreeIO.frame settle.left (.pair reply q) .nil) (.pair x y) 4 := by
        have first := a.left.left
        change Within T.arg.fst.fst _ row 4 at first
        rwa [e] at first
      exact (first.yes (a.left.mk Within.literal)).mono (by decide)
  exact ⟨_, Suspend.go start next saved⟩

theorem rejected {entry template : T} {label : Label} (nextLabel : Label) (tail : List Label)
    {coins : List Bool} {work : ℕ}
    (ran : (BandBulkRequestCm.block entry).Exec (state (.pair template label.tree) true)
      (state .nil false) coins work) :
    ∃ cost, (lap entry).Exec (state (pending template (label :: nextLabel :: tail)) true)
      (state (pending template (nextLabel :: tail)) true) coins cost := by
  let q := pending template (label :: nextLabel :: tail)
  let reply := result .nil (nextLabel :: tail)
  have start : Call openNext q (.pair q (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  obtain ⟨_, next⟩ := BandShellBulkRoundCm.next_exec (nextLabel :: tail) ran
  have saved : Call settle (.pair reply q)
      (.pair (pending template (nextLabel :: tail)) (.bit true)) 40 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame settle.left (.pair reply q) .nil) (.pair reply q) 2 := Within.arg
    exact (a.left.left.no
      (a.left.right.yes ((a.right.left.mk a.left.right).mk Within.literal))).mono (by decide)
  exact ⟨_, Suspend.go start next saved⟩

theorem last_rejected {entry template : T} {label : Label} {coins : List Bool} {work : ℕ}
    (ran : (BandBulkRequestCm.block entry).Exec (state (.pair template label.tree) true)
      (state .nil false) coins work) :
    ∃ cost, (lap entry).Exec (state (pending template [label]) true)
      (state .nil false) coins cost := by
  let q := pending template [label]
  let reply := result .nil []
  have start : Call openNext q (.pair q (.bit true)) 4 :=
    Call.body (Within.arg.mk Within.literal)
  obtain ⟨_, next⟩ := BandShellBulkRoundCm.next_exec [] ran
  have saved : Call settle (.pair reply q) (.pair .nil (.bit false)) 40 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame settle.left (.pair reply q) .nil) (.pair reply q) 2 := Within.arg
    exact (a.left.left.no (a.left.right.no Within.literal)).mono (by decide)
  exact ⟨_, Suspend.go start next saved⟩

inductive Reached (entry template : T) : List Label → T → List Bool → ℕ → Prop
  | finish {ls out coins cost}
      (ran : (lap entry).Exec (state (pending template ls) true) (state out false) coins cost) :
      Reached entry template ls out coins (cost + 2)
  | next {first second rest out coins tail cost later}
      (miss : (lap entry).Exec (state (pending template (first :: second :: rest)) true)
        (state (pending template (second :: rest)) true) coins cost)
      (more : Reached entry template (second :: rest) out tail later) :
      Reached entry template (first :: second :: rest) out (coins ++ tail) (cost + 2 + later)

theorem reached {entry template : T} {ls : List Label} {out : T} {coins : List Bool} {work : ℕ}
    (h : Reached entry template ls out coins work) :
    (block entry).Exec (state (pending template ls) true) (state out false) coins (work + 1) := by
  suffices h : (lap entry).Travel .second (state (pending template ls) true) (state out false) coins work by
    exact h.exit rfl
  induction h with
  | finish ran => exact ran.travel (by simp [state, Pair.setup]; decide)
  | next miss _ ih => exact (miss.travel (by simp [state, Pair.setup]; decide)).trans ih

def dispatch (entry : T) := BandShellBulkRoundCm.release.seq (block entry)

def cascade (source : Draw.Block Pair.Port) (entry : T) :=
  (BandShellBulkRoundCm.collectSource source).seq ((dispatch entry).again .second)

theorem released {source : Draw.Block Pair.Port} {origin entry template out : T}
    (r : BandShellRequestsCm.Request) {sourceCoins bulkCoins : List Bool} {sourceWork bulkWork : ℕ}
    (archive : source.Exec (state origin true) (state r.archive.tree false) sourceCoins sourceWork)
    (bulk : Reached entry template (labels r) out bulkCoins bulkWork) :
    ∃ cost, (cascade source entry).Exec
      (state (.pair origin (BandShellBulkRoundCm.config r template)) true)
      (state out false) (sourceCoins ++ bulkCoins) cost := by
  obtain ⟨_, first⟩ := BandShellBulkRoundCm.collect_hit r template archive
  obtain ⟨_, queue⟩ := BandShellBulkRoundCm.released r template
  have later := queue.seq (reached bulk)
  have routed := Suspend.once (P := dispatch entry) (by simpa only [dispatch, List.nil_append] using later)
  exact ⟨_, first.seq routed⟩

theorem source_missed {source : Draw.Block Pair.Port} {origin entry template : T}
    (r : BandShellRequestsCm.Request) {coins : List Bool} {sourceWork : ℕ}
    (archive : source.Exec (state origin true) (state .nil false) coins sourceWork) :
    ∃ cost, (cascade source entry).Exec
      (state (.pair origin (BandShellBulkRoundCm.config r template)) true)
      (state .nil false) coins cost := by
  obtain ⟨_, sourceRun⟩ := BandShellBulkRoundCm.collect_miss r template archive
  exact ⟨_, by simpa only [cascade, List.append_nil] using
    sourceRun.seq (Suspend.bypass (P := dispatch entry) (y := .nil))⟩

end BandShellLabelQueueCm

#print axioms BandShellLabelQueueCm.rejected
#print axioms BandShellLabelQueueCm.reached
#print axioms BandShellLabelQueueCm.released
