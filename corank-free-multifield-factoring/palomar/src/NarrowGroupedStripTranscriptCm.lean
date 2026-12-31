/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripQueueCm
public import NarrowGroupedStripCarriersCm
public import NarrowScheduledCapsCm
public import Batteries.Tactic.OpenPrivate
public import NarrowGroupQueueCm

public section

/-! Project typed rational and algebraic observations to the reached
paid queue. Cleanup uses only unpreserved local tapes. -/
noncomputable section
namespace NarrowGroupedStripTranscriptCm

open BitTape BitXCode BitTape.Packing
open NarrowAddressRunsCm (Group requests)
open NarrowFieldPacketRequestsCm (Kind)
open NarrowGroupedStripCarriersCm (Certified)
open NarrowGroupedStripSpentCm (spare)
open NarrowCensusFieldsScreenCm (Carrier Field Batch)
open NarrowCarrierRankWalkCm (fuel Transcript)
open NarrowCensusFieldMountCm (entries)
open NarrowCensusFieldsCm (archives)
open NarrowGroupQueueCm (workStore preserve)

set_option maxRecDepth 34500
set_option maxHeartbeats 6300000

@[expose] def clearCap {N : ℕ} (g : Group N) (cap : ℕ) (answers : List (Option (T×T)))
    (screened : List (List T)) (tail : List Cell) :=
  (Finset.univ : Finset NarrowGroupQueueCm.Tape).sup (fun i=>
    if preserve i then 0 else (workStore g (spare cap answers) answers screened tail [] i).length)

theorem clear_le {N : ℕ} (g : Group N) (cap : ℕ) (answers : List (Option (T×T)))
    (screened : List (List T)) (tail : List Cell) (i : NarrowGroupQueueCm.Tape) (off : preserve i=false) :
    (workStore g (spare cap answers) answers screened tail [] i).length≤clearCap g cap answers screened tail := by
  unfold clearCap
  have charged := Finset.le_sup
    (f:=fun i : NarrowGroupQueueCm.Tape=>if preserve i then 0 else
      (workStore g (spare cap answers) answers screened tail [] i).length)
    (Finset.mem_univ i)
  simpa only [off,Bool.false_eq_true,ite_false] using charged

structure Census {N : ℕ} (entry : T) (bulk : Bool) (cap : ℕ) (g : Group N) (w : Stream)
    (first : List Bool) where
  field : ℕ
  answers : List (Option (T×T))
  fare : ℕ
  paid : List (Carrier g.head.request)
  physical : Transcript entry (Trial.request g.head.ctx g.head.request) bulk fare 0 cap answers first
  length : answers.length=fuel g.head.request.s
  fit : answers.countP Option.isSome≤cap
  cover : Draw.Covers w 0 first
  stored : paid.map Carrier.tree=entries 0 answers

@[expose] def Census.certified {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ} {g : Group N} {w : Stream}
    {first : List Bool} (field localFare : ℕ) (answers : List (Option (T×T)))
    (physical : Transcript entry (Trial.request g.head.ctx g.head.request) bulk localFare 0 cap answers first)
    (length : answers.length=fuel g.head.request.s) (fit : answers.countP Option.isSome≤cap)
    (cover : Draw.Covers w 0 first) (typed : Certified g.head.request bulk field 0 answers) :
    Census entry bulk cap g w first :=
  let found := NarrowGroupedStripCarriersCm.receipt typed
  ⟨field,answers,localFare,Classical.choose found,physical,length,fit,cover,(Classical.choose_spec found).1⟩

structure Screens {N : ℕ} (entry : T) (bulk : Bool) (cap : ℕ) (g : Group N) (w : Stream)
    (first last : List Bool) (census : Census entry bulk cap g w first) (ys : List (List T)) where
  fields : List (Field entry g.head.request)
  addresses : fields.map Field.template=g.raw
  reached : Batch entry g.head.request census.paid fields ys (Fair.drop first.length w) last

@[expose] def scheduledCap (N : ℕ) : Kind→ℕ
  | .source=>NarrowScheduledCapsCm.sourceCap N
  | .evenBulk | .oddBulk=>NarrowScheduledCapsCm.bulkCap N

inductive TypedTrace {N : ℕ} (entry : T) (bulk : Bool) (cap : ℕ) :
    List (Group N)→List Cell→Stream→List Bool→Prop
  | done (w : Stream) : TypedTrace entry bulk cap [] [] w []
  | next {g : Group N} {gs : List (Group N)} {ys : List (List T)} {out : List Cell}
      {w : Stream} {first last tail : List Bool}
      (census : Census entry bulk cap g w first)
      (screens : Screens entry bulk cap g w first last census ys)
      (rest : TypedTrace entry bulk cap gs out (Fair.drop (first++last).length w) tail) :
      TypedTrace entry bulk cap (g::gs) (out++archives ys) w ((first++last)++tail)

theorem project {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ} {gs : List (Group N)}
    {out : List Cell} {w : Stream} {coins : List Bool} (trace : TypedTrace entry bulk cap gs out w coins) :
    ∃ work,NarrowGroupedStripQueueCm.Trace entry bulk cap gs out w coins work := by
  induction trace with
  | done w => exact ⟨0,.done w⟩
  | @next g gs ys out w first last tail census algebraic rest ih =>
    obtain ⟨work,reached⟩ := NarrowCensusFieldsScreenCm.inspected algebraic.reached
    rw [census.stored,algebraic.addresses] at reached
    obtain ⟨remaining,done⟩ := ih
    have cleanup := clear_le g cap census.answers ys (requests cap gs)
    exact ⟨_,.next census.physical census.length census.fit census.cover reached cleanup done⟩

theorem reached {N : ℕ} {entry : T} {kind : Kind} {gs : List (Group N)} {out : List Cell}
    {w : Stream} {coins : List Bool} (prior : List Cell)
    (trace : TypedTrace entry (NarrowGroupedStripCm.bulk kind) (scheduledCap N kind) gs out w coins) :
    ∃ work,(NarrowGroupQueueCm.block entry (NarrowGroupedStripCm.bulk kind)).Exec
      (NarrowGroupQueueCm.start (requests (scheduledCap N kind) gs) prior)
      (NarrowGroupQueueCm.start [] (out++prior)) coins (work+1) ∧ Draw.Covers w 0 coins := by
  obtain ⟨work,raw⟩ := project trace
  exact ⟨work,NarrowGroupedStripQueueCm.reached prior raw⟩

end NarrowGroupedStripTranscriptCm

#print axioms NarrowGroupedStripTranscriptCm.project
#print axioms NarrowGroupedStripTranscriptCm.reached
