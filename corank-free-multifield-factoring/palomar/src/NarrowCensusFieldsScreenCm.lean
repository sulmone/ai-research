/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusFieldsCm

@[expose] public section

/-! Specialize the repeated census scan to actual coefficient field
requests at the same Brown strip and exact stored ranks. -/
noncomputable section
namespace NarrowCensusFieldsScreenCm

open BitTape BitXCode BitTape.Packing
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)

set_option maxRecDepth 34000
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 100000

structure Carrier {N : ℕ} (base : Request N) where
  ordinal : ℕ
  stamp : T
  rational : Report
  width : ordinal.size≤BitYSource.Rank.width base.s
  paidPoint : Trial.got base ordinal=true

def Carrier.tree {N : ℕ} {base : Request N} (r : Carrier base) :=
  ReachedBandCarrierScreenCm.archive r.ordinal r.stamp r.rational

structure Field {N : ℕ} (entry : T) (base : Request N) where
  id : ℕ
  context : T
  request : Request N
  limit : ℕ
  sameStrip : request.s=base.s
  ready : Trial.Ok entry (.pair (num id) context) request limit

def Field.template {N : ℕ} {entry : T} {base : Request N} (f : Field entry base) :=
  Trial.request (.pair (num f.id) f.context) f.request

theorem same_rank_point {N : ℕ} {entry : T} {base : Request N} (f : Field entry base) (i : ℕ) :
    (f.request.job i).v=(base.job i).v := by
  unfold BitYSource.Rank.Request.job BitYSource.Rank.Job.v BitYSource.Rank.Request.point
  rw [f.sameStrip]

theorem same_rank_test {N : ℕ} {entry : T} {base : Request N} (f : Field entry base) (i : ℕ) :
    Trial.got f.request i=Trial.got base i := by
  unfold Trial.got BitYSource.Rank.Request.job BitYSource.Rank.Job.v BitYSource.Rank.Request.point
  rw [f.sameStrip]

def reply {N : ℕ} {entry : T} {base : Request N} (f : Field entry base)
    (r : Carrier base) (accepted : Bool) (algebraic : Report) : T :=
  if accepted then BandCandidateArchiveCm.row
    (BandCandidateCm.metadata false f.id f.request r.ordinal) r.rational algebraic else .nil

inductive FieldTrace {N : ℕ} {entry : T} {base : Request N} (f : Field entry base) :
    List (Carrier base)→List T→Stream→List Bool→Prop
  | done (w : Stream) : FieldTrace f [] [] w []
  | next {r : Carrier base} {rs : List (Carrier base)} {rows : List T}
      {accepted : Bool} {algebraic : Report} {w : Stream} {coins later : List Bool} {work : ℕ}
      (screen : BandScreenCm.block.Exec
        (state (BandCandidateCm.splitJobs false f.request (f.request.job r.ordinal).v).right true)
        (state (BandCandidateArchiveCm.reply accepted algebraic) false) coins work)
      (covered : Draw.Covers w 0 coins)
      (tail : FieldTrace f rs rows (Fair.drop coins.length w) later) :
      FieldTrace f (r::rs) (reply f r accepted algebraic::rows) w (coins++later)

theorem fieldTrace {N : ℕ} {entry : T} {base : Request N} {f : Field entry base}
    {rs : List (Carrier base)} {rows : List T} {w : Stream} {coins : List Bool}
    (ran : FieldTrace f rs rows w coins) :
    ∃ work, NarrowCarrierSweepCm.Trace (ReachedBandCarrierScreenCm.block entry) f.template
      (rs.map Carrier.tree) rows w coins work := by
  induction ran with
  | done w => exact ⟨0,.done w⟩
  | @next r rs rows accepted algebraic w coins later work screen covered tail ih =>
    have rank : r.ordinal.size≤BitYSource.Rank.width f.request.s := f.sameStrip.symm ▸ r.width
    have point := (same_rank_test f r.ordinal).trans r.paidPoint
    obtain ⟨charge,checked⟩ := ReachedBandCarrierScreenCm.reached (stamp:=r.stamp) (rat:=r.rational)
      f.ready rank point screen
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.next checked covered rest⟩

inductive Batch {N : ℕ} (entry : T) (base : Request N) (paid : List (Carrier base)) :
    List (Field entry base)→List (List T)→Stream→List Bool→Prop
  | done (w : Stream) : Batch entry base paid [] [] w []
  | next {f : Field entry base} {fs : List (Field entry base)} {ys : List T}
      {groups : List (List T)} {w : Stream} {used later : List Bool}
      (pass : FieldTrace f paid ys w used)
      (tail : Batch entry base paid fs groups (Fair.drop used.length w) later) :
      Batch entry base paid (f::fs) (ys::groups) w (used++later)

theorem inspected {N : ℕ} {entry : T} {base : Request N} {paid : List (Carrier base)}
    {fs : List (Field entry base)} {groups : List (List T)} {w : Stream} {coins : List Bool}
    (ran : Batch entry base paid fs groups w coins) :
    ∃ work, NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry) (paid.map Carrier.tree)
      (fs.map Field.template) groups w coins work := by
  induction ran with
  | done w => exact ⟨0,.done w⟩
  | next pass _ ih =>
    obtain ⟨_,rows⟩ := fieldTrace pass
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.next rows rest⟩

theorem reached {N : ℕ} {entry : T} {base : Request N} {paid : List (Carrier base)}
    {fs : List (Field entry base)} {groups : List (List T)} {w : Stream} {coins : List Bool}
    (c : Store NarrowCensusFieldMountCm.Census Cell)
    (saved : c NarrowCarrierRankWalkCm.archive=FieldArchiveDecodeCm.archive (paid.map Carrier.tree))
    (prior : List Cell) (ran : Batch entry base paid fs groups w coins) :
    ∃ work,
      (NarrowCensusFieldsCm.block (ReachedBandCarrierScreenCm.block entry)).Exec
        (NarrowCensusFieldsCm.idle c (batch Field.template fs) prior)
        (NarrowCensusFieldsCm.idle c [] (NarrowCensusFieldsCm.archives groups++prior)) coins (work+1) ∧
      Draw.Covers w 0 coins := by
  obtain ⟨work,trace⟩ := inspected ran
  have ran := NarrowCensusFieldsCm.reached c saved prior trace
  refine ⟨work,?_,ran.2⟩
  simpa only [batch,List.flatMap_map,Function.comp_def,id_eq] using ran.1

end NarrowCensusFieldsScreenCm

#print axioms NarrowCensusFieldsScreenCm.reached
