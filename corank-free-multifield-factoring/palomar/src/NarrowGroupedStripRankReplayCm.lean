/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRationalSoundCm
public import Batteries.Tactic.OpenPrivate
public import BandRationalCarrierCm
import all BandRationalCarrierCm

public section

/-! Project one reached rational report into the capped rank lap with
its exact clock and physical ranked label. -/
noncomputable section
namespace NarrowGroupedStripRankReplayCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs metadata retainedValue)
open NarrowCarrierRankWalkCm (header reply packet visits Transcript lapBound)
open private extract extracted finish finalized from BandRationalCarrierCm

set_option maxRecDepth 34500
set_option maxHeartbeats 4500000

@[expose] def answer {N : ℕ} (bulk : Bool) (field : ℕ) (R : Request N) (i : ℕ) (accepted : Bool) (rat : Report) :
    Option (T×T) :=
  if accepted then some (metadata bulk field R i,ScreenReport.output rat) else none

def price {N : ℕ} (entry ctx : T) (bulk : Bool) (field : ℕ) (R : Request N)
    (i limit : ℕ) (accepted : Bool) (rat : Report) (screenWork : ℕ) :=
  let raw := retainedValue bulk field R i
  let jobs := splitJobs bulk R (R.job i).v
  let result := BandCandidateArchiveCm.reply accepted rat
  DeterministicBandCandidateCm.price entry ctx bulk R i field limit+1+
    (Suspend.roundFee extract finish raw jobs.left result (reply (answer bulk field R i accepted rat))
      true false 8 20 screenWork+2+1)

theorem replay {N : ℕ} {entry ctx : T} {R : Request N} {limit field i screenWork : ℕ}
    {coins : List Bool} {rat : Report} {accepted : Bool} (bulk : Bool)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (screen : BandParentCm.block.Exec (state (splitJobs bulk R (R.job i).v).left true)
      (state (BandCandidateArchiveCm.reply accepted rat) false) coins screenWork) :
    (BandRationalCarrierCm.block entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state (reply (answer bulk field R i accepted rat)) false) coins
      (price entry ctx bulk field R i limit accepted rat screenWork) := by
  have mounted := DeterministicBandCandidateCm.mounted bulk ready width
  simp only [retainedValue,got,ite_true] at mounted
  let jobs := splitJobs bulk R (R.job i).v
  let label := metadata bulk field R i
  have run := Suspend.go (extracted jobs.left jobs.right label) screen
    (finalized jobs.left jobs.right label rat accepted)
  have pair : T.pair jobs.left jobs.right=jobs := rfl
  have out : (if accepted then BandRationalCarrierCm.carrier label rat else .nil)=
      reply (answer bulk field R i accepted rat) := by cases accepted <;> rfl
  rw [pair,out] at run
  simpa only [BandRationalCarrierCm.block,BandRationalCarrierCm.screen,price,retainedValue,got,ite_true,
    List.nil_append,jobs,label] using mounted.draw.seq (Suspend.once run)

def rankPrice {N : ℕ} (entry ctx : T) (bulk : Bool) (field : ℕ) (R : Request N)
    (i limit fuel cap : ℕ) (accepted : Bool) (rat : Report) (screenWork : ℕ) :=
  let req := Trial.request (.pair (num field) ctx) R
  let picked := answer bulk field R i accepted rat
  Suspend.roundFee NarrowCarrierRankWalkCm.openRank NarrowCarrierRankWalkCm.closeRank
    (header req i (fuel+1) cap) (Trial.drawn (.pair (num field) ctx) R i) (reply picked) (packet req i fuel cap picked)
    true true 24 (visits i fuel cap) (price entry ctx bulk field R i limit accepted rat screenWork)

theorem ranked {N : ℕ} {entry ctx : T} {R : Request N} {limit field i fuel cap screenWork : ℕ}
    {coins : List Bool} {rat : Report} {accepted : Bool} (bulk : Bool)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (screen : BandParentCm.block.Exec (state (splitJobs bulk R (R.job i).v).left true)
      (state (BandCandidateArchiveCm.reply accepted rat) false) coins screenWork) :
    let req := Trial.request (.pair (num field) ctx) R
    (NarrowCarrierRankWalkCm.scanRank entry bulk).Exec (state (header req i (fuel+1) cap) true)
      (state (packet req i fuel cap (answer bulk field R i accepted rat)) true) coins
      (rankPrice entry ctx bulk field R i limit fuel cap accepted rat screenWork) :=
  NarrowCarrierRankWalkCm.ranked bulk (replay bulk ready width got screen)

theorem report_step {N : ℕ} {entry ctx : T} {R : Request N} {limit field i cap screenWork fare : ℕ}
    {coins tail : List Bool} {rat : Report} {accepted : Bool} {bulk : Bool} {rest : List (Option (T×T))}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (screen : BandParentCm.block.Exec (state (splitJobs bulk R (R.job i).v).left true)
      (state (BandCandidateArchiveCm.reply accepted rat) false) coins screenWork)
    (budget : lapBound (Trial.request (.pair (num field) ctx) R) i rest.length cap
      (rankPrice entry ctx bulk field R i limit rest.length cap accepted rat screenWork) (answer bulk field R i accepted rat)≤fare)
    (next : Transcript entry (Trial.request (.pair (num field) ctx) R) bulk fare (i+1)
      (NarrowCarrierRankWalkCm.remaining (answer bulk field R i accepted rat) cap) rest tail) :
    Transcript entry (Trial.request (.pair (num field) ctx) R) bulk fare i cap
      (answer bulk field R i accepted rat::rest) (coins++tail) :=
  .step (ranked bulk ready width got screen) budget next

end NarrowGroupedStripRankReplayCm

#print axioms NarrowGroupedStripRankReplayCm.replay
#print axioms NarrowGroupedStripRankReplayCm.report_step
