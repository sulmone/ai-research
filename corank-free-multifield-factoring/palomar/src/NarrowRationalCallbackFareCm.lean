/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalLapEnvelopeCm
public import Batteries.Tactic.OpenPrivate
public import BandCandidateCm
import all BandCandidateCm
public import BandRationalCarrierCm
import all BandRationalCarrierCm
public import BandParentCm
public import NarrowUniformCarrierRateCm
import all NarrowUniformCarrierRateCm
import all NarrowRationalParentFareCm
import all NarrowGroupedStripRankRejectCm
import all NarrowGroupedStripRankReplayCm
import all BandScreenCm

public section

/-! Pay the deterministic rank producer in all branches. The valid
branch adds its actual rational parent receipt. Padding and malformed
division use the same local fee envelope. -/
noncomputable section
namespace NarrowRationalCallbackFareCm

open BitTape BitXCode BitYBackend Filter
open TreeIO (width)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowGroupedStripRationalSoundCm (job)
open NarrowGroupedStripRankReplayCm (answer)
open NarrowRationalReadStepCm (flags fee)
open NarrowRationalParentFareCm (area parentBound)
open NarrowCarrierRankWalkCm (reply lapBound)
open NarrowUniformCarrierWidthCm (rankGas metadata_width jobs_width drawn_width)
open NarrowRationalLapEnvelopeCm (scanned)
open BandCandidateCm (retainedValue splitJobs jobWidth)
open FifthOwnRationalPopulation (rationalCutoff)
open private visitsCeiling archiveProducer from BandCandidateCm
open private extract finish from BandRationalCarrierCm
open BandParentCm (openProgram)
open private fs_rate job_rate suspend_rate drawn_rate visits_rate from NarrowUniformCarrierRateCm

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 7000000

def producer (entry : T) (bulk : Bool) (N L : ℕ) := TreeIO.cubic (archiveProducer entry bulk) (rankGas N L)

def workBound (entry : T) (bulk : Bool) (N L : ℕ) :=
  producer entry bulk N L+Suspend.price extract finish (area N L)+parentBound N L+8

def fare (entry : T) (bulk : Bool) (N L C : ℕ) :=
  NarrowRationalLapEnvelopeCm.ceiling L C (area N L)+workBound entry bulk N L

variable {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {field i L : ℕ}

theorem retained_width (ready : Trial.Ok entry (.pair (num field) ctx) R L)
    (rank : i.size ≤ BitYSource.Rank.width R.s) :
    width (retainedValue bulk field R i)≤2*jobWidth N L+1 := by
  cases got : Trial.got R i with
  | false => simp only [retainedValue,got,Bool.false_eq_true,ite_false,TreeIO.nil_width]; omega
  | true =>
    have jobs := jobs_width bulk ready.2.2.1 rank got
    have label := metadata_width bulk ready rank
    simp only [retainedValue,got,ite_true,TreeIO.pair_width]
    omega

theorem producer_fee (ready : Trial.Ok entry (.pair (num field) ctx) R L)
    (rank : i.size ≤ BitYSource.Rank.width R.s) :
    DeterministicBandCandidateCm.price entry ctx bulk R i field L ≤ producer entry bulk N L := by
  have body := drawn_width ready rank
  have out := retained_width (bulk:=bulk) ready rank
  have guard : BitYPublic.Transaction.rawCharge (R.job i).v ≤ BitYSource.Point.guardCost (Request.pointCap false L) :=
    BitYSource.Point.guard_le (R.point_width false ready.2.2.1 i rank).point
  unfold DeterministicBandCandidateCm.price producer
  apply TreeIO.cubic_bound
  unfold TreeIO.visits BandCandidateCm.visits rankGas visitsCeiling
  omega

private theorem width_job_pair (ready : Trial.Ok entry (.pair (num field) ctx) R L)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true) :
    width (retainedValue bulk field R i) ≤ area N L ∧
    width (splitJobs bulk R (R.job i).v).left ≤ area N L := by
  have raw := retained_width (bulk:=bulk) ready rank
  have jobs := jobs_width bulk ready.2.2.1 rank got
  have selected := (BitTape.Private.Source.width_left (splitJobs bulk R (R.job i).v)).trans jobs
  exact ⟨raw.trans (by unfold area; omega),selected.trans (by unfold area; omega)⟩

theorem valid_work {rat : Report} {used left : List Bool} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R L) (rank : i.size ≤ BitYSource.Rank.width R.s)
    (got : Trial.got R i=true) (stock : R.params.y ≤ rationalCutoff N)
    (read : BitYSource.read rh grh false N R.params.base R.params.y
      (job R bulk i).quotient.cofactor (used++left)=some (rat,left)) :
    let j := job R bulk i
    let passed := flags j rat
    NarrowGroupedStripRankReplayCm.price entry ctx bulk field R i L passed rat (fee j rat) ≤ workBound entry bulk N L ∧
      width (reply (answer bulk field R i passed rat)) ≤ area N L := by
  intro j passed
  have work : fee j rat ≤ parentBound N L := NarrowRationalParentFareCm.parent_fee rh grh ready.2.2.1 rank got stock read
  have produce := producer_fee (bulk:=bulk) ready rank
  obtain ⟨raw,request⟩ := width_job_pair (bulk:=bulk) ready rank got
  have out := NarrowRationalReadStepCm.report_width rh grh read
  have label := metadata_width bulk ready rank
  have mark (b : Bool) : width (.bit b)≤3 := by cases b <;> decide
  have marked := mark passed
  have record : width (BandCandidateArchiveCm.reply passed rat) ≤ area N L := by
    unfold BandCandidateArchiveCm.reply
    rw [TreeIO.pair_width]
    unfold area
    omega
  have emitted : width (reply (answer bulk field R i passed rat)) ≤ area N L := by
    cases passed <;> simp only [answer,reply,Bool.false_eq_true,ite_false,ite_true,TreeIO.nil_width,TreeIO.pair_width] <;>
      unfold area <;> omega
  have joined : Suspend.roundFee extract finish (retainedValue bulk field R i) (splitJobs bulk R (R.job i).v).left
      (BandCandidateArchiveCm.reply passed rat) (reply (answer bulk field R i passed rat)) true false 8 20 (fee j rat)+1 ≤
      Suspend.price extract finish (area N L)+fee j rat :=
    Suspend.fits extract finish true false (fee j rat) raw request record emitted
      (show 8 ≤ area N L by unfold area; omega) (show 20 ≤ area N L by unfold area; omega)
  refine ⟨?_,emitted⟩
  unfold NarrowGroupedStripRankReplayCm.price workBound
  dsimp only
  omega

theorem invalid_work (ready : Trial.Ok entry (.pair (num field) ctx) R L) (rank : i.size ≤ BitYSource.Rank.width R.s)
    (got : Trial.got R i=true) :
    NarrowGroupedStripRankRejectCm.malformedPrice entry ctx R bulk field i L ≤ workBound entry bulk N L := by
  let j := job R bulk i
  have parse := NarrowRationalParentFareCm.parse_bounded (bulk:=bulk) ready.2.2.1 rank got false
  have produce := producer_fee (bulk:=bulk) ready rank
  obtain ⟨raw,request⟩ := width_job_pair (bulk:=bulk) ready rank got
  have blank : width (.nil : T) ≤ area N L := by rw [TreeIO.nil_width]; unfold area; omega
  have joined : Suspend.roundFee extract finish (retainedValue bulk field R i) (splitJobs bulk R (R.job i).v).left
      .nil .nil true false 8 20 (TreeIO.bill openProgram (job R bulk i).input (job R bulk i).ready false (job R bulk i).parseCost+1+1)+1 ≤
      Suspend.price extract finish (area N L)+(TreeIO.bill openProgram (job R bulk i).input (job R bulk i).ready false (job R bulk i).parseCost+1+1) :=
    Suspend.fits extract finish true false
      (TreeIO.bill openProgram (job R bulk i).input (job R bulk i).ready false (job R bulk i).parseCost+1+1)
      raw request blank blank
      (show 8 ≤ area N L by unfold area; omega) (show 20 ≤ area N L by unfold area; omega)
  have parseLimit : NarrowRationalParentFareCm.parseBound N L ≤ parentBound N L := by
    unfold parentBound
    omega
  unfold NarrowGroupedStripRankRejectCm.malformedPrice workBound
  dsimp only
  omega

theorem padding_work (ready : Trial.Ok entry (.pair (num field) ctx) R L) (rank : i.size ≤ BitYSource.Rank.width R.s) :
    DeterministicBandCandidateCm.price entry ctx bulk R i field L+1+1 ≤ workBound entry bulk N L := by
  have produce := producer_fee (bulk:=bulk) ready rank
  unfold workBound
  omega

theorem rate (entry : T) (bulk : Bool) {X : ℕ → Type} {L C : Cost X} (l : Rate 0 L) (c : Rate 0 C) :
    Rate 0 (fun N x=>fare entry bulk N (L N x) (C N x)) := by
  let constant := Rate.c (X:=X)
  have width := fs_rate (((constant 3).left Rate.bits).add (constant 1))
  have wire : Rate 0 (fun N x=>area N (L N x)) := (constant 8).left
    ((((((Rate.bits.add l).add (Request.point_rate true l)).add (job_rate l)).add width).add
      (BitYFlagAccept.report_rate X)).add (constant 100))
  have gas : Rate 0 (fun N x=>rankGas N (L N x)) :=
    ((((constant 40).left (((drawn_rate l).add ((constant 2).left (job_rate l))).add (constant 1))).add
      (visits_rate l)).add (constant 150))
  have build : Rate 0 (fun N x=>producer entry bulk N (L N x)) := by
    simpa only [producer,zero_add] using TreeIO.cubic_rate (archiveProducer entry bulk) gas
  have wrapped := suspend_rate extract finish wire
  have parent := NarrowRationalParentFareCm.bound_rate l
  have drain := NarrowRationalLapEnvelopeCm.rate l c wire
  exact drain.add (((build.add wrapped).add parent).add (constant 8))

end NarrowRationalCallbackFareCm

#print axioms NarrowRationalCallbackFareCm.valid_work
#print axioms NarrowRationalCallbackFareCm.invalid_work
#print axioms NarrowRationalCallbackFareCm.rate
