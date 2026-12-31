/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAlgebraicScanPaidCm
public import NarrowBandScreenRateCm
public import BitTapeTrialWidth
public import Batteries.Tactic.OpenPrivate
import all BitTapeTrialWidth
public import BandCandidateCm
import all BandCandidateCm
import all DeterministicBandCandidateCm
import all BandScreenCm

public section

/-! The actual grouped Trial.Ok and paid rank bound the metadata,
point jobs and rank producer. Accepted report bounds cover the reply. -/
noncomputable section
namespace NarrowUniformCarrierWidthCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width state)
open BitTape.Private.Source (width_left width_right)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (metadata splitJobs jobWidth retainedValue)
open NarrowCensusFieldsScreenCm (Carrier Field)
open BitYPublic.Floor.Rank (encode)
open private archiveProducer exponent visitsCeiling from BandCandidateCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6400000

variable {N : ℕ}

theorem metadata_width {entry ctx : T} {R : Request N} {field i limit : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) : width (metadata bulk field R i) ≤ jobWidth N limit := by
  have full : width (Trial.request (.pair (num field) ctx) R) ≤ limit := ready.2.1
  have fieldWidth : width (num field) ≤ limit :=
    ((width_left (.pair (num field) ctx)).trans (width_left (Trial.request (.pair (num field) ctx) R))).trans full
  have strip := ready.2.2.1.1
  unfold BitYPublic.Floor.Strip.size at strip
  have point := (R.point_width false ready.2.2.1 i rank).point
  have q := Genus.width_num R.s.q
  have slope := Genus.width_num R.s.slope
  have first := Genus.width_num (R.job i).v.1
  have second := Genus.width_num (R.job i).v.2
  have mark : width (.bit bulk) ≤ 3 := by cases bulk <;> decide
  change (R.job i).v.1.size + (R.job i).v.2.size ≤ Request.pointCap false limit at point
  unfold metadata encode jobWidth
  simp only [TreeIO.pair_width]
  omega

theorem jobs_width {R : Request N} {limit i : ℕ}
    (bulk : Bool) (ready : R.sized limit) (rank : i.size ≤ BitYSource.Rank.width R.s)
    (good : Trial.got R i = true) : width (splitJobs bulk R (R.job i).v) ≤ jobWidth N limit := by
  have measured := BandCandidateCm.value_width bulk ready rank
  simpa only [BandCandidateCm.value,good,ite_true] using measured

theorem drawn_width {entry ctx : T} {R : Request N} {limit i : ℕ}
    (ready : Trial.Ok entry ctx R limit) (rank : i.size ≤ BitYSource.Rank.width R.s) :
    width (Trial.drawn ctx R i) ≤ Trial.Sample.cap limit := by
  have bound := rank.trans (Trial.Sample.width_le ready.2.2.1)
  have digits := Genus.width_num i
  have req := ready.2.1
  unfold Trial.drawn Trial.Sample.cap
  rw [TreeIO.pair_width]
  omega

def rankGas (N limit : ℕ) := 40*(Trial.Sample.cap limit+2*jobWidth N limit+1)+visitsCeiling limit+150

def rankBound (entry : T) (N limit : ℕ) := TreeIO.cubic (archiveProducer entry false) (rankGas N limit)

theorem rank_bound {entry ctx : T} {R : Request N} {limit field i : ℕ}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (good : Trial.got R i = true) :
    DeterministicBandCandidateCm.price entry ctx false R i field limit ≤ rankBound entry N limit := by
  have input := drawn_width ready rank
  have jobs := jobs_width false ready.2.2.1 rank good
  have label := metadata_width false ready rank
  have output : width (retainedValue false field R i) ≤ 2*jobWidth N limit+1 := by
    simp only [retainedValue,good,ite_true,TreeIO.pair_width]
    omega
  have guard : BitYPublic.Transaction.rawCharge (R.job i).v ≤ BitYSource.Point.guardCost (Request.pointCap false limit) :=
    BitYSource.Point.guard_le (R.point_width false ready.2.2.1 i rank).point
  unfold DeterministicBandCandidateCm.price rankBound
  apply TreeIO.cubic_bound
  unfold TreeIO.visits BandCandidateCm.visits rankGas visitsCeiling
  omega

theorem output_width {R : Request N} {i field limit rationalBound : ℕ}
    {entry ctx : T} (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (rat alg : Report) (passed : Bool)
    (ratFits : BitYSparse.FactorRoom rationalBound rat.factors) (algFits : BitYSource.Point.proper N alg) :
    width (NarrowCarrierAlgebraicBillCm.result R field i rat alg passed) ≤
      jobWidth N limit+Trial.fs rationalBound+Trial.fs (3*N.size+1)+3 := by
  have head := metadata_width false ready rank
  have r := Trial.factors_size ratFits
  have a := Trial.factors_size algFits.1
  rw [←Trial.factors] at r a
  cases passed <;> simp only [NarrowCarrierAlgebraicBillCm.result,Bool.false_eq_true,ite_false,ite_true,
    BandCandidateArchiveCm.row,TreeIO.pair_width,TreeIO.nil_width] <;> omega

end NarrowUniformCarrierWidthCm

#print axioms NarrowUniformCarrierWidthCm.metadata_width
#print axioms NarrowUniformCarrierWidthCm.rank_bound
#print axioms NarrowUniformCarrierWidthCm.output_width
