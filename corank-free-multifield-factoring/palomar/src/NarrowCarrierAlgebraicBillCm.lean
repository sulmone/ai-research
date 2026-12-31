/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedBandCarrierScreenCm
public import Batteries.Tactic.OpenPrivate
import all ReachedBandCarrierScreenCm
public import BandCarrierAlgebraicCm
import all BandCarrierAlgebraicCm

public section

/-! Expose the exact work of the original retained-carrier algebraic
callback, keeping the rank, report and coefficient field unchanged. -/
noncomputable section
namespace NarrowCarrierAlgebraicBillCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs retainedValue metadata)
open private openRank keepRank openAlg finish opener preserved stored from BandCarrierAlgebraicCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 5800000

@[expose] def result {N : ℕ} (R : Request N) (field i : ℕ) (rat alg : Report) (accepted : Bool) : T :=
  if accepted then BandCandidateArchiveCm.row (metadata false field R i) rat alg else .nil

def rankPrice {N : ℕ} (entry ctx : T) (R : Request N) (limit field i : ℕ) (rat : Report) :=
  let drawn := Trial.drawn (.pair (num field) ctx) R i
  let jobs := splitJobs false R (R.job i).v
  let label := metadata false field R i
  let rational := ScreenReport.output rat
  Suspend.roundFee openRank keepRank (.pair drawn rational) drawn (.pair jobs label)
    (.pair jobs.right (.pair label rational)) true true 5 25
    (DeterministicBandCandidateCm.price entry ctx false R i field limit+1+3)

def reportPrice {N : ℕ} (R : Request N) (field i : ℕ) (rat alg : Report) (accepted : Bool) (work : ℕ) :=
  let job := (splitJobs false R (R.job i).v).right
  let label := metadata false field R i
  Suspend.roundFee openAlg finish (.pair job (.pair label (ScreenReport.output rat))) job
    (BandCandidateArchiveCm.reply accepted alg) (result R field i rat alg accepted) true false 5 25 work

def innerPrice {N : ℕ} (entry ctx : T) (R : Request N) (limit field i : ℕ) (rat alg : Report)
    (accepted : Bool) (work : ℕ) :=
  rankPrice entry ctx R limit field i rat+1+(reportPrice R field i rat alg accepted work+2+1)

theorem reachedInner {N : ℕ} {entry ctx : T} {R : Request N} {limit field i work : ℕ}
    {coins : List Bool} {rat alg : Report} {accepted : Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (good : Trial.got R i = true)
    (actual : BandScreenCm.block.Exec (state (splitJobs false R (R.job i).v).right true)
      (state (BandCandidateArchiveCm.reply accepted alg) false) coins work) :
    (BandCarrierAlgebraicCm.block entry).Exec (state (BandCarrierAlgebraicCm.input field ctx R i rat) true)
      (state (if accepted then BandCandidateArchiveCm.row (metadata false field R i) rat alg else .nil) false)
      coins (innerPrice entry ctx R limit field i rat alg accepted work) := by
  let drawn := Trial.drawn (.pair (num field) ctx) R i
  let jobs := splitJobs false R (R.job i).v
  let labelData := metadata false field R i
  have rankRun := DeterministicBandCandidateCm.mounted false ready rank
  simp only [retainedValue, good, ite_true] at rankRun
  have shape : T.pair jobs.left jobs.right = jobs := by simp only [jobs,splitJobs]; rfl
  have committed := preserved jobs.left jobs.right labelData (ScreenReport.output rat) drawn
  rw [shape] at committed
  have sealed : (Block.clear Pair.Port.second).Exec (state (.pair jobs labelData) true)
      (state (.pair jobs labelData) false) 3 :=
    Block.clear_exec _ (a:=[.bit true]) rfl rfl (by intro p off; cases p <;> first | rfl | exact (off rfl).elim)
  have readyAlg := Suspend.go (opener drawn (ScreenReport.output rat)) (rankRun.seq sealed).draw committed
  have algRun := Suspend.go (opener jobs.right (.pair labelData (ScreenReport.output rat))) actual
    (stored jobs.right labelData rat alg accepted)
  simpa only [BandCarrierAlgebraicCm.block,BandCarrierAlgebraicCm.prepare,BandCarrierAlgebraicCm.screen,
    innerPrice,rankPrice,reportPrice,openRank,openAlg,result,BandCarrierAlgebraicCm.input,drawn,jobs,labelData,
    List.nil_append] using readyAlg.seq (Suspend.once algRun)

end NarrowCarrierAlgebraicBillCm

namespace NarrowReachedCarrierAlgebraicBillCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs)
open NarrowCarrierAlgebraicBillCm (result innerPrice reachedInner)
open private mount mounted finish from ReachedBandCarrierScreenCm

def price {N : ℕ} (entry ctx stamp : T) (R : Request N) (limit field i : ℕ) (rat alg : Report)
    (accepted : Bool) (work : ℕ) :=
  let start := ReachedBandCarrierScreenCm.input (Trial.request (.pair (num field) ctx) R) i stamp rat
  let req := BandCarrierAlgebraicCm.input field ctx R i rat
  let out := result R field i rat alg accepted
  Suspend.roundFee mount finish start req out out true false 21 6 (innerPrice entry ctx R limit field i rat alg accepted work)

theorem reached {N : ℕ} {entry ctx stamp : T} {R : Request N}
    {limit field i work : ℕ} {coins : List Bool} {rat alg : Report} {accepted : Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (good : Trial.got R i=true)
    (actual : BandScreenCm.block.Exec (state (splitJobs false R (R.job i).v).right true)
      (state (BandCandidateArchiveCm.reply accepted alg) false) coins work) :
    (ReachedBandCarrierScreenCm.block entry).Exec
      (state (ReachedBandCarrierScreenCm.input (Trial.request (.pair (num field) ctx) R) i stamp rat) true)
      (state (result R field i rat alg accepted) false) coins (price entry ctx stamp R limit field i rat alg accepted work) := by
  let out := result R field i rat alg accepted
  let start := ReachedBandCarrierScreenCm.input (Trial.request (.pair (num field) ctx) R) i stamp rat
  have keep : Call finish (.pair out start) (.pair out (.bit false)) 6 :=
    Call.body ((Within.arg.left.mk Within.literal).mono (by decide))
  exact Suspend.go (mounted _ _ _ _) (reachedInner ready rank good actual) keep

end NarrowReachedCarrierAlgebraicBillCm

#print axioms NarrowCarrierAlgebraicBillCm.reachedInner
#print axioms NarrowReachedCarrierAlgebraicBillCm.reached
