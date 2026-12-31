/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCarrierAlgebraicCm
public import NarrowCarrierRankWalkCm

public section

/-! Remount the physical census ordinal and accepted rational report
on the field-specific algebraic request. -/
noncomputable section
namespace ReachedBandCarrierScreenCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs metadata)

set_option maxRecDepth 29000
set_option maxHeartbeats 4400000

@[expose] def archive (i : ℕ) (stamp : T) (rat : Report) : T :=
  .pair (num i) (BandRationalCarrierCm.carrier stamp rat)

@[expose] def input (trial : T) (i : ℕ) (stamp : T) (rat : Report) : T :=
  .pair trial (archive i stamp rat)

private def mount : T :=
  let rank := T.arg.snd.fst
  let report := T.arg.snd.snd.snd
  .pair (((rank.mk T.arg.fst).mk report).mk (.literal (.bit true))) .nil

private def finish : T := .pair (T.arg.fst.mk (.literal (.bit false))) .nil

def block (entry : T) := Suspend.step mount finish (BandCarrierAlgebraicCm.block entry)

private theorem mounted (trial : T) (i : ℕ) (stamp : T) (rat : Report) :
    Call mount (input trial i stamp rat)
      (.pair (.pair (.pair (num i) trial) (ScreenReport.output rat)) (.bit true)) 21 := by
  apply Call.body
  exact (((Within.arg.right.left.mk Within.arg.left).mk
    Within.arg.right.right.right).mk Within.literal).mono (by decide)

theorem reached {N : ℕ} {entry ctx stamp : T} {R : Request N}
    {limit field i work : ℕ} {coins : List Bool} {rat alg : Report} {accepted : Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size≤BitYSource.Rank.width R.s) (good : Trial.got R i=true)
    (actual : BandScreenCm.block.Exec (state (splitJobs false R (R.job i).v).right true)
      (state (BandCandidateArchiveCm.reply accepted alg) false) coins work) :
    let start := input (Trial.request (.pair (num field) ctx) R) i stamp rat
    let output := if accepted then BandCandidateArchiveCm.row (metadata false field R i) rat alg else .nil
    ∃ cost, (block entry).Exec (state start true) (state output false) coins cost := by
  intro start output
  obtain ⟨_,screened⟩ := BandCarrierAlgebraicCm.reached ready rank good actual
  have keep : Call finish (.pair output start) (.pair output (.bit false)) 6 :=
    Call.body ((Within.arg.left.mk Within.literal).mono (by decide))
  exact ⟨_,Suspend.go (mounted _ _ _ _) screened keep⟩

end ReachedBandCarrierScreenCm

#print axioms ReachedBandCarrierScreenCm.reached
