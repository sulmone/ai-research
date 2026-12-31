/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCarrierRankWalkCm
public import Batteries.Tactic.OpenPrivate
import all NarrowCarrierRankWalkCm

public section

/-! Compute the capped rank fuel from the actual field request and
load the census header at rank zero. -/
noncomputable section
namespace NarrowCensusStartCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)
open BitPrivateBudgetedRank (Strip)
open BitYPublic.Floor.Strip (tree size)
open NarrowCarrierRankWalkCm (fuel fuelCode rawBudget header)
open private fuel_num from NarrowCarrierRankWalkCm

set_option maxRecDepth 30000
set_option maxHeartbeats 4300000

@[expose] def input {N : ℕ} (ctx : T) (R : Request N) (cap : ℕ) :=
  T.pair (Trial.request ctx R) (num cap)

private def body : T :=
  let req := T.arg.fst
  let clock := (T.app (.literal fuelCode) req.snd.fst).fst
  let headers := (T.literal (num 0)).mk (clock.mk (T.arg.snd.mk req))
  headers.mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

def visits (s : Strip) := (size s+2)^BitYSeed.exp fuel_num.fast+25

theorem active (s : Strip) : fuel s != 0 := by
  have positive : 0<fuel s := lt_min (Nat.pow_pos (by decide)) (by unfold rawBudget; omega)
  simpa using Nat.ne_of_gt positive

theorem counted {N : ℕ} (ctx : T) (R : Request N) (cap : ℕ) :
    Call program (input ctx R cap)
      (.pair (header (Trial.request ctx R) 0 (fuel R.s) cap) (.bit true)) (visits R.s) := by
  apply Call.body
  let ρ := TreeIO.frame body (input ctx R cap) .nil
  have a : Within .arg ρ (input ctx R cap) 2 := Within.arg
  have numCall : Call fuelCode (tree R.s) (.pair (num (fuel R.s)) (.bit true))
      ((size R.s+2)^BitYSeed.exp fuel_num.fast+2) :=
    Call.body ((BitYSeed.priced fuel_num.fast R.s fuelCode).mk Within.literal)
  have computed := (numCall.run Within.literal a.left.right.left).left
  have assembled := (Within.literal (y:=num 0)).mk (computed.mk (a.right.mk a.left))
  exact (assembled.mk Within.literal).mono (by unfold visits; omega)

theorem reached {N : ℕ} (ctx : T) (R : Request N) (cap : ℕ) :
    block.Exec (TreeIO.state (input ctx R cap) true)
      (TreeIO.state (header (Trial.request ctx R) 0 (fuel R.s) cap) true)
      (TreeIO.bill program (input ctx R cap) (header (Trial.request ctx R) 0 (fuel R.s) cap) true
        (visits R.s)) :=
  TreeIO.one (counted ctx R cap)

end NarrowCensusStartCm

#print axioms NarrowCensusStartCm.reached
