/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningDriverCm
public import BitTapePackArchive
public import BitPrivateNumberSchedule
public import BitYFraction
import all BitTapePackArchive
import all BitPrivateNumberSchedule
import all BitYFraction

public section

/-! Produce the two survey keys from the actual saved plan and the
already reached first-band limits. Their shared high endpoint is the
stock Main rational cutoff. -/
noncomputable section
namespace CofinalWinningSurveyHeadersCm

open BitTape BitXCode BitYCost BitYFeasible
open BitTape.Packing
open BitYSeed (Bounded)
open TreeIO (tape width state)
open BandLowerDependenciesCm (bounds)

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 8500000

structure Input where
  plan : ProbePlanNumbersCm.Query
  firstLo : ℕ
  firstHi : ℕ

@[expose] def input (x : Input) : T := .pair (ProbePlanNumbersCm.saved x.plan) (bounds x.firstLo x.firstHi)
@[expose] def room (x : Input) := width (input x)
@[expose] def stock (x : Input) := FifthOwnRationalPopulation.rationalCutoff x.plan.N

@[expose] def wide (x : Input) := Survey.state (bounds x.firstHi (stock x)) 0 0

@[expose] def mask (x : Input) := Survey.state (bounds (ProbePlanNumbersCm.cutoff x.plan) (stock x)) 0 0

@[expose] def output (x : Input) : T := .pair (wide x) (mask x)

private theorem stock_eq (N : ℕ) (positive : 0<N) :
    2^((102400*FifthWindowCase.timeBits N+83-1)/83)=FifthOwnRationalPopulation.rationalCutoff N := by
  rw [BitYParameters.rounded _ _ (by decide : (0:ℕ)<83)]
  have scale : ((102400*FifthWindowCase.timeBits N : ℕ):ℚ)/83 =
      (1024:ℚ)*(FifthWindowCase.timeBits N:ℚ)/(83/100) := by push_cast; ring
  norm_num only [Nat.cast_ofNat]
  rw [scale]
  calc
    _ = BitPrivateNumberSchedule.rational N := by
      unfold BitPrivateNumberSchedule.rational BitSeedSelection.IntegerSchedule.mainTime FifthWindowCase.timeBits
      rw [BitSeedSelection.IntegerSchedule.mainDegree_eq positive]
    _ = _ := BitPrivateNumberSchedule.rational_eq positive

private theorem fast : Fast input room output := by
  have source : Fast input room input := Fast.input
  have space : Small room (fun x=>width (input x)) := Small.scale
  have planSpace := fitL space
  have fractionSpace := fitL (fitR (fitR planSpace))
  have n : Num input room (fun x=>x.plan.N) := by_width source.left.left (fitL planSpace)
  have a : Num input room (fun x=>x.plan.a) := by_width source.left.right.right.left.left (fitL fractionSpace)
  have b : Num input room (fun x=>x.plan.b) := by_width source.left.right.right.left.right (fitR fractionSpace)
  have positive : ∀ x : Input,0<x.plan.N := fun x=>x.plan.positive
  have time : Bounded input room (fun x=>FifthWindowCase.timeBits x.plan.N) :=
    ⟨BitYParameters.time_fast n positive,BitYParameters.time_small n positive⟩
  have exponent := (((((Bounded.const 102400).mul time).add (.const 83)).sub (.const 1)).div (.const 83))
  have high := exponent.power.eq (fun x=>stock_eq x.plan.N x.plan.positive)
  have lower := ScheduledThresholdCm.fast n a b positive (fun x=>x.plan.denominator) (fun x=>x.plan.bounded)
  have zero : Fast input room (fun _=>num 0) := .const _
  have wideBounds := source.right.right.pair high.fast
  have maskBounds := lower.fast.pair high.fast
  exact (zero.pair (zero.pair wideBounds)).pair (zero.pair (zero.pair maskBounds))

def program : T := .pair ((BitYSeed.body fast).mk (.literal (.bit false))) .nil

def bill (x : Input) := TreeIO.bill program (input x) (output x) false ((room x+2)^BitYSeed.exp fast+2)

theorem computed (x : Input) :
    (TreeIO.body program).Exec (state (input x) true) (state (output x) false) (bill x) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast x program).mk Within.literal))

end CofinalWinningSurveyHeadersCm

#print axioms CofinalWinningSurveyHeadersCm.computed
