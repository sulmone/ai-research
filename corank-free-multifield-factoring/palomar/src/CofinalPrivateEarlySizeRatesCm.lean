/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateSizeRatesCm
public import NumericPrivateEarlyOuterRateCm
public import CofinalWideFirstEarlyFactorCm
public import Batteries.Tactic.OpenPrivate
import all CofinalPrivateSizeRatesCm

public section

/-! The selected packed plan has the same small outer rate on an early
factor. The core wrapper additionally pays the final verified return. -/
noncomputable section
namespace CofinalPrivateEarlySizeRatesCm

open BitTape BitXCode BitYBackend Filter IntegerInputScales
open FixedCofinalParametersCm (Parameters privateQuery)
open ScheduledNativeClockCm (cutoff)
open CofinalPrivateSizeRatesCm (Completed B ζ raw_rate width_rate)
open Wave3GPrivateTenCenteredVisit (rawRate)
open private cutoff_rate from CofinalPrivateSizeRatesCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7200000

structure Early (p : Parameters) (N : ℕ) where
  prior : Completed p N
  next : KalaiClassLaw.Reduced N
  factor : ℕ
  safe : BitXHeap.Safe N factor
  hit : BitTape.Private.Endpoint.result prior.seed next = .factor factor

@[expose] def input (p : Parameters) (knobs probe rest : T) (k padding N : ℕ) (w : Early p N) :
    NumericPrivateEarlyOuterRateCm.Data :=
  ⟨CofinalPrivateSizeRatesCm.completed p knobs probe rest k padding N w.prior,w.next,w.factor,w.safe,w.hit⟩

@[expose] def cost (p : Parameters) (knobs probe rest : T) (k padding N : ℕ) (w : Early p N) :=
  CofinalWideFirstEarlyFactorCm.winningWork N w.factor
    (NumericPrivateEarlyOuterRateCm.cost (input p knobs probe rest k padding N w))

theorem rate (p : Parameters) (knobs probe rest : T) (k padding : ℕ)
    (basePositive : (0:ℝ) < B p) (slackPositive : (0:ℝ) < ζ p) :
    Rate (X:=Early p) (rawRate (B p) (ζ p) : ℝ) (cost p knobs probe rest k padding) := by
  let d := input p knobs probe rest k padding
  let positive := fun (N : ℕ) (w : Early p N) => w.prior.positive
  have rawPositive : (0:ℝ) < rawRate (B p) (ζ p) := by
    unfold rawRate
    push_cast
    linarith only [basePositive,slackPositive]
  have early := NumericPrivateEarlyOuterRateCm.rate d (fun _ _=>rfl)
    (width_rate p knobs probe rest k padding positive basePositive rawPositive)
    ((cutoff_rate (X:=Early p) k).size) (raw_rate p positive rawPositive)
  let c := Rate.c (X:=Early p)
  have digits := Rate.bits (X:=Early p)
  have wrapper := (((c 12).left ((digits.add (c 1)).pow 2)).add ((c 15).left digits)).add (c 59)
  apply (((c 2).left early).add (wrapper.widen rawPositive.le)).mono
  exact Eventually.of_forall fun N w => by
    have h := CofinalWideFirstEarlyFactorCm.winning_work_bound N w.factor
      (NumericPrivateEarlyOuterRateCm.cost (d N w))
    change CofinalWideFirstEarlyFactorCm.winningWork N w.factor (NumericPrivateEarlyOuterRateCm.cost (d N w)) ≤
      2 * NumericPrivateEarlyOuterRateCm.cost (d N w) + ((12 * (N.size + 1) ^ 2 + 15 * N.size) + 59)
    omega

end CofinalPrivateEarlySizeRatesCm

#print axioms CofinalPrivateEarlySizeRatesCm.rate
