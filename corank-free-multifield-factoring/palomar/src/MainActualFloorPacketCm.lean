module

public import MainActualLevelTapeCm
public import MainActualFloorDispatchCm
public import Batteries.Tactic.OpenPrivate
import all MainActualLevelTapeCm
public import MainLevelTapeNumbersCm
import all MainLevelTapeNumbersCm

public section

/-! Compute the exact Main ordinary-floor width, rational cutoff and
quota from the same saved binary floor coefficients. -/
noncomputable section
namespace MainActualFloorPacketCm

open BitXCode BitYCost BitYFeasible BitYSeed
open MainRetimedCutRecurrenceCm (plan)
open MainResidentFloorDispatchCm (floorPacket)
open RetimedMainFloorOverrideCm (search rational numericBits)
open MainLevelTapeNumbersCm (Input input room B)
open private argN argA argB from MainLevelTapeNumbersCm
open private ordinaryInverse from MainActualLevelTapeCm

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 4100000


private theorem search_fast : Num input room (fun s => search s.N (B s)) := by
  have d := ScheduledThresholdCm.degree_fast argN (.const 409) (.const 500)
  have time := d.mul argN.size.size
  have den := (Num.const 40900).mul argB
  have alpha := ((Num.const 100).mul argA).add argB
  have numerator := ((Num.const 500).mul alpha).mul time
  have exponent := ((numerator.add den).sub (.const 1)).div den
  have bound : Small room (fun s => numericBits s.N (B s+1/100)) := by
    have t := (BitYSeed.degree_small argN (fun _=>409) (fun _=>500)).mul argN.width.bits
    apply (((Small.const 2).mul t).add (.const 1)).mono
    intro s
    unfold numericBits
    apply Nat.ceil_le.mpr
    push_cast
    have b := MainLevelTapeNumbersCm.B_le s
    have nonneg : (0:ℚ)≤BitSeedSelection.IntegerSchedule.degree 409 500 s.N*s.N.size.size := by positivity
    have rate := mul_le_mul_of_nonneg_right (show B s+1/100≤(101/100:ℚ) by linarith) nonneg
    linarith only [rate,nonneg]
  have same : Num input room (fun s => numericBits s.N (B s+1/100)) := by
    apply exponent.eq
    intro s
    rw [BitYParameters.rounded _ _ (by have := s.den; positivity)]
    unfold numericBits B ScheduledThresholdCm.coefficient ScheduledThresholdCm.degree
    push_cast
    congr 1
    have d : (s.b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den.ne'
    field_simp
    ; ring
  exact (Num.const 2).pow same bound

private theorem rational_fast : Num input room (fun s => rational s.N) := by
  have d := ScheduledThresholdCm.degree_fast argN (.const 409) (.const 500)
  have time := d.mul argN.size.size
  have numerator := (Num.const 500000).mul time
  have exponent := (numerator.add (.const 408)).div (.const 409)
  have bound : Small room (fun s => numericBits s.N 1000) := by
    have t := (BitYSeed.degree_small argN (fun _=>409) (fun _=>500)).mul argN.width.bits
    apply (((Small.const 1300).mul t).add (.const 1)).mono
    intro s
    unfold numericBits
    apply Nat.ceil_le.mpr
    push_cast
    have nonneg : (0:ℚ)≤BitSeedSelection.IntegerSchedule.degree 409 500 s.N*s.N.size.size := by positivity
    linarith only [nonneg]
  have same : Num input room (fun s => numericBits s.N 1000) := by
    apply exponent.eq
    intro s
    have rounded := BitYParameters.rounded (500000 * (ScheduledThresholdCm.degree s.N 409 500 * s.N.size.size))
      409 (by decide)
    rw [show 500000 * (ScheduledThresholdCm.degree s.N 409 500 * s.N.size.size) + 408 =
      500000 * (ScheduledThresholdCm.degree s.N 409 500 * s.N.size.size) + 409-1 by omega,rounded]
    unfold numericBits ScheduledThresholdCm.degree
    push_cast
    congr 1
    ring
  exact (Num.const 2).pow same bound

private theorem fast : Fast input room (fun s => floorPacket (plan s.N (B s))) :=
  (search_fast.fast.pair rational_fast.fast).pair ordinaryInverse.fast

def program : T := .pair (BitYSeed.body fast) .nil

def fare (s : Input) := (room s+2)^BitYSeed.exp fast

theorem computed (s : Input) : Call program (input s) (floorPacket (plan s.N (B s))) (fare s) :=
  Call.body (BitYSeed.priced fast s _)

end MainActualFloorPacketCm

#print axioms MainActualFloorPacketCm.computed
