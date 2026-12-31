/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainUnmarkedSourceUnitCm
public import MainRetimedMarkedReserveCm
public import FifthOwnSource
import all FifthOwnSource

@[expose] public section

/-! Restrict the existing rough-input certificate to the two physical
rational cutoffs. Read the root tag bound from the actual ready request. -/
noncomputable section
namespace MainUnmarkedActualRowUnitCm

open Filter Real Finset
open AuxiliaryPrintedScales (alphabet alphabetScale)
open IntegerInputScales (H)
open FifthOwnRationalPopulation (timeTop scaleTop mainRanges workScale rationalCutoff)
open FifthWindowCase (topBits)
open BitTape.Private.Entry (Setting)
open CappedPrivateDescendantSlotCm (Row)
open MainUnmarkedSourceUnitCm (RoughAt)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4500000

variable {N k : ℕ}

theorem cutoffs : ∀ᶠ N : ℕ in atTop,
    MainPrivateGenusLimit.Rough N →
    RoughAt N (rationalCutoff N) ∧ RoughAt N (RetimedMainFloorOverrideCm.rational N) := by
  let d := RetimedMainFloorOverrideCm.delta
  have d0 : 0 < d := by
    norm_num [d, RetimedMainFloorOverrideCm.delta, TenScreenSchedule.delta_10]
  filter_upwards [FifthOwnSource.prices,mainRanges,scaleTop.eventually_ge_atTop 2200,
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    (alphabetScale d 1000 d0 (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (1000:ℝ)< 1001))]
    with N ordinary scales large time positive ratio
  intro rough
  have logBound := ((div_lt_iff₀ time).mp ratio).le
  have lower := mul_le_mul_of_nonneg_right large time.le
  change 2200*H N ≤ workScale N at lower
  have logs : log (alphabet d 1000 N : ℝ) ≤ log ((2^topBits N : ℕ) : ℝ) := by
    push_cast
    rw [log_pow]
    linarith only [logBound,lower,scales.1,time]
  have floorBound : RetimedMainFloorOverrideCm.rational N ≤ 2^topBits N := by
    rw [RetimedMainFloorOverrideCm.rational_eq positive]
    have left : 0 < (alphabet d 1000 N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have right : 0 < ((2^topBits N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((log_le_log_iff left right).mp logs)
  exact ⟨fun p prime le => rough p prime (le.trans ordinary.2.1),
    fun p prime le => rough p prime (le.trans floorBound)⟩

theorem soundSource (B : ℚ) (a : Setting k N) (row : Row N)
    (geometry : MainHybridParityCm.Geometry a)
    (rough : RoughAt N (rationalCutoff N))
    (floorRough : RoughAt N (RetimedMainFloorOverrideCm.rational N))
    (den : IsUnit (a.s.Q : ZMod N)) (endpoint : IsUnit (row.original.endpoint.a : ZMod N))
    (below : ∀ e ∈ row.factors, e.1 < a.s.Q) :
    MainStreamedDebitCm.SoundSource a.s.Q a.s.r
      (MainHybridReaderCm.source (MainRetimedMarkedReserveCm.plan N B) a) row.factors :=
  MainUnmarkedSourceUnitCm.soundSource _ a row geometry rough floorRough den
    ((ZMod.isUnit_iff_coprime _ _).mp endpoint) below

end MainUnmarkedActualRowUnitCm

#print axioms MainUnmarkedActualRowUnitCm.cutoffs
#print axioms MainUnmarkedActualRowUnitCm.soundSource
