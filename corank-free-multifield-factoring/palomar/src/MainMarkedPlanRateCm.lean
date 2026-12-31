/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLevelGeometryCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelGeometryCm
import all MainRetimedPlanRateCm
import all MainHybridLevelGapCm

@[expose] public section

/-! The corrected reserve keeps the reached fast scanner and the
ordinary report prices within the same aggregate Main fare. -/
noncomputable section
namespace MainMarkedPlanRateCm

open Filter Real BitYBackend
open MainRoutedSchedule (levelBits)
open NativeLateMainSchedule (threshold)
open RetimedMainCallbackCm (routes)
open MainRetimedMarkedReserveCm (step plan level)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedPlanRateCm (ordinaryReport ordinary_subexp)
open LateInternalGatePrices (genus)
open private high_big stock_geometry low_small from MainRetimedPlanRateCm
open private time_large from MainHybridLevelGapCm
open private tail_bounds later_step from MainMarkedLevelGeometryCm

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5100000

theorem bounds {B : ℚ} (b0 : 0≤B) (b1 : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      if ((plan N B).cut j).fast then ((plan N B).cut j).next≤levelBits N 1
      else genus (2^((plan N B).cut j).next)≤ordinaryReport N := by
  filter_upwards [time_large,high_big,stock_geometry,eventually_gt_atTop (0:ℕ)] with N large fast stock pos
  obtain ⟨thresholdBelow,stopBelow,band⟩ := stock
  have time : 100≤FifthWindowCase.timeBits N := (by decide : 100≤10000).trans large
  have tail := tail_bounds b0 b1 time fast stopBelow
  intro j
  change (if BitPrivateNumberSchedule.high N (level N B j) then level N B (j+1)≤levelBits N 1
    else genus (2^level N B (j+1))≤ordinaryReport N)
  have nextBound : level N B (j+1)≤levelBits N 1 := by
    by_cases early : j+1≤6
    · rw [level,ite_eq_left early]
      exact (band (j+1) early).2 (by omega)
    · exact (tail (j+1) (by omega)).2.trans ((band 6 le_rfl).2 (by decide))
  by_cases high : BitPrivateNumberSchedule.high N (level N B j)=true
  · rw [ite_eq_left high]; exact nextBound
  · rw [ite_eq_right high]
    have low := low_small pos (Bool.eq_false_iff.mpr high)
    have later : 6≤j := by
      by_contra notLater
      have early : j≤6 := by omega
      exact (not_le_of_gt thresholdBelow) ((band j early).1.trans (by simpa only [level,ite_eq_left early] using low))
    have after : level N B (j+1)≤threshold N := by
      rw [later_step later]
      by_cases bound : level N B j ≤ stop N
      · rw [step,ite_eq_left bound]
        exact (tail j later).1.trans low
      · have drops := MainRetimedMarkedReserveCm.contraction b0 b1 time _ _ (lt_of_not_ge bound) (fast _)
        exact drops.trans ((show stop N+(level N B j-stop N)/2≤level N B j by omega).trans low)
    unfold ordinaryReport genus SmallPart.ceilDiv
    apply Nat.pow_le_pow_right (by decide)
    have y : (2:ℕ)^level N B (j+1)≤2^threshold N := Nat.pow_le_pow_right (by decide) after
    have z := Nat.size_le_size y
    have bits : GuardedCantorRecognition.cutoffBits (2^level N B (j+1))≤GuardedCantorRecognition.cutoffBits (2^threshold N) := by
      rw [GuardedCantorRecognition.cutoffBitsExact,GuardedCantorRecognition.cutoffBitsExact]
      apply Nat.ceil_mono
      exact sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul z (Nat.size_le_size z))
    exact Nat.add_le_add bits
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ bits) _) _))

theorem aggregate {B : ℚ} (floor : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    Rate (X:=fun _=>Unit) (B:ℝ) (fun N _=>MainRecursiveFareCm.largest (plan N B)) := by
  have positive : (0:ℝ)<((B-1/100000:ℚ):ℝ) := by push_cast; norm_num; linarith
  have nonnegative : 0≤B := by exact_mod_cast (show 0≤(B:ℝ) by linarith)
  have caps := MainTenQuotaNumeralsCm.cutoff_rate (X:=fun _=>Unit) positive floor ordinary_subexp
  apply MainQuotaRecurrenceCm.aggregate caps
  filter_upwards [bounds nonnegative hi,stock_geometry] with N costs levels
  intro _
  have fits (i : Fin 10) : levelBits N (routes i+1)≤levelBits N 1 :=
    (levels.2.2 (routes i+1) (by fin_cases i <;> decide)).2 (by omega)
  exact MainTenQuotaNumeralsCm.paid _ ordinaryReport fits (fun j _ => costs j)

end MainMarkedPlanRateCm

#print axioms MainMarkedPlanRateCm.aggregate
