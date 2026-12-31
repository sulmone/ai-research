/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericSupplyCm
public import Wave3GPrivateTenAggregate
import all BitSeedSelection
import all Wave3GPrivateTenRates

@[expose] public section

/-! Charge the actual composite gate at the centered ten-window targets.
The old main genus cutoff has negligible cost and does not change the
ten-screen elliptic rate. -/
noncomputable section
namespace TenScreenGatePriceCm

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation
open LateInternalGatePrices (genus elliptic)
open Wave3GPrivateTenRates (elliptic_gate gateRate visitRate visits)
open TenScreenNumericCm (window)
open private mainTime_eq from BitSeedSelection
open private rates_eq from Wave3GPrivateTenRates
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

private def stock : ℚ := 9614997/10000000

private theorem base_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    (window N j).base = Wave3GPrivateTenAggregate.baseCutoff N stock j := by
  have stockBits : 2 ^ BitSeedSelection.IntegerSchedule.mainBase N = LatePrivateCutoffs.units stock N := by
    unfold BitSeedSelection.IntegerSchedule.mainBase LatePrivateCutoffs.units stock
    rw [mainTime_eq pos]
  have target := TenScreenNumericSupplyCm.target_agree pos j
  unfold Wave3GPrivateTenAggregate.baseCutoff
  rw [← stockBits, ← target]
  change (2 : ℕ) ^ min (BitSeedSelection.IntegerSchedule.mainBase N) (TenScreenNumericCm.bitCut N j) =
    min (2 ^ BitSeedSelection.IntegerSchedule.mainBase N) (2 ^ TenScreenNumericCm.bitCut N j)
  by_cases test : BitSeedSelection.IntegerSchedule.mainBase N ≤ TenScreenNumericCm.bitCut N j
  · have power : (2 : ℕ) ^ BitSeedSelection.IntegerSchedule.mainBase N ≤
        2 ^ TenScreenNumericCm.bitCut N j := Nat.pow_le_pow_right (by decide) test
    rw [min_eq_left test, min_eq_left power]
  · have reverse := le_of_not_ge test
    have power : (2 : ℕ) ^ TenScreenNumericCm.bitCut N j ≤
        2 ^ BitSeedSelection.IntegerSchedule.mainBase N := Nat.pow_le_pow_right (by decide) reverse
    rw [min_eq_right reverse, min_eq_right power]

def stages (N : ℕ) (j : Fin 10) : ℕ := genus (window N j).base + elliptic (window N j).target + 1

def reportCap (N : ℕ) (j : Fin 10) : ℕ :=
  (6 * N.size + 4) ^ BitTape.ScreenReport.degree * stages N j

theorem bitCut_le_size {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.bitCut N j ≤ N.size := by
  rw [TenScreenNumericSupplyCm.bits_agree pos]
  unfold Wave3GPrivateTenCutoffs.bits
  have jle : j.val + 1 ≤ 10 := j.isLt
  have factor : (j.val + 1)^2 * 8975 ≤ 1150000 :=
    (Nat.mul_le_mul_right 8975 (Nat.pow_le_pow_left jle 2)).trans (by decide)
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul factor (Nat.le_of_succ_le (LateInternalCutoffCost.topPlus pos))

theorem report_le {N r : ℕ} (pos : 0 < N) (fit : r ≤ N) (j : Fin 10) :
    ConfigurablePrivateScreensCm.reportPrice N r (window N j) ≤ reportCap N j := by
  have target : ((window N j).target).size ≤ N.size + 1 := by
    change ((2 : ℕ) ^ TenScreenNumericCm.bitCut N j).size ≤ _
    rw [Nat.size_pow]
    have bitsFit := bitCut_le_size pos j
    omega
  have base := (Nat.size_le_size (TenScreenNumericCm.base_le_target N j)).trans target
  have small := Nat.size_le_size fit
  unfold ConfigurablePrivateScreensCm.reportPrice reportCap stages
    BitTape.ScreenReport.gateCost BitTape.ScreenReport.scale
  simp only [ite_true]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  unfold BitTape.ScreenReport.size ConfigurablePrivateScreensCm.Window.job
  dsimp only
  omega

private theorem stage_bound (i : Fin 10) : ∀ᶠ N : ℕ in atTop,
    (stages N i : ℝ) ≤ 3 * exp ((gateRate i + 1/500) * H N) := by
  filter_upwards [elliptic_gate i, Wave3GPrivateTenAggregate.genus_negligible
    (B := stock) (by norm_num [stock]), timeTop.eventually_ge_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with N ell genus hN pos
  have gatePos : 0 ≤ gateRate i := by unfold gateRate Wave3GPrivateTenCutoffs.fraction; positivity
  have overhead : exp ((1/1000 : ℝ) * H N) ≤ exp ((gateRate i + 1/500) * H N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [gatePos]) hN)
  have unit : 1 ≤ exp ((gateRate i + 1/500) * H N) :=
    Real.one_le_exp (by positivity)
  have genus' := (genus i).trans overhead
  rw [← base_agree pos i] at genus'
  rw [← TenScreenNumericSupplyCm.target_agree pos i] at ell
  unfold stages
  push_cast
  linarith only [ell, genus', unit]

theorem per_window {B : ℚ} (base : (19/20 : ℝ) ≤ B) (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop, ∀ used : ℕ, used ≤ visits N B i →
      (used : ℝ) * stages N i ≤ 3 * exp ((2 * (B : ℝ) - 1/500) * H N) := by
  have cast : (i.val : ℝ) ≤ 10 := Nat.cast_le.mpr i.isLt.le
  have visitPositive : (0 : ℝ) < (visitRate B i : ℝ) := by
    unfold visitRate
    push_cast
    linarith only [cast, base]
  filter_upwards [(LatePrivateCutoffs.units_limit visitPositive).eventually
    (gt_mem_nhds (show (visitRate B i : ℝ) < (visitRate B i : ℝ) + 1/10000 by linarith)),
    stage_bound i, timeTop.eventually_gt_atTop 0] with N visit gate Hp
  intro used fit
  have countPositive : (0 : ℝ) < visits N B i := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have count := (log_le_iff_le_exp countPositive).mp ((div_lt_iff₀ Hp).mp visit).le
  have rates := rates_eq B i
  have strict := TenScreenSchedule.screen10_all_windows_lt (i.val + 1) (by omega) i.isLt
  have enough : (visitRate B i : ℝ) + 1/10000 + (gateRate i + 1/500) ≤ 2 * (B : ℝ) - 1/500 :=
    by linarith only [base, rates, strict]
  calc
    _ ≤ exp (((visitRate B i : ℝ) + 1/10000) * H N) * (3 * exp ((gateRate i + 1/500) * H N)) :=
      mul_le_mul ((Nat.cast_le.mpr fit).trans count) gate (Nat.cast_nonneg _) (by positivity)
    _ = 3 * exp (((visitRate B i : ℝ) + 1/10000 + (gateRate i + 1/500)) * H N) := by
      rw [show ((visitRate B i : ℝ) + 1/10000 + (gateRate i + 1/500)) * H N =
        ((visitRate B i : ℝ) + 1/10000) * H N + (gateRate i + 1/500) * H N by ring,
        exp_add (((visitRate B i : ℝ) + 1/10000) * H N) ((gateRate i + 1/500) * H N)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right enough Hp.le)) (by norm_num)

/-- Under the ten actual visit ceilings the sum of the physical
composite report budgets fits below twice the private threshold. -/
theorem report_aggregate {B : ℚ} (base : (19/20 : ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ used : Fin 10 → ℕ, (∀ i, used i ≤ visits N B i) →
      (∑ i : Fin 10, (used i : ℝ) * reportCap N i) ≤ exp ((2 * (B : ℝ) - 1/1000) * H N) := by
  let D := BitTape.ScreenReport.degree
  let C : ℝ := 30 * 6 ^ D
  have poly := LateInternalOverhead.polynomial (1/1000) C (by norm_num) (by dsimp [C]; positivity) D
  filter_upwards [eventually_all.mpr (per_window base), poly] with N limits polynomial
  intro used fit
  have total : (∑ i : Fin 10, (used i : ℝ) * stages N i) ≤ 30 * exp ((2 * (B : ℝ) - 1/500) * H N) :=
    (sum_le_sum (fun i _ => limits i (used i) (fit i))).trans_eq (by simp [sum_const, nsmul_eq_mul]; ring)
  have power : ((6 * N.size + 4 : ℕ) : ℝ) ^ D ≤ (6 : ℝ)^D * ((N.size : ℝ) + 1)^D := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    push_cast
    linarith
  have below : 0 ≤ (∑ i : Fin 10, (used i : ℝ) * stages N i) :=
    sum_nonneg fun i _ => by positivity
  calc
    _ = ((6 * N.size + 4 : ℕ) : ℝ) ^ D * (∑ i : Fin 10, (used i : ℝ) * stages N i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold reportCap D
      push_cast
      ring
    _ ≤ ((6 : ℝ)^D * ((N.size : ℝ) + 1)^D) * (30 * exp ((2 * (B : ℝ) - 1/500) * H N)) :=
      mul_le_mul power total below (by positivity)
    _ = (C * ((N.size : ℝ) + 1)^D) * exp ((2 * (B : ℝ) - 1/500) * H N) := by unfold C; ring
    _ ≤ exp ((1/1000 : ℝ) * H N) * exp ((2 * (B : ℝ) - 1/500) * H N) :=
      mul_le_mul_of_nonneg_right polynomial (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end TenScreenGatePriceCm

#print axioms TenScreenGatePriceCm.report_aggregate
