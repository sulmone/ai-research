/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryClosedCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelGeometryCm
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The late complete-band theorem uses the actual corrected Main
frame and its computed cutoff, width, and active stop decision. -/
noncomputable section
namespace MainMarkedOctaveLevelCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthWindowCase (topBits timeBits boxBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (level step)
open Wave3GPrivateTenMainInputs (width)
open private tail_bounds step_gap later_step from MainMarkedLevelGeometryCm
open private time_large from MainHybridLevelGapCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6300000

theorem geometry {B : ℚ} (blo : 9508/10000≤B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j,6≤j →
      let e := level N B j
      let e' := level N B (j+1)
      let fast := BitPrivateNumberSchedule.high N e
      let Y := E e'
      e'≠base N B →
      e'=step N B e fast ∧ base N B≤e ∧ stop N < e ∧ e≤topBits N ∧ e≤levelBits N 1 ∧ e'≤e ∧
      (968/1000:ℝ)*H N≤Y ∧ Y≤workScale N ∧ Y≤log (width N B e:ℝ) ∧ E e≤workScale N := by
  have b0 : 0≤B := (by norm_num : (0:ℚ)≤9508/10000).trans blo
  filter_upwards [time_large,high_big,stock_geometry,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ) < 1)),
    (LatePrivateCutoffs.units_limit (c:=969/1000) (by norm_num : (0:ℝ) < ((969/1000:ℚ):ℝ))).eventually
      (Ioi_mem_nhds (by norm_num : (968/1000:ℝ) < ((969/1000:ℚ):ℝ))),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1000]
    with N large high stock topLimit stopLimit scale time
  intro j j6 e e' fast Y regular
  have same : e'=step N B e fast := later_step j6
  have Time : 100≤timeBits N := (by decide : 100≤10000).trans large
  have eBounds := tail_bounds b0 bhi Time high stock.2.1 j j6
  have eTop : e≤topBits N := eBounds.2.trans ((stock.2.2 0 (by decide)).1)
  have eFirst : e≤levelBits N 1 := eBounds.2.trans ((stock.2.2 6 (by decide)).2 (by decide))
  have entered : stop N < e := by
    by_contra! small
    exact regular (by rw [same,step,ite_eq_left small])
  have Hp : 0 < H N := by linarith only [time]
  have Wp : 0 < workScale N := mul_pos (zero_lt_one.trans_le scale) Hp
  have yFit : e'≤e := by
    rw [same]
    exact (MainRetimedMarkedReserveCm.contraction b0 bhi Time e fast entered (high e)).trans (by omega)
  have log2 := (log_pos (by norm_num : (1:ℝ) < 2)).le
  have Ehi : E e≤workScale N := by
    have h : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ Wp).mp topLimit).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr eTop) log2).trans h
  have Yhi : Y≤workScale N := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr yFit) log2).trans Ehi
  have Ylo : (968/1000:ℝ)*H N≤Y := by
    have abs : stop N≤e' := by rw [same,step,ite_eq_right (not_le_of_gt entered)]; exact le_max_left _ _
    have eq : 2^stop N=LatePrivateCutoffs.units (969/1000) N := by
      unfold stop; rw [MainRetimedCutRecurrenceCm.floor_eq,Wave3GMainRetimedStop.cutoff]
    have h := ((lt_div_iff₀ Hp).mp stopLimit).le
    rw [←eq,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr abs) log2)
  have box := step_gap N B blo large e eBounds.1 fast (high e)
  have VY : Y≤log (width N B e:ℝ) := by
    unfold Y E width
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←MainRetimedCutRecurrenceCm.floor_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show e'≤boxBits e (base N B) by omega)) log2
  exact ⟨same,eBounds.1,entered,eTop,eFirst,yFit,Ylo,Yhi,VY,Ehi⟩

end MainMarkedOctaveLevelCm

#print axioms MainMarkedOctaveLevelCm.geometry
