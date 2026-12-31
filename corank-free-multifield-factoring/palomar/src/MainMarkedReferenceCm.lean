/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedSmoothPriceCm
public import MainMarkedLevelGeometryCm
public import Wave3GMainRetimedRadius
public import Wave3GMainRetimedStop
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelGeometryCm
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! Specialize the marked smooth reference to every regular
post-prefix parent of the corrected numerical plan. -/
noncomputable section
namespace MainMarkedReferenceCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open FifthWindowCase (timeBits topBits boxBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (δ degree fieldHeight width sigma)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (level step)
open MainRetimedMarkedAxisCm (axis)
open MainMarkedSmoothPriceCm (loss)
open private tail_bounds step_gap from MainMarkedLevelGeometryCm
open private time_large from MainHybridLevelGapCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6700000

theorem continuation (rh : RiemannHypothesis) {B : ℚ} (lo : 9508/10000≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ n j q h : ℕ, n+2=degree N → 6≤j →
      let e := level N B j
      let fast := BitPrivateNumberSchedule.high N e
      let y := step N B e fast
      let V := width N B e
      2^y < q → q≤2^e → y≠base N B → 0<h → h≤fieldHeight N*V → log (h:ℝ)≤2*workScale N →
      ∀ v : ℕ×ℕ, 0<v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      exp (-(loss fast*H N)) ≤ FixedContentBand.dens y ⌊axis N B (n+2) q h v⌋₊ 1 := by
  have Bp : 0 < B := (by norm_num : (0:ℚ)<9508/10000).trans_le lo
  have bp : 0 < (B:ℝ) := by exact_mod_cast Bp
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedSmoothPriceCm.density rh bp,Wave3GMainRetimedRadius.actual_log bp,
    time_large,high_big,stock_geometry,NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<1)),
    (LatePrivateCutoffs.units_limit (c:=969/1000) (by norm_num : (0:ℝ)<((969/1000:ℚ):ℝ))).eventually
      (Ioi_mem_nhds (by norm_num : (97/100:ℝ)-1/100<((969/1000:ℚ):ℝ))),
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<δ by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 100,timeTop.eventually_ge_atTop 1000]
    with N smooth radius large high stock topLimit stopLimit degreeLimit rLarge hLarge
  intro n j q h deg later e fast y V active cap regular hp hm hx v vb ab vbLo vbHi
  have time : 100≤timeBits N := (by decide : 100≤10000).trans large
  have Hp : 0<H N := by linarith only [hLarge]
  have Rp : 0<rootScale N := by linarith only [rLarge]
  have Wp : 0<workScale N := mul_pos Rp Hp
  have eBounds := tail_bounds Bp.le hi time high stock.2.1 j later
  have notFloor : stop N < e := by
    by_contra! small
    exact regular (by dsimp only [y]; rw [step,ite_eq_left small])
  have yFit : y≤e := by
    have z := MainRetimedMarkedReserveCm.contraction Bp.le hi time e fast notFloor (high e)
    have pay : stop N+(e-stop N)/2≤e := by omega
    exact z.trans pay
  have tTop : levelBits N 6≤topBits N := (stock.2.2 0 (by decide)).1
  have qTop : q≤2^topBits N := cap.trans (Nat.pow_le_pow_right (by decide) (eBounds.2.trans tTop))
  have qp : 0<q := (Nat.zero_le _).trans_lt active
  have yTop : E y≤workScale N := by
    have bits := yFit.trans (eBounds.2.trans tTop)
    have le : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ Wp).mp topLimit).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bits) (log_pos (by norm_num : (1:ℝ)<2)).le).trans le
  have yLow : (96/100:ℝ)*H N≤E y := by
    have low : stop N≤y := by dsimp only [y]; rw [step,ite_eq_right (not_le_of_gt notFloor)]; exact le_max_left _ _
    have recv := ((lt_div_iff₀ Hp).mp stopLimit).le
    have scale : 2^base N (969/1000) = LatePrivateCutoffs.units (969/1000) N := by
      rw [MainRetimedCutRecurrenceCm.floor_eq,Wave3GMainRetimedStop.cutoff]
    rw [←scale] at recv
    change (97/100-1/100:ℝ)*H N≤log ((2^base N (969/1000):ℕ):ℝ) at recv
    simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow] at recv
    rw [show (97/100:ℝ)-1/100=96/100 by norm_num] at recv
    exact recv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr low) (log_pos (by norm_num : (1:ℝ)<2)).le)
  have box := step_gap N B lo large e eBounds.1 fast (high e)
  have yBox : E y≤log (V:ℝ) := by
    unfold V width E
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←MainRetimedCutRecurrenceCm.floor_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show y≤boxBits e (base N B) by omega))
      (log_pos (by norm_num : (1:ℝ)<2)).le
  obtain ⟨_,Xlow,_⟩ := radius deg qp qTop hp v vb ab vbLo vbHi hx
  change ((degree N:ℝ)-1)*(log (V:ℝ)-log 2)≤log (axis N B (n+2) q h v) at Xlow
  have dL := ((lt_div_iff₀ Rp).mp degreeLimit).le
  have dHalf : rootScale N/2≤(degree N:ℝ)-1 := by
    change (4/5:ℝ)*rootScale N≤degree N at dL
    linarith only [dL,rLarge]
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have spare : E y/2≤log (V:ℝ)-log 2 := by linarith only [yBox,yLow,hLarge,log2]
  have ratio : rootScale N/5≤log (axis N B (n+2) q h v)/E y := by
    apply (le_div_iff₀ (show 0<E y by linarith only [yLow,hLarge])).mpr
    have cost := mul_le_mul dHalf spare (show 0≤E y/2 by linarith only [yLow,hLarge])
      (show 0≤(degree N:ℝ)-1 by linarith only [dHalf,rLarge])
    nlinarith only [cost,Xlow,mul_nonneg Rp.le (show 0≤E y by linarith only [yLow,hLarge])]
  exact smooth (n+2) e q h deg notFloor qp hp hm v vb ab vbHi fast
    ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤96/100) Hp.le).trans yLow) yTop ratio

end MainMarkedReferenceCm

#print axioms MainMarkedReferenceCm.continuation
