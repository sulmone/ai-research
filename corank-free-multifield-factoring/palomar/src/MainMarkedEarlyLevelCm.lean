/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveLevelCm
public import Batteries.Tactic.OpenPrivate
import all MainRoutedSchedule
import all BitAuxiliaryNumberSchedule
import all MainRetimedPlanRateCm
import all MainHybridLevelGapCm

@[expose] public section

/-! The six printed early Main levels keep their actual cutoff.
Record the numerical range for their marked tests independently
of the later corrected recurrence. -/
noncomputable section
namespace MainMarkedEarlyLevelCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthWindowCase (topBits timeBits boxBits baseBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits levelsApprox nextApprox smallTime)
open MainRetimedCutRecurrenceCm (base stop floor_eq)
open MainRetimedMarkedReserveCm (level)
open Wave3GPrivateTenMainInputs (width)
open private widthApprox from MainRoutedSchedule
open private ceil_cast from BitAuxiliaryNumberSchedule
open private stock_geometry from MainRetimedPlanRateCm
open private early_gap halve from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6300000

private theorem base_le_stock (N : ℕ) {B : ℚ} (hi : B≤24/25) : base N B≤baseBits N := by
  unfold base baseBits
  rw [←ceil_cast]
  apply Nat.ceil_mono
  push_cast
  have br : (B:ℝ)≤24/25 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hi
  have b := mul_le_mul_of_nonneg_right br (Nat.cast_nonneg (α:=ℝ) (timeBits N))
  linarith only [b,Nat.cast_nonneg (α:=ℝ) (timeBits N)]

theorem geometry {B : ℚ} (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,
      let e := level N B j
      let e' := level N B (j+1)
      let V := width N B e
      let Y := E e'
      e=levelBits N j ∧ e'=levelBits N (j+1) ∧
      e'≤e ∧ e≤topBits N ∧ 2^e'≤V/2 ∧
      (3/1000:ℝ)*workScale N≤Y ∧ (968/1000:ℝ)*H N≤Y ∧ Y≤workScale N ∧ E e≤3*Y ∧
      Y≤log (V:ℝ) ∧ log (V:ℝ)≤(5/4:ℝ)*Y := by
  filter_upwards [stock_geometry,early_gap (B:=B),levelsApprox,smallTime,
    NativeLateMainLimits.top.eventually (Ioo_mem_nhds
      (by norm_num : (69/100:ℝ)<250/359) (by norm_num : (250/359:ℝ)<1)),
    scaleTop.eventually_ge_atTop 1000,timeTop.eventually_ge_atTop 1000]
    with N stock gap limits small lim r h
  intro j j6 e e' V Y
  have eq : e=levelBits N j := ite_eq_left (by omega)
  have eq' : e'=levelBits N (j+1) := ite_eq_left (by omega)
  have j5 : j≤5 := by omega
  have E0 : (0:ℝ)≤topBits N := Nat.cast_nonneg _
  have W0 : 0 < workScale N := mul_pos (by linarith only [r]) (by linarith only [h])
  have first := stock.2.2 j (by omega)
  have last := stock.2.2 (j+1) (by omega)
  have r5 : MainRoutedSchedule.slope^5 ≤ MainRoutedSchedule.slope^j := pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope]) j5
  have lower := (mul_le_mul_of_nonneg_right r5 E0).trans (limits j).1
  have eLow : (1/100:ℝ)*topBits N≤e := by
    rw [eq]
    norm_num [MainRoutedSchedule.slope] at lower
    linarith only [lower,E0]
  have near := nextApprox (e:=levelBits N j) small.1 small.2.1 small.2.2.1
  have child : MainRoutedSchedule.slope*(e:ℝ)≤e' ∧ (e':ℝ)≤MainRoutedSchedule.slope*e+(topBits N:ℝ)/1000000 := by
    rw [eq,eq']
    exact near
  have eTop : e≤topBits N := by
    by_cases j0 : j=0
    · rw [eq,j0,levelBits]
    · have zero : (0:ℕ)<j := by omega
      have h1 := ((nextApprox (e:=topBits N) small.1 small.2.1 small.2.2.1).2)
      have h1' : (levelBits N 1:ℝ)≤topBits N := by
        change (levelBits N 1:ℝ)≤_ at h1
        norm_num [MainRoutedSchedule.slope] at h1
        linarith only [h1,E0]
      rw [eq]
      exact (first.2 zero).trans (by exact_mod_cast h1')
  have down : e'≤e := by
    have up := child.2
    norm_num [MainRoutedSchedule.slope] at up
    exact_mod_cast (show (e':ℝ)≤e by linarith only [up,eLow,E0])
  have log2 := (log_pos (by norm_num : (1:ℝ)<2)).le
  have yRoom : e'+1≤boxBits e (base N B) := by rw [eq,eq']; exact gap j j5
  have room : 2^e'≤V/2 := by
    exact halve (by rwa [floor_eq] at yRoom)
  have Vlog : log (V:ℝ)=E (boxBits e (base N B)) := by simp [V,width,FifthHighBoxes.E,floor_eq,log_pow]
  have YV : Y≤log (V:ℝ) := by
    rw [Vlog]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : e'≤boxBits e (base N B))) log2
  have topLower := ((lt_div_iff₀ W0).mp lim.1).le
  have topUpper : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ W0).mp lim.2).le
  have six := mul_le_mul_of_nonneg_right (limits 6).1 log2
  have ySix : E (levelBits N 6)≤Y := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (eq'.symm ▸ last.1)) log2
  have yLower : (3/1000:ℝ)*workScale N≤Y := by
    have s0 : 0≤MainRoutedSchedule.slope^6 := by norm_num [MainRoutedSchedule.slope]
    have rate : (3/1000:ℝ)≤MainRoutedSchedule.slope^6*(69/100) := by norm_num [MainRoutedSchedule.slope]
    calc
      _ ≤ MainRoutedSchedule.slope^6*((69/100)*workScale N) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right rate W0.le
      _ ≤ MainRoutedSchedule.slope^6*E (topBits N) := mul_le_mul_of_nonneg_left topLower s0
      _ ≤ E (levelBits N 6) := by simpa only [E,mul_assoc] using six
      _ ≤ Y := ySix
  have yH : (968/1000:ℝ)*H N≤Y := by
    have scale := mul_le_mul_of_nonneg_right r (by linarith only [h] : 0≤H N)
    change (1000:ℝ)*H N≤workScale N at scale
    linarith only [scale,yLower,h]
  have yUpper : Y≤workScale N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (down.trans eTop)) log2).trans topUpper
  have eRatio : E e≤3*Y := by
    have lo := child.1
    norm_num [MainRoutedSchedule.slope] at lo
    have cmp : (e:ℝ)≤3*e' := by linarith only [lo,Nat.cast_nonneg (α:=ℝ) e]
    have w := mul_le_mul_of_nonneg_right cmp log2
    simpa only [Y,E,mul_assoc] using w
  have wPre := (widthApprox (e:=e) small.1 small.2.2.1).2
  have wStock : boxBits e (base N B)≤boxBits e (baseBits N) := by
    unfold boxBits
    apply Nat.div_le_div_right
    have mul := Nat.mul_le_mul_left 5099 (base_le_stock N hi)
    omega
  have wSmall : (boxBits e (base N B):ℝ)≤(5/4:ℝ)*e' := by
    have topFit := (Nat.cast_le.mpr wStock).trans wPre
    have ch := child.1
    norm_num [MainRoutedSchedule.slope] at ch
    linarith only [topFit,eLow,ch,E0]
  have final : log (V:ℝ)≤(5/4:ℝ)*Y := by
    rw [Vlog]
    have w := mul_le_mul_of_nonneg_right wSmall log2
    simpa only [Y,E,mul_assoc] using w
  exact ⟨eq,eq',down,eTop,room,yLower,yH,yUpper,eRatio,YV,final⟩

end MainMarkedEarlyLevelCm

#print axioms MainMarkedEarlyLevelCm.geometry
