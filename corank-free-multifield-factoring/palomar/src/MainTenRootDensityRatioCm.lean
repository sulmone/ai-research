module

public import RetimedMainCallbackCm
public import NativeLateMainLimits
import all NativeLateMainLimits

@[expose] public section

/-! Use the exact ten-route box width and target to bound the exponent
of the scalar smoothness test. -/
noncomputable section
namespace MainTenRootDensityRatioCm

open Filter Real IntegerInputScales
open FifthHighBoxes (E)
open FifthWindowCase (topBits boxBits)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open RetimedMainCallbackCm (routes)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree δ width)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

theorem ratio {B : ℚ} (bp : (0 : ℝ) < B) (small : (B : ℝ) < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 10,
      let V := width N B (levelBits N (routes i))
      let Y := E (levelBits N (routes i+1))
      0 < Y ∧ ∀ x : ℝ, x ≤ ((degree N : ℝ)-1)*log (V : ℝ) + 4*workScale N →
        x/Y ≤ (12203/10000 : ℝ)*δ*rootScale N := by
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  have dlim := (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds
    (show δ < (81801/100000 : ℝ) by norm_num [δ,TenScreenSchedule.delta_10]))
  have tlim := NativeLateMainLimits.top.eventually (Ioi_mem_nhds (by norm_num : (69/100 : ℝ)<250/359))
  have blim := (LatePrivateCutoffs.units_limit bp).eventually
    (Iio_mem_nhds (small.trans (by norm_num : (1:ℝ)<2)))
  filter_upwards [dlim,tlim,blim,MainRoutedSchedule.levelsApprox,MainRoutedSchedule.smallTime,
    scaleTop.eventually_ge_atTop 1000000000,timeTop.eventually_ge_atTop (log 2),timeTop.eventually_gt_atTop 0]
      with N dl tl bl levels time aBig Hlarge Hp
  intro i V Y
  let e := levelBits N (routes i)
  let base := Wave3GPrivateTenMainInputs.base N B
  have AP : 0 < rootScale N := (by norm_num : (0 : ℝ)<1000000000).trans_le aBig
  have WP : 0 < workScale N := show 0 < rootScale N * H N from mul_pos AP Hp
  have root : (degree N : ℝ) ≤ (81801/100000 : ℝ)*rootScale N := ((div_lt_iff₀ AP).mp dl).le
  have top : (69/100 : ℝ)*workScale N ≤ E (topBits N) := ((lt_div_iff₀ WP).mp tl).le
  have top0 : 0 ≤ E (topBits N) := (mul_nonneg (by norm_num) WP.le).trans top
  have i5 : routes i ≤ 5 := by fin_cases i <;> decide
  have least : MainRoutedSchedule.slope^5 ≤ MainRoutedSchedule.slope^(routes i) := pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope])
    (by norm_num [MainRoutedSchedule.slope]) i5
  have eFloor : workScale N/200 ≤ E e := calc
    _ ≤ MainRoutedSchedule.slope^5 * ((69/100 : ℝ)*workScale N) := by
      norm_num [MainRoutedSchedule.slope]
      linarith only [WP.le]
    _ ≤ MainRoutedSchedule.slope^5 * E (topBits N) := mul_le_mul_of_nonneg_left top (by norm_num [MainRoutedSchedule.slope])
    _ ≤ MainRoutedSchedule.slope^(routes i) * E (topBits N) := mul_le_mul_of_nonneg_right least top0
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right ((levels (routes i)).1) (log_nonneg (by norm_num : (1:ℝ)≤2))
      unfold e E
      linarith only [h,
        show MainRoutedSchedule.slope^routes i * (topBits N:ℝ) * log 2 =
          MainRoutedSchedule.slope^routes i * ((topBits N:ℝ) * log 2) by ring]
  have e0 : 0 ≤ E e := (div_nonneg WP.le (by norm_num)).trans eFloor
  have target : MainRoutedSchedule.slope * E e ≤ Y := by
    have step := (MainRoutedSchedule.nextApprox (e:=e) time.1 time.2.1 time.2.2.1).1
    have h := mul_le_mul_of_nonneg_right step (log_nonneg (by norm_num : (1:ℝ)≤2))
    simpa only [Y,levelBits,e,E,mul_assoc] using h
  have yFloor : workScale N/500 ≤ Y := calc
    _ ≤ MainRoutedSchedule.slope * (workScale N/200) := by
      norm_num [MainRoutedSchedule.slope]; linarith only [WP.le]
    _ ≤ _ := (mul_le_mul_of_nonneg_left eFloor (by norm_num [MainRoutedSchedule.slope])).trans target
  have Yp : 0 < Y := (div_pos WP (by norm_num)).trans_le yFloor
  have powBase : 2^base = LatePrivateCutoffs.units B N := by
    unfold base Wave3GPrivateTenMainInputs.base LatePrivateCutoffs.units
    rw [Nat.size_pow,Nat.add_sub_cancel]
  have baseSize : E base ≤ 2*H N := by
    rw [←powBase,Nat.cast_pow,Nat.cast_ofNat,log_pow] at bl
    exact ((div_lt_iff₀ Hp).mp bl).le
  have volume : log (V : ℝ) = E (boxBits e base) := by
    simp only [V,width,e,base,E,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have round : (boxBits e base : ℝ) ≤ (5001/10000:ℝ)*e + (5099/10000:ℝ)*base+1 := by
    have p := Nat.div_mul_le_self (5001*e+5099*base+9999) 10000
    have h : (boxBits e base : ℝ)*10000 ≤ 5001*(e:ℝ)+5099*(base:ℝ)+9999 := by
      unfold boxBits
      exact_mod_cast p
    linarith only [h]
  have vSize : log (V : ℝ) ≤ (50011/100000 : ℝ)*E e := by
    have h := mul_le_mul_of_nonneg_right round (log_nonneg (by norm_num : (1:ℝ)≤2))
    have exact : log (V : ℝ) ≤ (5001/10000 : ℝ)*E e+(5099/10000 : ℝ)*E base+log 2 := by
      rw [volume]
      unfold E
      convert h using 1; ring
    have work := mul_le_mul_of_nonneg_right aBig Hp.le
    change (1000000000 : ℝ)*H N ≤ workScale N at work
    linarith only [exact,work,eFloor,baseSize,Hlarge,Hp.le]
  have vNonneg : 0 ≤ log (V : ℝ) := by rw [volume]; unfold E; positivity
  have vRatio : log (V : ℝ) ≤ (12201/10000 : ℝ)*Y := by
    have h := mul_le_mul_of_nonneg_left target (by norm_num : (0 : ℝ) ≤ 12201/10000)
    norm_num [MainRoutedSchedule.slope] at h
    linarith only [h,vSize,e0]
  have stretch : 4*workScale N ≤ ((2/100000 : ℝ)*rootScale N)*Y := by
    have price := mul_le_mul_of_nonneg_right aBig Yp.le
    nlinarith only [price,yFloor,Yp.le]
  refine ⟨Yp,fun x cap => (div_le_iff₀ Yp).mpr ?_⟩
  have num : ((degree N:ℝ)-1)*log (V:ℝ) ≤
      ((81801/100000 : ℝ)*(12201/10000))*rootScale N*Y := by
    have h := mul_le_mul (show (degree N:ℝ)-1 ≤ (81801/100000 : ℝ)*rootScale N by linarith only [root])
      vRatio vNonneg (by positivity : 0 ≤ (81801/100000 : ℝ)*rootScale N)
    convert h using 1; ring
  norm_num [δ,TenScreenSchedule.delta_10]
  nlinarith only [num,cap,stretch,mul_nonneg AP.le Yp.le]

end MainTenRootDensityRatioCm

#print axioms MainTenRootDensityRatioCm.ratio
