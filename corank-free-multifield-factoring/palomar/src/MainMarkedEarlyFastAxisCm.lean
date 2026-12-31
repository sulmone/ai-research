/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyAxisCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedEarlyLevelCm
import all MainHybridLevelGapCm

@[expose] public section

/-! The printed early fast cutoff pays the actual Main scalar width
at the fast report exponent. The slack comes from its positive
printed interior term and the growing actual field degree. -/
noncomputable section
namespace MainMarkedEarlyFastAxisCm

open Filter Real IntegerInputScales
open FifthWindowCase (baseBits timeBits boxBits)
open FifthHighBoxes (E nextBits)
open FifthOwnRationalPopulation (rootScale scaleTop workScale timeTop)
open Wave3GPrivateTenMainInputs (degree δ fieldHeight width)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base floor_eq)
open MainRetimedMarkedAxisCm (axis)
open private base_le_stock from MainMarkedEarlyLevelCm
open private time_large from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6800000

def θ : ℝ := 61/50+1/100000

private theorem printed_width {B : ℚ} (hi : B≤24/25) {N e : ℕ} (big : 10000≤timeBits N) :
    (boxBits e (base N B):ℝ)≤(61/50:ℝ)*nextBits N e := by
  have stock : base N B≤baseBits N := base_le_stock N hi
  have arr : 10000*boxBits e (base N B)≤5001*e+5099*base N B+9999 := by
    unfold boxBits
    exact Nat.mul_div_le _ _
  have arr' : 10000*(boxBits e (base N B):ℝ)≤5001*(e:ℝ)+5099*(base N B:ℝ)+9999 := by exact_mod_cast arr
  have a : ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
      ≤ (nextBits N e:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have u := (div_le_iff₀ (by norm_num : (0:ℝ)<61/50)).mp a
  have interior : (1:ℝ)≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have t := mul_le_mul_of_nonneg_right interior (Nat.cast_nonneg (α:=ℝ) (timeBits N))
  have b : (10000:ℝ)≤timeBits N := by exact_mod_cast big
  linarith only [arr',u,t,b,(Nat.cast_le.mpr stock : (base N B:ℝ)≤baseBits N)]

theorem reached {B : ℚ} (blo : (9508/10000:ℝ)≤B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,∀ q h : ℕ,∀ v : ℕ×ℕ,
      let e := level N B j
      let e' := level N B (j+1)
      let V := width N B e
      let X := axis N B (degree N) q h v
      0 < q → 0 < h → h≤fieldHeight N*V → 0 < v.2 → v.1≤v.2 → v.2≤V →
      0 < X ∧ log X≤(degree N:ℝ)*θ*E e' := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le blo
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedEarlyLevelCm.geometry bhi,MainRetimedMarkedAxisCm.overhead bp,time_large,
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<δ by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1000000000,timeTop.eventually_ge_atTop 1000] with N levels overhead big dim root time
  intro j j6 q h v e e' V X qp hp ceiling den num right
  obtain ⟨eq,eq',drop,top,room,yLower,yH,yHi,eRatio,yV,vY⟩ := levels j j6
  have cast : (boxBits e (base N B):ℝ)≤(61/50:ℝ)*e' := by
    change e'=levelBits N (j+1) at eq'
    change e=levelBits N j at eq
    rw [eq,eq',levelBits]
    exact printed_width bhi big
  have Vprice : log (V:ℝ)≤(61/50:ℝ)*E e' := by
    simpa [V,width,←floor_eq,E,log_pow,mul_assoc] using
      mul_le_mul_of_nonneg_right cast (log_nonneg (by norm_num : (1:ℝ)≤2))
  obtain ⟨xp,bound⟩ := overhead (degree N) q h V rfl qp hp ceiling v den num right
  have root0 : 0<rootScale N := by linarith only [root]
  have dLow := ((lt_div_iff₀ root0).mp dim).le
  change (4/5:ℝ)*rootScale N≤degree N at dLow
  have W0 : 0≤workScale N := mul_nonneg root0.le (by linarith only [time])
  have rankLower : (800000000:ℝ)≤degree N := by linarith only [root,dLow]
  have widthExtra : (961/500:ℝ)*workScale N≤(degree N:ℝ)*(1/100000:ℝ)*E e' := by
    have h := mul_le_mul rankLower yLower (show 0≤(3/1000:ℝ)*workScale N by positivity) (Nat.cast_nonneg _)
    have k := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤1/100000)
    nlinarith only [k,W0]
  have plain := mul_le_mul_of_nonneg_left Vprice (Nat.cast_nonneg (α:=ℝ) (degree N))
  refine ⟨xp,?_⟩
  unfold θ
  nlinarith only [bound,plain,widthExtra]

end MainMarkedEarlyFastAxisCm

#print axioms MainMarkedEarlyFastAxisCm.reached
