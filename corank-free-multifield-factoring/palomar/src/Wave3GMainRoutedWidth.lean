/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoute10Scales
public import Wave3GMainRoutedSpectrum
import all Wave3GMainRoute10Scales
import all MainRoutedSchedule

@[expose] public section

noncomputable section
namespace Wave3GMainRoutedWidth

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits levelsApprox smallTime)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (base width)
open scoped Topology
open private base_le_stock from Wave3GMainRoute10Scales
open private widthApprox from MainRoutedSchedule

/-- The actual retimed width and next cutoff have ample
logarithmic separation throughout all ten routed bands. -/
theorem bounds {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N in atTop, ∀ j : Fin 10,
    let i := route10 j
    let V := width N B (levelBits N i)
    let Y := E (levelBits N (i+1))
    workScale N/300≤log (V:ℝ) ∧ log (V:ℝ)≤(9/20:ℝ)*workScale N ∧
    (7/10:ℝ)*log (V:ℝ)≤Y ∧ Y≤log (V:ℝ) ∧ H N≤2*Y := by
  filter_upwards [levelsApprox, smallTime, mainRanges, base_le_stock bp bhi,
    scaleTop.eventually_ge_atTop 1000,timeTop.eventually_gt_atTop 0]
    with N lev ⟨big,_,baseSmall,_⟩ main baseLe scale Hp
  intro j i V Y
  let Etop := E (topBits N)
  let u := MainRoutedSchedule.slope^i
  have i5 : i≤5 := by fin_cases j <;> decide
  have uLo : (115/10000:ℝ) ≤ u := by
    exact (by norm_num [MainRoutedSchedule.slope] : (115/10000:ℝ)≤ MainRoutedSchedule.slope^5).trans
      (pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope]) i5)
  have uHi : u≤1 := pow_le_one₀ (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope])
  have w0 : 0<workScale N :=
    mul_pos (by linarith only [scale]) Hp
  have ep : 0<Etop := (mul_pos (by norm_num : (0:ℝ)<3/5) w0).trans_le main.1
  have l2 : 0<log 2 := log_pos (by norm_num)
  have top := main.1
  have topU := main.2.1
  change (3/5:ℝ)*workScale N≤Etop at top
  change Etop≤(4/5:ℝ)*workScale N at topU
  let b := boxBits (levelBits N i) (base N B)
  have blogs : log (V:ℝ)=(b:ℝ)*log 2 := by simp [V,width,b,log_pow]
  have aLo : (5001/10000:ℝ)*u*Etop≤log (V:ℝ) := by
    have m : (5001:ℝ)*levelBits N i≤10000*(b:ℝ) := by
      exact_mod_cast widthMargin (levelBits N i) (base N B)
    have data := mul_le_mul_of_nonneg_right (lev i).1 l2.le
    have m := mul_le_mul_of_nonneg_right m l2.le
    rw [blogs]
    have data' : u*Etop≤(levelBits N i:ℝ)*log 2 := by
      simpa only [u,Etop,E,mul_assoc] using data
    nlinarith only [data',m]
  have aHi : log (V:ℝ)≤((5001/10000:ℝ)*u+1/200000)*Etop := by
    have rb : b≤boxBits (levelBits N i) (baseBits N) := by
      unfold b boxBits
      exact Nat.div_le_div_right (by omega)
    have bUp := (Nat.cast_le.mpr rb : (b:ℝ)≤boxBits (levelBits N i) (baseBits N))
    have stock := (widthApprox (e:=levelBits N i) big baseSmall).2
    have s := mul_le_mul_of_nonneg_right (bUp.trans stock) l2.le
    have r := mul_le_mul_of_nonneg_right (lev i).2 l2.le
    have i5' : (i:ℝ)≤5 := Nat.cast_le.mpr i5
    have iPay := mul_le_mul_of_nonneg_right i5' ep.le
    rw [blogs]
    dsimp only [Etop,u,E] at *
    nlinarith only [s,r,iPay,ep]
  have yLo : MainRoutedSchedule.slope*u*Etop≤Y := by
    have pay := mul_le_mul_of_nonneg_right (lev (i+1)).1 l2.le
    dsimp only [Y,E,Etop,u]
    rw [pow_succ] at pay
    nlinarith only [pay]
  have yHi : Y≤(MainRoutedSchedule.slope*u+6/1000000)*Etop := by
    have pay := mul_le_mul_of_nonneg_right (lev (i+1)).2 l2.le
    have iU : ((i+1:ℕ):ℝ)≤6 := Nat.cast_le.mpr (Nat.succ_le_succ i5)
    have iPay := mul_le_mul_of_nonneg_right iU ep.le
    dsimp only [Y,E,Etop,u] at *
    rw [pow_succ] at pay
    nlinarith only [pay,iPay]
  have uE := mul_le_mul_of_nonneg_right uLo ep.le
  have uEup := mul_le_mul_of_nonneg_right uHi ep.le
  have WH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right scale Hp.le
  change workScale N/300≤log (V:ℝ) ∧ log (V:ℝ)≤(9/20:ℝ)*workScale N ∧
    (7/10:ℝ)*log (V:ℝ)≤Y ∧ Y≤log (V:ℝ) ∧ H N≤2*Y
  constructor
  · nlinarith only [aLo,uE,top,w0]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [aHi,uEup,topU,w0]
  · norm_num [MainRoutedSchedule.slope] at yLo
    nlinarith only [aHi,yLo,uE,ep]
  · norm_num [MainRoutedSchedule.slope] at yHi
    nlinarith only [aLo,yHi,uE,ep]
  · norm_num [MainRoutedSchedule.slope] at yLo
    nlinarith only [WH,yLo,uE,top,w0]

end Wave3GMainRoutedWidth

#print axioms Wave3GMainRoutedWidth.bounds
