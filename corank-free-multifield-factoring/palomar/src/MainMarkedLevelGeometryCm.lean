/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedMarkedReserveCm
public import MainHybridLevelGapCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm
import all MainRetimedCutRecurrenceCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The widened reserve keeps every corrected child cutoff below the
physical denominator strip, and keeps its last parent in the floor range. -/
noncomputable section
namespace MainMarkedLevelGeometryCm

open Filter Real
open FifthWindowCase (timeBits boxBits)
open MainRoutedSchedule (levelBits)
open RetimedMainCallbackCm (routes)
open MainRetimedMarkedReserveCm (step proposal theta reserve plan level)
open MainRetimedCutRecurrenceCm (base stop)
open BitTape.Private.Entry (Setting)
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open private time_large box_bound early_gap halve from MainHybridLevelGapCm

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 5700000

private theorem step_gap (N : ℕ) (B : ℚ) (lo : (9508/10000 : ℚ)≤B) (large : 10000≤timeBits N)
    (e : ℕ) (above : base N B≤e) (fast : Bool) (high : fast=true → 40*timeBits N≤e) :
    step N B e fast+1 ≤ boxBits e (base N B) := by
  let T := (timeBits N:ℚ)
  let X := (boxBits e (base N B):ℚ)
  have big : (10000:ℚ)≤T := by dsimp only [T]; exact_mod_cast large
  have box : (5001/10000:ℚ)*e+(5099/10000:ℚ)*base N B≤X := box_bound _ _
  have lb : B*T/(83/100)≤base N B := Nat.le_ceil _
  have cmp := mul_le_mul_of_nonneg_right lo (show 0≤T by dsimp only [T]; positivity)
  have el : (base N B:ℚ)≤e := by exact_mod_cast above
  by_cases atFloor : e ≤ stop N
  · rw [step,ite_eq_left atFloor]
    have pay : (base N B:ℚ)+1≤X := by linarith only [box,lb,cmp,el,big]
    dsimp only [X] at pay
    exact_mod_cast pay
  · rw [step,ite_eq_right atFloor]
    have entered : (stop N:ℚ)≤e := by exact_mod_cast Nat.le_of_not_ge atFloor
    have lowStop : (969/1000:ℚ)*T/(83/100) ≤ stop N := Nat.le_ceil _
    have highStop : (stop N:ℚ) < (969/1000:ℚ)*T/(83/100)+1 :=
      Nat.ceil_lt_add_one (show 0≤(969/1000:ℚ)*T/(83/100) by positivity)
    have room : (stop N:ℚ)+1≤X := by linarith only [box,lb,cmp,entered,lowStop,highStop,big]
    have stopBox : stop N+1≤boxBits e (base N B) := by dsimp only [X] at room; exact_mod_cast room
    have propFit : proposal N B e fast+1 ≤ boxBits e (base N B) := by
      apply (Nat.le_sub_iff_add_le (by omega : 1≤boxBits e (base N B))).mp
      unfold proposal
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub (by omega : 1≤boxBits e (base N B)),Nat.cast_one]
      cases fast
      · simp only [theta,ite_eq_right (by decide : false≠true)]
        apply (div_le_iff₀ (by norm_num : (0:ℚ)<69/20)).mpr
        norm_num [reserve]
        linarith only [box,room,lowStop,big]
      · simp only [theta]
        have far : 40*T≤(e:ℚ) := by dsimp only [T]; exact_mod_cast high rfl
        have b0 : (0:ℚ)≤base N B := Nat.cast_nonneg _
        apply (div_le_iff₀ (by norm_num : (0:ℚ)<61/50)).mpr
        norm_num [reserve]
        linarith only [box,far,b0,big]
    omega

private theorem later_step {N : ℕ} {B : ℚ} {j : ℕ} (hj : 6≤j) :
    level N B (j+1) = step N B (level N B j) (BitPrivateNumberSchedule.high N (level N B j)) := by
  rcases eq_or_lt_of_le hj with same | later
  · subst j; simp [level]
  · have next : j+1-6=(j-6)+1 := by omega
    simp only [level,ite_eq_right (show ¬j+1≤6 by omega),ite_eq_right (not_le_of_gt later),next,
      Function.iterate_succ_apply']

private theorem tail_bounds {N : ℕ} {B : ℚ} (bp : 0≤B) (hi : B≤24/25) (large : 100≤timeBits N)
    (high : ∀ e, BitPrivateNumberSchedule.high N e=true → 40*timeBits N≤e)
    (first : stop N ≤ levelBits N 6) : ∀ j, 6≤j → base N B≤level N B j ∧ level N B j≤levelBits N 6 := by
  intro j after
  induction after with
  | refl =>
    rw [level,ite_eq_left le_rfl]
    exact ⟨(floor_lt_stop bp hi large).le.trans first,le_rfl⟩
  | @step j after ih =>
    rw [later_step after]
    let e := level N B j
    by_cases atFloor : e ≤ stop N
    · rw [step,ite_eq_left atFloor]
      exact ⟨le_rfl,(floor_lt_stop bp hi large).le.trans first⟩
    · have drops := MainRetimedMarkedReserveCm.contraction bp hi large e _ (lt_of_not_ge atFloor) (high e)
      have below : stop N+(e-stop N)/2≤e := by omega
      refine ⟨?_,drops.trans (below.trans ih.2)⟩
      rw [step,ite_eq_right atFloor]
      exact (floor_lt_stop bp hi large).le.trans (le_max_left _ _)

theorem numerals {B : ℚ} (lo : 9508/10000≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,
      (∀ i : Fin 10, ((plan N B).top i).target≤((plan N B).top i).width/2) ∧
      (∀ j, 2^((plan N B).level j).frame.cut≤((plan N B).level j).frame.width/2) := by
  filter_upwards [early_gap (B:=B),time_large,high_big,stock_geometry] with N early large high stock
  have bp : (0:ℚ)≤B := (by norm_num : (0:ℚ)≤9508/10000).trans lo
  have baseEq : Wave3GPrivateTenMainInputs.base N B=base N B := (MainRetimedCutRecurrenceCm.floor_eq N B).symm
  constructor
  · intro i
    change 2^(levelBits N (routes i+1)) ≤ 2^(boxBits (levelBits N (routes i)) (Wave3GPrivateTenMainInputs.base N B))/2
    rw [baseEq]
    exact halve (early (routes i) (by fin_cases i <;> decide))
  · intro j
    change 2^(level N B (j+1)) ≤ 2^(boxBits (level N B j) (Wave3GPrivateTenMainInputs.base N B))/2
    rw [baseEq]
    apply halve
    by_cases pre : j≤5
    · rw [level,ite_eq_left (show j+1≤6 by omega),level,ite_eq_left (show j≤6 by omega)]
      exact early j pre
    · have post : 6≤j := by omega
      rw [later_step post]
      exact step_gap N B lo large _ (tail_bounds bp hi ((by decide : 100≤10000).trans large) high stock.2.1 j post).1 _ (high _)

theorem geometry {B : ℚ} (lo : 9508/10000≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ k (a : Setting k N), MainHybridParityCm.Geometry a →
      a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs) →
      MainHybridReturnedNormCm.Geometry (plan N B) a := by
  filter_upwards [numerals lo hi] with N bounds
  intro k a field complete
  exact ⟨field,complete,fun p _ => bounds.1 ((plan N B).tag p),fun _ j _ _ _ => bounds.2 j⟩

end MainMarkedLevelGeometryCm

#print axioms MainMarkedLevelGeometryCm.geometry
