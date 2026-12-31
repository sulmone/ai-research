module

public import MainRetimedPlanRateCm
public import MainHybridReturnedNormCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm
import all LateInternalQuotaCost
import all MainRetimedCutRecurrenceCm

@[expose] public section

/-! At every concrete retimed Main frame, the algebraic child cutoff
is below the lower endpoint for denominators. -/
noncomputable section
namespace MainHybridLevelGapCm

open Filter Real IntegerInputScales
open FifthWindowCase (timeBits boxBits topBits)
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (timeTop)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base stop plan level step proposal)
open RetimedMainCallbackCm (routes)
open BitTape.Private.Entry (Setting)
open private timeRate from LateInternalQuotaCost
open private high_big stock_geometry bounded_iterate from MainRetimedPlanRateCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 5600000

private theorem time_large : ∀ᶠ N : ℕ in atTop, 10000 ≤ timeBits N := by
  filter_upwards [timeRate.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<83/100)),
    timeTop.eventually_ge_atTop 100000,timeTop.eventually_gt_atTop 0] with N limit large Hp
  have bound := (lt_div_iff₀ Hp).mp limit
  have small := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α:=ℝ) (timeBits N))
  unfold E at bound
  exact_mod_cast (show (10000:ℝ)≤timeBits N by linarith only [bound,small,large])

private theorem box_bound (e b : ℕ) : (5001/10000 : ℚ)*e+(5099/10000 : ℚ)*b ≤ boxBits e b := by
  have h := (Nat.div_lt_iff_lt_mul (by decide : 0<10000)).mp (Nat.lt_succ_self (boxBits e b))
  change 5001*e+5099*b+9999 < (boxBits e b+1)*10000 at h
  have raw : 5001*e+5099*b≤10000*boxBits e b := by omega
  have d : (5001:ℚ)*e+5099*b≤10000*boxBits e b := by exact_mod_cast raw
  linarith only [d]

private theorem later_gap (N : ℕ) (B : ℚ) (lo : (9508/10000 : ℚ)≤B) (small : 10000≤timeBits N)
    (e : ℕ) (above : base N B≤e) (fast : Bool) (largeFast : fast=true → 40*timeBits N≤e) :
    step N B e fast+1 ≤ boxBits e (base N B) := by
  let T := (timeBits N : ℚ)
  let X := (boxBits e (base N B) : ℚ)
  have small' : (10000:ℚ)≤T := by dsimp only [T]; exact_mod_cast small
  have bound : (5001/10000 : ℚ)*e+(5099/10000 : ℚ)*base N B ≤ X := box_bound _ _
  have lowB : B*T/(83/100)≤base N B := Nat.le_ceil _
  have lowCut : (969/1000:ℚ)*T/(83/100) ≤ stop N := Nat.le_ceil _
  have topCut : (stop N : ℚ)<(969/1000:ℚ)*T/(83/100)+1 :=
    Nat.ceil_lt_add_one (show 0 ≤ (969/1000:ℚ)*T/(83/100) by positivity)
  have lowPrice := mul_le_mul_of_nonneg_right lo (show 0≤T by dsimp [T]; positivity)
  have e0 : (base N B : ℚ) ≤ e := by exact_mod_cast above
  have Xlo : ((101/100:ℚ)*((9508/10000:ℚ)*T/(83/100))) ≤ X := by
    linarith only [bound,lowB,lowPrice,e0]
  by_cases atFloor : e ≤ stop N
  · rw [step,ite_eq_left atFloor]
    have b : (base N B : ℚ)+1≤X := by linarith only [bound,lowB,lowPrice,small',e0]
    dsimp only [X] at b
    exact_mod_cast b
  · rw [step,ite_eq_right atFloor]
    have entered : (stop N : ℚ) ≤ e := by exact_mod_cast Nat.le_of_not_ge atFloor
    have slice : stop N+1≤boxBits e (base N B) := by
      have h : (stop N : ℚ)+1 ≤ X := by linarith only [bound,lowB,lowPrice,entered,lowCut,topCut,small']
      dsimp only [X] at h
      exact_mod_cast h
    have proposal : proposal N B e fast+1 ≤ boxBits e (base N B) := by
      have wpos : 0 < boxBits e (base N B) := by
        have x : 0<X := by linarith only [Xlo,small']
        exact Nat.cast_pos.mp x
      apply (Nat.le_sub_iff_add_le (by omega : 1≤boxBits e (base N B))).mp
      unfold proposal
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub (by omega : 1≤boxBits e (base N B)),Nat.cast_one]
      cases fast
      · rw [ite_eq_right (by decide : false≠true)]
        apply (div_le_iff₀ (by norm_num : (0:ℚ)<69/20)).mpr
        norm_num [MainRetimedCutRecurrenceCm.interior]
        linarith only [Xlo,bound,small']
      · rw [ite_eq_left rfl]
        have fl : 40*T≤(e:ℚ) := by dsimp only [T]; exact_mod_cast largeFast rfl
        apply (div_le_iff₀ (by norm_num : (0:ℚ)<61/50)).mpr
        norm_num [MainRetimedCutRecurrenceCm.interior]
        have cap0 : (0:ℚ)≤(base N B) := Nat.cast_nonneg _
        linarith only [bound,fl,small',cap0]
    omega

private theorem early_gap {B : ℚ} : ∀ᶠ N : ℕ in atTop, ∀ i≤5,
    levelBits N (i+1)+1 ≤ boxBits (levelBits N i) (base N B) := by
  filter_upwards [MainRoutedSchedule.levelsApprox,MainRoutedSchedule.smallTime] with N levels time
  intro i bound
  have pi : MainRoutedSchedule.slope^5≤MainRoutedSchedule.slope^i :=
    pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope]) bound
  have low := (mul_le_mul_of_nonneg_right pi (Nat.cast_nonneg (α:=ℝ) (topBits N))).trans (levels i).1
  have next := (MainRoutedSchedule.nextApprox (e:=levelBits N i) time.1 time.2.1 time.2.2.1).2
  change (levelBits N (i+1):ℝ) ≤ _ at next
  have big : (100000000:ℝ)≤topBits N := by exact_mod_cast time.1
  have width := box_bound (levelBits N i) (base N B)
  have width' : (5001/10000 : ℝ)*levelBits N i+(5099/10000 : ℝ)*base N B ≤ boxBits (levelBits N i) (base N B) := by
    have lifted := (Rat.cast_le (K:=ℝ)).mpr width
    push_cast at lifted
    exact lifted
  norm_num [MainRoutedSchedule.slope] at low next
  have top0 : (0:ℝ)≤topBits N := Nat.cast_nonneg _
  have low' : (1/100:ℝ)*topBits N≤levelBits N i := by linarith only [low,top0]
  exact_mod_cast (show (levelBits N (i+1):ℝ)+1≤boxBits (levelBits N i) (base N B) by
    linarith only [low',next,big,width',Nat.cast_nonneg (α:=ℝ) (base N B)])

private theorem later_step {N : ℕ} {B : ℚ} {j : ℕ} (hj : 6≤j) :
    level N B (j+1) = step N B (level N B j) (BitPrivateNumberSchedule.high N (level N B j)) := by
  rcases eq_or_lt_of_le hj with same | later
  · subst j
    simp [level]
  · have next : j+1-6=(j-6)+1 := by omega
    simp only [level,ite_eq_right (show ¬j+1≤6 by omega),ite_eq_right (not_le_of_gt later),next,
      Function.iterate_succ_apply']

private theorem halve {e w : ℕ} (gap : e+1≤w) : 2^e≤2^w/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by decide) gap

theorem numerals {B : ℚ} (lo : 9508/10000≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,
      (∀ i : Fin 10, ((plan N B).top i).target ≤ ((plan N B).top i).width/2) ∧
      (∀ j, 2^((plan N B).level j).frame.cut ≤ ((plan N B).level j).frame.width/2) := by
  filter_upwards [early_gap (B:=B),time_large,high_big,stock_geometry] with N early large high stock
  have positive : (0:ℚ)≤B := (by norm_num : (0:ℚ)≤9508/10000).trans lo
  have base_eq : Wave3GPrivateTenMainInputs.base N B = base N B := (MainRetimedCutRecurrenceCm.floor_eq N B).symm
  constructor
  · intro i
    change 2^(levelBits N (routes i+1)) ≤ 2^(boxBits (levelBits N (routes i)) (Wave3GPrivateTenMainInputs.base N B))/2
    rw [base_eq]
    exact halve (early (routes i) (by fin_cases i <;> decide))
  · intro j
    change 2^(level N B (j+1)) ≤ 2^(boxBits (level N B j) (Wave3GPrivateTenMainInputs.base N B))/2
    rw [base_eq]
    apply halve
    by_cases pre : j≤5
    · rw [level,ite_eq_left (show j+1≤6 by omega),level,ite_eq_left (show j≤6 by omega)]
      exact early j pre
    · have post : 6≤j := by omega
      have bnd := bounded_iterate positive hi (large.trans' (by decide : 100≤10000)) high stock.2.1 (j-6)
      have stockFloor : base N B ≤ levelBits N 6 :=
        (floor_lt_stop positive hi ((by decide : 100≤10000).trans large)).le.trans stock.2.1
      have floor : base N B ≤ level N B j := by
        by_cases atSix : j≤6
        · rw [level,ite_eq_left atSix,show j=6 by omega]
          exact stockFloor
        · rw [level,ite_eq_right atSix]
          exact bnd.1
      rw [later_step post]
      exact later_gap N B lo large _ floor _ (high _)

theorem geometry {B : ℚ} (lo : 9508/10000≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ k (a : Setting k N), MainHybridParityCm.Geometry a →
      a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs) →
      MainHybridReturnedNormCm.Geometry (plan N B) a := by
  filter_upwards [numerals lo hi] with N bounds
  intro k a field complete
  exact ⟨field,complete,fun p _ => bounds.1 ((plan N B).tag p),fun _ j _ _ _ => bounds.2 j⟩

end MainHybridLevelGapCm

#print axioms MainHybridLevelGapCm.geometry
