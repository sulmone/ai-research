module

public import MainRetimedCutRecurrenceCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedCutRecurrenceCm
import all LateInternalRationalOddsScale
import all LateInternalQuotaCost
import all LateInternalGatePrices

@[expose] public section

/-! The specific retimed Main itinerary meets the report cutoff
premises for the ten-root fare recurrence. -/
noncomputable section
namespace MainRetimedPlanRateCm

open Filter Real BitXCode BitYBackend IntegerInputScales
open FifthHighBoxes (E)
open FifthWindowCase (timeBits topBits)
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale workTop)
open MainRoutedSchedule (levelBits)
open NativeLateMainSchedule (threshold)
open LateInternalGatePrices (genus)
open RetimedMainCallbackCm (routes)
open MainRetimedCutRecurrenceCm (base stop step level plan)
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private thresholdLimit from LateInternalRationalOddsScale
open private timeRate from LateInternalQuotaCost
open private genusLog from LateInternalGatePrices
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6500000

def ordinaryReport (N : ℕ) := genus (2^threshold N)

theorem ordinary_subexp : RetimedMainFloorRateCm.Rate0 ordinaryReport := by
  refine ⟨le_rfl,fun η hp=>?_⟩
  obtain ⟨v,vp,pay⟩ := LateInternalCutoffCost.negligible (show 0 < η/8 by positivity)
  filter_upwards [pay,thresholdLimit.eventually (Iio_mem_nhds vp),MainRoutedSchedule.smallTime,
    eventually_gt_atTop (0:ℕ),timeTop.eventually_ge_atTop (2*log 2/η),
    timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0]
      with N useful limit time np rounding Hp Wp
  intro _
  have fits : threshold N+1 ≤ N.size := by
    have bound : threshold N ≤ topBits N := time.2.2.2.trans (Nat.div_le_self _ _)
    exact (Nat.add_le_add_right bound 1).trans (LateInternalCutoffCost.topPlus np)
  have h := useful (threshold N) fits ((div_lt_iff₀ Wp).mp limit).le
  have cost := genusLog (2^threshold N)
  have pay := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2001/1000)
  have round := (div_le_iff₀ hp).mp rounding
  unfold ordinaryReport
  apply (log_le_log_iff (by unfold genus; positivity) (exp_pos _)).mp
  rw [log_exp,zero_add]
  nlinarith only [cost,pay,round,mul_nonneg hp.le Hp.le]

private theorem time_large : ∀ᶠ N : ℕ in atTop, 100 ≤ timeBits N := by
  filter_upwards [timeRate.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<83/100)),
    timeTop.eventually_ge_atTop 1000,timeTop.eventually_gt_atTop 0] with N limit big Hp
  have lower := (lt_div_iff₀ Hp).mp limit
  have upper := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α:=ℝ) (timeBits N))
  unfold E at lower
  exact_mod_cast (show (100:ℝ)≤ timeBits N by linarith only [lower,upper,big])

private theorem high_big : ∀ᶠ N : ℕ in atTop, ∀ e, BitPrivateNumberSchedule.high N e = true → 40*timeBits N≤ e := by
  have scale := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<83/100))
  filter_upwards [scale,scaleTop.eventually_ge_atTop 4000,eventually_gt_atTop (0:ℕ)] with N large root np
  intro e high
  have d : (1600:ℝ)≤ FifthWindowCase.mainDegree N := by
    have a := (lt_div_iff₀ (show 0<rootScale N by linarith only [root])).mp large
    exact show (1600:ℝ)≤ ActualFieldDegree.degree (83/100) N by linarith only [a,root]
  have s : (40:ℝ)≤ sqrt (FifthWindowCase.mainDegree N:ℝ) := by
    have h := sqrt_le_sqrt d
    rw [show (1600:ℝ)=40^2 by norm_num,sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at h
    exact h
  have s' : 40≤⌈sqrt (FifthWindowCase.mainDegree N:ℝ)⌉₊ := by
    exact_mod_cast s.trans (Nat.le_ceil _)
  exact (Nat.mul_le_mul_right _ s').trans ((BitPrivateNumberSchedule.high_iff np e).mp high).le

private theorem low_small {N e : ℕ} (np : 0<N) (low : BitPrivateNumberSchedule.high N e = false) :
    e ≤ threshold N := by
  by_contra h
  have yes := (BitPrivateNumberSchedule.high_iff np e).mpr (lt_of_not_ge h)
  rw [low] at yes
  contradiction

private theorem stock_geometry : ∀ᶠ N : ℕ in atTop,
    threshold N < levelBits N 6 ∧ stop N ≤ levelBits N 6 ∧
    ∀ j≤6, levelBits N 6 ≤ levelBits N j ∧ (j>0 → levelBits N j ≤ levelBits N 1) := by
  filter_upwards [MainRoutedSchedule.levelsApprox,MainRoutedSchedule.smallTime,
    NativeLateMainLimits.top.eventually (Ioi_mem_nhds (by norm_num : (69/100:ℝ)<250/359)),
    thresholdLimit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/1000)),
    MainRetimedCutRecurrenceCm.terminal_parent_scale,scaleTop.eventually_ge_atTop 1000,
    timeTop.eventually_gt_atTop 0] with N levels shape lim cut slice big Hp
  have wp : 0<workScale N := mul_pos (by linarith only [big]) Hp
  have tp := ((lt_div_iff₀ wp).mp lim).le
  have low : (3/1000:ℝ)*workScale N ≤ E (levelBits N 6) := by
    have realTop : (0:ℝ)≤ E (topBits N) := by unfold E; positivity
    have a := mul_le_mul_of_nonneg_right (levels 6).1 (log_nonneg (by norm_num : (1:ℝ)≤2))
    have b := mul_le_mul_of_nonneg_left tp (by positivity : 0≤ MainRoutedSchedule.slope^6)
    unfold E at a ⊢ b
    norm_num [MainRoutedSchedule.slope] at a b
    nlinarith only [a,b,wp.le]
  have th : threshold N < levelBits N 6 := by
    have h := (div_lt_iff₀ wp).mp cut
    unfold E at h low
    have pos := log_pos (by norm_num : (1:ℝ)<2)
    exact_mod_cast (show (threshold N:ℝ)<levelBits N 6 by
      exact (lt_of_mul_lt_mul_right (by linarith only [h,low,wp.le]) pos.le))
  have stopFit : stop N ≤ levelBits N 6 := by
    have positive : 0<((2^stop N:ℕ):ℝ) := by positivity
    have h := (log_le_iff_le_exp positive).mpr slice
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    have budget := mul_le_mul_of_nonneg_right big Hp.le
    change (1000:ℝ)*H N ≤ workScale N at budget
    unfold E at low
    exact_mod_cast (show (stop N:ℝ)≤ levelBits N 6 by
      exact (le_of_mul_le_mul_right (by linarith only [h,low,budget,Hp.le]) (log_pos (by norm_num))))
  have mono (j : ℕ) (hj : j < 6) : levelBits N (j+1) ≤ levelBits N j := by
    have sp : 0≤ MainRoutedSchedule.slope := by norm_num [MainRoutedSchedule.slope]
    have su : MainRoutedSchedule.slope≤1 := by norm_num [MainRoutedSchedule.slope]
    have power := pow_le_pow_of_le_one sp su (show j≤6 by omega)
    have topP : 0 < (topBits N:ℝ) := Nat.cast_pos.mpr (by have h := shape.1; omega)
    have delta := (mul_le_mul_of_nonneg_right power topP.le).trans (levels j).1
    have step := (MainRoutedSchedule.nextApprox (e:=levelBits N j) shape.1 shape.2.1 shape.2.2.1).2
    change (levelBits N (j+1):ℝ)≤ _ at step
    norm_num [MainRoutedSchedule.slope] at delta step
    exact_mod_cast (show (levelBits N (j+1):ℝ)≤ levelBits N j by linarith only [delta,step,topP.le])
  have falls : ∀ a b, a≤ b → b≤6 → levelBits N b≤ levelBits N a := by
    intro a b ab
    induction ab with
    | refl => intro _; exact le_rfl
    | step below ih => intro H; exact (mono _ (by omega)).trans (ih (by omega))
  exact ⟨th,stopFit,fun j j6 => ⟨falls j 6 j6 le_rfl,fun h => falls 1 j h j6⟩⟩

private theorem bounded_iterate {N : ℕ} {B : ℚ} (b0 : 0≤ B) (b1 : B≤24/25) (large : 100≤ timeBits N)
    (high : ∀ e, BitPrivateNumberSchedule.high N e=true→40*timeBits N≤ e) (stock : stop N≤ levelBits N 6)
    (j : ℕ) : base N B ≤ (fun e=>step N B e (BitPrivateNumberSchedule.high N e))^[j] (levelBits N 6) ∧
      (fun e=>step N B e (BitPrivateNumberSchedule.high N e))^[j] (levelBits N 6) ≤ levelBits N 6 := by
  have b := (floor_lt_stop b0 b1 large).le
  induction j with
  | zero => exact ⟨b.trans stock,le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let e := (fun e=>step N B e (BitPrivateNumberSchedule.high N e))^[j] (levelBits N 6)
    change base N B≤ step N B e _ ∧ _≤ _
    by_cases h : e≤ stop N
    · rw [step,ite_eq_left h]
      exact ⟨le_rfl,b.trans stock⟩
    · have shrink := MainRetimedCutRecurrenceCm.contraction b0 b1 large e _ (lt_of_not_ge h) (high e)
      have E := ih.2
      change e≤ levelBits N 6 at E
      have stopFit : stop N+(e-stop N)/2≤ e := by omega
      have child : base N B≤ step N B e (BitPrivateNumberSchedule.high N e) := by
        rw [step,ite_eq_right h]
        exact b.trans (le_max_left _ _)
      exact ⟨child,shrink.trans (stopFit.trans E)⟩

theorem bounds {B : ℚ} (b0 : 0≤ B) (b1 : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,
      ∀ j : ℕ, if ((plan N B).cut j).fast then ((plan N B).cut j).next ≤ levelBits N 1
        else genus (2^((plan N B).cut j).next) ≤ ordinaryReport N := by
  filter_upwards [time_large,high_big,stock_geometry,eventually_gt_atTop (0:ℕ)] with N large fast stock np
  obtain ⟨thresholdBelow,stopBelow,band⟩ := stock
  intro j
  change (if BitPrivateNumberSchedule.high N (level N B j) then level N B (j+1)≤ levelBits N 1
    else genus (2^level N B (j+1))≤ ordinaryReport N)
  have nextBound : level N B (j+1)≤ levelBits N 1 := by
    unfold level
    split
    · exact (band (j+1) (by assumption)).2 (by omega)
    · exact (bounded_iterate b0 b1 large fast stopBelow (j+1-6)).2.trans ((band 6 le_rfl).2 (by decide))
  by_cases high : BitPrivateNumberSchedule.high N (level N B j) = true
  · rw [ite_eq_left high]; exact nextBound
  · rw [ite_eq_right high]
    have low := low_small np (Bool.eq_false_iff.mpr high)
    have after : level N B (j+1)≤ threshold N := by
      have later : ¬j≤6 := by
        intro early
        have h := (band j early).1
        rw [level,ite_eq_left early] at low
        exact (not_le_of_gt thresholdBelow) (h.trans low)
      have next : ¬j+1≤6 := by omega
      change level N B j≤ threshold N at low
      rw [level,ite_eq_right later] at low
      rw [level,ite_eq_right next,show j+1-6=(j-6)+1 by omega,Function.iterate_succ_apply']
      let e := (fun e=>step N B e (BitPrivateNumberSchedule.high N e))^[j-6] (levelBits N 6)
      have h0 : base N B≤ e := (bounded_iterate b0 b1 large fast stopBelow (j-6)).1
      change e ≤ threshold N at low
      by_cases h : e≤ stop N
      · rw [step,ite_eq_left h]
        exact h0.trans low
      · have eq := MainRetimedCutRecurrenceCm.contraction b0 b1 large e _ (lt_of_not_ge h) (fast e)
        exact eq.trans ((show stop N+(e-stop N)/2≤ e by omega).trans low)
    unfold ordinaryReport genus SmallPart.ceilDiv
    apply Nat.pow_le_pow_right (by decide)
    have y : (2:ℕ)^level N B (j+1) ≤ 2^threshold N := Nat.pow_le_pow_right (by decide) after
    have z := Nat.size_le_size y
    have ordered : GuardedCantorRecognition.cutoffBits (2^level N B (j+1)) ≤
        GuardedCantorRecognition.cutoffBits (2^threshold N) := by
      rw [GuardedCantorRecognition.cutoffBitsExact,GuardedCantorRecognition.cutoffBitsExact]
      apply Nat.ceil_mono
      exact sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul z (Nat.size_le_size z))
    exact Nat.add_le_add ordered
      (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ordered) _) _))

theorem aggregate {B : ℚ} (floor : (9508/10000 : ℝ)≤ B) (hi : B≤24/25) :
    Rate (X:=fun _=>Unit) (B:ℝ) (fun N _=>MainRecursiveFareCm.largest (plan N B)) := by
  have positive : (0:ℝ)<((B-1/100000:ℚ):ℝ) := by push_cast; norm_num; linarith
  have nonnegative : 0≤ B := by exact_mod_cast (show 0≤(B:ℝ) by linarith)
  have caps := MainTenQuotaNumeralsCm.cutoff_rate (X:=fun _=>Unit) positive floor ordinary_subexp
  apply MainQuotaRecurrenceCm.aggregate caps
  filter_upwards [bounds nonnegative hi,stock_geometry] with N costs levels
  intro _
  have fit (i : Fin 10) : MainRoutedSchedule.levelBits N (routes i+1) ≤ MainRoutedSchedule.levelBits N 1 :=
    (levels.2.2 (routes i+1) (by fin_cases i <;> decide)).2 (by omega)
  exact MainTenQuotaNumeralsCm.paid _ ordinaryReport fit (fun j _ => costs j)

end MainRetimedPlanRateCm

#print axioms MainRetimedPlanRateCm.aggregate
