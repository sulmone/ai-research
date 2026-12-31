module

public import RetimedMainCallbackCm
public import LateMainSourceGateCost
public import Batteries.Tactic.OpenPrivate
import all LateMainSourceGateCost
import all LateInternalGatePrices

@[expose] public section

/-! The exact elliptic price at all ten Main root targets, including
route zero. The binary second-length factor has rate two thirds. -/
noncomputable section
namespace MainTenRootScannerCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop workTop workScale rootScale)
open FifthHighBoxes (E)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open RetimedMainCallbackCm (routes)
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open LateInternalGatePrices (elliptic)
open private secondBudget from LateMainSourceGateCost
open private ceilDivUpper from LateInternalGatePrices
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 4700000

private theorem elliptic_log (y : ℕ) :
    log (elliptic y : ℝ) ≤ (141425/100000 : ℝ)*E (cutoffBits y)+2*log 2 := by
  have u := mul_le_mul_of_nonneg_right (ceilDivUpper (7071*cutoffBits y) (by decide : 0<10000))
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have v := mul_le_mul_of_nonneg_right (ceilDivUpper (500021213*cutoffBits y) (by decide : 0<707100000))
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cutoffBits y)) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold elliptic E
  push_cast at u v ⊢
  rw [log_pow,Nat.cast_add]
  nlinarith only [u,v,h]

theorem exponent : ∀ᶠ N : ℕ in atTop, ∀ i : Fin 10,
    E (levelBits N (routes i+1)) ≤ (28548/100000 : ℝ)*workScale N := by
  filter_upwards [MainRoutedSchedule.levelsApprox,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359 : ℝ) < 69639/100000)),
    workTop.eventually_gt_atTop 0] with N layers top Wpos
  intro i
  let j := routes i+1
  have j1 : 1 ≤ j := by unfold j; omega
  have j6 : j ≤ 6 := by fin_cases i <;> decide
  have topUpper : E (topBits N) ≤ (69639/100000 : ℝ)*workScale N := ((div_lt_iff₀ Wpos).mp top).le
  have raw := mul_le_mul_of_nonneg_right (layers j).2 (log_nonneg (by norm_num : (1 : ℝ)≤2))
  have sl : MainRoutedSchedule.slope^j ≤ MainRoutedSchedule.slope := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope])
      (by norm_num [MainRoutedSchedule.slope]) j1
  have E0 : 0 ≤ E (topBits N) := by unfold E; positivity
  have jc : (j : ℝ) ≤ 6 := by exact_mod_cast j6
  have sharp : MainRoutedSchedule.slope^j+(j:ℝ)/1000000 ≤ (409925/1000000 : ℝ) := by
    calc
      _ ≤ MainRoutedSchedule.slope + 6/1000000 := add_le_add sl (div_le_div_of_nonneg_right jc (by norm_num))
      _ ≤ _ := by norm_num [MainRoutedSchedule.slope]
  calc
    E (levelBits N j) ≤ (MainRoutedSchedule.slope^j+(j:ℝ)/1000000)*E (topBits N) :=
      raw.trans_eq (by unfold E; ring)
    _ ≤ (409925/1000000 : ℝ)*E (topBits N) := mul_le_mul_of_nonneg_right sharp E0
    _ ≤ (409925/1000000 : ℝ)*((69639/100000 : ℝ)*workScale N) :=
      mul_le_mul_of_nonneg_left topUpper (by norm_num)
    _ ≤ _ := by nlinarith only [Wpos.le]

theorem scanner : ∀ᶠ N : ℕ in atTop, ∀ i : Fin 10,
    (elliptic (2^levelBits N (routes i+1)) : ℝ) ≤ exp ((6173/10000 : ℝ)*H N) := by
  filter_upwards [exponent,secondBudget,workTop.eventually_ge_atTop (100000*log 2),
    timeTop.eventually_ge_atTop (100000*log 2),timeTop.eventually_gt_atTop 0] with N upper sec work rounding Hpos
  intro i
  let e := levelBits N (routes i+1)
  let size := (2^e : ℕ).size
  let p := (size:ℝ)*(size.size:ℝ)
  have h : E e ≤ (28548/100000 : ℝ)*workScale N := upper i
  have W0' : 0≤workScale N := ((mul_nonneg (by norm_num : (0:ℝ)≤100000) (log_nonneg (by norm_num : (1:ℝ)≤2))).trans work)
  have hb : E e ≤ (2855/10000 : ℝ)*workScale N := h.trans
    (mul_le_mul_of_nonneg_right (by norm_num) W0')
  have second : E size.size ≤ (667/1000 : ℝ)*lam N := sec e hb
  have first : E size ≤ (28549/100000 : ℝ)*workScale N := by
    rw [show size=e+1 from by unfold size; rw [Nat.size_pow]]
    unfold E at h ⊢
    push_cast
    linarith only [h,work]
  have identity : workScale N * lam N = (H N)^2 := by
    change rootScale N*(rootScale N*lam N)*lam N=(rootScale N*lam N)^2
    ring
  have log2 := log_nonneg (by norm_num : (1 : ℝ)≤2)
  have second0 : 0 ≤ E size.size := by unfold E; positivity
  have W0 : 0 ≤ (28549/100000 : ℝ) * workScale N := mul_nonneg (by norm_num) W0'
  have sq : (sqrt p*log 2)^2 ≤ ((4364/10000 : ℝ)*H N)^2 := calc
    _ = E size * E size.size := by
      have p0 : 0 ≤ p := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [mul_pow,sq_sqrt p0]
      unfold p E
      ring
    _ ≤ ((28549/100000 : ℝ)*workScale N)*((667/1000 : ℝ)*lam N) := mul_le_mul first second second0 W0
    _ = ((28549/100000 : ℝ)*(667/1000))*(H N)^2 := by rw [←identity]; ring
    _ ≤ ((4364/10000 : ℝ)^2)*(H N)^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by ring
  have sizePay : sqrt p*log 2 ≤ (4364/10000 : ℝ)*H N :=
    by simpa only [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) log2),
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4364/10000) Hpos.le)] using (sq_le_sq.mp sq)
  have ceiling : (cutoffBits (2^e) : ℝ) ≤ sqrt p+1 := by
    rw [cutoffBitsExact,Nat.cast_mul]
    exact (Nat.ceil_lt_add_one (sqrt_nonneg p)).le
  have cutPay : E (cutoffBits (2^e)) ≤ (43641/100000 : ℝ)*H N := by
    have bounded := mul_le_mul_of_nonneg_right ceiling log2
    unfold E
    rw [add_mul,one_mul] at bounded
    linarith only [sizePay,bounded,rounding]
  apply (log_le_log_iff (by unfold elliptic; positivity) (exp_pos _)).mp
  rw [log_exp]
  have exact := elliptic_log (2^e)
  have weighted := mul_le_mul_of_nonneg_left cutPay (by norm_num : (0:ℝ)≤141425/100000)
  linarith only [exact,weighted,rounding,Hpos.le]

end MainTenRootScannerCm

#print axioms MainTenRootScannerCm.scanner
