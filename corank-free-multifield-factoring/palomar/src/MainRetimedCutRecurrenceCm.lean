module

public import MainTenQuotaNumeralsCm

@[expose] public section

/-! A finite integer continuation for the retimed Main roots. It keeps
the last active parent inside the reserved terminal interval. -/
noncomputable section
namespace MainRetimedCutRecurrenceCm

open Filter Real IntegerInputScales
open RetimedMainCallbackCm (Plan Cut)
open MainTenQuotaNumeralsCm (numbered)
open FifthWindowCase (timeBits)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

def base (N : ℕ) (B : ℚ) := ⌈B * (timeBits N : ℚ) / (83/100)⌉₊

def stop (N : ℕ) := base N (969/1000)

def interior : ℚ := (1+(5001/10000)/(359/415))*(83/100:ℚ)⁻¹^3+1/10000

def proposal (N : ℕ) (B : ℚ) (e : ℕ) (fast : Bool) :=
  ⌈((5001/10000:ℚ)*e+(5099/10000:ℚ)*base N B+interior*timeBits N) /
    (if fast then (61/50:ℚ) else 69/20)⌉₊

def step (N : ℕ) (B : ℚ) (e : ℕ) (fast : Bool) :=
  if e ≤ stop N then base N B else max (stop N) (proposal N B e fast)

def level (N : ℕ) (B : ℚ) (j : ℕ) :=
  if j≤6 then MainRoutedSchedule.levelBits N j
  else (fun e=>step N B e (BitPrivateNumberSchedule.high N e))^[j-6]
    (MainRoutedSchedule.levelBits N 6)

def plan (N : ℕ) (B : ℚ) : Plan N := numbered
  ⟨B,RetimedMainTagCm.tag N,MainRoutedSchedule.levelBits N 1,(fun j =>
      let e := level N B j
      ⟨e,level N B (j+1),BitPrivateNumberSchedule.high N e,⟨0,0,0⟩⟩),fun _ => ⟨0,0,0⟩⟩

theorem floor_eq (N : ℕ) (B : ℚ) : base N B = Wave3GPrivateTenMainInputs.base N B := by
  rw [Wave3GPrivateTenMainInputs.base,LatePrivateCutoffs.units,Nat.size_pow,Nat.add_sub_cancel]
  rfl

theorem root_targets (N : ℕ) (B : ℚ) (i : Fin 10) :
    ((plan N B).top i).target = 2 ^ ((plan N B).cut (RetimedMainCallbackCm.routes i+1)).bits := by
  have h : RetimedMainCallbackCm.routes i+1 ≤ 6 := by fin_cases i <;> decide
  change 2 ^ MainRoutedSchedule.levelBits N (RetimedMainCallbackCm.routes i+1) =
    2 ^ level N B (RetimedMainCallbackCm.routes i+1)
  rw [level,ite_eq_left h]

private theorem floor_lt_stop {N : ℕ} {B : ℚ} (nonnegative : 0 ≤ B) (hi : B ≤ 24/25) (large : 100≤timeBits N) :
    base N B < stop N := by
  let T := (timeBits N : ℚ)
  have large' : (100:ℚ) ≤ T := by dsimp [T]; exact_mod_cast large
  have floorU : (base N B : ℚ) < B*T/(83/100)+1 := Nat.ceil_lt_add_one (by positivity)
  have stopL : (969/1000:ℚ)*T/(83/100) ≤ stop N := Nat.le_ceil _
  have compare := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℚ) (timeBits N))
  exact_mod_cast (show (base N B : ℚ)<stop N by linarith only [floorU,stopL,compare,large'])

theorem terminal_parent {N : ℕ} {B : ℚ} (nonnegative : 0 ≤ B) (hi : B ≤ 24/25) (large : 100≤timeBits N)
    {e : ℕ} {fast : Bool} (selected : step N B e fast = base N B) : e ≤ stop N := by
  by_contra above
  rw [step,ite_eq_right above] at selected
  exact (not_le_of_gt (floor_lt_stop nonnegative hi large)) (by simpa only [←selected] using (le_max_left (stop N) (proposal N B e fast)))

theorem terminal_parent_scale : ∀ᶠ N : ℕ in atTop,
    (2^stop N : ℕ) ≤ exp ((97/100:ℝ)*H N) := by
  have law := (LatePrivateCutoffs.units_limit (c:=969/1000) (by norm_num : (0 : ℝ)<((969/1000 : ℚ):ℝ))).eventually
    (Iio_mem_nhds (by norm_num : ((969/1000:ℚ):ℝ)<97/100))
  filter_upwards [law,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N h Hp
  have p : 0 < ((2^stop N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact (log_le_iff_le_exp p).mp ((div_lt_iff₀ Hp).mp h).le

set_option linter.constructorNameAsVariable false in
theorem contraction {N : ℕ} {B : ℚ} (nonnegative : 0 ≤ B) (hi : B ≤ 24/25) (large : 100≤timeBits N)
    (e : ℕ) (fast : Bool) (above : stop N<e) (largeFast : fast=true → 40*timeBits N≤e) :
    step N B e fast ≤ stop N+(e-stop N)/2 := by
  let T := (timeBits N : ℚ)
  let R := stop N+(e-stop N)/2
  have large' : (100:ℚ) ≤ T := by dsimp [T]; exact_mod_cast large
  have stopLower : (969/1000:ℚ)*T/(83/100) ≤ stop N := Nat.le_ceil _
  have floorU : (base N B : ℚ) < B*T/(83/100)+1 := Nat.ceil_lt_add_one (by positivity)
  have compare := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℚ) (timeBits N))
  have coefficient : (5099/10000:ℚ)*base N B+interior*T ≤ (335/100:ℚ)*T+51/100 := by
    norm_num [interior]
    linarith only [floorU,compare,large']
  have Rpos : (stop N : ℚ)≤R := by exact_mod_cast (Nat.le_add_right (stop N) ((e-stop N)/2))
  have half : (e : ℚ)+(stop N : ℚ) ≤ 2*(R : ℚ)+1 := by
    exact_mod_cast (show e+stop N ≤ 2*R+1 by dsimp only [R]; omega)
  rw [step,ite_eq_right (not_le_of_gt above)]
  apply max_le (Nat.le_add_right _ _)
  unfold proposal
  apply Nat.ceil_le.mpr
  cases fast
  · rw [ite_eq_right (by decide : false≠true)]
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<69/20)).mpr
    linarith only [coefficient,half,Rpos,stopLower,large']
  · rw [ite_eq_left rfl]
    have eLarge : 40*T ≤ (e:ℚ) := by
      dsimp [T]
      exact_mod_cast (largeFast rfl)
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<61/50)).mpr
    linarith only [coefficient,half,Rpos,stopLower,large',eLarge]

end MainRetimedCutRecurrenceCm

#print axioms MainRetimedCutRecurrenceCm.root_targets
#print axioms MainRetimedCutRecurrenceCm.contraction
