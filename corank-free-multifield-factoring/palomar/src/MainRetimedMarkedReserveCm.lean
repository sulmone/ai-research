/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedCutRecurrenceCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedCutRecurrenceCm

@[expose] public section

/-! The resident retimed Main field needs a larger width reserve in
the post-prefix schedule. The larger reserve keeps the same contraction. -/
noncomputable section
namespace MainRetimedMarkedReserveCm

open FifthWindowCase (timeBits boxBits)
open MainRetimedCutRecurrenceCm (base stop)
open MainRoutedSchedule (levelBits)
open RetimedMainCallbackCm (Plan)
open MainTenQuotaNumeralsCm (numbered)
open private floor_lt_stop from MainRetimedCutRecurrenceCm

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 5200000

def reserve : ℚ := 71/25

def theta (fast : Bool) : ℚ := if fast then 61/50 else 69/20

def proposal (N : ℕ) (B : ℚ) (e : ℕ) (fast : Bool) :=
  ⌈((5001/10000:ℚ)*e+(5099/10000:ℚ)*base N B+reserve*timeBits N)/theta fast⌉₊

def step (N : ℕ) (B : ℚ) (e : ℕ) (fast : Bool) :=
  if e ≤ stop N then base N B else max (stop N) (proposal N B e fast)

def level (N : ℕ) (B : ℚ) (j : ℕ) :=
  if j≤6 then levelBits N j else (fun e => step N B e (BitPrivateNumberSchedule.high N e))^[j-6] (levelBits N 6)

def plan (N : ℕ) (B : ℚ) : Plan N := numbered
  ⟨B,RetimedMainTagCm.tag N,levelBits N 1,(fun j =>
      let e := level N B j
      ⟨e,level N B (j+1),BitPrivateNumberSchedule.high N e,⟨0,0,0⟩⟩),fun _ => ⟨0,0,0⟩⟩

theorem contraction {N : ℕ} {B : ℚ} (nonnegative : 0≤B) (hi : B≤24/25) (large : 100≤timeBits N)
    (e : ℕ) (fast : Bool) (above : stop N < e) (fastLarge : fast=true → 40*timeBits N≤e) :
    step N B e fast ≤ stop N+(e-stop N)/2 := by
  let T := (timeBits N : ℚ)
  let R := stop N+(e-stop N)/2
  have large' : (100:ℚ)≤T := by dsimp only [T]; exact_mod_cast large
  have stopLower : (969/1000:ℚ)*T/(83/100) ≤ stop N := Nat.le_ceil _
  have floorU : (base N B:ℚ)<B*T/(83/100)+1 := Nat.ceil_lt_add_one (by positivity)
  have compare := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℚ) (timeBits N))
  have coefficient : (5099/10000:ℚ)*base N B+reserve*T ≤ (343/100:ℚ)*T+51/100 := by
    norm_num [reserve]
    linarith only [floorU,compare,large']
  have Rpos : (stop N : ℚ)≤R := by exact_mod_cast Nat.le_add_right (stop N) ((e-stop N)/2)
  have half : (e : ℚ)+(stop N : ℚ)≤2*(R : ℚ)+1 := by
    exact_mod_cast (show e+stop N≤2*R+1 by dsimp only [R]; omega)
  rw [step,ite_eq_right (not_le_of_gt above)]
  apply max_le (Nat.le_add_right _ _)
  unfold proposal
  apply Nat.ceil_le.mpr
  cases fast
  · simp only [theta,ite_eq_right (by decide : false≠true)]
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<69/20)).mpr
    linarith only [coefficient,half,Rpos,stopLower,large']
  · simp only [theta]
    have eLarge : 40*T≤(e:ℚ) := by dsimp only [T]; exact_mod_cast fastLarge rfl
    apply (div_le_iff₀ (by norm_num : (0:ℚ)<61/50)).mpr
    linarith only [coefficient,half,Rpos,stopLower,large',eLarge]

theorem terminal_parent {N : ℕ} {B : ℚ} (nonnegative : 0≤B) (hi : B≤24/25) (large : 100≤timeBits N)
    {e : ℕ} {fast : Bool} (selected : step N B e fast=base N B) : e ≤ stop N := by
  by_contra late
  rw [step,ite_eq_right late] at selected
  exact (not_le_of_gt (floor_lt_stop nonnegative hi large))
    (selected ▸ le_max_left (stop N) (proposal N B e fast))

theorem width_reserve {N : ℕ} (B : ℚ) (e : ℕ) (fast : Bool) (late : stop N < e)
    (large : 1000≤timeBits N) :
    (boxBits e (base N B) : ℚ)+(2839/1000:ℚ)*timeBits N ≤ theta fast*step N B e fast := by
  have ceil := Nat.le_ceil (((5001/10000:ℚ)*e+(5099/10000:ℚ)*base N B+reserve*timeBits N)/theta fast)
  change _≤(proposal N B e fast:ℚ) at ceil
  have θp : 0 < theta fast := by cases fast <;> norm_num [theta]
  have scaled := (div_le_iff₀ θp).mp ceil
  have sup : (proposal N B e fast:ℚ) ≤ step N B e fast := by
    rw [step,ite_eq_right (not_le_of_gt late)]
    exact_mod_cast le_max_right (stop N) (proposal N B e fast)
  have pay := mul_le_mul_of_nonneg_left sup θp.le
  have fit : 10000*boxBits e (base N B)≤5001*e+5099*base N B+9999 := by
    unfold boxBits
    rw [mul_comm 10000]
    exact Nat.div_mul_le_self _ _
  have rounded : (10000:ℚ)*boxBits e (base N B)≤5001*(e:ℚ)+5099*base N B+9999 := by exact_mod_cast fit
  have large' : (1000:ℚ)≤timeBits N := by exact_mod_cast large
  norm_num [reserve] at scaled
  linarith only [scaled,pay,rounded,large']

end MainRetimedMarkedReserveCm

#print axioms MainRetimedMarkedReserveCm.contraction
#print axioms MainRetimedMarkedReserveCm.width_reserve
