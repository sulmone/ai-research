/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCutoffs
import all LateInternalGatePrices

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenRates

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenCutoffs
open FifthHighBoxes (E)
open GuardedCantorRecognition (cutoffBits)
open scoped Topology

set_option maxHeartbeats 2200000

open private ellipticLog from LateInternalGatePrices

def gateRate (i : Fin 10) : ℝ := sqrt 2*(fraction i*sqrt (25/69:ℝ))
def visitRate (B : ℚ) (i : Fin 10) : ℚ := B+(10-(i.val:ℚ))*(92/1155)
def visits (N : ℕ) (B : ℚ) (i : Fin 10) : ℕ := LatePrivateCutoffs.units (visitRate B i) N

private theorem fraction_bounds (i : Fin 10) : 0≤fraction i ∧ fraction i≤1 := by
  have hi : i.val+1≤10 := i.isLt
  have h : (i.val:ℝ)+1≤10 := by exact_mod_cast hi
  unfold fraction
  constructor
  · positivity
  · linarith only [h]

theorem elliptic_gate (i : Fin 10) : ∀ᶠ N : ℕ in atTop,
    (LateInternalGatePrices.elliptic (target N i):ℝ)≤
      exp ((gateRate i+1/500)*H N) := by
  let u : ℝ := fraction i*sqrt (25/69:ℝ)
  have u0 : 0≤u := mul_nonneg (fraction_bounds i).1 (sqrt_nonneg _)
  have u1 : u ≤ 1 := by
    have p := mul_le_mul_of_nonneg_right (fraction_bounds i).2 (sqrt_nonneg (25/69:ℝ))
    rw [one_mul] at p
    exact p.trans ((sqrt_le_left zero_le_one).mpr (by norm_num : (25/69:ℝ)≤1^2))

  have sq : (1414/1000:ℝ)<sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [(cutoff_rate i).eventually (gt_mem_nhds (show u<u+1/10000 by linarith)),
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (10000*log 2)] with N limit Hp bits
  have e := ellipticLog (target N i)
  have paid := mul_le_mul_of_nonneg_left ((div_lt_iff₀ Hp).mp limit).le (by norm_num : (0:ℝ)≤1415/1000)
  have rate : (1415/1000:ℝ)*(u+1/10000)+1/5000≤gateRate i+1/500 := by
    have q := mul_le_mul_of_nonneg_right sq.le u0
    change _ ≤ sqrt 2*u+1/500
    linarith only [q,u1]
  have room := mul_le_mul_of_nonneg_right rate Hp.le
  have r : 2*log 2≤H N/5000 := by linarith only [bits]
  have Epos : 0<(LateInternalGatePrices.elliptic (target N i):ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (log_le_log_iff Epos (exp_pos _)).mp
  rw [log_exp]
  linarith only [e,r,paid,room,
    show (1415/1000:ℝ)*((u+1/10000)*H N)=(1415/1000)* (u+1/10000)*H N by ring,
    show ((1415/1000:ℝ)*(u+1/10000)+1/5000)*H N =
      (1415/1000)*(u+1/10000)*H N+H N/5000 by ring]

private theorem rates_eq (B : ℚ) (i : Fin 10) :
    (visitRate B i:ℝ)+gateRate i=(B:ℝ)+TenScreenSchedule.screen10_window (i.val+1) := by
  have sqrtEq : sqrt (25/69:ℝ) = (sqrt (3*TenScreenSchedule.x_10))⁻¹ := by
    rw [show (25/69:ℝ) = 1/(3*TenScreenSchedule.x_10) by norm_num [TenScreenSchedule.x_10],
      sqrt_div zero_le_one,sqrt_one,one_div]
  unfold visitRate gateRate fraction TenScreenSchedule.screen10_window
  rw [sqrtEq]
  push_cast
  unfold TenScreenSchedule.x_10
  ring

/-- The exact ten binary elliptic cutoffs fit the numerical schedule's
work exponent at its stated visit ceilings. This bound concerns
reserved work for these ten screens. -/
theorem ten_reserved_rate {B : ℚ} (bp : (19/20:ℝ)≤(B:ℝ)) (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop,
      (visits N B i:ℝ)*(LateInternalGatePrices.elliptic (target N i):ℝ)≤
        exp ((2*(B:ℝ)-1/500)*H N) := by
  have i10 : i.val+1≤10 := i.isLt
  have vi : (0:ℝ)<(visitRate B i:ℝ) := by
    have iv : (i.val:ℝ)≤10 := Nat.cast_le.mpr i.isLt.le
    unfold visitRate
    push_cast
    linarith only [bp,iv]
  filter_upwards [(LatePrivateCutoffs.units_limit vi).eventually
    (gt_mem_nhds (show (visitRate B i:ℝ)<(visitRate B i:ℝ)+1/10000 by linarith)),
    elliptic_gate i,timeTop.eventually_gt_atTop 0] with N v gate Hp
  have vp : (0:ℝ)<visits N B i := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have visit := (log_le_iff_le_exp vp).mp ((div_lt_iff₀ Hp).mp v).le
  have rates := rates_eq B i
  have screen := TenScreenSchedule.screen10_all_windows_lt (i.val+1) (by omega) i10
  have enough : (visitRate B i:ℝ)+1/10000+(gateRate i+1/500)≤2*(B:ℝ)-1/500 := by
    linarith only [bp,rates,screen]
  calc
    _ ≤ exp (((visitRate B i:ℝ)+1/10000)*H N)*exp ((gateRate i+1/500)*H N) :=
      mul_le_mul visit gate (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_add,←add_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right enough Hp.le)

end Wave3GPrivateTenRates

#print axioms Wave3GPrivateTenRates.ten_reserved_rate
