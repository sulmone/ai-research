/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainInternalDepthFirst
public import OriginalWeightedExcess
import all MainInternalDepthFirst
import all OriginalWeightedExcess

@[expose] public section

/-! The executed floor retry term pays the actual reciprocal
per-launch threshold before averaging over reached resident fields. -/
noncomputable section
namespace MainMarkedFloorPowerCm

open Filter Real IntegerInputScales MainInternalDepthFirst
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

theorem threshold : ∀ᶠ N : ℕ in atTop,
    exp (-(exp ((1/20000:ℝ)*H N)/48))≤1/(budgetScale N:ℝ) := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 0 3 (1/20000)
    (by norm_num) (by norm_num) (by norm_num),IntegerInputScales.geometry,Dtop.eventually_ge_atTop 336,
    eventually_gt_atTop 0] with N paid geo large n0
  let d := D N
  have d0 : 0<d := zero_lt_one.trans_le geo.1
  have small1 : (N.size:ℝ)≤3*d^2 := by
    have g := logSize n0
    have eq : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
    have b := mul_le_mul_of_nonneg_left geo.2.2.2.2 d0.le
    nlinarith only [g,eq,b,one_le_pow₀ (n:=2) geo.1]
  have budgetPos : 0<(budgetScale N:ℝ) := by unfold budgetScale; push_cast; positivity
  have logBudget : log (budgetScale N:ℝ)≤7*d^2 := by
    unfold budgetScale
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),log_pow]
    have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have sixteen := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    have tail := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(N.size:ℝ)+1)
    have prod := mul_le_mul_of_nonneg_left (show log 2≤1 by linarith only [two]) (Nat.cast_nonneg (α:=ℝ) N.size)
    have bb : 15≤d^2 := by nlinarith only [large,sq_nonneg (d-4)]
    linarith only [sixteen,tail,small1,prod,bb]
  have pay : d^(3:ℝ)≤exp ((1/20000:ℝ)*H N) := by
    have w : exp (-(1/20000:ℝ)*H N)≤d^(-(3:ℝ)) := by simpa only [zero_mul,zero_add] using paid
    rw [neg_mul,exp_neg,rpow_neg d0.le] at w
    have p : 0 < d^(3:ℝ) := rpow_pos_of_pos d0 _
    have u := exp_pos ((1/20000:ℝ)*H N)
    rw [←one_div,←one_div] at w
    rwa [div_le_div_iff₀ u p,one_mul,one_mul] at w
  have numer : 7*d^2≤exp ((1/20000:ℝ)*H N)/48 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<48)).mpr
    refine (show (7*d^2)*48≤d^(3:ℝ) by
      rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
      have b := mul_le_mul_of_nonneg_right large (sq_nonneg d)
      nlinarith only [b]).trans pay
  rw [show 1/(budgetScale N:ℝ)=exp (-log (budgetScale N:ℝ)) by rw [exp_neg,exp_log budgetPos,one_div]]
  exact exp_le_exp.mpr (neg_le_neg (logBudget.trans numer))

end MainMarkedFloorPowerCm

#print axioms MainMarkedFloorPowerCm.threshold
