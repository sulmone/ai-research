/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalWeightedExcess
public import Wave3GBulkEnergy
import all OriginalWeightedExcess

@[expose] public section

noncomputable section
namespace Wave3GBulkBudget

open Real Filter IntegerInputScales
open scoped Classical Topology
set_option maxHeartbeats 1400000

/-- The fixed polynomial near-pair cost, counted endpoints, diagonal
cost and signed far remainder all fit the original bulk reserve. -/
theorem numerical (K C E ε : ℝ) (K0 : 0≤K) (C0 : 0≤C) (E0 : 0≤E) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
    let d := D N
    let b := B N
    let θ := (ShortDescent.angleBins N:ℝ)
    K*(d^C/θ+d^C*exp (-ε*H N)+d^(-8*b+E)+exp (-(98*H N)))≤d^(-7*b) := by
  let e := min ε 98
  have eP := lt_min ep (by norm_num : (0:ℝ)<98)
  filter_upwards [OriginalWeightedExcess.meshPrices 8 C e (by norm_num) C0 eP,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop (E+1),geometry,
    Dtop.eventually_ge_atTop (4*K)] with N mesh reserve geo Kd
  intro d b θ
  have D0 : 0<d := zero_lt_one.trans_le geo.1
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg D0.le _) (zero_le_one.trans geo.2.1)
  have θ1 : 1≤θ := Nat.one_le_cast.mpr mesh.1
  have r0 : 0≤d^C := rpow_nonneg D0.le _
  have θp : 0<θ := zero_lt_one.trans_le θ1
  have p : 1/θ≤d^(-(8*b+C)) := mesh.2.1
  have tail : θ*exp (-e*H N)≤d^(-(8*b+C)) := mesh.2.2
  have exp' : exp (-e*H N)≤d^(-(8*b+C)) := by
    exact (le_mul_of_one_le_left (exp_pos _).le θ1).trans tail
  have cancel : d^C*d^(-(8*b+C))=d^(-8*b) := by
    rw [←rpow_add D0]
    congr 1
    ring
  have near : d^C/θ≤d^(-8*b) := by
    rw [div_eq_mul_inv,inv_eq_one_div]
    exact (mul_le_mul_of_nonneg_left p r0).trans_eq cancel
  have ends : d^C*exp (-ε*H N)≤d^(-8*b) :=
    (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left ε 98)) H0)).trans exp') r0).trans_eq cancel
  have diag : exp (-(98*H N))≤d^(-8*b) := by
    have small := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ε 98)) H0)
    rw [neg_mul] at small
    exact small.trans (exp'.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [C0])))
  have le : d^(-8*b)≤d^(-8*b+E) := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [E0])
  have z : d^C/θ+d^C*exp (-ε*H N)+d^(-8*b+E)+exp (-(98*H N))≤4*d^(-8*b+E) := by
    linarith only [near.trans le,ends.trans le,diag.trans le]
  calc
    _ ≤ K*(4*d^(-8*b+E)) := mul_le_mul_of_nonneg_left z K0
    _ = (4*K)*d^(-8*b+E) := by ring
    _ ≤ d*d^(-8*b+E) := mul_le_mul_of_nonneg_right Kd (rpow_nonneg D0.le _)
    _ = d^(1+(-8*b+E)) := by simpa only [rpow_one] using (rpow_add D0 1 (-8*b+E)).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [show E+1≤b from reserve])

end Wave3GBulkBudget

#print axioms Wave3GBulkBudget.numerical
