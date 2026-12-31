/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedRows
public import PairGeometry
import all PairGeometry

@[expose] public section

noncomputable section
namespace Wave3GProjectedAngle

open Finset Real CoefficientFibres EvaluationPlane KernelSmoothing
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000

/-- The evaluation rows are polynomially Lipschitz throughout the
native slope band. -/
theorem row_width (d : ℕ) (dp : 0<d) {s t : ℝ} (hs : |s|≤1) (ht : |t|≤1) :
    ‖row d t-row d s‖≤(d:ℝ)^2*|t-s| := by
  let v := row d t-row d s
  let w := |t-s| *(d:ℝ)
  have w0 : 0≤w := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have each (i : Fin d) : |v i|≤w := by
    have base : max |t| |s|≤1 := max_le ht hs
    have high : (i.val:ℝ)≤d := Nat.cast_le.mpr i.isLt.le
    change |t^(i:ℕ)-s^(i:ℕ)|≤w
    apply (abs_pow_sub_pow_le t s (i:ℕ)).trans
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) base)).trans
      (mul_le_mul_of_nonneg_left high (abs_nonneg _))
  have sq : ‖v‖^2=∑i : Fin d,(v i)^2 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have dd : (1:ℝ)≤d := Nat.one_le_cast.mpr dp
  have bound : ‖v‖^2≤((d:ℝ)*w)^2 := by
    rw [sq]
    calc
      _ ≤ ∑_ : Fin d,w^2 := sum_le_sum (fun i _ => sq_le_sq.mpr (by simpa [abs_of_nonneg w0] using each i))
      _ = (d:ℝ)*w^2 := by simp
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg d : 0≤(d:ℝ)) (sub_nonneg.mpr dd)) (sq_nonneg w)]
  have z := (pow_le_pow_iff_left₀ (norm_nonneg v) (mul_nonneg (Nat.cast_nonneg _) w0)
    (by decide : (2:ℕ)≠0)).mp bound
  change ‖v‖≤_
  exact z.trans_eq (by dsimp only [w];ring)

theorem width (n : ℕ) (a t : ℝ) (an : |a|≤1) (tn : |t|≤1) :
    |t-a|/2≤‖remove (row (n+3) a) (row (n+3) t)‖ ∧
    ‖remove (row (n+3) a) (row (n+3) t)‖≤((n+3:ℕ):ℝ)^2*|t-a| := by
  let c := row (n+3) a
  let r := row (n+3) t
  have c0 : c≠0 := rowNonzero (n+1) a
  have vanish : remove c c=0 := by
    rw [remove_eq,KernelSmoothing.coefficient,real_inner_self_eq_norm_sq,div_self
      (pow_ne_zero _ (norm_ne_zero_iff.mpr c0)),one_smul,sub_self]
  constructor
  · have sep : |t-a|≤(1+|a|)*‖remove c r‖ := slopeDifference (n+1) a t
    have cap := mul_le_mul_of_nonneg_right (show 1+|a|≤2 by linarith only [an]) (norm_nonneg (remove c r))
    rw [mul_comm 2] at cap
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (sep.trans cap)
  · have eq : remove c (r-c)=remove c r := by rw [map_sub,vanish,sub_zero]
    rw [←eq]
    exact (remove_contracts c (r-c)).trans (row_width (n+3) (by omega) an tn)

theorem reciprocal_sine (n : ℕ) (a s t : ℝ) (an : |a|≤1) (sn : |s|≤1) (tn : |t|≤1)
    (ta : t≠a) (ts : t≠s) :
    (sine (remove (row (n+3) a) (row (n+3) s))
      (remove (row (n+3) a) (row (n+3) t)))⁻¹≤
      4*((n+3:ℕ):ℝ)^2/|t-s| := by
  let l := remove (row (n+3) a) (row (n+3) s)
  let r := remove (row (n+3) a) (row (n+3) t)
  let d := ((n+3:ℕ):ℝ)
  have A : 0 < |t-a| := abs_pos.mpr (sub_ne_zero.mpr ta)
  have S : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr ts)
  have sep : |t-a| *|t-s|≤4*‖remove l r‖ := by
    rw [←abs_mul]
    exact Wave3GProjectedRows.conditional_separation n a s t an sn
  have rr : 0<‖remove l r‖ := by linarith only [sep,mul_pos A S]
  have width := (width n a t an tn).2
  change ‖r‖≤d^2*|t-a| at width
  change (‖remove l r‖/‖r‖)⁻¹≤4*d^2/|t-s|
  rw [inv_div,div_le_div_iff₀ rr S]
  calc
    _ ≤ (d^2*|t-a|)*|t-s| := mul_le_mul_of_nonneg_right width S.le
    _ = d^2*(|t-a| *|t-s|) := by ring
    _ ≤ d^2*(4*‖remove l r‖) := mul_le_mul_of_nonneg_left sep (sq_nonneg d)
    _ = _ := by ring

/-- In the all-angle positive estimate, the same determinant occurs in
the grid period and the reciprocal sine. The bulk slope gap cancels. -/
theorem period_price (n : ℕ) (a : ℝ) (w z : ℕ×ℕ) (wb : 0<w.2) (zb : 0<z.2)
    (a1 : |a|≤1) :
    let s := (w.1:ℝ)/w.2
    let t := (z.1:ℝ)/z.2
    let k := (PairGeometry.det w.1 w.2 z.1 z.2).natAbs
    let τ := sine (remove (row (n+3) a) (row (n+3) s))
      (remove (row (n+3) a) (row (n+3) t))
    |s|≤1 → |t|≤1 → t≠a → t≠s →
    (k:ℝ)/τ≤4*((n+3:ℕ):ℝ)^2*((w.2:ℝ)*z.2) := by
  intro s t k τ s1 t1 ta ts
  have wbp : 0<(w.2:ℝ) := Nat.cast_pos.mpr wb
  have zbp : 0<(z.2:ℝ) := Nat.cast_pos.mpr zb
  have kd : (k:ℝ)=|t-s| *((w.2:ℝ)*z.2) := by
    dsimp only [k,s,t]
    rw [Nat.cast_natAbs,Int.cast_abs,←abs_of_pos (mul_pos wbp zbp),←abs_mul,←abs_neg]
    congr 1
    unfold PairGeometry.det
    push_cast
    field_simp [wbp.ne',zbp.ne']
    ring
  have r := reciprocal_sine n a s t a1 s1 t1 ta ts
  have gap : 0 < |t-s| := abs_pos.mpr (sub_ne_zero.mpr ts)
  have k0 : 0≤(k:ℝ) := Nat.cast_nonneg _
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left r k0).trans_eq
  rw [kd]
  field_simp [gap.ne']

end Wave3GProjectedAngle

#print axioms Wave3GProjectedAngle.width
#print axioms Wave3GProjectedAngle.reciprocal_sine

#print axioms Wave3GProjectedAngle.period_price
