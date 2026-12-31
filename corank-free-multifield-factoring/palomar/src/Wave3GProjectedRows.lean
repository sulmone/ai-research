/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EvaluationPlane
import all EvaluationPlane

@[expose] public section

noncomputable section
namespace Wave3GProjectedRows

open CoefficientFibres EvaluationPlane KernelSmoothing
open scoped RealInnerProductSpace

/-- The transverse component of the bulk rows after conditioning on
one ancestor is controlled by two slope gaps. -/
theorem conditional_separation (n : ℕ) (a s t : ℝ)
    (an : |a| ≤ 1) (sn : |s| ≤ 1) :
    |(t-a)*(t-s)| ≤
      4*‖remove (remove (row (n+3) a) (row (n+3) s))
        (remove (row (n+3) a) (row (n+3) t))‖ := by
  let i : Fin (n+3) := ⟨0, by omega⟩
  let j : Fin (n+3) := ⟨1, by omega⟩
  let k : Fin (n+3) := ⟨2, by omega⟩
  let v := remove (remove (row (n+3) a) (row (n+3) s))
    (remove (row (n+3) a) (row (n+3) t))
  have eq : v k-(a+s)*v j+(a*s)*v i = (t-a)*(t-s) := by
    dsimp only [v]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, remove_eq,
      row_apply, i, j, k, pow_zero, pow_one]
    ring
  have A : |a+s| ≤ 2 := (abs_add_le _ _).trans (by linarith only [an,sn])
  have S : |a*s| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) an).trans sn
  calc
    |(t-a)*(t-s)| = |v k-(a+s)*v j+(a*s)*v i| := congrArg abs eq.symm
    _ ≤ |v k| + |a+s| * |v j| + |a*s| * |v i| := by
      apply (abs_add_le _ _).trans
      exact add_le_add (by simpa only [abs_mul] using abs_sub (v k) ((a+s)*v j))
        (by rw [abs_mul])
    _ ≤ ‖v‖ + 2*‖v‖ + 1*‖v‖ := by
      apply add_le_add _ _
      · exact add_le_add (coordinateBound v k)
          (mul_le_mul A (coordinateBound v j) (abs_nonneg _) (by norm_num))
      · exact mul_le_mul S (coordinateBound v i) (abs_nonneg _) zero_le_one
    _ = 4*‖v‖ := by ring

theorem conditional_reciprocal_sine (n : ℕ) (a s t : ℝ)
    (an : |a| ≤ 1) (sn : |s| ≤ 1) (tn : |t| ≤ 11/12)
    (ta : t ≠ a) (ts : t ≠ s) :
    (sine (remove (row (n+3) a) (row (n+3) s))
      (remove (row (n+3) a) (row (n+3) t)))⁻¹ ≤
      16 / |(t-a)*(t-s)| := by
  let first := remove (row (n+3) a) (row (n+3) s)
  let second := remove (row (n+3) a) (row (n+3) t)
  have sep := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr ta) (sub_ne_zero.mpr ts))
  have control : |(t-a)*(t-s)| ≤ 4*‖remove first second‖ :=
    conditional_separation n a s t an sn
  have pos : 0 < ‖remove first second‖ := by linarith only [control, sep]
  have row4 : ‖row (n+3) t‖ ≤ 4 := by
    have bound := rowNorm (n+3) tn
    norm_num at bound
    nlinarith only [bound, norm_nonneg (row (n+3) t)]
  have secondBound : ‖second‖ ≤ 4 := (remove_contracts _ _).trans row4
  change (‖remove first second‖ / ‖second‖)⁻¹ ≤ _
  rw [inv_div, div_le_div_iff₀ pos sep]
  calc
    _ ≤ 4 * |(t-a)*(t-s)| := mul_le_mul_of_nonneg_right secondBound sep.le
    _ ≤ _ := by linarith only [control]

end Wave3GProjectedRows

#print axioms Wave3GProjectedRows.conditional_separation
#print axioms Wave3GProjectedRows.conditional_reciprocal_sine
