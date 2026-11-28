import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
namespace StageII

/-- A mod-r row-span certificate, lifted to integers with its row carries. -/
theorem rootCertificate {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J]
    (t : J) (D : I → J → ℤ) (c u q : I → ℤ) (x v : J → ℤ) (M r : ℤ)
    (coeff : ∀ j, (if j = t then (1 : ℤ) else 0) =
      (∑ i, u i * D i j) + r * v j)
    (rows : ∀ i, ∑ j, D i j * x j = c i + M * q i) :
    x t = (∑ i, u i * c i) + r * (∑ j, v j * x j) + M * (∑ i, u i * q i) := by
  classical
  calc
    x t = ∑ j, (if j = t then (1 : ℤ) else 0) * x j := by simp [ite_mul]
    _ = (∑ j, ∑ i, u i * (D i j * x j)) + r * (∑ j, v j * x j) := by
      simp_rw [coeff, add_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ i, u i * (c i + M * q i)) + r * (∑ j, v j * x j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, rows]
    _ = _ := by
      simp_rw [mul_add, mul_left_comm (u _) M, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_right_comm _ _ _

#print axioms rootCertificate
end StageII
