/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorGridLaw

@[expose] public section

noncomputable section
namespace Wave3GOrientedGrid

open GaussianFibres EvaluationPlane CoefficientFibres KernelSmoothing

/-- Opposite orientations of the two integer progressions change the
sign of the Gaussian correlation and preserve its conditional width. -/
theorem gaussian_joint {d : ℕ} (l r x : Space d) {s : ℝ} (spos : 0 < s)
    (l0 : l ≠ 0) (r0 : r ≠ 0) (transverse : remove l r ≠ 0)
    (a b : GaussianMarginals.Axis) (k : ℤ×ℤ) (sgnL sgnR : ℝ)
    (leftUnit : sgnL^2 = 1) (rightUnit : sgnR^2 = 1)
    (first : GaussianMarginals.coord a k.1 = sgnL*(normalized l x/s))
    (second : GaussianMarginals.coord b k.2 = sgnR*(normalized r x/s)) :
    gaussian s ‖lift l r x‖ =
      GaussianMarginals.joint a b (sgnL*sgnR*correlation l r) (sine l r) k := by
  have nz : sine l r ≠ 0 := div_ne_zero
    (norm_ne_zero_iff.mpr transverse) (norm_ne_zero_iff.mpr r0)
  let u := normalized l x/s
  let v := normalized r x/s
  have orientation :
      sgnR*v-(sgnL*sgnR*correlation l r)*(sgnL*u) =
        sgnR*(v-correlation l r*u) := by
    calc
      _ = sgnR*(v-sgnL^2*correlation l r*u) := by ring
      _ = _ := by rw [leftUnit, one_mul]
  unfold gaussian GaussianMarginals.joint GaussianCells.weight GaussianCells.Q
  rw [first, second]
  change _ = Real.exp (-Real.pi*((sgnL*u)^2 +
    (sgnR*v-(sgnL*sgnR*correlation l r)*(sgnL*u))^2/(sine l r)^2))
  rw [orientation, mul_pow, mul_pow, leftUnit, rightUnit, one_mul, one_mul]
  rw [div_pow, liftNorm _ _ _ l0 transverse, normalizedPerp _ _ _ l0 r0 transverse]
  congr 1
  dsimp only [u,v]
  field_simp [spos.ne', nz]

end Wave3GOrientedGrid

#print axioms Wave3GOrientedGrid.gaussian_joint
