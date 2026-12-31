/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorGridLaw
public import PhysicalPositiveLaw
import all PhysicalPositiveLaw

@[expose] public section

noncomputable section
namespace Wave3GAncestorNear

open Finset GaussianMarginals GaussianPair GaussianSlice GaussianFibres FibreWeights Real
open scoped Classical

/-- The all-angle positive bound applies on the projected axes once
the scalar row estimates hold, including small conditional angles. -/
theorem positive_grid {T : Type*} [Fintype T] [Nonempty T] (x y : T→Axis) (ρ τ : ℝ)
    (angle : 0 < τ) (R A B : ℝ) (R0 : 0 ≤ R) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (ax : ∀ t, thetaError ((1*(x t).width)/(x t).step) ≤ 1/2)
    (ay : ∀ t, thetaError ((τ*(y t).width)/(y t).step) ≤ 1/2)
    (f g : T→ℤ→ℝ) (f0 : ∀ t i, 0 ≤ f t i ∧ f t i ≤ 1)
    (g0 : ∀ t i, 0 ≤ g t i ∧ g t i ≤ 1)
    (outer : ∀ t, let X := (x t).mesh 1 zero_lt_one (ax t)
      ∑ i ∈ X.central (x t).center R, f t i ≤ X.scale*A)
    (inner : ∀ t, let X := (x t).mesh 1 zero_lt_one (ax t)
      let Y := (y t).mesh τ angle (ay t)
      ∀ i∈X.central (x t).center R,
        ∑ j ∈ Y.central (centre (x t) (y t) ρ i) R, g t j ≤ Y.scale*B) :
    FibreWeights.mean (fun z : T×(ℤ×ℤ) => joint (x z.1) (y z.1) ρ τ z.2)
      (fun z => f z.1 z.2.1*g z.1 z.2.2) ≤
        4*((A+4*tail R)*(B+4*tail R)+8*tail R) := by
  let weights (z : T×(ℤ×ℤ)) := joint (x z.1) (y z.1) ρ τ z.2
  let score (z : T×(ℤ×ℤ)) := f z.1 z.2.1*g z.1 z.2.2
  let P := 4*((A+4*tail R)*(B+4*tail R)+8*tail R)
  have w0 (z : T×(ℤ×ℤ)) : 0 ≤ weights z := (Real.exp_pos _).le
  have rows (t : T) : Summable (fun ij => weights (t,ij)) := by
    change Summable (fun ij => joint (x t) (y t) ρ τ ij)
    simp_rw [GaussianMarginals.factor (x t) (y t) angle (ax t) (ay t)]
    exact gridSummable _ _ _ _
  have ws : Summable weights :=
    (summable_prod_of_nonneg (show 0 ≤ weights from w0)).mpr ⟨rows, Summable.of_finite⟩
  let t : T := Classical.choice inferInstance
  have wp : 0 < ∑' z,weights z := FibreWeights.positive ws w0 (j:=(t,(0,0))) (Real.exp_pos _)
  refine PhysicalPositiveLaw.mixture weights score ws wp w0 ?_ P ?_
  · intro z
    change |f z.1 z.2.1*g z.1 z.2.2| ≤ 1
    rw [abs_mul, abs_of_nonneg (f0 _ _).1, abs_of_nonneg (g0 _ _).1]
    exact (mul_le_of_le_one_right (f0 _ _).1 (g0 _ _).2).trans (f0 _ _).2
  · intro t
    have rowPos : 0 < ∑' ij, weights (t,ij) :=
      FibreWeights.positive (rows t) (fun _ => (Real.exp_pos _).le) (j:=(0,0)) (Real.exp_pos _)
    apply (div_le_iff₀ rowPos).mp
    change (∑' ij, joint (x t) (y t) ρ τ ij * (f t ij.1 * g t ij.2)) /
      (∑' ij, joint (x t) (y t) ρ τ ij) ≤ P
    simp_rw [GaussianMarginals.factor (x t) (y t) angle (ax t) (ay t)]
    exact GaussianPair.probability _ _ _ _ R A B R0 A0 B0 (f t) (g t)
      (fun i => (f0 t i).1) (fun i => (f0 t i).2) (fun i => (g0 t i).1) (fun i => (g0 t i).2)
      (outer t) (inner t)

end Wave3GAncestorNear

#print axioms Wave3GAncestorNear.positive_grid
