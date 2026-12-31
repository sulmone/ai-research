/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorPairDensity
import all Wave3GAncestorPairDensity

@[expose] public section

noncomputable section
namespace Wave3GAncestorMarginal

open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane (slope)
open GaussianFibres Real EvaluationPlane KernelSmoothing CoefficientFibres
open scoped RealInnerProductSpace Classical

/-- The conditioned marginal cancels the ancestor term and leaves just
the projected scalar Gaussian. -/
theorem reference_factor (n : ℕ) (p q : PrimitivePoint) (different : slope p ≠ slope q)
    (s : ℝ) (x : Space (n+2)) :
    let U := row (n+2) (slope p)
    let V := row (n+2) (slope q)
    let B₁ := LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine p.a p.b)
    let B₂ := column n ((pairPolynomial p.a p.b q.a q.b).map realMap)
    reference s B₂ x * scaleProduct s B₁ =
      reference s B₁ x * scaleProduct s B₂ * gaussian s (normalized (remove U V) x) := by
  intro U V B₁ B₂
  have productNe : ((p.b:ℝ)*q.b) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr p.nonzero) (Int.cast_ne_zero.mpr q.nonzero)
  have resid := residualEq n (slope p) (slope q) ((p.b:ℝ)*q.b) different productNe x
  have basisEq : B₂ = column n (quadratic (slope p) (slope q) ((p.b:ℝ)*q.b)) :=
    congrArg (column n) (integerQuadratic p.a p.b q.a q.b p.nonzero q.nonzero)
  have rEq : residual B₂ x = lift U V x := basisEq.symm ▸ resid
  have marginalNorm : ‖residual B₁ x‖ = |normalized U x| := by
    have h := ScalarCoefficientPlane.residualNorm (n+1) p.a p.b p.nonzero x
    change ‖residual B₁ x‖ = |⟪U,x⟫|/‖U‖ at h
    unfold normalized
    rw [abs_div, abs_of_nonneg (norm_nonneg _)]
    exact h
  have sq := liftNorm U V x (rowNonzero n _) (transverse n different)
  have factor : gaussian s ‖residual B₂ x‖ =
      gaussian s ‖residual B₁ x‖ * gaussian s (normalized (remove U V) x) := by
    rw [rEq, marginalNorm]
    unfold gaussian
    rw [←exp_add]
    congr 1
    simp only [div_pow, sq_abs, sq]
    ring
  rw [reference_eq, reference_eq, factor]
  ring

open private ref_positive source_basis_independent from Wave3GAncestorPairDensity

/-- Each reachable bulk value has a probability on the exact ancestor
fibre controlled by its projected scalar Gaussian. -/
theorem ellipse_bounds {n : ℕ} (p q : PrimitivePoint)
    (distinct : Wave3GTripleKernel.separate p q) (different : slope p ≠ slope q)
    (c : Fin (n+2) → ℤ) {s W : ℝ} (spos : 0 < s) (Wpos : 0 < W)
    (pA : |(p.a:ℝ)| ≤ W) (pB : |(p.b:ℝ)| ≤ W) (qA : |(q.a:ℝ)| ≤ W) (qB : |(q.b:ℝ)| ≤ W)
    (small₂ : thetaError (s/(sqrt 6*W^2)) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1) :
    let X := coefficientVector c
    let B₁ := LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine p.a p.b)
    let B₂ := column n ((pairPolynomial p.a p.b q.a q.b).map realMap)
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError (s/(sqrt 6*W^2))
    let F := fun z : Fin (n+2) → ℤ => EvaluationKernel.atPoint p.a p.b (pack z)
    let G := fun z : Fin (n+2) → ℤ => EvaluationKernel.atPoint q.a q.b (pack z)
    let E := {z | F z = F c}
    let C := {z | G z = G c}
    let P := FibreWeights.conditioned (CoefficientLaw.raw s) id E (C.indicator (fun _ => 1))
    let model := (scaleProduct s B₂ / scaleProduct s B₁)*
      gaussian s (normalized (remove (row (n+2) (slope p)) (row (n+2) (slope q))) X)
    ((1-e₂)^n/(1+e₁)^(n+1))*model ≤ P ∧
      P ≤ ((1+e₂)^n/(1-e₁)^(n+1))*model := by
  intro X B₁ B₂ e₁ e₂ F G E C P model
  let A := {z : Fin (n+2) → ℤ | sameValues p.a p.b q.a q.b c z}
  let M₁ := ∑' z : E, CoefficientLaw.raw s z.val
  let M₂ := ∑' z : A, CoefficientLaw.raw s z.val
  have eq : P = M₂/M₁ := by
    have num : (fun z => CoefficientLaw.raw s z * E.indicator (C.indicator (fun _ => 1)) z) =
        A.indicator (CoefficientLaw.raw s) := by
      funext z
      by_cases hp : z ∈ E <;> by_cases hq : z ∈ C <;>
        simp [A, E, C, F, G, sameValues] at hp hq ⊢ <;> simp [hp,hq]
    have den : (fun z => CoefficientLaw.raw s z * E.indicator (fun _ => 1) z) =
        E.indicator (CoefficientLaw.raw s) := by
      funext z
      by_cases hp : z ∈ E <;> simp [hp]
    dsimp only [P, FibreWeights.conditioned, id_eq, M₂, M₁]
    rw [num, den, ←_root_.tsum_subtype, ←_root_.tsum_subtype]
  obtain ⟨lower₁, upper₁⟩ :=
    LinearCoefficientFibre.rawBounds p.a p.b p.u p.v p.nonzero p.bezout c spos small₁
  change (1-e₁)^(n+1)*(scaleProduct s B₁*gaussian s ‖residual B₁ X‖) ≤ M₁ at lower₁
  change M₁ ≤ (1+e₁)^(n+1)*(scaleProduct s B₁*gaussian s ‖residual B₁ X‖) at upper₁
  rw [←reference_eq] at lower₁ upper₁
  obtain ⟨_, lower₂, upper₂⟩ := binaryGaussianFibre p.a p.b q.a q.b p.u p.v q.u q.v
    p.nonzero q.nonzero p.bezout q.bezout distinct c spos Wpos pA pB qA qB small₂
  change (1-e₂)^n*(scaleProduct s B₂*gaussian s ‖residual B₂ X‖) ≤ M₂ at lower₂
  change M₂ ≤ (1+e₂)^n*(scaleProduct s B₂*gaussian s ‖residual B₂ X‖) at upper₂
  rw [←reference_eq] at lower₂ upper₂
  have refPos := ref_positive spos B₁ (source_basis_independent (n+1) p) X
  have lowerPos : 0 < (1-e₁)^(n+1)*reference s B₁ X :=
    mul_pos (pow_pos (sub_pos.mpr small₁) _) refPos
  have massPos := lowerPos.trans_le lower₁
  have m₂0 : 0 ≤ M₂ := tsum_nonneg (fun _ => (exp_pos _).le)
  have factor := reference_factor n p q different s X
  change reference s B₂ X*scaleProduct s B₁ = reference s B₁ X*scaleProduct s B₂*
    gaussian s (normalized (remove (row (n+2) (slope p)) (row (n+2) (slope q))) X) at factor
  have scaleNe : scaleProduct s B₁ ≠ 0 := by
    intro z
    rw [reference_eq,z,zero_mul] at refPos
    exact (lt_irrefl _ refPos)
  have normalizedRef : reference s B₂ X / reference s B₁ X = model := by
    dsimp only [model]
    field_simp [refPos.ne',scaleNe]
    linarith only [factor]
  rw [eq, ←normalizedRef, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ m₂0 lower₂ massPos upper₁,
    div_le_div₀ (m₂0.trans upper₂) upper₂ lowerPos lower₁⟩

end Wave3GAncestorMarginal

#print axioms Wave3GAncestorMarginal.reference_factor
#print axioms Wave3GAncestorMarginal.ellipse_bounds
