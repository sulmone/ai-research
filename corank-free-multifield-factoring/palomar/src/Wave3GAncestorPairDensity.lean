/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTriplePlane
public import ScalarCoefficientPlane
import all ScalarCoefficientPlane

@[expose] public section

noncomputable section
namespace Wave3GAncestorPairDensity

open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane CoefficientFibres EvaluationPlane KernelSmoothing
open GaussianFibres Real
open scoped RealInnerProductSpace Classical

/-- The exact ancestor term cancels between the three-value reference
and the source normalizer. The remaining weight is the bivariate
Gaussian of the projected evaluation rows. -/
theorem reference_factor (n : ℕ) (p q r : PrimitivePoint)
    (pq : slope p ≠ slope q) (pr : slope p ≠ slope r) (qr : slope q ≠ slope r)
    (capP : |slope p| ≤ 1) (capQ : |slope q| ≤ 1) (s : ℝ) (x : Space (n+3)) :
    let U := row (n+3) (slope p)
    let V := row (n+3) (slope q)
    let W := row (n+3) (slope r)
    let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
    let B₃ := Wave3GTripleMass.basis n p q r
    reference s B₃ x * scaleProduct s B₁ =
      reference s B₁ x * scaleProduct s B₃ *
        gaussian s ‖lift (remove U V) (remove U W) x‖ := by
  intro U V W B₁ B₃
  let g := lift (remove U V) (remove U W) x
  let a := coefficient U x • U
  have u0 : 0 < ‖U‖ := norm_pos_iff.mpr (rowNonzero (n+1) _)
  have sourceNorm : ‖residual B₁ x‖ = ‖a‖ := by
    have norm := ScalarCoefficientPlane.residualNorm (n+2) p.a p.b p.nonzero x
    change ‖residual B₁ x‖ = |⟪U,x⟫|/‖U‖ at norm
    rw [norm]
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, coefficient, abs_div, abs_of_nonneg (sq_nonneg ‖U‖)]
    field_simp [u0.ne']
  have hU : ⟪U,g⟫=0 := by
    dsimp only [g, lift]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      remove_orthogonal, mul_zero, zero_add]
    have h : ⟪U,remove (remove U V) (remove U W)⟫=0 := by
      rw [remove_eq,inner_sub_right,real_inner_smul_right,remove_orthogonal,remove_orthogonal,
        mul_zero,sub_zero]
    rw [h,mul_zero]
  have orth : ⟪a,g⟫=0 := by dsimp only [a]; rw [real_inner_smul_left,hU,mul_zero]
  have residuals : residual B₃ x = a+g := residual_three n p q r pq pr qr capP capQ x
  have split : gaussian s ‖residual B₃ x‖ =
      gaussian s ‖residual B₁ x‖ * gaussian s ‖g‖ := by
    rw [residuals,sourceNorm]
    unfold gaussian
    rw [← exp_add]
    congr 1
    have norm := norm_add_sq_real a g
    rw [orth,mul_zero,add_zero] at norm
    simp only [div_pow]
    rw [norm]
    ring
  rw [reference_eq, reference_eq, split]
  ring

private theorem ref_positive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Fin n → E) (independent : LinearIndependent ℝ B) (x : E) :
    0 < reference s B x := by
  induction n generalizing x with
  | zero => exact exp_pos _
  | succ n ih =>
    rw [reference]
    exact mul_pos (div_pos hs (norm_pos_iff.mpr (independent.ne_zero 0)))
      (ih (residualBasis B) (residualIndependent independent) _)

private theorem source_basis_independent (n : ℕ) (p : PrimitivePoint) :
    LinearIndependent ℝ (LinearCoefficientFibre.columns n (LinearCoefficientFibre.realLine p.a p.b)) := by
  have noZero := EvaluationKernel.lineNonzero p.a p.b p.nonzero
  have mapped : LinearCoefficientFibre.realLine p.a p.b ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f:=Int.castRingHom ℝ) Int.cast_injective).mpr noZero
  have degree : (LinearCoefficientFibre.realLine p.a p.b).natDegree ≤ 1 :=
    (Polynomial.natDegree_map_le (f:=Int.castRingHom ℝ)).trans
      (EvaluationKernel.degreeLine p.a p.b p.nonzero).le
  exact LinearCoefficientFibre.linearIndependentColumns n _ mapped degree

/-- Compare two actual bulk values after fixing the exact ancestor.
The representative c certifies that the values are reachable. -/
theorem conditional_pair_bounds {n : ℕ} (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r) (c : Fin (n+3)→ℤ) {s W : ℝ}
    (spos : 0 < s) (Wpos : 0 < W)
    (bound : ∀ i, ‖Wave3GTripleMass.basis n p q r i‖ ≤ W)
    (small₃ : thetaError (s/W) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1) :
    let X := coefficientVector c
    let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
    let B₃ := Wave3GTripleMass.basis n p q r
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let M₁ := CoefficientLaw.mass (CoefficientLaw.raw s)
      (fun z : Fin (n+3) → ℤ => EvaluationKernel.atPoint p.a p.b (pack z)) (EvaluationKernel.atPoint p.a p.b (pack c))
    let M₃ := ∑' z : {z // Wave3GTripleKernel.sameValues p q r c z}, CoefficientLaw.raw s z.val
    ((1-e₃)^n*reference s B₃ X)/((1+e₁)^(n+2)*reference s B₁ X) ≤ M₃/M₁ ∧
    M₃/M₁ ≤ ((1+e₃)^n*reference s B₃ X)/((1-e₁)^(n+2)*reference s B₁ X) := by
  intro X B₁ B₃ e₁ e₃ M₁ M₃
  have p1 := ref_positive spos B₁ (source_basis_independent (n+2) p) X
  have lowerPos : 0 < (1-e₁)^(n+2)*reference s B₁ X := mul_pos (pow_pos (sub_pos.mpr small₁) _) p1
  obtain ⟨l₁,u₁⟩ := LinearCoefficientFibre.rawBounds p.a p.b p.u p.v p.nonzero p.bezout c spos small₁
  change (1-e₁)^(n+2)*(scaleProduct s B₁*gaussian s ‖residual B₁ X‖) ≤ M₁ at l₁
  change M₁ ≤ (1+e₁)^(n+2)*(scaleProduct s B₁*gaussian s ‖residual B₁ X‖) at u₁
  rw [←reference_eq] at l₁ u₁
  have positive := lowerPos.trans_le l₁
  obtain ⟨l₃,u₃⟩ := Wave3GTripleMass.gaussian_fibre p q r pq pr qr c spos Wpos bound small₃
  have m30 : 0 ≤ M₃ := tsum_nonneg (fun _ => (exp_pos _).le)
  have e30 : 0 ≤ e₃ := thetaErrorNonneg (div_pos spos Wpos)
  have cPos : 0 < (1+e₃)^n := pow_pos (by linarith only [e30]) _
  have ref30 : 0 ≤ reference s B₃ X := by
    by_contra! bad
    exact (not_lt_of_ge (m30.trans u₃)) (mul_neg_of_pos_of_neg cPos bad)
  exact ⟨div_le_div₀ m30 l₃ positive u₁,
    div_le_div₀ (m30.trans u₃) u₃ lowerPos l₁⟩

/-- The conditional probability of the two bulk values is the ratio
of the actual lattice masses in the preceding comparison. -/
theorem conditional_pair_probability {n : ℕ} (p q r : PrimitivePoint)
    (c : Fin (n+3)→ℤ) (s : ℝ) :
    let E := {z : Fin (n+3)→ℤ | EvaluationKernel.atPoint p.a p.b (pack z) =
      EvaluationKernel.atPoint p.a p.b (pack c)}
    let B := {z : Fin (n+3)→ℤ | Wave3GTripleKernel.sameValues p q r c z}
    FibreWeights.conditioned (CoefficientLaw.raw s) id E (B.indicator (fun _ => 1)) =
      (∑' z : B, CoefficientLaw.raw s z.val) / (∑' z : E, CoefficientLaw.raw s z.val) := by
  intro E B
  have contain : B ⊆ E := fun _ hz => hz.1
  have obs : (fun z => CoefficientLaw.raw s z * E.indicator (B.indicator (fun _ => 1)) z) =
      B.indicator (CoefficientLaw.raw s) := by
    funext z
    by_cases hb : z ∈ B
    · have he := contain hb
      simp [hb,he]
    · by_cases he : z ∈ E <;> simp [hb,he]
  have den : (fun z => CoefficientLaw.raw s z * E.indicator (fun _ => 1) z) =
      E.indicator (CoefficientLaw.raw s) := by
    funext z
    by_cases he : z ∈ E <;> simp [he]
  unfold FibreWeights.conditioned
  simp only [id_eq]
  rw [obs, den, ←_root_.tsum_subtype, ←_root_.tsum_subtype]

def bulk_lift {d : ℕ} (p q r : PrimitivePoint) (x : Space d) : Space d :=
  let u := row d (slope p)
  lift (remove u (row d (slope q))) (remove u (row d (slope r))) x

/-- The normalized mass of each reachable pair has a common
projected elliptical Gaussian reference. -/
theorem ellipse_bounds {n : ℕ} (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r)
    (spq : slope p ≠ slope q) (spr : slope p ≠ slope r) (sqr : slope q ≠ slope r)
    (pCap : |slope p| ≤ 1) (qCap : |slope q| ≤ 1) (c : Fin (n+3)→ℤ) {s W : ℝ}
    (spos : 0 < s) (Wpos : 0 < W)
    (bound : ∀ i, ‖Wave3GTripleMass.basis n p q r i‖ ≤ W)
    (small₃ : thetaError (s/W) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1) :
    let X := coefficientVector c
    let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
    let B₃ := Wave3GTripleMass.basis n p q r
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let E := {z : Fin (n+3)→ℤ | EvaluationKernel.atPoint p.a p.b (pack z) =
      EvaluationKernel.atPoint p.a p.b (pack c)}
    let C := {z : Fin (n+3)→ℤ | Wave3GTripleKernel.sameValues p q r c z}
    let P := FibreWeights.conditioned (CoefficientLaw.raw s) id E (C.indicator (fun _ => 1))
    let G := (scaleProduct s B₃ / scaleProduct s B₁)*gaussian s ‖bulk_lift p q r X‖
    ((1-e₃)^n/(1+e₁)^(n+2))*G ≤ P ∧
      P ≤ ((1+e₃)^n/(1-e₁)^(n+2))*G := by
  intro X B₁ B₃ e₁ e₃ E C P G
  have ref1 := ref_positive spos B₁ (source_basis_independent (n+2) p) X
  have factor := reference_factor n p q r spq spr sqr pCap qCap s X
  change reference s B₃ X * scaleProduct s B₁ =
    reference s B₁ X * scaleProduct s B₃ * gaussian s ‖bulk_lift p q r X‖ at factor
  have S1 : scaleProduct s B₁ ≠ 0 := by
    intro zero
    rw [reference_eq, zero, zero_mul] at ref1
    exact (lt_irrefl _ ref1)
  have id : reference s B₃ X / reference s B₁ X = G := by
    dsimp only [G]
    field_simp [S1, ref1.ne']
    linarith only [factor]
  obtain ⟨lo, hi⟩ := conditional_pair_bounds p q r pq pr qr c spos Wpos bound small₃ small₁
  have eq : P =
      (∑' z : C, CoefficientLaw.raw s z.val) / (∑' z : E, CoefficientLaw.raw s z.val) :=
    conditional_pair_probability p q r c s
  rw [eq]
  change _ ≤ (∑' z : C, CoefficientLaw.raw s z.val) / (∑' z : E, CoefficientLaw.raw s z.val) at lo
  change (∑' z : C, CoefficientLaw.raw s z.val) / (∑' z : E, CoefficientLaw.raw s z.val) ≤ _ at hi
  rw [←id, div_mul_div_comm, div_mul_div_comm]
  exact ⟨lo,hi⟩

end Wave3GAncestorPairDensity

#print axioms Wave3GAncestorPairDensity.reference_factor
#print axioms Wave3GAncestorPairDensity.conditional_pair_bounds
#print axioms Wave3GAncestorPairDensity.conditional_pair_probability
#print axioms Wave3GAncestorPairDensity.ellipse_bounds
