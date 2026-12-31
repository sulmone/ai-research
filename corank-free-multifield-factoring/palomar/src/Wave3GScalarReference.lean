/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScalarProgression
import all Wave3GAncestorPairDensity
import all Wave3GAncestorPlaneLaw

@[expose] public section

noncomputable section
namespace Wave3GScalarReference

open CoefficientFibres EvaluationPlane KernelSmoothing GaussianFibres
open Wave3GTripleKernel (PrimitivePoint)
open Wave3GAncestorPlaneLaw Wave3GPhysicalAxes
open Wave3GAncestorLaw (evaluation)
open Wave3GScalarProgression (cofactor)
open FifthSourceIdealPair (multiplier)
open scoped RealInnerProductSpace

open private ref_positive source_basis_independent from Wave3GAncestorPairDensity
open private represent from Wave3GAncestorPlaneLaw

def width (n Q r : ℕ) (v w : ℕ×ℕ) (D : ℤ) (s : ℝ) : ℝ :=
  s * |stretch n Q r w / (D:ℝ)| * ‖remove (axis n v) (axis n w)‖

def center {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (D : ℤ) (c₀ : Fin (n+2)→ℤ) : ℝ :=
  (FieldIncidences.evaluation f w:ℝ)/(D:ℝ) +
    (stretch n Q r w / (D:ℝ)) *
      (coefficient (axis n v) (axis n w) * ⟪axis n v, coefficientVector c₀⟫)

private theorem scale_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {s : ℝ} (spos : 0<s) (B : Fin m→E) (independent : LinearIndependent ℝ B) :
    0 < scaleProduct s B := by
  have h := ref_positive spos B independent 0
  rw [reference_eq] at h
  exact pos_of_mul_pos_left h (Real.exp_pos _).le

/-- The Gaussian reference on an actual cofactor site has the
projected width and the shift determined by the exact observed ancestor. -/
theorem exact_weight {n Q r : ℕ} (f : FieldIncidences.Form (n+3)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vstep : multiplier Q r v ≠ 0) (wstep : multiplier Q r w ≠ 0)
    (different : (v.1:ℝ)/v.2 ≠ (w.1:ℝ)/w.2) (c₀ : Fin (n+3)→ℤ)
    (D : ℤ) (D0 : D ≠ 0) (s : ℝ) (spos : 0 < s) :
    let p := primitive v vb vp
    let q := primitive w wb wp
    (∀ z : Fibre p c₀, D ∣ evaluation (Q:=Q) (r:=r) f w z.val) →
    ∃ K : ℝ, K ≠ 0 ∧ ∀ i : Image p q q c₀,
      Wave3GScalarPlaneLaw.referenceWeight s i =
        K * gaussian (width (n+1) Q r v w D s)
          ((cofactor (Q:=Q) (r:=r) f w D i.val.1:ℝ) -
            center (Q:=Q) (r:=r) f v w D c₀) := by
  intro p q divides
  let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
  let B₂ := column (n+1) ((pairPolynomial p.a p.b q.a q.b).map realMap)
  have poly : pairPolynomial p.a p.b q.a q.b ≠ 0 := mul_ne_zero
    (EvaluationKernel.lineNonzero _ _ p.nonzero) (EvaluationKernel.lineNonzero _ _ q.nonzero)
  have mapped : (pairPolynomial p.a p.b q.a q.b).map realMap ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f:=realMap) Int.cast_injective).mpr poly
  have dg : ((pairPolynomial p.a p.b q.a q.b).map realMap).natDegree ≤ 2 :=
    (Polynomial.natDegree_map_le (f:=realMap)).trans (degreePair _ _ _ _ p.nonzero q.nonzero).le
  let K := scaleProduct s B₂ / scaleProduct s B₁
  have Kpos : 0 < K := div_pos (scale_pos spos B₂ (columnIndependent _ _ mapped dg))
    (scale_pos spos B₁ (source_basis_independent (n+2) p))
  refine ⟨K,Kpos.ne',fun i => ?_⟩
  let z := representative i
  have ancestor : evaluation (Q:=Q) (r:=r) f v z.val = evaluation (Q:=Q) (r:=r) f v c₀ :=
    (Wave3GAncestorLaw.evaluation_fibre f v vb vstep z.val c₀).mpr z.property
  have read_eq : read q z.val = i.val.1 := congrArg Prod.fst (represent i)
  have rat : ((evaluation (Q:=Q) (r:=r) f w z.val / D : ℤ):ℚ) =
      cofactor (Q:=Q) (r:=r) f w D i.val.1 := by
    rw [←read_eq]
    exact rational_divided_value f w wb wp z.val D (divides z)
  have ratReal := congrArg (fun x : ℚ => (x:ℝ)) rat
  rw [Rat.cast_intCast] at ratReal
  let U := axis (n+1) v
  let V := axis (n+1) w
  let T := stretch (n+1) Q r w / (D:ℝ)
  let C := center (Q:=Q) (r:=r) f v w D c₀
  have affine := divided_projection f v w vb wb vstep c₀ z.val D ancestor (divides z)
  change _ = C + T*⟪remove U V, coefficientVector z.val⟫ at affine
  have step0 : T ≠ 0 := div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr wstep) (pow_ne_zero _ (Nat.cast_ne_zero.mpr wb.ne')))
    (Int.cast_ne_zero.mpr D0)
  have axis0 : remove U V ≠ 0 := transverse (n+1) different
  have gauss := gaussian_on_axis (remove U V) (coefficientVector z.val)
    s T C _ axis0 step0 spos.ne' (ratReal.symm.trans affine)
  have ax (a : ℕ×ℕ) (ab : 0<a.2) (ap : a.1.Coprime a.2) :
      row (n+3) (Wave3GTriplePlane.slope (primitive a ab ap)) = axis (n+1) a := by
    simp only [Wave3GTriplePlane.slope,primitive,Int.cast_natCast,axis]
  unfold Wave3GScalarPlaneLaw.referenceWeight
  dsimp only [p,q]
  rw [ax v vb vp,ax w wb wp]
  change K*gaussian s (normalized (remove U V) (coefficientVector z.val)) = _
  rw [gauss]
  rfl

end Wave3GScalarReference

#print axioms Wave3GScalarReference.exact_weight
