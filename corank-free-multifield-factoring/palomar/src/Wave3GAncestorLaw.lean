/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23BezoutGaussianGlue
public import FifthSourceIdealPair
public import OriginalSignedRootTape
import all FifthSourceIdealPair
import all OriginalSignedRootTape

@[expose] public section

noncomputable section
namespace Wave3GAncestorLaw

open FifthIncoming CoefficientFibres LinearCoefficientFibre
open FifthSourceIdealPair
open scoped Classical

def evaluation {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (z : Fin (n+2) → ℤ) : ℤ :=
  FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed z)) v

/-- The exact source value fixes the shift polynomial's evaluation
when the rational form is nonzero. -/
theorem evaluation_fibre {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (denom : 0 < v.2) (step : multiplier Q r v ≠ 0) (z c : Fin (n+2) → ℤ) :
    evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c ↔
      EvaluationKernel.atPoint (v.1:ℤ) (v.2:ℤ) (pack z) =
        EvaluationKernel.atPoint (v.1:ℤ) (v.2:ℤ) (pack c) := by
  unfold evaluation
  rw [listedObservation, listedObservation]
  have scalar :
      FieldIncidences.evaluation f v + multiplier Q r v * ScalarCoefficientPlane.target n v.1 v.2 z =
      FieldIncidences.evaluation f v + multiplier Q r v * ScalarCoefficientPlane.target n v.1 v.2 c ↔
      ScalarCoefficientPlane.target n v.1 v.2 z = ScalarCoefficientPlane.target n v.1 v.2 c :=
    ⟨fun h => mul_left_cancel₀ step (add_left_cancel h), fun same => by rw [same]⟩
  rw [scalar]
  have den : (v.2:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr denom.ne'
  have id (a : Fin (n+2) → ℤ) :
      (ScalarCoefficientPlane.target n v.1 v.2 a : ℚ) =
        (v.2:ℚ)^(n+1)*EvaluationKernel.atPoint (v.1:ℤ) (v.2:ℤ) (pack a) := by
    have h := Link23BezoutGaussianGlue.homogeneous_pack_eval (n+1) v.1 v.2 den a
    change (((∑ i : Fin (n+2), a i * ((v.1:ℤ)^(i:ℕ) * (v.2:ℤ)^(n+1-(i:ℕ)))) : ℤ) : ℚ) =
      _ at h
    simpa only [ScalarCoefficientPlane.target, EvaluationPlane.homogeneous,
      mul_assoc, Int.cast_natCast] using h
  have scale : ((v.2:ℚ)^(n+1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr denom.ne')
  constructor
  · intro h
    apply mul_left_cancel₀ scale
    rw [←id, ←id, h]
  · intro h
    have hz : (ScalarCoefficientPlane.target n v.1 v.2 z : ℚ) =
        (ScalarCoefficientPlane.target n v.1 v.2 c : ℚ) := by rw [id, id, h]
    exact_mod_cast hz

private def chart {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (denom : 0 < v.2) (step : multiplier Q r v ≠ 0) (u w : ℤ)
    (primitive : u*(v.1:ℤ)+w*(v.2:ℤ)=1) (c : Fin (n+2) → ℤ) :
    KernelSmoothing.Coords (n+1) ≃
      {z : Fin (n+2) → ℤ //
        evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c} :=
  (tupleEquiv (n+1)).trans
    ((parametrizes v.1 v.2 u w (Int.ofNat_ne_zero.mpr denom.ne') primitive c).trans
      (Equiv.subtypeEquivRight (fun z => (evaluation_fibre f v denom step z c).symm)))

/-- The ideal coefficient law on an exact source fibre is the shifted
Gaussian on the integer kernel chart. -/
theorem exact_conditioned_mean {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (denom : 0 < v.2) (step : multiplier Q r v ≠ 0) (primitive : v.1.Coprime v.2)
    (c : Fin (n+2) → ℤ) (σ : ℝ) (score : (Fin (n+2) → ℤ) → ℝ) :
    let fibre := {z | evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c}
    let line := EvaluationKernel.line v.1 v.2
    let lattice := columns (n+1) (realLine v.1 v.2)
    FibreWeights.conditioned (CoefficientLaw.raw σ) id fibre score =
      FibreWeights.mean (KernelSmoothing.mass σ lattice (coefficientVector c))
        (fun t => score (param line c (tupleEquiv (n+1) t))) := by
  intro fibre line lattice
  obtain ⟨u,w,hw⟩ := primitive.isCoprime
  let e : KernelSmoothing.Coords (n+1) ≃ fibre := chart f v denom step u w hw c
  have value (t : KernelSmoothing.Coords (n+1)) :
      (e t).val = param line c (tupleEquiv (n+1) t) := rfl
  have degree : line.natDegree ≤ 1 :=
    (EvaluationKernel.degreeLine v.1 v.2 (Int.ofNat_ne_zero.mpr denom.ne')).le
  have weight (t : KernelSmoothing.Coords (n+1)) :
      CoefficientLaw.raw σ (e t).val = KernelSmoothing.mass σ lattice (coefficientVector c) t := by
    rw [value, CoefficientLaw.raw, paramVector line degree c, KernelSmoothing.mass]
    rfl
  have changeSum (g : (Fin (n+2) → ℤ) → ℝ) :
      (∑' z, CoefficientLaw.raw σ z * Set.indicator fibre g z) =
        ∑' t, KernelSmoothing.mass σ lattice (coefficientVector c) t *
          g (param line c (tupleEquiv (n+1) t)) := by
    have restrict :
        (fun z => CoefficientLaw.raw σ z * Set.indicator fibre g z) =
          Set.indicator fibre (fun z => CoefficientLaw.raw σ z * g z) := by
      funext z
      by_cases h : z ∈ fibre <;> simp [h]
    rw [restrict, ←_root_.tsum_subtype]
    rw [←e.tsum_eq (fun z => CoefficientLaw.raw σ z.val * g z.val)]
    apply tsum_congr
    intro t
    rw [weight t, value t]
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [id_eq]
  rw [changeSum score, changeSum (fun _ => 1)]
  simp only [mul_one]

/-- The finite-to-ideal error is charged to the mass of the exact fibre. -/
theorem finite_conditioned_mean {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (denom : 0 < v.2) (step : multiplier Q r v ≠ 0) (primitive : v.1.Coprime v.2)
    (c : Fin (n+2) → ℤ) (j σ : ℕ) (large : 64 ≤ j) (sp : 0 < σ) (degree : n+2 ≤ j)
    (score : (Fin (n+2) → ℤ) → ℝ) (bounded : ∀ z, |score z| ≤ 1) (L : ℝ) (Lpos : 0 < L) :
    let fibre := {z | evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c}
    let line := EvaluationKernel.line v.1 v.2
    let lattice := columns (n+1) (realLine v.1 v.2)
    L ≤ OriginalSignedRootTape.mass σ fibre →
    4*Real.exp (-(j:ℝ)^10) ≤ L →
    L/2 ≤ OriginalSignedRootTape.finiteMass j σ fibre ∧
    |OriginalSignedRootTape.finiteMean j σ fibre score -
      FibreWeights.mean (KernelSmoothing.mass σ lattice (coefficientVector c))
        (fun t => score (param line c (tupleEquiv (n+1) t)))| ≤
        8*Real.exp (-(j:ℝ)^10)/L := by
  intro fibre line lattice lower small
  obtain ⟨mass, _, fit⟩ := OriginalSignedRootTape.compare j σ large sp degree fibre score bounded Lpos lower small
  have eq := exact_conditioned_mean (Q:=Q) (r:=r) f v denom step primitive c (σ:ℝ) score
  exact ⟨mass, eq ▸ fit⟩

/-- One representative of the exact fibre gives its ideal mass a
positive lower bound. -/
theorem mass_at_representative {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (c : Fin (n+2) → ℤ) (σ : ℕ) (sp : 0 < σ) :
    let fibre := {z | evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c}
    let Z := ∑' z : Fin (n+2) → ℤ, CoefficientLaw.raw σ z
    CoefficientLaw.raw σ c / Z ≤ OriginalSignedRootTape.mass σ fibre := by
  intro fibre Z
  have sum := CoefficientLaw.summable (k:=n+2) (Nat.one_le_cast.mpr sp)
  have masked : Summable (fun z : Fin (n+2) → ℤ =>
      CoefficientLaw.raw σ z * fibre.indicator (fun _ => (1:ℝ)) z) :=
    CoefficientLaw.boundedMul sum (fun z => (Real.exp_pos _).le) _ (by
      intro z
      by_cases h : z ∈ fibre <;> simp [h])
  have one := masked.le_tsum c (by
    intro z _
    exact mul_nonneg (Real.exp_pos _).le (by by_cases h : z ∈ fibre <;> simp [h]))
  have hc : c ∈ fibre := rfl
  simp only [Set.indicator_of_mem hc, mul_one] at one
  exact div_le_div_of_nonneg_right one (tsum_nonneg (fun z => (Real.exp_pos _).le))

/-- The bulk evaluation varies by the exact source-to-bulk
determinant on the selected source fibre. -/
theorem bulk_evaluation {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (sourceDenom : 0 < v.2) (bulkDenom : 0 < w.2) (c : Fin (n+2) → ℤ) (z : Fin (n+1) → ℤ) :
    let line := EvaluationKernel.line v.1 v.2
    evaluation (Q:=Q) (r:=r) f w (param line c z) =
      evaluation (Q:=Q) (r:=r) f w c +
        multiplier Q r w * ((v.2:ℤ)*w.1-(v.1:ℤ)*w.2) *
          Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z := by
  intro line
  have sourceNZ : (v.2:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr sourceDenom.ne'
  have bulkNZ : (w.2:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr bulkDenom.ne'
  have bulkQ : (w.2:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr bulkDenom.ne'
  have degree : line.natDegree ≤ 1 := (EvaluationKernel.degreeLine _ _ sourceNZ).le
  let P := fun c' : Fin (n+2) → ℤ => ScalarCoefficientPlane.target n w.1 w.2 c'
  have realTarget (c' : Fin (n+2) → ℤ) :
      (P c' : ℚ) = (w.2:ℚ)^(n+1)*EvaluationKernel.atPoint (w.1:ℤ) (w.2:ℤ) (pack c') := by
    have h := Link23BezoutGaussianGlue.homogeneous_pack_eval (n+1) w.1 w.2 bulkNZ c'
    change (((∑ i : Fin (n+2), c' i * ((w.1:ℤ)^(i:ℕ) * (w.2:ℤ)^(n+1-(i:ℕ)))) : ℤ) : ℚ) =
      _ at h
    simpa only [P, ScalarCoefficientPlane.target, EvaluationPlane.homogeneous, mul_assoc,
      Int.cast_natCast] using h
  have point :
      EvaluationKernel.atPoint (w.1:ℤ) (w.2:ℤ) (pack (param line c z)) =
        EvaluationKernel.atPoint (w.1:ℤ) (w.2:ℤ) (pack c) +
          ((v.2:ℚ)*((w.1:ℚ)/w.2)-(v.1:ℚ)) * EvaluationKernel.atPoint (w.1:ℤ) (w.2:ℤ) (pack z) := by
    rw [paramPoly line c z degree]
    simp [line, EvaluationKernel.atPoint, EvaluationKernel.line, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_add]
  have physical :
      P (param line c z) = P c + ((v.2:ℤ)*w.1-(v.1:ℤ)*w.2) *
          Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z := by
    suffices h : (P (param line c z) : ℚ) = (P c : ℚ) + ((v.2:ℚ)*w.1-(v.1:ℚ)*w.2) *
          (Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z : ℚ) by
      exact_mod_cast h
    rw [realTarget, realTarget, point,
      Link23BezoutGaussianGlue.homogeneous_pack_eval n w.1 w.2 bulkNZ z]
    simp only [Int.cast_natCast, pow_succ]
    field_simp [bulkQ]
  unfold evaluation
  rw [listedObservation, listedObservation]
  change FieldIncidences.evaluation f w + multiplier Q r w * P (param line c z) =
    FieldIncidences.evaluation f w + multiplier Q r w * P c +
      multiplier Q r w * ((v.2:ℤ)*w.1-(v.1:ℤ)*w.2) *
        Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z
  rw [physical]
  ring

end Wave3GAncestorLaw

#print axioms Wave3GAncestorLaw.evaluation_fibre
#print axioms Wave3GAncestorLaw.exact_conditioned_mean
#print axioms Wave3GAncestorLaw.finite_conditioned_mean
#print axioms Wave3GAncestorLaw.mass_at_representative
#print axioms Wave3GAncestorLaw.bulk_evaluation
