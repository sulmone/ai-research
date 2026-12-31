/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorLaw
public import Wave3GScalarPlaneLaw

@[expose] public section

noncomputable section
namespace Wave3GPhysicalAxes

open Wave3GAncestorLaw (evaluation)
open CoefficientFibres EvaluationPlane KernelSmoothing
open FifthSourceIdealPair (multiplier)
open scoped RealInnerProductSpace

def axis (n : ℕ) (v : ℕ × ℕ) : Space (n+2) := row (n+2) ((v.1:ℝ)/v.2)

def stretch (n Q r : ℕ) (v : ℕ × ℕ) : ℝ :=
  (multiplier Q r v:ℝ) * (v.2:ℝ)^(n+1)

theorem linear_value {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ × ℕ)
    (den : 0 < v.2) (c : Fin (n+2) → ℤ) :
    (evaluation (Q:=Q) (r:=r) f v c:ℝ) =
      (FieldIncidences.evaluation f v:ℝ) +
        stretch n Q r v * ⟪axis n v, coefficientVector c⟫ := by
  unfold evaluation
  rw [FifthSourceIdealPair.listedObservation]
  push_cast
  have linear := physicalLinear c (v.1:ℤ) (v.2:ℤ) (Int.ofNat_ne_zero.mpr den.ne')
  change (ScalarCoefficientPlane.target n v.1 v.2 c:ℝ) = _ at linear
  rw [linear]
  simp [stretch, axis, mul_assoc]

theorem fixed_projection {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ × ℕ)
    (den : 0 < v.2) (step : multiplier Q r v ≠ 0) (c₀ c : Fin (n+2) → ℤ)
    (same : evaluation (Q:=Q) (r:=r) f v c = evaluation (Q:=Q) (r:=r) f v c₀) :
    ⟪axis n v, coefficientVector c⟫ = ⟪axis n v, coefficientVector c₀⟫ := by
  have eq := congrArg (fun x : ℤ => (x:ℝ)) same
  rw [linear_value f v den, linear_value f v den] at eq
  have nonzero : stretch n Q r v ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr step)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr den.ne'))
  exact mul_left_cancel₀ nonzero (add_left_cancel eq)

/-- Dividing the physical bulk value gives an affine coordinate on
the free projection orthogonal to its exact source observation. -/
theorem divided_projection {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : ℕ × ℕ)
    (vden : 0 < v.2) (wden : 0 < w.2) (vstep : multiplier Q r v ≠ 0)
    (c₀ c : Fin (n+2) → ℤ) (D : ℤ)
    (same : evaluation (Q:=Q) (r:=r) f v c = evaluation (Q:=Q) (r:=r) f v c₀)
    (divides : D ∣ evaluation (Q:=Q) (r:=r) f w c) :
    let U := axis n v
    let V := axis n w
    let T := stretch n Q r w / (D:ℝ)
    let C := (FieldIncidences.evaluation f w:ℝ)/D +
      T * (coefficient U V * ⟪U, coefficientVector c₀⟫)
    ((evaluation (Q:=Q) (r:=r) f w c / D : ℤ):ℝ) =
      C + T * ⟪remove U V, coefficientVector c⟫ := by
  intro U V T C
  have proj : ⟪U, coefficientVector c⟫ = ⟪U, coefficientVector c₀⟫ :=
    fixed_projection f v vden vstep c₀ c same
  rw [Int.cast_div_charZero divides, linear_value f w wden]
  dsimp only [C,T]
  rw [remove_eq, inner_sub_left, real_inner_smul_left, proj]
  ring


open Wave3GTripleKernel (PrimitivePoint)
open Wave3GAncestorPlaneLaw (read)
open GaussianFibres

def primitive (v : ℕ × ℕ) (den : 0 < v.2) (cop : v.1.Coprime v.2) : PrimitivePoint :=
  ⟨v.1,v.2,v.1.gcdA v.2,v.1.gcdB v.2,Int.ofNat_ne_zero.mpr den.ne',by
    simpa only [cop.gcd_eq_one, Nat.cast_one, mul_comm] using
      (Nat.gcd_eq_gcd_ab v.1 v.2).symm⟩

theorem rational_value {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (w : ℕ × ℕ)
    (den : 0 < w.2) (cop : w.1.Coprime w.2) (c : Fin (n+2) → ℤ) :
    (evaluation (Q:=Q) (r:=r) f w c:ℚ) =
      (FieldIncidences.evaluation f w:ℚ) +
        ((multiplier Q r w:ℚ)*(w.2:ℚ)^(n+1))*read (primitive w den cop) c := by
  unfold evaluation
  rw [FifthSourceIdealPair.listedObservation]
  push_cast
  have linear :=
    ScalarCoefficientPlane.targetRational (n:=n) w.1 w.2
      (Int.ofNat_ne_zero.mpr den.ne') c
  rw [linear]
  simp only [primitive, Wave3GAncestorPlaneLaw.read, Int.cast_natCast, mul_assoc]

/-- The divided bulk value is still an exact read of the scalar
projection. Its denominator is paid before any Gaussian estimates. -/
theorem rational_divided_value {n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (w : ℕ × ℕ) (den : 0 < w.2) (cop : w.1.Coprime w.2) (c : Fin (n+2) → ℤ)
    (D : ℤ) (d : D ∣ evaluation (Q:=Q) (r:=r) f w c) :
    ((evaluation (Q:=Q) (r:=r) f w c / D : ℤ):ℚ) =
      ((FieldIncidences.evaluation f w:ℚ) +
        ((multiplier Q r w:ℚ)*(w.2:ℚ)^(n+1))*read (primitive w den cop) c) / D := by
  rw [Int.cast_div_charZero d, rational_value f w den cop]

theorem gaussian_on_axis {m : ℕ} (V x : Space m) (σ T C y : ℝ)
    (hV : V ≠ 0) (hT : T ≠ 0) (hσ : σ ≠ 0)
    (y_eq : y=C+T*⟪V,x⟫) :
    gaussian σ (normalized V x) = gaussian (σ * |T| * ‖V‖) (y-C) := by
  have hn := norm_ne_zero_iff.mpr hV
  have hA := abs_ne_zero.mpr hT
  have hy : y-C=T*⟪V,x⟫ := by rw [y_eq]; ring
  unfold gaussian normalized
  rw [hy]
  congr 2
  simp only [div_pow, mul_pow, sq_abs]
  field_simp [hn,hA,hσ]

end Wave3GPhysicalAxes

#print axioms Wave3GPhysicalAxes.rational_value
#print axioms Wave3GPhysicalAxes.rational_divided_value
#print axioms Wave3GPhysicalAxes.gaussian_on_axis
