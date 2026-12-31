/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalMainScalarObservation
public import AuxiliaryFiniteTransfer
import all OriginalMainScalarObservation
import all AuxiliaryFiniteTransfer

@[expose] public section

noncomputable section
namespace Wave3GUnmarkedScalar

open Real Finset FibreWeights FifthSourceIdealPair
open OriginalMainScalarObservation
open scoped Classical

def root {n : ℕ} (Q r : ℕ) (v : ℕ×ℕ) (f : FieldIncidences.Form (n+2))
    (step : multiplier Q r v≠0) : ScalarConditioned.Root :=
  ⟨FieldIncidences.evaluation f v,multiplier Q r v,1,0,FieldIncidences.evaluation f v,
    by decide,step,⟨1,0,by simp⟩,by simp⟩

/-- The one-dimensional conditioning identity on the unmarked
ordinary source uses a unit root modulus. -/
theorem unmarkedProjection {n Q r : ℕ} (v : ℕ×ℕ) (f : FieldIncidences.Form (n+2))
    (step : multiplier Q r v≠0) (σ : ℝ) (F : ℕ→ℝ) :
    let R := root Q r v f step
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
      R.allowed (fun j => F (R.divide j).natAbs) =
    FibreWeights.mean (CoefficientLaw.raw σ) (fun x => F (FifthChildPointCase.value 1 Q r f v x)) := by
  intro R
  have all : R.allowed=Set.univ := by
    ext j
    change (1:ℤ)∣FieldIncidences.evaluation f v+multiplier Q r v*j ↔ j∈Set.univ
    simp
  rw [all]
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [Set.indicator_univ,mul_one]
  congr 1
  apply tsum_congr
  intro x
  rw [FifthChildPointCase.value,FifthSourceIdealPair.listedObservation]
  simp [R,root,ScalarConditioned.Root.divide]

/-- The finite central count lower bound lifts to the genuine
unconditioned Gaussian coefficient law. -/
theorem idealAt {n Q r : ℕ} (v : ℕ×ℕ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    (f : FieldIncidences.Form (n+2)) (step : multiplier Q r v≠0)
    {σ : ℝ} (sp : 1≤σ) (fine : scalarError v σ<1)
    (factor : (1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1)≤2)
    (F : ℕ→ℝ) (range : ∀ j,0≤F j ∧ F j≤1) (J : Finset ℤ) (d : ℝ) :
    let R := root Q r v f step
    let S := scalarWidth n v σ
    let h := R.h.natAbs
    let T := dividedWidth R S
    let c := center R
    0<T → GaussianFibres.thetaError (T/h)≤1/2 →
    (∀ i∈J, |GaussianSlice.pos R.x₀ h i-c|≤4*T) →
    (1/512:ℝ)*d*(T/h)≤∑ i∈J,F (PhysicalCentralRows.physical R.x₀ h i).natAbs →
    (exp (-(16*Real.pi))/2048)*d ≤ FibreWeights.mean (CoefficientLaw.raw σ)
      (fun x => F (FifthChildPointCase.value 1 Q r f v x)) := by
  intro R S h T c Tp flat within core
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr step)
  have g := gaussianLower Tp hp R.x₀ c flat J within
    (fun i => F (PhysicalCentralRows.physical R.x₀ h i).natAbs) (fun _ => range _)
  have tilted := scalarLower (n:=n) v vb prim sp R fine factor
    (fun j => F j.natAbs) (fun _ => range _)
  dsimp only at tilted
  rw [oriented R S (fun j : ℤ => F j.natAbs), unmarkedProjection v f step σ F] at tilted
  have together := (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤1/2)).trans tilted
  let ratio := T/(h:ℝ)
  have rp := div_pos Tp hp
  have spend := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left core (exp_pos (-(16*Real.pi))).le)
      (by positivity : 0≤2*ratio)
  calc
    _ = (1/2:ℝ)*(exp (-(16*Real.pi))*((1/512:ℝ)*d*ratio)/(2*ratio)) := by
      have rr : 0<ratio := rp
      field_simp [rr.ne']
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left spend (by norm_num : (0:ℝ)≤1/2)).trans together

end Wave3GUnmarkedScalar

#print axioms Wave3GUnmarkedScalar.unmarkedProjection
#print axioms Wave3GUnmarkedScalar.idealAt
