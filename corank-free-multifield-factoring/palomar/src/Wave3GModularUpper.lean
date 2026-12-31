/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GModularSource
public import Wave3GProjectedSingleLaw

@[expose] public section

noncomputable section
namespace Wave3GModularUpper

open Real Filter IntegerInputScales AuxiliaryPrintedScales
open FifthSourceIdealPair FifthChildAlgebra FifthIncoming FifthOwnRationalPopulation
open GaussianFibres GaussianContent ScalarConditioned OriginalMainScalarObservation
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

/-- The actual q-marked one-point law uses its own scalar progression,
including when the rational root label has only one source site. -/
theorem ideal {n q y M V Q r : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (q2 : 2<q) {s : ZMod q} (phase : admissible q Q r s)
    {v : ℕ×ℕ} (vd : PointData q y M V Q r s v) {σ : ℝ} (σ1 : 1≤σ)
    (F : ℕ→ℝ) (F1 : ∀i,0≤F i ∧ F i≤1) (A : ℝ) :
    let R := FifthChildAnyModulus.scalarRoot f q2 phase vd
    let S := scalarWidth n v σ
    let w := GaussianContent.w R.x₀ R.h.natAbs (dividedWidth R S) (center R)
    let err := scalarError v σ
    err<1 → (1+err)^(n+1)/(1-err)^(n+1)≤2 →
    FibreWeights.mean w (fun i => F (GaussianContent.value R.x₀ R.h.natAbs i).natAbs)≤A →
    |FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun z => F (FifthChildPointCase.value q Q r f v z))|≤2*A := by
  intro R S w err fine factor model
  let F' (z : ℤ) := F z.natAbs
  have bound (z : ℤ) : |F' z|≤1 := by rw [abs_of_nonneg (F1 _).1];exact (F1 _).2
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vd.below
  obtain ⟨u,t,bez⟩ := vd.primitive.isCoprime
  have price := R.conditionedLaw n (v.1:ℤ) (v.2:ℤ) u t (Int.natCast_pos.mpr vb) bez σ1 F' bound
  simp only [Int.cast_natCast] at price
  have s' := price fine
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
    R.allowed (fun j => F' (R.divide j))|≤
    |FibreWeights.mean (R.gaussianWeight S) (fun i => F' (R.value i))|+
      ((1+err)^(n+1)/(1-err)^(n+1)-1)*FibreWeights.mean (R.gaussianWeight S) (fun i => |F' (R.value i)|) at s'
  have absolute (z : ℤ) : |F' z|=F' z := abs_of_nonneg (F1 _).1
  simp_rw [absolute] at s'
  rw [OriginalMainScalarObservation.oriented] at s'
  let B := FibreWeights.mean w (fun i => F (GaussianContent.value R.x₀ R.h.natAbs i).natAbs)
  change _≤|B|+((1+err)^(n+1)/(1-err)^(n+1)-1)*B at s'
  have B0 : 0≤B := by
    unfold B FibreWeights.mean
    exact div_nonneg (tsum_nonneg (fun _ => mul_nonneg (exp_pos _).le (F1 _).1))
      (tsum_nonneg (fun _ => (exp_pos _).le))
  rw [abs_of_nonneg B0] at s'
  have eq : B+((1+err)^(n+1)/(1-err)^(n+1)-1)*B=((1+err)^(n+1)/(1-err)^(n+1))*B := by ring
  rw [eq] at s'
  rw [OriginalMainScalarObservation.rootLaw f q2 phase vd F]
  exact s'.trans ((mul_le_mul_of_nonneg_right factor B0).trans (mul_le_mul_of_nonneg_left model (by norm_num)))

/-- The normalized finite q-root tape inherits the scalar upper
bound with the uniform finite comparison cost. -/
theorem finite {κ cap : ℝ} (κp : 0<κ) (κ2 : κ<2) (cap0 : 0<cap) :
    ∀ᶠ N : ℕ in atTop,∀ (n q y M V Q r : ℕ) [Fact q.Prime],
    n+2=ActualFieldDegree.degree κ N → ∀ q2 : 2<q,q≤alphabet κ cap N →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),∀hs : admissible q Q r s,
    ∀ v : ℕ×ℕ,∀vd : PointData q y M V Q r s v,
    ∀(F : ℕ→ℝ) (A : ℝ), (∀i,0≤F i ∧ F i≤1) →
    let R := FifthChildAnyModulus.scalarRoot f q2 hs vd
    let S := scalarWidth n v (noise N:ℝ)
    let err := scalarError v (noise N:ℝ)
    err<1 → (1+err)^(n+1)/(1-err)^(n+1)≤2 →
    FibreWeights.mean (GaussianContent.w R.x₀ R.h.natAbs (dividedWidth R S) (center R))
      (fun i => F (GaussianContent.value R.x₀ R.h.natAbs i).natAbs)≤A →
    |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s
      (fun z => F (FifthChildPointCase.value q Q r f v z))|≤2*A+(exp (-H N))^2 := by
  filter_upwards [Wave3GFinitePair.finiteComparison κp κ2 cap0] with N compare
  intro n q y M V Q r prime degree q2 capQ f s hs v vd F A F1 R S err fine factor model
  have σ1 : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have b := ideal f q2 hs vd σ1 F F1 A fine factor model
  let G := fun z => F (FifthChildPointCase.value q Q r f v z)
  have c := compare n q Q r degree (Or.inr ⟨Fact.out,q2⟩) capQ f s (Or.inr hs) G
    (fun z => by rw [abs_of_nonneg (F1 _).1];exact (F1 _).2)
  rw [AuxiliaryFiniteTransfer.ideal,ite_eq_right (by omega : q≠1)] at c
  have delta := abs_sub_le (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s G)
    (FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) G) 0
  rw [sub_zero,sub_zero] at delta
  exact delta.trans ((add_le_add c b).trans_eq (add_comm _ _))

end Wave3GModularUpper

#print axioms Wave3GModularUpper.ideal
#print axioms Wave3GModularUpper.finite
