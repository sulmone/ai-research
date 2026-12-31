/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GExactTilt
public import Wave3GPhysicalFibreTape

@[expose] public section

noncomputable section
namespace Wave3GAncestorFiniteDebit

open Filter Real IntegerInputScales AuxiliaryPrintedScales
open CoefficientFibres FiniteExpectation OriginalFieldLaw
open Wave3GPhysicalFibreTape (reaches decode)
open Wave3GAncestorLaw (evaluation)
open scoped Topology

/-- Mount a signed scalar or pair bound on the operative finite
coefficient law, using the central representative's mass floor. -/
theorem bound (K : ℝ) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
      (c₀ : Fin (n+2)→ℤ) (_size : 64≤N.size) (Npos : 0<N.size),
    n+2≤N.size → ‖coefficientVector c₀‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
    ∀ (score : (Fin (n+2)→ℤ)→ℝ) (R : ℝ),
    (∀ c, |score c|≤1) →
    let E := {c | evaluation (Q:=Q) (r:=r) f v c=evaluation (Q:=Q) (r:=r) f v c₀}
    let P := SharedRootDrawCm.coefficientLaw N n Npos
    |FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id E score|≤R →
    0<P.prob (reaches E) ∧
    |(conditioned P (reaches E)).mean (fun xs => score (decode (n+2) xs))|≤
      R+exp (-(K*H N)) := by
  filter_upwards [Wave3GExactTilt.finite_floor K K0] with N ready
  intro n Q r f v c₀ size Npos degree central score R unit E P ideal
  obtain ⟨mass,small,fine⟩ := ready f v c₀ degree central
  have floorPos : 0<exp (-(5*(N.size:ℝ)^4)) := exp_pos _
  obtain ⟨m,_,drift⟩ := OriginalSignedRootTape.compare N.size (noise N) size
    (SharedRootDrawCm.noise_pos N) degree E score unit floorPos mass small
  obtain ⟨massEq,meanEq⟩ := Wave3GPhysicalFibreTape.ancestor_mean N Npos E score
  have pos : 0<P.prob (reaches E) := massEq.symm ▸ (half_pos floorPos).trans_le m
  refine ⟨pos,?_⟩
  rw [meanEq pos]
  have t := abs_add_le
    (OriginalSignedRootTape.finiteMean N.size (noise N) E score -
      FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id E score)
    (FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id E score)
  rw [sub_add_cancel] at t
  exact t.trans ((add_le_add (drift.trans fine) ideal).trans_eq (add_comm _ _))

end Wave3GAncestorFiniteDebit

#print axioms Wave3GAncestorFiniteDebit.bound
