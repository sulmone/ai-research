/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCentralFibreGuard
public import Wave3GPhysicalSourceObs

@[expose] public section

noncomputable section
namespace Wave3GSourceRepresentative

open Real FiniteExpectation OriginalFieldLaw AuxiliaryPrintedScales CoefficientFibres
open Wave3GPhysicalFibreTape (decode)
open Wave3GCentralFibreGuard (complete central)
open scoped Classical

/-- A complete observed signed norm with a reached central word has
the exact central coefficient vector needed by the bulk theorem. -/
theorem actual {n Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (z : ℤ)
    (known : ∃xs∈(SharedRootDrawCm.coefficientLaw N n jp).support,
      Wave3GPhysicalSourceObs.observe (Q:=Q) (r:=r) f v xs=some z ∧ central N (n+2) xs) :
    ∃c : Fin (n+2)→ℤ,Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c=z ∧
      ‖coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2 := by
  obtain ⟨xs,_,obs,norm⟩ := known
  have e := congrFun (Wave3GPhysicalSourceObs.ancestor_event (Q:=Q) (r:=r) f v z) xs
  rw [e] at obs
  exact ⟨decode (n+2) xs,obs.2,norm⟩

end Wave3GSourceRepresentative

#print axioms Wave3GSourceRepresentative.actual
