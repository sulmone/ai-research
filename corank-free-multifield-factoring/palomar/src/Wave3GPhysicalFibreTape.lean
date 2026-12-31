/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhysicalBadSite
public import SharedRootDrawCm

@[expose] public section

noncomputable section
namespace Wave3GPhysicalFibreTape

open FiniteExpectation OriginalFieldLaw
open scoped Classical

abbrev decode (d : ℕ) (xs : List (Option ℤ)) : Fin d → ℤ :=
  PhysicalFiniteSampler.decode d xs

def reaches {d : ℕ} (E : Set (Fin d→ℤ)) (xs : List (Option ℤ)) : Prop :=
  xs = VectorCoefficientLaw.listed (decode d xs) ∧ PhysicalFiniteSampler.decode d xs ∈ E

theorem joint {d : ℕ} (σ j : ℕ) (σpos : 0<σ) (jpos : 0<j)
    (E : Set (Fin d→ℤ)) (F : (Fin d→ℤ) → ℝ) :
    (OriginalFiniteCoefficientLaw.vectors σ j σpos jpos d).mean
      (keep (reaches E) (fun xs => F (decode d xs))) =
    DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed (E.indicator F)) := by
  have same : keep (reaches E) (fun xs => F (decode d xs)) =
      DyadicSearchLaw.completed (E.indicator F) := by
    funext xs
    unfold keep reaches DyadicSearchLaw.completed
    by_cases hc : xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    · rw [ite_eq_left hc]
      by_cases he : PhysicalFiniteSampler.decode d xs ∈ E
      · rw [ite_eq_left ⟨hc,he⟩,Set.indicator_of_mem he]
      · rw [ite_eq_right (fun h => he h.2),Set.indicator_of_notMem he]
    · rw [ite_eq_right hc,ite_eq_right (fun h => hc h.1)]
  rw [same]
  exact OriginalFiniteCoefficientLaw.original σ j σpos jpos d _

/-- The normalized tape moment uses the actual finite coefficient law
conditioned on a complete draw and the exact ancestor read. -/
theorem physical_mean {d : ℕ} (σ j : ℕ) (σpos : 0<σ) (jpos : 0<j)
    (E : Set (Fin d→ℤ)) (F : (Fin d→ℤ) → ℝ) :
    let P := OriginalFiniteCoefficientLaw.vectors σ j σpos jpos d
    P.prob (reaches E) = OriginalSignedRootTape.finiteMass j σ E ∧
    (0 < P.prob (reaches E) →
      (conditioned P (reaches E)).mean (fun xs => F (decode d xs)) =
        OriginalSignedRootTape.finiteMean j σ E F) := by
  intro P
  have mass : P.prob (reaches E) = OriginalSignedRootTape.finiteMass j σ E :=
    joint σ j σpos jpos E (fun _ => 1)
  refine ⟨mass,fun pos => ?_⟩
  have integr := (conditionalIntegral P (reaches E) (fun xs => F (decode d xs))).trans
    (joint σ j σpos jpos E F)
  unfold OriginalSignedRootTape.finiteMean
  rw [←mass,←integr]
  exact (mul_div_cancel_left₀ _ pos.ne').symm

theorem ancestor_mean {n : ℕ} (N : ℕ) (Npos : 0<N.size) (E : Set (Fin (n+2)→ℤ))
    (F : (Fin (n+2)→ℤ) → ℝ) :
    let P := SharedRootDrawCm.coefficientLaw N n Npos
    let σ := SharedRootDrawCm.noise N
    P.prob (reaches E) = OriginalSignedRootTape.finiteMass N.size σ E ∧
    (0 < P.prob (reaches E) →
      (conditioned P (reaches E)).mean (fun xs => F (decode (n+2) xs)) =
        OriginalSignedRootTape.finiteMean N.size σ E F) :=
  physical_mean _ N.size (SharedRootDrawCm.noise_pos N) Npos E F

end Wave3GPhysicalFibreTape

#print axioms Wave3GPhysicalFibreTape.joint
#print axioms Wave3GPhysicalFibreTape.ancestor_mean
