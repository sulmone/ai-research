/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23ReachedWitness

@[expose] public section

noncomputable section
namespace Wave3GAncestorMark

open FieldIncidences

/-- On one exact source-value fibre, the prescribed root holds at
every bulk point on the source slope. This is a pointwise statement
and does not identify the modular and exact conditioned laws. -/
theorem fixedAncestorDivides {Ω : Type*} {degree q : ℕ} [Fact q.Prime]
    (field : Ω → Form degree) (ancestor bulk : Point) (normValue : ℤ)
    (ancestorUnit : ancestor.2.Coprime q) (bulkUnit : bulk.2.Coprime q)
    (same : slope q bulk=slope q ancestor) (root : q∣normValue.natAbs)
    {x : Ω} (exactValue : evaluation (field x) ancestor=normValue) :
    q∣norm (field x) bulk := by
  have source : q∣norm (field x) ancestor := by
    unfold FieldIncidences.norm
    rwa [exactValue]
  have mark := (rootAtSlope (field x) ancestor ancestorUnit).mp source
  exact (rootAtSlope (field x) bulk bulkUnit).mpr (same.symm ▸ mark)

/-- The fixed parent's unary test on that exact fibre is ordinary
smoothness of its divided norm. -/
theorem fixedAncestorCofactor {Ω : Type*} {degree q cut : ℕ} [Fact q.Prime]
    (field : Ω → Form degree) (ancestor bulk : Point) (normValue : ℤ)
    (ancestorUnit : ancestor.2.Coprime q) (bulkUnit : bulk.2.Coprime q)
    (same : slope q bulk=slope q ancestor) (root : q∣normValue.natAbs)
    {x : Ω} (exactValue : evaluation (field x) ancestor=normValue) :
    ScalarPopulations.hit cut q (norm (field x) bulk) ↔
      SmoothIntervals.smooth cut (norm (field x) bulk/q) := by
  exact and_iff_right (fixedAncestorDivides field ancestor bulk normValue ancestorUnit bulkUnit same root exactValue)

end Wave3GAncestorMark

#print axioms Wave3GAncestorMark.fixedAncestorDivides
#print axioms Wave3GAncestorMark.fixedAncestorCofactor
