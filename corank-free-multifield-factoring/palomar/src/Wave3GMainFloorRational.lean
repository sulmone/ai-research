/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorAddress
public import FifthChildRationalGrid
import all FifthChildRationalGrid

@[expose] public section

noncomputable section
namespace Wave3GMainFloorRational

open Finset Filter Real FifthIncoming FifthOwnRationalPopulation
open scoped Classical Topology

theorem oneNum (q y M V : ℕ) : childNumerators q y M V=tagNumerators q y M V 1 := by
  simp only [childNumerators,tagNumerators,Nat.mul_one]

theorem oneDen {q V : ℕ} (qp : q.Prime) :
    childDenominatorsAt q V=AuxiliaryTaggedPopulation.keptDen V q 1 := by
  ext b
  simp only [childDenominatorsAt,AuxiliaryTaggedPopulation.keptDen,mem_filter,mem_erase]
  constructor
  · rintro ⟨hb,bc⟩
    have p := (denominatorData hb).1
    have ne : b≠q := by
      intro e
      subst b
      exact (qp.coprime_iff_not_dvd.mp bc) (dvd_refl q)
    exact ⟨p.ne_one,ne,hb⟩
  · rintro ⟨_,ne,hb⟩
    refine ⟨hb,(denominatorData hb).1.coprime_iff_not_dvd.mpr ?_⟩
    exact fun d=>ne ((Nat.prime_dvd_prime_iff_eq (denominatorData hb).1 qp).mp d)

theorem reference {q y M V : ℕ} (qp : q.Prime) :
    childReference q y M V=AuxiliaryTaggedPopulation.reference q 1 y M V := by
  unfold childReference AuxiliaryTaggedPopulation.reference
  rw [oneNum,oneDen qp]

/-- The exact marked child box and its one-tag auxiliary view contain
the same primitive rational candidates. -/
theorem points {q y M V Q r : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    childBox q y M V Q r s=AuxiliaryTaggedPoints.points q 1 y M V Q r s := by
  rw [←FifthChildRationalGrid.physicalBox hQ hr s hs,oneNum,oneDen (Fact.out : q.Prime)]
  rfl

end Wave3GMainFloorRational

#print axioms Wave3GMainFloorRational.reference
#print axioms Wave3GMainFloorRational.points
