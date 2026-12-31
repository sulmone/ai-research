/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveRationalParityCm
public import FifthSignedSourceWord
import all FifthSignedSourceWord

@[expose] public section

noncomputable section

namespace Wave3GCRTArchiveResidue

open BandArchiveRationalParityCm
open scoped Classical

/-- The ordinary archive stores a divided rational report, while its
parity view restores the parent factor. At a homogeneous anchor the
first expression preserves the parent residue and the second has
value one. -/
theorem ordinary {N Q r : ℕ} (a : Archive) (cutoff : ℕ) (isOrdinary : a.bulk=false)
    (order : Q*a.point.1≤r*a.point.2) (markedPrime : a.parent.Prime)
    (parentDivides : a.parent∣BandCandidateCm.rational Q r a.point)
    (checked : FifthPrintedGateWiring.accepts cutoff
      ((BandCandidateCm.rational Q r a.point)/a.parent) a.rational.factors)
    (qUnit : IsUnit (Q : ZMod N)) (parentUnit : IsUnit (a.parent : ZMod N))
    (dividedUnit : IsUnit (SmallPart.value a.rational.factors : ZMod N)) :
    let atom := (a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q
    IsUnit atom ∧
      (-(Q : ZMod N)*(SmallPart.value a.rational.factors : ZMod N)⁻¹)*atom=(a.parent : ZMod N) ∧
      (-(Q : ZMod N)*(SmallPart.value (rationalFactors a) : ZMod N)⁻¹)*atom=1 := by
  intro atom
  let magnitude := BandCandidateCm.rational Q r a.point
  have divideValue : SmallPart.value a.rational.factors=magnitude/a.parent := checked.2.2
  have factors : a.parent*SmallPart.value a.rational.factors=magnitude := by
    rw [divideValue,Nat.mul_div_cancel' parentDivides]
  have magnitudeDef : Q*a.point.1+magnitude=r*a.point.2 := by
    change Q*a.point.1+(r*a.point.2-Q*a.point.1)=r*a.point.2
    exact Nat.add_sub_of_le order
  have divideIdentity : Q*a.point.1+a.parent*SmallPart.value a.rational.factors=r*a.point.2 := by
    rwa [factors]
  have fullValue : SmallPart.value (rationalFactors a)=magnitude :=
    (rational_checked a cutoff magnitude markedPrime (fun _=>parentDivides)
      (by simpa only [isOrdinary,Bool.false_eq_true,ite_false] using checked)).2.2
  have fullUnit : IsUnit (magnitude : ZMod N) := by
    rw [←factors,Nat.cast_mul]
    exact parentUnit.mul dividedUnit
  have divided := FifthSignedSourceWord.sourceResidue a.point divideIdentity qUnit dividedUnit parentUnit
  have full := FifthSignedSourceWord.sourceResidue a.point
    (show Q*a.point.1+1*magnitude=r*a.point.2 by simpa only [one_mul] using magnitudeDef)
    qUnit fullUnit (by simp)
  refine ⟨divided.1,divided.2,?_⟩
  rw [fullValue]
  simpa only [Nat.cast_one] using full.2

/-- A bulk archive already stores the full rational magnitude and
gives a unit-valued local relation with product one. -/
theorem bulk {N Q r : ℕ} (a : Archive) (cutoff : ℕ) (isBulk : a.bulk=true)
    (order : Q*a.point.1≤r*a.point.2)
    (checked : FifthPrintedGateWiring.accepts cutoff (BandCandidateCm.rational Q r a.point) a.rational.factors)
    (qUnit : IsUnit (Q : ZMod N))
    (rationalUnit : IsUnit (SmallPart.value a.rational.factors : ZMod N)) :
    let atom := (a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q
    IsUnit atom ∧
      (-(Q : ZMod N)*(SmallPart.value (rationalFactors a) : ZMod N)⁻¹)*atom=1 := by
  intro atom
  have relation : Q*a.point.1+1*SmallPart.value a.rational.factors=r*a.point.2 := by
    rw [checked.2.2,one_mul]
    exact Nat.add_sub_of_le order
  have residue := FifthSignedSourceWord.sourceResidue a.point relation qUnit rationalUnit (by simp)
  simpa only [rationalFactors,isBulk,ite_true,Nat.cast_one] using residue

end Wave3GCRTArchiveResidue

#print axioms Wave3GCRTArchiveResidue.ordinary
#print axioms Wave3GCRTArchiveResidue.bulk
