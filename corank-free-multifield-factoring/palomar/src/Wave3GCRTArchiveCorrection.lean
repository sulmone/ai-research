/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTArchiveResidue
public import PrintedPublicMatrixLayout
import all PrintedPublicMatrixLayout

@[expose] public section

noncomputable section

namespace Wave3GCRTArchiveCorrection

open BandArchiveRationalParityCm FifthSignedSourceWord PrintedPublicMatrixLayout
open scoped Classical

/-- Preserve the captured rational factors in the signed correction.
The ordinary record contains its divided factors at this port. -/
def atom (a : Archive) : MainInternalRequestLoop.Atom :=
  ⟨a.parent,a.point,a.rational.factors,a.algebraic.factors⟩

def entries (a : Archive) : List (RationalKey×ℤ) := correction a.field (atom a)

theorem exponent_sign (a : Archive) : exponentVector (entries a) .sign=1 := by
  have zero : exponentVector (a.rational.factors.map (fun (p,e)=>(RationalKey.prime p,-(e:ℤ)))) .sign=0 := by
    induction a.rational.factors with
    | nil => rfl
    | cons pe rest ih =>
      obtain ⟨p,e⟩ := pe
      simpa [List.map_cons,exponentVector,Finsupp.single_apply] using ih
  simp [entries,correction,atom,exponentVector,zero]

theorem exponent_denominator (a : Archive) (j : ℕ) :
    exponentVector (entries a) (.denominator j)=(if a.field=j then 1 else 0) := by
  have zero : exponentVector (a.rational.factors.map (fun (p,e)=>(RationalKey.prime p,-(e:ℤ))))
      (.denominator j)=0 := by
    induction a.rational.factors with
    | nil => rfl
    | cons pe rest ih =>
      obtain ⟨p,e⟩ := pe
      simpa [List.map_cons,exponentVector,Finsupp.single_apply] using ih
  simp [entries,correction,atom,exponentVector,Finsupp.single_apply,zero]

/-- The actual captured correction list evaluates to the correction
residue used in the homogeneous archive relation. -/
theorem correction_value {N Q : ℕ} (a : Archive) (val : RationalKey→(ZMod N)ˣ)
    (sign : (val .sign:ZMod N)= -1)
    (denom : (val (.denominator a.field):ZMod N)=Q)
    (primes : ∀ f∈a.rational.factors,(val (.prime f.1):ZMod N)=(f.1:ZMod N)) :
    (entriesValue (G:=(ZMod N)ˣ) val (entries a):ZMod N)=
      -(Q : ZMod N)*(SmallPart.value a.rational.factors : ZMod N)⁻¹ :=
  correctionValue val a.field Q (atom a) sign denom primes

theorem ordinary_word {N Q r : ℕ} (a : Archive) (cutoff : ℕ) (isOrdinary : a.bulk=false)
    (order : Q*a.point.1≤r*a.point.2) (markedPrime : a.parent.Prime)
    (parentDivides : a.parent∣BandCandidateCm.rational Q r a.point)
    (checked : FifthPrintedGateWiring.accepts cutoff
      ((BandCandidateCm.rational Q r a.point)/a.parent) a.rational.factors)
    (qUnit : IsUnit (Q : ZMod N)) (parentUnit : IsUnit (a.parent : ZMod N))
    (dividedUnit : IsUnit (SmallPart.value a.rational.factors : ZMod N))
    (val : RationalKey→(ZMod N)ˣ) (sign : (val .sign:ZMod N)= -1)
    (denom : (val (.denominator a.field):ZMod N)=Q)
    (primes : ∀ f∈a.rational.factors,(val (.prime f.1):ZMod N)=(f.1:ZMod N)) :
    (entriesValue (G:=(ZMod N)ˣ) val (entries a):ZMod N)*
      ((a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q)=(a.parent : ZMod N) := by
  rw [correction_value a val sign denom primes]
  exact (Wave3GCRTArchiveResidue.ordinary a cutoff isOrdinary order markedPrime parentDivides
    checked qUnit parentUnit dividedUnit).2.1

theorem bulk_word {N Q r : ℕ} (a : Archive) (cutoff : ℕ) (isBulk : a.bulk=true)
    (order : Q*a.point.1≤r*a.point.2)
    (checked : FifthPrintedGateWiring.accepts cutoff (BandCandidateCm.rational Q r a.point) a.rational.factors)
    (qUnit : IsUnit (Q : ZMod N))
    (rationalUnit : IsUnit (SmallPart.value a.rational.factors : ZMod N))
    (val : RationalKey→(ZMod N)ˣ) (sign : (val .sign:ZMod N)= -1)
    (denom : (val (.denominator a.field):ZMod N)=Q)
    (primes : ∀ f∈a.rational.factors,(val (.prime f.1):ZMod N)=(f.1:ZMod N)) :
    (entriesValue (G:=(ZMod N)ˣ) val (entries a):ZMod N)*
      ((a.point.1 : ZMod N)-(a.point.2 : ZMod N)*PublicAnchorGuards.point N r Q)=1 := by
  rw [correction_value a val sign denom primes]
  simpa only [rationalFactors,isBulk,ite_true] using
    (Wave3GCRTArchiveResidue.bulk a cutoff isBulk order checked qUnit rationalUnit).2

end Wave3GCRTArchiveCorrection

#print axioms Wave3GCRTArchiveCorrection.exponent_sign
#print axioms Wave3GCRTArchiveCorrection.exponent_denominator
#print axioms Wave3GCRTArchiveCorrection.correction_value
#print axioms Wave3GCRTArchiveCorrection.ordinary_word
#print axioms Wave3GCRTArchiveCorrection.bulk_word
