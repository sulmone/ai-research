/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourcePointBridgeCm
public import FifthChildPointCase
public import FifthIncomingPublic
import all FifthChildPointCase
import all FifthIncomingPublic

@[expose] public section

/-! Use the actual tag of each pooled point. Its smooth cofactor is paid by
the preprocessing roughness, and the tag uses the separate unit guard. -/
noncomputable section
namespace MainUnmarkedSecondMomentUnitsCm

open Finset FifthIncoming FifthIncomingPublic FifthChildAlgebra
open FifthWindowCase (baseForm)
open FifthSourceIdealPair (rationalHeight)
open scoped Classical

set_option autoImplicit false

theorem coprime_height {N q y M V P Q r : ℕ} (s : ZMod q)
    (tag : ∀ p∈sourcePrimes P,N.Coprime p)
    (rough : ∀ l : ℕ,l.Prime → l≤ y → ¬l∣N)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    N.Coprime (rationalHeight Q r v) := by
  obtain ⟨_,pop,_,_⟩ := mem_filter.mp hv
  have hPop : rationalHeight Q r v∈pooledNumerators q y M V P := by
    simpa only [PhysicalRationalHistogram.numerator,Nat.div_one,rationalHeight] using pop
  obtain ⟨p,hp,nt⟩ := mem_biUnion.mp hPop
  obtain ⟨k,hk,eq⟩ := mem_image.mp nt
  have cofactor := (tagData (sourcePrimeData hp).1.pos hk).2.2.2.1
  rw [←eq]
  apply (tag p hp).mul_right
  by_contra h
  obtain ⟨l,lp,lN,lk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact rough l lp (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp cofactor l lp lk)) lN

theorem reached {N n q y M V P Q r : ℕ}
    {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b)
    (irr : Irreducible b) (monic : b.Monic) (degree : b.natDegree=n+2)
    (fit : V≤ 3*M/4) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q)
    (tag : ∀ p∈sourcePrimes P,N.Coprime p)
    (rough : ∀ l : ℕ,l.Prime → l≤ y → ¬l∣N)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    IsCoprime (FieldIncidences.evaluation (family.form Q r) v) (FifthSourceUnit.step Q r v) := by
  let f := family.form Q r
  have data := family.valid Q hQ r hr
  have anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ) := data.2.2.2.1
  have binary : baseForm 2 f=b := data.2.2.2.2
  have point := MainTenSourcePointBridgeCm.marked s hQ hr hv
  have primitive : v.1.Coprime v.2 := point.primitive
  have parity := FifthSourceUnit.binaryParity f v primitive (by omega)
    (by simpa only [binary] using irr) (by simpa only [binary] using monic)
    (by simpa only [binary] using degree)
  have unit := FifthChildPointCase.unitOfCoprimeHeight fit hQ s point f
    (coprime_height s tag rough hv) anchor parity
  rw [FifthSourceUnit.step]
  exact unit.neg_right

end MainUnmarkedSecondMomentUnitsCm

#print axioms MainUnmarkedSecondMomentUnitsCm.reached
