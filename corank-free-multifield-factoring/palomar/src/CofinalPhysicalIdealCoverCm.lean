/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalSparseTerminalCoverCm
public import PhysicalFieldSetup
public import TotientLoss
import all PhysicalFieldSetup
import all TotientLoss

@[expose] public section

/-! A surviving physical slope comes from a root of the accepted
primitive field, or the single slope used for a vanishing denominator.
The latter can occur only at a prime of the stored bad integer. -/

noncomputable section
namespace CofinalPhysicalIdealCoverCm

open Finset Polynomial Filter
open FieldIncidences (Form norm)
open MainInternalRequestLoop (Atom)
open MainReturnedNormFactors (ValidNorm)
open FifthSourceIncidence (pointSlope)
open PhysicalPublicPolynomial (polynomial)
open SignedCertificates (Probe)
open Wave3GCRTParityLabels (Column code)
open CofinalSparseTerminalCoverCm (idealCode ideals terminal)
open BitYBackend (Rate Cost)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 8200000

def ideal (field p : ℕ) (s : ZMod p) : ℕ :=
  code (.ideal field (RetainedColumnCodes.label ⟨p,s⟩))

theorem primitive_mod {d p : ℕ} (F : Form d) (primitive : PhysicalFieldSetup.content F=1)
    (prime : p.Prime) : (polynomial F).map (algebraMap ℤ (ZMod p))≠0 := by
  letI : NeZero p := ⟨prime.ne_zero⟩
  intro empty
  have all (i : Fin (d+1)) : p∣(F i).natAbs := by
    have z := congrArg (fun f : (ZMod p)[X]=>f.coeff i.val) empty
    rw [Polynomial.coeff_map,PhysicalPublicPolynomial.coeff,Polynomial.coeff_zero] at z
    have asInt : (p:ℤ)∣F i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr asInt
  have everywhere : p∣PhysicalFieldSetup.content F := Finset.dvd_gcd_iff.mpr (fun i _=>all i)
  rw [primitive] at everywhere
  exact prime.ne_one (Nat.dvd_one.mp everywhere)

theorem atom_observed {d : ℕ} (F : Form d) (a : Atom) (p : ℕ) (s : ZMod p)
    (proved : ValidNorm F a) (survives : MainWordIdealParity.atom a p s≠0) :
    p.Prime ∧ pointSlope p a.point=s ∧ (norm F a.point).factorization p≠0 := by
  have slope : pointSlope p a.point=s := by
    by_contra diff
    exact survives (if_neg diff)
  obtain ⟨_,_,y,factors⟩ := proved
  have val := MainInternalRecognizedSearch.checkedExponent p y (norm F a.point) a.algebraic factors
  have power : (norm F a.point).factorization p≠0 := by
    intro h
    apply survives
    rw [MainWordIdealParity.atom,ite_eq_left slope,val,h,Nat.cast_zero]
  exact ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr power),slope,power⟩

private theorem roots_of_norm {d p : ℕ} (F : Form d) (a : Atom) (s : ZMod p)
    (lead : F (Fin.last d)≠0) (prime : p.Prime) (slope : pointSlope p a.point=s)
    (den : (a.point.2:ZMod p)≠0) (seen : (norm F a.point).factorization p≠0) :
    aeval s (polynomial F)=0 := by
  letI : Fact p.Prime := ⟨prime⟩
  let f := polynomial F
  have listed : p∈(norm F a.point).primeFactors := Finsupp.mem_support_iff.mpr seen
  have normEq : ((f.scaleRoots (a.point.2:ℤ)).eval (a.point.1:ℤ)).natAbs=norm F a.point := by
    rw [PhysicalPublicPolynomial.evaluated F lead]
    rfl
  have dvd : (p:ℤ)∣(f.scaleRoots (a.point.2:ℤ)).eval (a.point.1:ℤ) :=
    Int.natCast_dvd.mpr (normEq.symm ▸ Nat.dvd_of_mem_primeFactors listed)
  have zeroNorm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
  have line : (a.point.1:ZMod p)=(a.point.2:ZMod p)*s := by
    rw [←slope]
    unfold pointSlope
    rw [mul_comm (a.point.2:ZMod p),mul_assoc,inv_mul_cancel₀ den,mul_one]
  have eq := Polynomial.scaleRoots_eval₂_mul (p:=f) (Int.castRingHom (ZMod p)) s (a.point.2:ℤ)
  have eqA : aeval ((Int.castRingHom (ZMod p)) (a.point.2 : ℤ) * s) (f.scaleRoots (a.point.2:ℤ)) =
      (Int.castRingHom (ZMod p)) (a.point.2 : ℤ) ^ f.natDegree * aeval s f := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq
  have h1 : (Int.castRingHom (ZMod p)) (a.point.2 : ℤ) * s = (a.point.1 : ZMod p) := by
    simpa using line.symm
  rw [h1] at eqA
  have evalCast : aeval (a.point.1 : ZMod p) (f.scaleRoots (a.point.2:ℤ)) =
      (((f.scaleRoots (a.point.2:ℤ)).eval (a.point.1:ℤ) : ℤ) : ZMod p) := by
    rw [Polynomial.aeval_def]
    have hx : (a.point.1 : ZMod p) = (((a.point.1 : ℤ)) : ZMod p) := by simp
    rw [hx]
    exact Polynomial.eval₂_at_apply (algebraMap ℤ (ZMod p)) (a.point.1 : ℤ)
  rw [evalCast, zeroNorm] at eqA
  have den' : (Int.castRingHom (ZMod p)) (a.point.2 : ℤ) ≠ 0 := by
    simpa using den
  have h2 : aeval s f = 0 :=
    (mul_eq_zero.mp eqA.symm).resolve_left (pow_ne_zero _ den')
  exact h2

def rootBucket (field : ℕ) (f : ℤ[X]) (p : ℕ) : Finset ℕ :=
  (ProbeRootEnumeration.roots f p).toFinset.image (idealCode field)

def exceptional (field : ℕ) (f : ℤ[X]) (bad : ℤ) : Finset ℕ :=
  bad.natAbs.primeFactors.biUnion (fun p=>insert (ideal field p 0) (rootBucket field f p))

theorem exceptional_count (field : ℕ) (f : ℤ[X]) (bad : ℤ) (nonzero : bad≠0) :
    (exceptional field f bad).card≤(f.natDegree+1)*bad.natAbs.size := by
  have each (p : ℕ) : (insert (ideal field p 0) (rootBucket field f p)).card ≤ f.natDegree+1 := by
    have cardinal : (rootBucket field f p).card ≤ f.natDegree :=
      Finset.card_image_le.trans ((List.toFinset_card_le _).trans (ProbeRootEnumeration.length_le_degree f p))
    exact (Finset.card_insert_le _ _).trans (by omega)
  unfold exceptional
  apply (Finset.card_biUnion_le ..).trans
  apply (Finset.sum_le_sum (fun p _=>each p)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (TotientLoss.primeCount bad.natAbs (Int.natAbs_pos.mpr nonzero)).le

theorem atom_cover {d : ℕ} (F : Form d) (primitive : PhysicalFieldSetup.content F=1)
    (lead : F (Fin.last d)≠0) (bad : ℤ) (badNonzero : bad≠0) (leading : F (Fin.last d)∣bad)
    (field p Y : ℕ) (s : ZMod p) (a : Atom) (proved : ValidNorm F a)
    (survives : MainWordIdealParity.atom a p s≠0)
    (large : Y<p → (p:ℤ)∣bad) :
    ideal field p s∈terminal field (polynomial F) Y ∨
      ideal field p s∈exceptional field (polynomial F) bad := by
  obtain ⟨prime,slope,factor⟩ := atom_observed F a p s proved survives
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero p := ⟨prime.ne_zero⟩
  have badMem (h : (p:ℤ)∣bad) : p∈bad.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime,by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h,
      (Int.natAbs_pos.mpr badNonzero).ne'⟩
  by_cases den : (a.point.2:ZMod p)=0
  · have s0 : s=0 := by rw [←slope]; simp [pointSlope,den]
    have leadingZero : (F (Fin.last d):ZMod p)=0 := by
      by_contra h
      exact PhysicalPublicPolynomial.denominatorGood F a.point prime h proved.1 factor den
    have inBad := badMem (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp leadingZero).trans leading)
    right
    apply Finset.mem_biUnion.mpr
    refine ⟨p,inBad,?_⟩
    rw [s0]
    exact Finset.mem_insert_self _ _
  · let q : Probe (polynomial F) := ⟨p,prime,s,roots_of_norm F a s lead prime slope den factor⟩
    have found : q∈ProbeRootEnumeration.roots (polynomial F) p :=
      ProbeRootEnumeration.complete _ q (primitive_mod F primitive prime)
    have root : ideal field p s∈rootBucket field (polynomial F) p :=
      Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr found,rfl⟩
    by_cases small : p ≤ Y
    · left
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨small,prime⟩,root⟩)
    · right
      exact Finset.mem_biUnion.mpr ⟨p,badMem (large (Nat.lt_of_not_ge small)),Finset.mem_insert_of_mem root⟩

end CofinalPhysicalIdealCoverCm

#print axioms CofinalPhysicalIdealCoverCm.primitive_mod
#print axioms CofinalPhysicalIdealCoverCm.atom_cover
#print axioms CofinalPhysicalIdealCoverCm.exceptional_count
