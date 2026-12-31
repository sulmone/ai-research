/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceGuardTape
public import Wave3GOneFieldHit
public import Wave3GPhysicalFibreTape

@[expose] public section

noncomputable section
namespace Wave3GPhysicalSourceObs

open Filter Real IntegerInputScales Finset FiniteExpectation OriginalFieldLaw StrongConcentration
open Wave3GPhysicalFibreTape (decode reaches)
open Wave3GAncestorLaw (evaluation)
open Wave3GAnchorRetention
open scoped Classical

/-- The signed norm, with a separate result for an incomplete
coefficient draw, is the ancestor observation on the actual tape. -/
def observe {n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (xs : List (Option ℤ)) : Option ℤ :=
  let c := decode (n+2) xs
  if xs=VectorCoefficientLaw.listed c then some (evaluation (Q:=Q) (r:=r) f v c) else none

def ordinary (cut : ℕ) : Option ℤ→Prop
  | none => False
  | some z => SmoothIntervals.smooth cut z.natAbs

theorem source_bit {n Q r : ℕ} (cut : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (xs : List (Option ℤ)) :
    rawBit (observe (Q:=Q) (r:=r) f) (fun _ => ordinary cut) v xs =
      Wave3GOneFieldHit.hitScore cut Q r f v xs := by
  let c := decode (n+2) xs
  by_cases h : xs=VectorCoefficientLaw.listed c
  · have obs : observe (Q:=Q) (r:=r) f v xs = some (evaluation (Q:=Q) (r:=r) f v c) :=
      ite_eq_left h
    have ok : Wave3GRawOrdinary.hit cut Q r f v xs ↔
        SmoothIntervals.smooth cut (evaluation (Q:=Q) (r:=r) f v c).natAbs := by
      unfold Wave3GRawOrdinary.hit FifthChildPointCase.value evaluation
      exact (and_iff_right h).trans (by simp only [Nat.cast_one,Int.ediv_one,c])
    unfold rawBit Wave3GOneFieldHit.hitScore
    rw [obs]
    exact if_congr ok.symm rfl rfl
  · have obs : observe (Q:=Q) (r:=r) f v xs = none := ite_eq_right h
    have gone : ¬Wave3GRawOrdinary.hit cut Q r f v xs := fun hh => h hh.1
    unfold rawBit Wave3GOneFieldHit.hitScore
    rw [obs,ite_eq_right gone]
    exact ite_eq_right (show ¬ordinary cut none from id)

/-- The law conditioned on a successful physical source observation
is the checked finite law on the exact signed evaluation fibre. -/
theorem ancestor_event {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (z : ℤ) :
    (fun xs => observe (Q:=Q) (r:=r) f v xs=some z) =
      reaches {c | evaluation (Q:=Q) (r:=r) f v c=z} := by
  funext xs
  let c := decode (n+2) xs
  unfold observe reaches
  by_cases h : xs=VectorCoefficientLaw.listed c
  · rw [ite_eq_left h,Option.some.injEq]
    exact propext (and_iff_right h).symm
  · rw [ite_eq_right h]
    exact propext (iff_of_false (fun e => by cases e) (fun a => h a.1))

/-- The physically emitted tags are a subset of prime divisors of
the exact source value. Tag zero and incomplete draws are absent. -/
def tags (S : Finset ℕ) : Option ℤ→Finset ℕ
  | none => ∅
  | some z => S ∩ z.natAbs.primeFactors

theorem tag_data (S : Finset ℕ) (z : ℤ) (q : ℕ) (hq : q∈tags S (some z)) :
    q∈S ∧ q.Prime ∧ q∣z.natAbs := by
  obtain ⟨mem,divides⟩ := mem_inter.mp hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp divides
  exact ⟨mem,prime,dvd⟩

end Wave3GPhysicalSourceObs

#print axioms Wave3GPhysicalSourceObs.source_bit
#print axioms Wave3GPhysicalSourceObs.ancestor_event
