/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CRTSignSwitchCm
public import PrivateChronologicalPlan
public import Wave3EFairBatch
public import ReachedClassFibreMean
public import LiteralLateFibre
import all PrivateChronologicalPlan
import all ReachedClassFibreMean
import all LiteralLateFibre

@[expose] public section

noncomputable section

namespace Wave3GReachedCRTSwitch

open Finset MeasureTheory
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronologicalPlan PrivateChronologicalScalars PrivateChronological
open PrivateVirtualUniform
open scoped Classical BigOperators

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 7500

/-- Reversing the orientation used by the physical comparison does not
change the canonical divisor chosen by the guard. -/
theorem guard_swap {N : ℕ} [NeZero N] (budget : ℕ) (x z : ZMod N) :
    BitTape.Compare.Guard.answer budget z x = BitTape.Compare.Guard.answer budget x z := by
  unfold BitTape.Compare.Guard.answer
  by_cases eq : x^2=z^2
  · rw [ite_eq_left eq.symm,ite_eq_left eq,BitPublicFinalClock.compare_value,
      BitPublicFinalClock.compare_value,PublicCanonicalFactor.compare,PublicCanonicalFactor.compare,
      PublicCanonicalFactor.diff,PublicCanonicalFactor.diff,
      show z-x = -(x-z) by ring,LiteralPublicFactorJoin.gcd_neg]
  · rw [ite_eq_right (fun q=>eq q.symm),ite_eq_right eq]

/-- A global sign of the private output does not change the actual
square-and-GCD guard reply. -/
theorem guard_private_sign {N : ℕ} [NeZero N] (budget : ℕ) (odd : Odd N)
    {pub z ideal : ZMod N} (unit : IsUnit pub) (square : pub^2=z^2)
    (rel : sameSign z ideal) :
    BitTape.Compare.Guard.answer budget z pub = BitTape.Compare.Guard.answer budget pub ideal := by
  have signedSquare : z^2=ideal^2 := by rcases rel with e|e <;> simp [e]
  have idealSquare := square.trans signedSquare
  rw [guard_swap,BitTape.Compare.Guard.answer,BitTape.Compare.Guard.answer,
    ite_eq_left square,ite_eq_left idealSquare,BitPublicFinalClock.compare_value,
    BitPublicFinalClock.compare_value,PublicCanonicalFactor.compare_sign odd pub ideal z unit idealSquare rel]

section Fibre

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {ι FieldIndex PRow B : Type} {K Atom Probe : FieldIndex → Type}
variable [∀j,Field (K j)] [∀j,NumberField (K j)] [∀j,Fintype (Probe j)]
variable {ends : ι → Classes u v}
variable (P : CheckedPlan (FieldIndex:=FieldIndex) (Row:=PRow) (B:=B) (K:=K)
    (Atom:=Atom) (Probe:=Probe) ends)

abbrev Fibre (I : Classes u v) (ends : ι → Classes u v) :=
  RawFibre (canonical I) (canonical ∘ ends)

omit [NeZero (u*v)] in
private theorem checked_mark :
    P.mark ∈ selectedPrivate P.rows P.privateRows ∧
      Even (Fintype.card {r : PRow // r ∈ selectedPrivate P.rows P.privateRows}) := by
  obtain ⟨_, mark, e⟩ := of_decide_eq_true P.checked
  have count : (∑ r ∈ P.rows, if r∈P.privateRows then (1:ZMod 2) else 0) =
      ((selectedPrivate P.rows P.privateRows).card : ZMod 2) := by
    rw [←sum_filter]
    simp [selectedPrivate]
  rw [count] at e
  have parity : Even (selectedPrivate P.rows P.privateRows).card :=
    even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp e)
  exact ⟨mark,by simpa only [Fintype.card_coe] using parity⟩

/-- Fix the actually selected dependency and its public root. The
public root need only have the checked endpoint-norm square. The
hidden class witnesses range over the full raw-slot fibre, and early
safe divisors can enlarge the abstract blocked set. -/
theorem physical_half (start : Classes u v) [Fintype (Fibre start ends)]
    [Nonempty (Fibre start ends)] (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (budget : ℕ) (pub : A u v) (pubSquare : pub^2=P.publicRoot^2)
    (early : Fibre start ends → Prop) (z : Fibre start ends → A u v)
    (covered : ∀ t,blocked start ends P.visited t → early t)
    (square : ∀ t,¬early t → pub^2=(z t)^2)
    (agree : ∀ t, ¬early t →
      sameSign (z t) (compareValue P.source (blocked start ends P.visited) (checkedData P start) t)) :
    (1:ℝ)/2 ≤ prob (fun t => early t ∨ (BitTape.Compare.Guard.answer budget (z t) pub).isSome) := by
  by_cases live : ∃ t, ¬early t
  · obtain ⟨t,ht⟩ := live
    have unit := selected_units P start t (fun bad=>ht (covered t bad))
    obtain ⟨mark,parity⟩ := checked_mark P
    let data (t : Fibre start ends) (h : ¬early t) :=
      checkedData P start t (fun bad => h (covered t bad))
    have pubNorm : pub^2 =
        ∏ i : selectedPrivate P.rows P.privateRows, ((canonical (ends (P.source i))).norm : A u v) :=
      pubSquare.trans P.public_certified.2
    have pubUnit : IsUnit pub :=
      (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
        (pubNorm.symm ▸ Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => (unit.2 i).1))
    have result := actual_class_fibre_half (Fact.out : 2<u) (Fact.out : 2<v) cop
      (canonical start) (canonical ∘ ends) P.source ⟨P.mark,mark⟩ early data parity unit.1
      (fun i=>(unit.2 i).1) pub pubNorm
    have port : ∀ t,
        (early t ∨ separates pub (compareValue P.source early data t)) →
        (early t ∨ (BitTape.Compare.Guard.answer budget (z t) pub).isSome) := by
      intro t winner
      by_cases h : early t
      · exact Or.inl h
      · have blockedOff : ¬blocked start ends P.visited t := fun bad=>h (covered t bad)
        have choose : compareValue P.source early data t =
            compareValue P.source (blocked start ends P.visited) (checkedData P start) t := by
          simp only [compareValue,dite_eq_left h,dite_eq_left blockedOff,data]
        have equiv := (agree t h)
        rw [←choose] at equiv
        have sameSq : pub^2=(compareValue P.source early data t)^2 :=
          (square t h).trans (by rcases equiv with e|e <;> simp [e])
        right
        rw [guard_private_sign budget odd pubUnit (square t h) equiv]
        exact (CRTSignSwitchCm.guard_iff_separates budget pub _ sameSq).mpr (winner.resolve_left h)
    have lower : (1:ℝ)/2 ≤ prob (fun t => early t ∨ separates pub (compareValue P.source early data t)) :=
      LiteralLateFibre.half_of_count _ _ result
    exact lower.trans (prob_mono port)
  · have all (t : Fibre start ends) : early t := by
      by_contra h
      exact live ⟨t,h⟩
    have h : (fun t => early t ∨ (BitTape.Compare.Guard.answer budget (z t) pub).isSome = true) =
        fun _ => True := by
      funext t
      exact propext (iff_true_intro (Or.inl (all t)))
    rw [h,NativeProbeFiniteCoupling.prob_const]
    norm_num [indicator]

/-- Transfer the finite checked fibre to actual chronological fair bits by
a uniform pushforward. The decoder can map many words to one fibre
member, which matters when unread bits remain in the clock slice. -/
theorem fair_half (start : Classes u v) [Fintype (Fibre start ends)]
    [Nonempty (Fibre start ends)] (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (budget cap : ℕ) (pub : A u v) (pubSquare : pub^2=P.publicRoot^2)
    (early : Fibre start ends→Prop) (z : Fibre start ends→A u v)
    (covered : ∀ t,blocked start ends P.visited t → early t)
    (square : ∀ t,¬early t → pub^2=(z t)^2)
    (agree : ∀ t, ¬early t →
      sameSign (z t) (compareValue P.source (blocked start ends P.visited) (checkedData P start) t))
    (decode : (Fin cap→Bool) → Fibre start ends)
    (law : ∀ event : Fibre start ends→Prop,
      BitZFair.law.real {w | event (decode (BitZFair.cut cap w))} = prob event) :
    (1:ℝ)/2 ≤ BitZFair.law.real
      {w | let t := decode (BitZFair.cut cap w)
        early t ∨ (BitTape.Compare.Guard.answer budget (z t) pub).isSome} := by
  let success := fun t=>early t ∨ (BitTape.Compare.Guard.answer budget (z t) pub).isSome
  change _≤BitZFair.law.real {w| success (decode (BitZFair.cut cap w))}
  rw [law success]
  exact physical_half P start odd cop budget pub pubSquare early z covered square agree

end Fibre

end Wave3GReachedCRTSwitch

#print axioms Wave3GReachedCRTSwitch.guard_swap
#print axioms Wave3GReachedCRTSwitch.guard_private_sign
#print axioms Wave3GReachedCRTSwitch.physical_half
#print axioms Wave3GReachedCRTSwitch.fair_half
