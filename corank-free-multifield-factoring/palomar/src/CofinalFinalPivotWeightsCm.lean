/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandRuleSemanticsCm

@[expose] public section

/-! Rational pivots remove rational labels from the ordered frontier.
The actual inserted words separately add their signed contributions
to each algebraic slope that survives the completed ledger. -/
noncomputable section
namespace CofinalFinalPivotWeightsCm

open FifthSignedSourceWord (RationalKey)
open SignedPeelingSubstitutionCm (Entry peel replace scale substitute)
open OrderedPhysicalPeelCm (Rule)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 7200000

variable {A : Type}

def localWeight (read : A → ZMod 2) : Entry A → ZMod 2
  | (.inl _, _) => 0
  | (.inr a, e) => (e : ZMod 2) * read a

def algebraic (read : A → ZMod 2) (es : List (Entry A)) : ZMod 2 :=
  (es.map (localWeight read)).sum

def pivotMultiplicity (key : RationalKey) (e : Entry A) : ZMod 2 :=
  if e.1 = .inl key then (e.2 : ZMod 2) else 0

def pivot (key : RationalKey) (es : List (Entry A)) : ZMod 2 :=
  (es.map (pivotMultiplicity key)).sum

theorem append (read : A → ZMod 2) (a b : List (Entry A)) :
    algebraic read (a ++ b) = algebraic read a + algebraic read b := by
  simp only [algebraic, List.map_append, List.sum_append]

theorem scaled (read : A → ZMod 2) (e : ℤ) (es : List (Entry A)) :
    algebraic read (scale e es) = (e : ZMod 2) * algebraic read es := by
  induction es with
  | nil => simp [scale, algebraic]
  | cons x tail ih =>
    rcases x with ⟨(k | a), n⟩
    · change 0 + algebraic read (scale e tail) = (e : ZMod 2) * (0 + algebraic read tail)
      rw [zero_add, zero_add, ih]
    · change ((n * e : ℤ) : ZMod 2) * read a + algebraic read (scale e tail) =
        (e : ZMod 2) * ((n : ZMod 2) * read a + algebraic read tail)
      rw [ih, mul_add, Int.cast_mul]
      ac_rfl

private theorem one (read : A → ZMod 2) (key : RationalKey) (replacement : List (Entry A)) (e : Entry A) :
    algebraic read (replace key replacement e) = localWeight read e +
      pivotMultiplicity key e * algebraic read replacement := by
  rcases e with ⟨(k | a), n⟩
  · by_cases same : k = key
    · subst k
      simp [replace, scaled, localWeight, pivotMultiplicity]
    · have apart : key ≠ k := Ne.symm same
      have separated : Sum.inl k ≠ (Sum.inl key : RationalKey ⊕ A) := fun h => same (Sum.inl.inj h)
      simp only [replace, ite_eq_right apart, localWeight, pivotMultiplicity, ite_eq_right separated, zero_mul,
        algebraic, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · have apart : (Sum.inr a : RationalKey ⊕ A) ≠ .inl key := by nofun
    simp only [replace, localWeight, pivotMultiplicity, ite_eq_right apart, zero_mul,
      algebraic, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem substitution (read : A → ZMod 2) (key : RationalKey) (replacement es : List (Entry A)) :
    algebraic read (substitute key replacement es) = algebraic read es + pivot key es * algebraic read replacement := by
  induction es with
  | nil => simp [substitute, algebraic, pivot]
  | cons e tail ih =>
    change algebraic read (replace key replacement e ++ substitute key replacement tail) =
      (localWeight read e + algebraic read tail) +
        (pivotMultiplicity key e + pivot key tail) * algebraic read replacement
    rw [append, one, ih, add_mul]
    ac_rfl

def contributions (read : A → ZMod 2) : List (Rule A) → List (Entry A) → ZMod 2
  | [], _ => 0
  | rule :: tail, es =>
      pivot rule.1 es * algebraic read rule.2 +
        contributions read tail (substitute rule.1 rule.2 es)

theorem whole (read : A → ZMod 2) (rs : List (Rule A)) (es : List (Entry A)) :
    algebraic read (peel rs es) = algebraic read es + contributions read rs es := by
  induction rs generalizing es with
  | nil => simp [peel, contributions]
  | cons r rest ih =>
    cases r with
    | mk key value =>
      simp only [peel, contributions, ih, substitution, add_assoc]

theorem final_rational {base p : ℕ} (rules : List (Rule PhysicalSignedPeelingCm.StampedAtom))
    (es : List (Entry PhysicalSignedPeelingCm.StampedAtom))
    (initial : ∀ e ∈ es, Covered base rules e.1) (coverage : OrderedCoverage base rules)
    {n : ℤ} (survives : (Sum.inl (.prime p), n) ∈ peel rules es) : p ≤ base :=
  PairedBandRuleSemanticsCm.no_remaining_descendants base rules es initial coverage _ survives

end CofinalFinalPivotWeightsCm

#print axioms CofinalFinalPivotWeightsCm.substitution
#print axioms CofinalFinalPivotWeightsCm.whole
#print axioms CofinalFinalPivotWeightsCm.final_rational
