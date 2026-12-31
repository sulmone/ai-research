/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTArchiveCorrection

@[expose] public section

/-! Replace an eliminated rational factor by the checked signed word
that evaluates to it. Field-atom exponents and the original
multiplicity are carried through each ordered substitution. -/
noncomputable section
namespace SignedPeelingSubstitutionCm

open FifthSignedSourceWord (RationalKey)

abbrev Key (Atom : Type) := RationalKey ⊕ Atom
abbrev Entry (Atom : Type) := Key Atom × ℤ

variable {Atom G : Type} [CommGroup G]

def value (read : Key Atom → G) (word : List (Entry Atom)) : G :=
  (word.map (fun e => read e.1 ^ e.2)).prod

def scale (exponent : ℤ) (word : List (Entry Atom)) : List (Entry Atom) :=
  word.map fun e => (e.1, e.2 * exponent)

theorem scale_value (read : Key Atom → G) (word : List (Entry Atom)) (exponent : ℤ) :
    value read (scale exponent word) = (value read word) ^ exponent := by
  induction word with
  | nil => simp [scale, value]
  | cons e tail ih =>
    simp only [scale, value, List.map_cons, List.prod_cons] at ih ⊢
    rw [zpow_mul, mul_zpow, ih]

def replace (key : RationalKey) (word : List (Entry Atom)) : Entry Atom → List (Entry Atom)
  | (.inl candidate, exponent) =>
    if key = candidate then scale exponent word else [(.inl candidate, exponent)]
  | (.inr atom, exponent) => [(.inr atom, exponent)]

def substitute (key : RationalKey) (word row : List (Entry Atom)) : List (Entry Atom) :=
  row.flatMap (replace key word)

theorem preserve_value (read : Key Atom → G) (key : RationalKey)
    (word row : List (Entry Atom)) (evaluation : value read word = read (.inl key)) :
    value read (substitute key word row) = value read row := by
  have part (e : Entry Atom) : value read (replace key word e) = read e.1 ^ e.2 := by
    rcases e with ⟨(k | x), n⟩
    · by_cases h : key = k
      · subst k
        simp [replace, scale_value, evaluation]
      · simp [replace, h, value]
    · simp [replace, value]
  induction row with
  | nil => rfl
  | cons e row ih =>
    change value read (replace key word e ++ substitute key word row) = value read (e :: row)
    simp only [value, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    exact congrArg (· * (List.map (fun e => read e.1 ^ e.2) row).prod) (part e)

theorem retain {P : Key Atom → Prop} (key : RationalKey) (word row : List (Entry Atom))
    (resolved : ∀ e ∈ word, P e.1)
    (prior : ∀ e ∈ row, e.1 ≠ .inl key → P e.1) :
    ∀ e ∈ substitute key word row, P e.1 := by
  intro e present
  obtain ⟨b, used, written⟩ := List.mem_flatMap.mp present
  rcases b with ⟨(k | atom), exponent⟩
  · by_cases h : key = k
    · subst k
      rw [replace, ite_eq_left rfl] at written
      obtain ⟨term, seen, eq⟩ := List.mem_map.mp written
      exact (congrArg Prod.fst eq) ▸ resolved term seen
    · rw [replace, ite_eq_right h, List.mem_singleton] at written
      subst e
      exact prior _ used (by intro eq; exact h (Sum.inl.inj eq).symm)
  · have eq : e = (.inr atom, exponent) := List.mem_singleton.mp written
    subst e
    exact prior _ used (by simp)

theorem absent (key : RationalKey) (word row : List (Entry Atom))
    (lower : ∀ e ∈ word, e.1 ≠ .inl key) :
    ∀ e ∈ substitute key word row, e.1 ≠ .inl key :=
  retain (P := fun label => label ≠ .inl key) key word row lower (fun _ _ ne => ne)

def peel : List (RationalKey × List (Entry Atom)) → List (Entry Atom) → List (Entry Atom)
  | [], row => row
  | (key, word) :: rest, row => peel rest (substitute key word row)

theorem peel_value (read : Key Atom → G) (steps : List (RationalKey × List (Entry Atom))) (row : List (Entry Atom))
    (relations : ∀ e ∈ steps, value read e.2 = read (.inl e.1)) :
    value read (peel steps row) = value read row := by
  induction steps generalizing row with
  | nil => rfl
  | cons p steps ih =>
    obtain ⟨key, word⟩ := p
    rw [peel, ih _ (fun e he => relations e (List.mem_cons_of_mem _ he))]
    exact preserve_value read key word row (relations _ List.mem_cons_self)

end SignedPeelingSubstitutionCm

#print axioms SignedPeelingSubstitutionCm.absent
#print axioms SignedPeelingSubstitutionCm.peel_value
