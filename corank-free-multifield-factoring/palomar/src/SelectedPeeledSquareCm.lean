/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedSignedFieldSequenceRecoverCm
public import Wave3GCRTRecordProduct

@[expose] public section

/-! The live rational and field packet selectors partition the same
post-peeling row. A repeated field identifier would count its atoms twice. -/
noncomputable section
namespace SelectedPeeledSquareCm

open BitTape
open FifthSignedSourceWord (RationalKey)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (SignedAtom rationalPart atomPart)
open SelectedExpandedFieldCm (SignedRow fieldAtoms selected)
open SelectedRationalRootsCm (chosen)
open SignedPeelingSubstitutionCm (Entry value)
open scoped Classical

set_option maxRecDepth 24000
set_option maxHeartbeats 3100000

variable {G : Type} [CommGroup G]

def rationalValue (rat : RationalKey → G) (r : SignedRow) : G :=
  ((rationalPart r.entries).map (fun e => rat e.1 ^ e.2)).prod

def fieldValue (alg : StampedAtom → G) (r : SignedRow) (field : ℕ) : G :=
  ((fieldAtoms r field).map (fun e => alg e.1 ^ e.2)).prod

private theorem divide_word (rat : RationalKey → G) (alg : StampedAtom → G)
    (es : List (Entry StampedAtom)) :
    ((rationalPart es).map (fun e => rat e.1 ^ e.2)).prod *
      ((atomPart es).map (fun e => alg e.1 ^ e.2)).prod = value (Sum.elim rat alg) es := by
  induction es with
  | nil => simp [rationalPart, atomPart, value]
  | cons e es ih =>
    rcases e with ⟨(k | a), n⟩
    · simpa only [rationalPart, atomPart, List.filterMap_cons, List.map_cons, List.prod_cons,
        value, Sum.elim_inl, mul_assoc] using congrArg (fun x => rat k ^ n * x) ih
    · simp only [rationalPart, atomPart, List.filterMap_cons, List.map_cons, List.prod_cons,
        value, Sum.elim_inr] at *
      rw [← ih]
      ac_rfl

private theorem prod_components {I : Type} (xs : List I) (f g : I → G) :
    (xs.map (fun x => f x * g x)).prod = (xs.map f).prod * (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ac_rfl

private theorem prod_single (fields : List ℕ) (unique : fields.Nodup)
    (field : ℕ) (inBook : field ∈ fields) (v : G) :
    (fields.map (fun k => if k = field then v else 1)).prod = v := by
  induction fields with
  | nil => cases inBook
  | cons x xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    by_cases head : x = field
    · subst x
      have tail : xs.map (fun k => if k = field then v else 1) = xs.map (fun _ => (1:G)) :=
        List.map_congr_left fun k used => ite_eq_right (fun equal : k = field => fresh (by simpa only [← equal] using used))
      simp [tail]
    · have used := (List.mem_cons.mp inBook).resolve_left (Ne.symm head)
      simpa only [List.map_cons, List.prod_cons, head, ite_false, one_mul] using ih rest used

private theorem partition_fields (fields : List ℕ) (unique : fields.Nodup)
    (atoms : List SignedAtom) (read : SignedAtom → G)
    (cover : ∀ e ∈ atoms, e.1.field ∈ fields) :
    (fields.map (fun k => ((atoms.filter (fun e => e.1.field == k)).map read).prod)).prod =
      (atoms.map read).prod := by
  induction atoms with
  | nil => simp
  | cons e es ih =>
    have each (k : ℕ) :
        ((((e::es).filter (fun e => e.1.field == k)).map read).prod) =
          (if k = e.1.field then read e else 1) *
            ((es.filter (fun e => e.1.field == k)).map read).prod := by
      by_cases head : k = e.1.field
      · subst k
        simp
      · simp [head, Ne.symm head]
    rw [List.map_congr_left (fun k _ => each k), prod_components,
      prod_single fields unique _ (cover e List.mem_cons_self),
      ih (fun a used => cover a (List.mem_cons_of_mem _ used)), List.map_cons, List.prod_cons]

theorem row_value (fields : List ℕ) (unique : fields.Nodup)
    (rat : RationalKey → G) (alg : StampedAtom → G) (r : SignedRow)
    (cover : ∀ e ∈ atomPart r.entries, e.1.field ∈ fields) :
    rationalValue rat r * (fields.map (fieldValue alg r)).prod = value (Sum.elim rat alg) r.entries := by
  unfold rationalValue fieldValue fieldAtoms
  rw [partition_fields fields unique _ _ cover]
  exact divide_word rat alg r.entries

theorem fields_value (rows : List SignedRow) (field : ℕ) (reply : Pick.Answer)
    (alg : StampedAtom → G) :
    (((selected rows field reply).map (fun e => alg e.1 ^ e.2)).prod) =
      ((chosen rows reply).map (fun r => fieldValue alg r field)).prod := by
  unfold selected
  induction chosen rows reply with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      fieldValue, ih]

end SelectedPeeledSquareCm

#print axioms SelectedPeeledSquareCm.row_value
#print axioms SelectedPeeledSquareCm.fields_value
