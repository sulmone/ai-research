/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSignedFieldPacketCm
public import SelectedItineraryRootsCm
public import Wave3GCRTRecoveryResidency
public import Batteries.Tactic.OpenPrivate
import all Wave3GCRTRecoveryResidency
import all SelectedDenominatorCm

@[expose] public section

/-! A validated reply selects positions from the same post-peel rows
for the coefficient stream and for the signed denominator. -/
noncomputable section
namespace SelectedExpandedFieldCm

open BitTape BitTape.Order
open BitTape.Order.Stream (word words)
open LiteralPublicOrder (Word initial initial_length)
open LiteralPhysicalFieldData (product)
open PhysicalSignedPeelingCm (Row StampedAtom)
open ExpandedSignedSplitCm (SignedAtom atomPart)
open ExpandedSignedFieldPacketCm (numerator denominatorWords occurrences)
open SelectedRationalRootsCm (chosen)
open private productLink partLink putPart from SelectedDenominatorCm
open private sum_exchange from Wave3GCRTRecoveryResidency

set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

abbrev SignedRow := Row StampedAtom

def fieldAtoms (row : SignedRow) (field : ℕ) : List SignedAtom :=
  (atomPart row.entries).filter (fun e => e.1.field == field)

def view (rows : List SignedRow) (field : ℕ) (a : ℤ) :=
  rows.map (fun r => words (numerator a (fieldAtoms r field)))

def denView (rows : List SignedRow) (field : ℕ) (low : Word) (a : ℤ) :=
  rows.map (fun r => words (denominatorWords low a (fieldAtoms r field)))

def selected (rows : List SignedRow) (field : ℕ) (reply : Pick.Answer) :=
  (chosen rows reply).flatMap (fun r => fieldAtoms r field)

theorem numerator_append (a : ℤ) (xs ys : List SignedAtom) :
    numerator a (xs++ys) = numerator a xs ++ numerator a ys := by
  simp only [numerator, occurrences, List.flatMap_append, List.map_append]

theorem denominator_append (low : Word) (a : ℤ) (xs ys : List SignedAtom) :
    denominatorWords low a (xs++ys) = denominatorWords low a xs ++ denominatorWords low a ys := by
  simp only [denominatorWords, occurrences, List.flatMap_append, List.map_append]

theorem serialized (rows : List SignedRow) (field : ℕ) (a : ℤ) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (view rows field a) reply).flatten =
      words (numerator a (selected rows field reply)) := by
  rw [view, SelectedRationalRootsCm.chosen_map, selected]
  induction chosen rows reply with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, numerator_append, words, List.flatMap_append] at ih ⊢
    rw [ih]

theorem denominator_serialized (rows : List SignedRow) (field : ℕ) (low : Word) (a : ℤ) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (denView rows field low a) reply).flatten =
      words (denominatorWords low a (selected rows field reply)) := by
  rw [denView, SelectedRationalRootsCm.chosen_map, selected]
  induction chosen rows reply with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, denominator_append, words, List.flatMap_append] at ih ⊢
    rw [ih]

structure OrderedViews (signed : List SignedRow) (aligned : List MultiFieldAlignmentCm.Row)
    (leading : ℕ → ℤ) : Prop where
  count : aligned.length = signed.length
  views : ∀ field, MultiFieldAlignmentCm.coefficientRows aligned field = view signed field (leading field)

theorem exact_job {N : ℕ} {signed : List SignedRow} {aligned : List MultiFieldAlignmentCm.Row}
    {leading : ℕ → ℤ} (order : OrderedViews signed aligned leading)
    (field : ℕ) (reply : Pick.Answer) (packet : MultiFieldFoldCm.Packet N)
    (factors : packet.factors = numerator (leading field) (selected signed field reply)) :
    ∃ job : AlignedItineraryCm.Job N aligned reply, job.field = field ∧ job.packet = packet := by
  have exact := serialized signed field (leading field) reply
  rw [← order.views field, MultiFieldAlignmentCm.chosen_coefficients, ← factors] at exact
  have flatten (xs : List (List Cell)) : xs.flatten = xs.flatMap id := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatten_cons, List.flatMap_cons, id_eq, ih]
  rw [flatten] at exact
  exact ⟨⟨field, packet, exact⟩, rfl, rfl⟩

open BitPublicOrderClock (productRun product_value)

def denFactors (rows : List SignedRow) (field : ℕ) (low : Word) (a : ℤ) (reply : Pick.Answer) :=
  denominatorWords low a (selected rows field reply)

def denominator (rows : List SignedRow) (field : ℕ) (low : Word) (a : ℤ) (reply : Pick.Answer) :=
  product low (denFactors rows field low a reply)

def denominatorCost (A w : ℕ) (low : Word) (a : ℤ) (rows : List SignedRow)
    (field : ℕ) (reply : Pick.Answer) :=
  SelectedRationalRootsCm.fee w (denView rows field low a) reply
    (36 * (productRun A low (denFactors rows field low a reply) (initial low.length 1)).2)

theorem denominator_exec (A w : ℕ) (low : Word) (a : ℤ) (rows : List SignedRow)
    (field : ℕ) (reply : Pick.Answer) (pos : 0 < low.length) :
    let v := denView rows field low a
    SelectedDenominatorCm.product.Exec
      (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w v reply)
        (Add.bank (word (initial low.length 1)) [] (word low)))
      (SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output v reply))
        (Add.bank (word (denominator rows field low a reply)) [] (word low)))
      (denominatorCost A w low a rows field reply) := by
  intro v
  have one : initial low.length 1 ≠ [] := Field.not_nil pos (initial_length _ _)
  have nonempty : ∀ p ∈ denFactors rows field low a reply, p ≠ [] := by
    intro p mem
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp mem
    cases h : o.2
    · simp only [ExpandedSignedFieldPacketCm.denominatorWord, h, Bool.false_eq_true, ite_false]
      exact Field.not_nil pos (initial_length _ _)
    · simp only [ExpandedSignedFieldPacketCm.denominatorWord, h, ite_true]
      simp [LiteralPhysicalFieldData.atomWord]
  apply SelectedRationalRootsCm.selected_exec .y Stream.fold w v reply
    (ready := Add.bank (word (initial low.length 1)) (words (denFactors rows field low a reply)) (word low))
  · rfl
  · exact (denominator_serialized rows field low a reply).symm
  · intro i h; cases i <;> first | rfl | exact (h rfl).elim
  · simpa only [product_value, denominator, product] using Stream.product_exec A low (initial low.length 1) _ pos one nonempty

theorem denominator_job {N : ℕ} {aligned : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (j : AlignedItineraryCm.Job N aligned reply) (A w : ℕ) (a : ℤ)
    (signed : List SignedRow) (tail : List Cell)
    (den : j.packet.denominator = denominator signed j.field j.packet.modulus a reply) :
    let v := denView signed j.field j.packet.modulus a
    let done := SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output v reply)
    SelectedDenominatorCm.packet.Exec
      (SelectedDenominatorCm.bank (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w v reply)
        (Add.bank (word j.packet.initial) [] (word j.packet.modulus)))
        (SelectedItineraryRootsCm.jobStem j).reverse (.sep :: .mark :: tail))
      (SelectedDenominatorCm.bank (SelectedRationalRootsCm.bank done (Add.bank [] [] (word j.packet.modulus)))
        [] (j.line ++ tail))
      (denominatorCost A w j.packet.modulus a signed j.field reply + 1 +
        ((word j.packet.denominator).length+1) + 1 + ((SelectedItineraryRootsCm.jobStem j).length+1)) := by
  intro v done
  let stem := SelectedItineraryRootsCm.jobStem j
  let low := word j.packet.modulus
  let denTape := word j.packet.denominator
  let remaining := .sep :: .mark :: tail
  let h := SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w v reply)
    (Add.bank (word j.packet.initial) [] low)
  let pending := SelectedRationalRootsCm.bank done (Add.bank denTape [] low)
  let doneBank := SelectedRationalRootsCm.bank done (Add.bank [] [] low)
  have folded := denominator_exec A w j.packet.modulus a signed j.field reply j.packet.positive
  rw [← den] at folded
  have made := productLink.subrun folded
    (m := SelectedDenominatorCm.bank h stem.reverse remaining)
    (s := SelectedDenominatorCm.bank pending stem.reverse remaining)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|i) h; cases h; cases i <;> rfl)
  have added := (partLink false).subrun (Stream.Shift.turn_exec denTape remaining [])
    (m := SelectedDenominatorCm.bank pending stem.reverse remaining)
    (s := SelectedDenominatorCm.bank doneBank stem.reverse (denTape.reverse ++ remaining))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i|i)|i) h <;> first | rfl | cases i <;> first | rfl | cases h)
  have next := Stream.Shift.turn_exec stem.reverse (denTape.reverse ++ remaining) []
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc] at next
  have complete := (partLink true).subrun next
    (m := SelectedDenominatorCm.bank doneBank stem.reverse (denTape.reverse ++ remaining))
    (s := SelectedDenominatorCm.bank doneBank [] (stem ++ denTape.reverse ++ remaining))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i|i)|i) h
      · rfl
      · rfl
      · cases i <;> cases h)
  rw [SelectedItineraryRootsCm.line_with_denominator]
  exact (made.seq added).seq complete

def atomMass (row : SignedRow) (field : ℕ) := ((fieldAtoms row field).map (·.2.natAbs)).sum

theorem selected_mass (rs : List SignedRow) (field : ℕ) (reply : Pick.Answer) (a : ℤ) :
    (numerator a (selected rs field reply)).length =
      ((chosen rs reply).map (fun r => atomMass r field)).sum := by
  simp only [numerator, List.length_map, ExpandedSignedFieldPacketCm.occurrence_count, selected]
  induction chosen rs reply with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, atomMass] at ih ⊢
    rw [ih]

theorem aggregate_atom_bound {N : ℕ} {aligned : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N aligned reply)) (rs : List SignedRow) (a : ℕ → ℤ) (bound : ℕ)
    (exactWords : ∀ j ∈ jobs, j.packet.factors = numerator (a j.field) (selected rs j.field reply))
    (resident : ∀ r ∈ chosen rs reply, (jobs.map (fun j => atomMass r j.field)).sum ≤ bound) :
    (jobs.map (fun j => j.packet.factors.length)).sum ≤ (chosen rs reply).length*bound := by
  have each (j : AlignedItineraryCm.Job N aligned reply) (mem : j ∈ jobs) :
      j.packet.factors.length = ((chosen rs reply).map (fun r => atomMass r j.field)).sum := by
    rw [exactWords j mem, selected_mass]
  rw [List.map_congr_left each, sum_exchange]
  have total (xs : List SignedRow) (paid : ∀ r ∈ xs, (jobs.map (fun j => atomMass r j.field)).sum ≤ bound) :
      (xs.map (fun r => (jobs.map (fun j => atomMass r j.field)).sum)).sum ≤ xs.length*bound := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      apply Nat.le_trans (Nat.add_le_add (paid r List.mem_cons_self)
        (ih (fun r h => paid r (List.mem_cons_of_mem _ h))))
      rw [Nat.add_comm]
  exact total _ resident

end SelectedExpandedFieldCm

#print axioms SelectedExpandedFieldCm.denominator_job
#print axioms SelectedExpandedFieldCm.aggregate_atom_bound
