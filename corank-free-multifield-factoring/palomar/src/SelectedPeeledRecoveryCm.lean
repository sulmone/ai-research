/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedPeeledSquareCm
public import ReachedSignedEndpointCm
import all ReachedSignedEndpointCm

@[expose] public section

/-! Use the same sparse reply in both readers. The recovered square
evaluates the original selected norms after the checked replacements. -/
noncomputable section
namespace SelectedPeeledRecoveryCm

open BitTape
open FifthSignedSourceWord (RationalKey)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (atomPart rationalPart)
open SelectedExpandedFieldCm (SignedRow selected)
open SelectedRationalRootsCm (chosen selectedEntries)
open SelectedSignedFieldPacketCm (Recipe)
open SelectedPeeledSquareCm (fieldValue rationalValue)
open SignedPeelingSubstitutionCm (Entry value peel peel_value)
open PrintedPublicMatrixLayout (exponentVector aggregateValue entriesValue)
open MainInternalChildLoop (Outcome)
open private chosenMap from ReachedSignedEndpointCm
open scoped Classical

set_option maxRecDepth 25000
set_option maxHeartbeats 4100000

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem rational_product (rows : List SignedRow) (reply : Pick.Answer)
    (rat : RationalKey → (ZMod N)ˣ) :
    (entriesValue (G := (ZMod N)ˣ) rat (selectedEntries (rows.map (fun r => rationalPart r.entries)) reply) : ZMod N) =
      ((chosen rows reply).map (fun r => (rationalValue (G := (ZMod N)ˣ) rat r : ZMod N))).prod := by
  rw [selectedEntries, chosenMap]
  induction chosen rows reply with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons, List.flatten_cons, entriesValue, List.map_append, List.prod_append,
      List.prod_cons, Units.val_mul] at ih ⊢
    rw [ih]
    rfl

theorem reached (budget : ℕ) (recipes : List (Recipe N)) (rows : List SignedRow) (reply : Pick.Answer)
    (rat : RationalKey → (ZMod N)ˣ) (rawRat : RationalKey → ZMod N) (alg : StampedAtom → (ZMod N)ˣ)
    (point : Recipe N → ZMod N) (a z : ZMod N) (norm : SignedRow → ZMod N)
    (original : SignedRow → List (Entry StampedAtom))
    (steps : SignedRow → List (RationalKey × List (Entry StampedAtom)))
    (unique : (recipes.reverse.map (·.field)).Nodup)
    (cover : ∀ r ∈ chosen rows reply, ∀ e ∈ atomPart r.entries, e.1.field ∈ recipes.reverse.map (·.field))
    (ratUnit : ∀ e ∈ selectedEntries (rows.map (fun r => rationalPart r.entries)) reply, rawRat e.1 = rat e.1)
    (parity : ∀ k, Even (exponentVector (selectedEntries (rows.map (fun r => rationalPart r.entries)) reply) k))
    (ratHit : SelectedRationalRootsCm.publicOutcome budget rawRat (rows.map (fun r => rationalPart r.entries)) reply = .row a)
    (folded : MultiFieldFoldCm.outcome budget (SelectedSignedFieldSequenceCm.packets recipes rows reply) a = .row z)
    (linked : ∀ p ∈ recipes, ExpandedSignedFieldPacketCm.Link (p.packet rows reply) (point p) (selected rows p.field reply))
    (coherent : ∀ p ∈ recipes, ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences (selected rows p.field reply),
      (alg o.1 : ZMod N) = Wave3GCRTFieldPacketLink.atAtom (point p) o.1.atom)
    (peeled : ∀ r ∈ chosen rows reply, r.entries = peel (steps r) (original r))
    (rel : ∀ r ∈ chosen rows reply, ∀ e ∈ steps r, value (Sum.elim rat alg) e.2 = rat e.1)
    (origValue : ∀ r ∈ chosen rows reply, (value (G := (ZMod N)ˣ) (Sum.elim rat alg) (original r) : ZMod N) = norm r) :
    z^2 = ((chosen rows reply).map norm).prod := by
  let picked := chosen rows reply
  let fields := recipes.reverse.map (·.field)
  let ratRows := rows.map (fun r => rationalPart r.entries)
  let exponents := exponentVector (selectedEntries ratRows reply)
  let rational := fun r => (rationalValue (G := (ZMod N)ˣ) rat r : ZMod N)
  let algebraic := fun r j => (fieldValue (G := (ZMod N)ˣ) alg r j : ZMod N)
  have rationalSquare := Wave3GCRTRecoveredSquare.rational_square budget rawRat rat ratRows reply a
    exponents.support ratUnit parity (by rfl) ratHit
  change a^2 = ((exponents.prod (fun k e => rat k ^ e) : (ZMod N)ˣ) : ZMod N) at rationalSquare
  rw [show exponents = exponentVector (selectedEntries ratRows reply) from rfl, aggregateValue,
    rational_product rows reply rat] at rationalSquare
  have half := SelectedSignedFieldSequenceRecoverCm.reached_square budget recipes rows reply point
    (fun _ => alg) a z folded linked coherent
  have exactFields (p : Recipe N) :
      (((((selected rows p.field reply).map (ExpandedSignedFieldPacketCm.unitTerm alg)).prod) : (ZMod N)ˣ) : ZMod N) =
        ((picked.map (fun r => algebraic r p.field))).prod := by
    change ((((selected rows p.field reply).map (fun e => alg e.1 ^ e.2)).prod : (ZMod N)ˣ) : ZMod N) = _
    rw [SelectedPeeledSquareCm.fields_value]
    change Units.coeHom (ZMod N) ((picked.map (fun r => fieldValue alg r p.field)).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  rw [rationalSquare, List.map_congr_left (fun p _ => exactFields p)] at half
  change z^2 = (picked.map rational).prod * (recipes.reverse.map (fun p =>
    (picked.map (fun r => algebraic r p.field)).prod)).prod at half
  have columnOrder : (recipes.reverse.map (fun p => (picked.map (fun r => algebraic r p.field)).prod)) =
      fields.map (fun j => (picked.map (fun r => algebraic r j)).prod) := by
    simp only [fields, List.map_map, Function.comp_def]
  rw [columnOrder, Wave3GCRTRecordProduct.selected_column_product] at half
  rw [half]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r mem
  have part := congrArg (fun x : (ZMod N)ˣ => (x : ZMod N))
    (SelectedPeeledSquareCm.row_value fields unique rat alg r (cover r mem))
  have join : (((fields.map (fieldValue alg r)).prod : (ZMod N)ˣ) : ZMod N) =
      (fields.map (algebraic r)).prod := by
    change Units.coeHom (ZMod N) ((fields.map (fieldValue alg r)).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  rw [Units.val_mul, join, peeled r mem, peel_value _ _ _ (rel r mem), origValue r mem] at part
  exact part

end SelectedPeeledRecoveryCm

#print axioms SelectedPeeledRecoveryCm.reached
