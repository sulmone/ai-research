/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedRationalRootsCm
public import Wave3GReachedCRTSwitch

@[expose] public section

noncomputable section

namespace Wave3GCRTSelectedScalars

open BitTape Finset PrivateVirtualUniform
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronological PrivateChronologicalPlan PrivateChronologicalScalars
open PrivateChronologicalAdaptive (Verified)
open Wave3GReachedCRTSwitch (Fibre)
open scoped Classical BigOperators

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 8500

private theorem chosen_map {X Y : Type} (f : X → Y) (rows : List X) (reply : Pick.Answer) :
    SelectedRationalRootsCm.chosen (rows.map f) reply =
      (SelectedRationalRootsCm.chosen rows reply).map f := by
  change Pick.chosen (rows.map f) (reply.getD []) = (Pick.chosen rows (reply.getD [])).map f
  generalize reply.getD [] = marks
  induction rows generalizing marks with
  | nil => rfl
  | cons a rows ih =>
    cases marks with
    | nil => rfl
    | cons m marks =>
      by_cases hit : m.2 = 1 <;> simp [Pick.chosen,hit] at ih ⊢
      all_goals rw [ih]

/-- The selected rational/private views use one fixed reply. A public row
has no absolute private slot. The retained private scalar lookup is
applied exactly to the selected private absolute slots. -/
theorem selected_scalar_slots {N : ℕ} {X : Type} (publicRows : List X)
    (slot : X→Option ℕ) (scalar : ℕ→Option (ZMod N)) (reply : Pick.Answer) :
    SelectedRationalRootsCm.selectedScalars
      (publicRows.map (fun row => (slot row).bind scalar)) reply =
        ((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot).filterMap scalar := by
  rw [SelectedRationalRootsCm.selectedScalars,chosen_map,List.filterMap_map,List.filterMap_filterMap]
  rfl

/-- The physical product view agrees exactly with the checked chronological
fold when the actual private archive lookup decodes the reached scalars. -/
theorem selected_private_root {N : ℕ} {X : Type}
    (publicRows : List X) (slot : X→Option ℕ) (start : ℕ)
    (archive : List (ℕ × PrivateChronological.Row N))
    (scalar : ℕ→Option (ZMod N)) (reply : Pick.Answer)
    (correct : ∀ p∈archive,scalar p.1=some p.2.scalar) (z : ZMod N)
    (fold : scalarFold start ((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot)
        archive = some z) :
    SelectedRationalRootsCm.privateRoot (start:ZMod N)
      (publicRows.map (fun row => (slot row).bind scalar)) reply=z := by
  let ids := (SelectedRationalRootsCm.chosen publicRows reply).filterMap slot
  change scalarFold start ids archive=some z at fold
  cases h : PrivateChronologicalScalars.select ids archive with
  | none => simp [scalarFold,h] at fold
  | some chosen =>
    have picked := select_exact h
    have same : ids.filterMap scalar=chosen.map (fun d=>d.2.scalar) := by
      rw [←picked.1,List.filterMap_map]
      apply List.filterMap_eq_map_iff_forall_eq_some.mpr
      intro row inChosen
      exact correct row (picked.2 row inChosen)
    have size : chosen.length=ids.length := by
      simpa only [List.length_map] using congrArg List.length picked.1
    rw [SelectedRationalRootsCm.privateRoot,selected_scalar_slots]
    change (start:ZMod N)^((ids.filterMap scalar).length/2)*(ids.filterMap scalar).prod = z
    change ((PrivateChronologicalScalars.select ids archive).map
      (fun picked=>(start:ZMod N)^(ids.length/2)*(picked.map (fun d=>d.2.scalar)).prod))=some z at fold
    rw [h] at fold
    simpa only [same,List.length_map,size] using Option.some.inj fold

section ExactReply

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {FieldIndex PRow B X : Type} {K Atom Probe : FieldIndex→Type}
variable [∀j,Field (K j)] [∀j,NumberField (K j)] [∀j,Fintype (Probe j)]
variable {ends : Fin raw→Classes u v}
variable (P : CheckedPlan (FieldIndex:=FieldIndex) (Row:=PRow) (B:=B) (K:=K)
    (Atom:=Atom) (Probe:=Probe) ends)

/-- The actual fixed sparse reply is used to read the scalar archive.
All possible hidden class witnesses retain the same public plan, public
rows, slot IDs, and reply. The certificate premises describe the
chronological scalar decoder on each non-factor branch. -/
theorem selected_half (start : Classes u v) [Fintype (Fibre start ends)]
    [Nonempty (Fibre start ends)] (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (budget : ℕ) (pub : A u v) (pubSquare : pub^2=P.publicRoot^2)
    (publicRows : List X) (slot : X→Option ℕ) (reply : Pick.Answer)
    (early : Fibre start ends→Prop)
    (archive : Fibre start ends→List (ℕ × PrivateChronological.Row (u*v)))
    (scalar : Fibre start ends→ℕ→Option (A u v))
    (covered : ∀ t,blocked start ends P.visited t→early t)
    (ordered : ((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot).Pairwise (·<·))
    (literally : ∀ a, a∈((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot) ↔
      ∃ i : Selected P, absoluteSlot P i=a)
    (returned : ∀ t,¬early t →
      ((archive t).map Prod.fst).Pairwise (·<·) ∧
      (∀ i∈P.visited,i.val∈(archive t).map Prod.fst) ∧
      (∀ p∈archive t,∃ i : Fin raw, i.val=p.1 ∧
        Verified (canonPair start) (canonPair (t i).val) p.2) ∧
      ∀ p∈archive t,scalar t p.1=some p.2.scalar) :
    (1:ℝ)/2 ≤ prob (fun t => early t ∨
      (Compare.Guard.answer budget
        (SelectedRationalRootsCm.privateRoot ((canonPair start).a:ZMod (u*v))
          (publicRows.map (fun row=>(slot row).bind (scalar t))) reply) pub).isSome) := by
  let z (t : Fibre start ends) := SelectedRationalRootsCm.privateRoot
    ((canonPair start).a:ZMod (u*v)) (publicRows.map (fun row=>(slot row).bind (scalar t))) reply
  have verified (t : Fibre start ends) (live : ¬early t) :
      pub^2=(z t)^2 ∧
      sameSign (z t) (compareValue P.source (blocked start ends P.visited) (checkedData P start) t) := by
    obtain ⟨sorted,seen,correct,scalarOk⟩ := returned t live
    obtain ⟨value,fold,sign,square⟩ := fold_checked P start t (fun bad=>live (covered t bad))
      _ (archive t) ordered sorted literally seen correct
    have same : z t=value := selected_private_root publicRows slot (canonPair start).a
      (archive t) (scalar t) reply scalarOk value fold
    rw [same]
    exact ⟨pubSquare.trans square.symm,sign⟩
  exact Wave3GReachedCRTSwitch.physical_half P start odd cop budget pub pubSquare early z covered
    (fun t live=>(verified t live).1) (fun t live=>(verified t live).2)

end ExactReply

end Wave3GCRTSelectedScalars

#print axioms Wave3GCRTSelectedScalars.selected_scalar_slots
#print axioms Wave3GCRTSelectedScalars.selected_private_root
#print axioms Wave3GCRTSelectedScalars.selected_half
