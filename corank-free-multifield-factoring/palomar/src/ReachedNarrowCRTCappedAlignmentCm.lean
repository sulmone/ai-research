/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTTraceCm
public import ReachedNarrowCRTKeptPositionsCm

@[expose] public section

/-! Use the chronological native visits and the actual source cap to
address private scalar payloads by the shared kept raw coordinates. -/
noncomputable section
namespace ReachedNarrowCRTCappedAlignmentCm

open KalaiCompositeRow (Classes classEquiv)
open KalaiCompositeHalving RamifiedTranslation
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open ReachedCRTCompactCm (Captured)
open ReachedNarrowCRTSelectionCm (Aligned position)
open ReachedNarrowCRTTraceCm (capture fromVisits address)
open ReachedNarrowCRTKeptPositionsCm (positions)
open Wave3GCRTEndpointCertificate (Fibre)
open InitialMainSignedLedgerCm (ReachedRow)
open PrivateMixedDriverTailCm (Ledger)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 5600000

private theorem enumerate {X : Type} (data : List X) :
    (List.finRange data.length).map (fun i => (data.get i,i.val)) = data.zipIdx := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_zipIdx]

private theorem zip_map {X Y : Type} (f : X → Y) (data : List X) :
    (data.map f).zipIdx = data.zipIdx.map (fun t => (f t.1, t.2)) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_zipIdx]

private theorem filterMap_flag {X Y : Type} (yes : X → Bool) (f : X → Y) (data : List X) :
    data.filterMap (fun a => if yes a then some (f a) else none) = (data.filter yes).map f := by
  induction data with
  | nil => rfl
  | cons h t ih => cases mark : yes h <;> simp [mark, ih]

private theorem kept_index {X Y : Type} (answer : Option X) (value : Y) :
    answer.map (fun _ => value) = if answer.isSome then some value else none := by
  cases answer <;> rfl

private theorem exposed_slots {N : ℕ} {I : Reduced N} (visits : List (Visit I)) :
    (ScheduledPrivateFibreCm.exposed visits).map (fun x => x.1.val) =
      (((visits.map (fun v => v.response.isSome)).zipIdx.filter Prod.fst).map Prod.snd) := by
  let mark (v : Visit I) := v.response.isSome
  let all := List.finRange visits.length
  unfold ScheduledPrivateFibreCm.exposed
  rw [List.map_filterMap, zip_map]
  calc
    _ = all.filterMap (fun i => if mark (visits.get i) then some i.val else none) := by
      apply List.filterMap_congr
      intro i _
      simp only [Function.comp_def, Visit.kept, Option.map_map, mark]
      exact kept_index (visits.get i).response i.val
    _ = visits.zipIdx.filterMap (fun p => if mark p.1 then some p.2 else none) := by
      simp only [all, ← enumerate visits, List.filterMap_map, Function.comp_def]
    _ = _ := by
      change _ = (((visits.zipIdx.map (fun t => (mark t.1,t.2))).filter Prod.fst).map Prod.snd)
      simp only [← filterMap_flag Prod.fst Prod.snd, List.filterMap_map, Function.comp_def]

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw → Classes u v} {startClass : Classes u v}

structure Source (t : Fibre startClass ends) (base cap : ℕ) (l : Ledger (u*v)) where
  seed : Reduced (u*v)
  visits : List (Visit seed)
  complete : visits.length = raw
  initial : classEquiv seed = startClass
  classes : ∀ i : Fin visits.length, classEquiv (visits.get i).draw =
    (t (Fin.castLE complete.le i)).val
  numbered : l.original.map ReachedRow.index = List.range' base l.original.length
  payload : l.original.map (fun r => r.row.original) =
    ((fromVisits visits complete.le startClass initial t classes).take cap).map (fun r => r.row)

def Source.captures {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) : List (Captured startClass t) :=
  (fromVisits s.visits s.complete.le startClass s.initial t s.classes).take cap

def Source.flags {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) : List Bool := s.visits.map (fun v => v.response.isSome)

def sharedAddress (base cap : ℕ) (flags : List Bool) (i : ℕ) : ℕ :=
  ((positions flags cap)[i-base]?).getD 0

theorem slots {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)} (s : Source t base cap l) :
    s.captures.map (fun r => r.slot.val) = positions s.flags cap := by
  unfold Source.captures Source.flags positions fromVisits
  rw [List.map_take, List.map_map]
  change ((ScheduledPrivateFibreCm.exposed s.visits).map (fun x => x.1.val)).take cap = _
  rw [exposed_slots]

theorem common_address {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) : address base s.captures = sharedAddress base cap s.flags := by
  funext i
  unfold address sharedAddress
  rw [← slots s, List.getElem?_map]

def aligned {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) (flags : List Bool) (same : s.flags = flags) :
    Aligned startClass t (sharedAddress base cap flags) l := by
  have earlier := ReachedNarrowCRTTraceCm.ordered s.visits s.complete.le startClass s.initial t s.classes
  have order : (s.captures.map (fun r => r.slot.val)).Pairwise (·<·) := by
    unfold Source.captures
    rw [List.map_take]
    exact earlier.sublist (List.take_sublist _ _)
  have a := ReachedNarrowCRTTraceCm.aligned l base s.captures order s.numbered s.payload
  rw [common_address s, same] at a
  exact a

theorem visited {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) (i : Fin raw) : ∃ r : Captured startClass t, r.slot = i :=
  ReachedNarrowCRTTraceCm.visited s.visits s.complete.le startClass s.initial t s.classes i
    (s.complete.symm ▸ i.isLt)

theorem present {t : Fibre startClass ends} {base cap : ℕ} {l : Ledger (u*v)}
    (s : Source t base cap l) (flags : List Bool) (same : s.flags = flags) :
    ∀ r ∈ l.origins, ∃ i ∈ (Finset.univ : Finset (Fin raw)),
      i.val = sharedAddress base cap flags r.index := by
  intro r live
  obtain ⟨c, _, index, _⟩ := position (aligned s flags same) r live
  exact ⟨c.slot, Finset.mem_univ _, index⟩

end ReachedNarrowCRTCappedAlignmentCm

#print axioms ReachedNarrowCRTCappedAlignmentCm.slots
#print axioms ReachedNarrowCRTCappedAlignmentCm.aligned
#print axioms ReachedNarrowCRTCappedAlignmentCm.present
