/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTCappedAlignmentCm
public import CofinalOversampleMainTrimCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteTrimmedAlignmentCm

open KalaiCompositeRow (Classes classEquiv)
open KalaiCompositeHalving RamifiedTranslation
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open ReachedCRTCompactCm (Captured archive)
open ReachedNarrowCRTSelectionCm (Aligned position)
open ReachedNarrowCRTTraceCm (capture fromVisits address)
open ReachedNarrowCRTKeptPositionsCm (positions)
open Wave3GCRTEndpointCertificate (Fibre)
open InitialMainSignedLedgerCm (ReachedRow)
open PrivateMixedDriverTailCm (Ledger)
open DescendantExpandedSparseCm (selected)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 100000

theorem sublist_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α} {ys : List β}, ys.Sublist (xs.map f) →
      ∃ xs', List.Sublist xs' xs ∧ List.map f xs' = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases h with
    | slnil => exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons x xs ih =>
    intro ys h
    cases h with
    | cons _ h' =>
      obtain ⟨xs', hsub, hmap⟩ := ih h'
      exact ⟨xs', List.Sublist.cons x hsub, hmap⟩
    | cons_cons _ h' =>
      obtain ⟨xs', hsub, hmap⟩ := ih h'
      exact ⟨x :: xs', List.Sublist.cons_cons x hsub, by simp [hmap]⟩

theorem zip_filter_map_fst_sublist {α : Type} :
    ∀ (xs : List α) (ys : List Bool),
      List.Sublist (((xs.zip ys).filter Prod.snd).map Prod.fst) xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    exact List.Sublist.slnil
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => exact List.nil_sublist _
    | cons b bs =>
      cases b
      · simpa using (ih bs).cons x
      · simpa using (ih bs).cons_cons x

theorem trimmed_sublist {α : Type} (ss : List α) (bs : List Bool) (trimCap : ℕ) :
    List.Sublist ((((ss.zip bs).filter Prod.snd).take trimCap).map Prod.fst) ss := by
  have h1 : List.Sublist ((((ss.zip bs).filter Prod.snd).take trimCap).map Prod.fst)
      (((ss.zip bs).filter Prod.snd).map Prod.fst) := by
    have := List.take_sublist trimCap ((ss.zip bs).filter Prod.snd)
    exact this.map Prod.fst
  exact h1.trans (zip_filter_map_fst_sublist ss bs)

theorem selected_sublist {α : Type} (xs : List α) (mask : List Bool) :
    List.Sublist (selected xs mask) xs := by
  induction xs generalizing mask with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    cases mask with
    | nil => exact List.nil_sublist _
    | cons b bs =>
      cases b
      · exact (ih bs).cons x
      · exact (ih bs).cons_cons x

variable {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {ends : Fin raw → Classes u v} {startClass : Classes u v}

structure PreTrimSource (t : Fibre startClass ends) (base cap : ℕ)
    (ss : List (ReachedRow (u * v))) where
  seed : Reduced (u * v)
  visits : List (Visit seed)
  complete : visits.length = raw
  initial : classEquiv seed = startClass
  classes : ∀ i : Fin visits.length, classEquiv (visits.get i).draw =
    (t (Fin.castLE complete.le i)).val
  numbered : ss.map ReachedRow.index = List.range' base ss.length
  payload : ss.map (fun r => r.row.original) =
    ((fromVisits visits complete.le startClass initial t classes).take cap).map (fun r => r.row)

def PreTrimSource.captures {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss) :
    List (Captured startClass t) :=
  (fromVisits s.visits s.complete.le startClass s.initial t s.classes).take cap

def PreTrimSource.flags {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss) : List Bool :=
  s.visits.map (fun v => v.response.isSome)

private theorem kept_index {X Y : Type} (answer : Option X) (value : Y) :
    answer.map (fun _ => value) = if answer.isSome then some value else none := by
  cases answer <;> rfl

private theorem enumerate {X : Type} (data : List X) :
    (List.finRange data.length).map (fun i => (data.get i, i.val)) = data.zipIdx := by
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
      change _ = (((visits.zipIdx.map (fun t => (mark t.1, t.2))).filter Prod.fst).map Prod.snd)
      simp only [← filterMap_flag Prod.fst Prod.snd, List.filterMap_map, Function.comp_def]

theorem PreTrimSource.slots {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss) :
    s.captures.map (fun r => r.slot.val) = positions s.flags cap := by
  unfold PreTrimSource.captures PreTrimSource.flags positions fromVisits
  rw [List.map_take, List.map_map]
  change ((ScheduledPrivateFibreCm.exposed s.visits).map (fun x => x.1.val)).take cap = _
  rw [exposed_slots]

theorem PreTrimSource.common_address {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss) :
    address base s.captures =
      ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap s.flags := by
  funext i
  unfold address ReachedNarrowCRTCappedAlignmentCm.sharedAddress
  rw [← PreTrimSource.slots s, List.getElem?_map]

theorem address_base_add {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss)
    (flags : List Bool) (same : s.flags = flags)
    {i : ℕ} (left : i < s.captures.length) :
    ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags (base + i) =
      (s.captures[i]'left).slot.val := by
  have h := congrFun (PreTrimSource.common_address s) (base + i)
  rw [same] at h
  unfold address at h
  have hidx : base + i - base = i := by omega
  rw [hidx, List.getElem?_eq_getElem left] at h
  simp only [Option.map_some, Option.getD_some] at h
  exact h.symm

omit [Fact (2 < u)] [Fact (2 < v)] in
theorem ledger_origins_eq (l : Ledger (u * v)) :
    l.origins = selected l.original l.mask := by
  unfold Ledger.origins
  exact l.selected

def aligned_of_sublist {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss)
    (flags : List Bool) (same : s.flags = flags) (l : Ledger (u * v))
    (hsub : l.original.Sublist ss) :
    Aligned startClass t
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags) l := by
  have earlier := ReachedNarrowCRTTraceCm.ordered s.visits s.complete.le startClass s.initial t s.classes
  have order : (s.captures.map (fun r => r.slot.val)).Pairwise (· < ·) := by
    unfold PreTrimSource.captures
    rw [List.map_take]
    exact earlier.sublist (List.take_sublist _ _)
  have archive_eq : archive s.captures =
      ss.map (fun r => (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index,
        r.row.original)) := by
    apply List.ext_getElem
    · simp only [archive, List.length_map]
      have hlen : s.captures.length = ss.length := by
        have h := congrArg List.length s.payload
        simp only [List.length_map] at h
        exact h.symm
      simp [hlen]
    · intro i hl hr
      have left : i < s.captures.length := by simpa only [archive, List.length_map] using hl
      have right : i < ss.length := by simpa only [List.length_map] using hr
      have number : (ss[i]'right).index = base + i := by
        have same' := List.getElem_of_eq s.numbered (i := i)
          (by simpa only [List.length_map] using right)
        simpa only [List.getElem_map, List.getElem_range', Nat.one_mul] using same'
      have row : (ss[i]'right).row.original = (s.captures[i]'left).row := by
        have same' := List.getElem_of_eq s.payload (i := i)
          (by simpa only [List.length_map] using right)
        simpa only [List.getElem_map, PreTrimSource.captures] using same'
      have addr : ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags
          (ss[i]'right).index = (s.captures[i]'left).slot.val := by
        rw [number]
        exact address_base_add s flags same left
      simp only [archive, List.getElem_map, addr, row]
  have origins_sub : l.origins.Sublist ss := by
    rw [ledger_origins_eq l]
    exact (selected_sublist l.original l.mask).trans hsub
  have mapped_sub : (l.origins.map (fun r =>
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index,
        r.row.original))).Sublist
      (s.captures.map (fun c => (c.slot.val, c.row))) := by
    have h := origins_sub.map (fun r =>
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index,
        r.row.original))
    rw [← archive_eq] at h
    have h2 : archive s.captures = s.captures.map (fun c => (c.slot.val, c.row)) := rfl
    rwa [h2] at h
  have ex : ∃ records : List (Captured startClass t),
      records.Sublist s.captures ∧
        records.map (fun c => (c.slot.val, c.row)) =
          l.origins.map (fun r =>
            (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index,
              r.row.original)) :=
    sublist_of_map (fun c : Captured startClass t => (c.slot.val, c.row)) mapped_sub
  refine ⟨Classical.choose ex, ?_, ?_⟩
  · have h := order.sublist
      ((Classical.choose_spec ex).1.map (fun c : Captured startClass t => c.slot.val))
    simpa only [List.map_map, Function.comp_def] using h
  · have h := (Classical.choose_spec ex).2
    change archive (Classical.choose ex) = _
    rw [show archive (Classical.choose ex) =
        (Classical.choose ex).map (fun c : Captured startClass t => (c.slot.val, c.row)) from rfl]
    exact h

theorem present_of_sublist {t : Fibre startClass ends} {base cap : ℕ}
    {ss : List (ReachedRow (u * v))} (s : PreTrimSource t base cap ss)
    (flags : List Bool) (same : s.flags = flags) (l : Ledger (u * v))
    (hsub : l.original.Sublist ss) :
    ∀ r ∈ l.origins, ∃ i ∈ (Finset.univ : Finset (Fin raw)),
      i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index := by
  intro r live
  obtain ⟨c, _, index, _⟩ := position (aligned_of_sublist s flags same l hsub) r live
  exact ⟨c.slot, Finset.mem_univ _, index⟩

end Wave3GConcreteTrimmedAlignmentCm

#print axioms Wave3GConcreteTrimmedAlignmentCm.sublist_of_map
#print axioms Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist
#print axioms Wave3GConcreteTrimmedAlignmentCm.aligned_of_sublist
#print axioms Wave3GConcreteTrimmedAlignmentCm.present_of_sublist
