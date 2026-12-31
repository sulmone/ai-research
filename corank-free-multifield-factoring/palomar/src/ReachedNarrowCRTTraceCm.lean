/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTSelectionCm
public import ScheduledPrivateFibreCm

public section

/-! Keep physical descendant ordinals separate from the original raw
draw addresses, and follow the actual erasure mask on both sequences. -/
noncomputable section
namespace ReachedNarrowCRTTraceCm

open BitTape KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronological (Row)
open KalaiClassLaw (Reduced)
open ReachedCRTCompactCm (Captured archive)
open ReachedNarrowCRTSelectionCm (Aligned)
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateMixedDriverTailCm (Ledger)
open InitialMainSignedLedgerCm (ReachedRow)
open ScheduledPrivateTraceCm (Visit)
open DescendantExpandedSparseCm (selected)
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 5800000

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw → Classes u v}

@[expose] def capture {I : Reduced (u*v)} (vs : List (Visit I)) (bound : vs.length ≤ raw)
    (start : Classes u v) (initial : classEquiv I=start) (t : Fibre start ends)
    (classes : ∀ i : Fin vs.length, classEquiv (vs.get i).draw=(t (Fin.castLE bound i)).val)
    (i : Fin vs.length) : Captured start t where
  slot := Fin.castLE bound i
  draw := (vs.get i).draw
  classAt := classes i
  row := (vs.get i).row
  reached := by
    rw [←initial,Equiv.symm_apply_apply]
    exact (vs.get i).endpoint

@[expose] def fromVisits {I : Reduced (u*v)} (vs : List (Visit I)) (bound : vs.length ≤ raw)
    (start : Classes u v) (initial : classEquiv I=start) (t : Fibre start ends)
    (classes : ∀ i : Fin vs.length, classEquiv (vs.get i).draw=(t (Fin.castLE bound i)).val) :
    List (Captured start t) :=
  (ScheduledPrivateFibreCm.exposed vs).map (fun p=>capture vs bound start initial t classes p.1)

theorem ordered {I : Reduced (u*v)} (vs : List (Visit I)) (bound : vs.length ≤ raw)
    (start : Classes u v) (initial : classEquiv I=start) (t : Fibre start ends)
    (classes : ∀ i : Fin vs.length, classEquiv (vs.get i).draw=(t (Fin.castLE bound i)).val) :
    ((fromVisits vs bound start initial t classes).map (fun r=>r.slot.val)).Pairwise (·<·) := by
  rw [fromVisits,List.map_map]
  exact (ScheduledPrivateFibreCm.exposed_order vs).map _ (fun _ _ h => h)

theorem visited {I : Reduced (u*v)} (vs : List (Visit I)) (bound : vs.length ≤ raw)
    (start : Classes u v) (initial : classEquiv I=start) (t : Fibre start ends)
    (classes : ∀ i : Fin vs.length, classEquiv (vs.get i).draw=(t (Fin.castLE bound i)).val)
    (i : Fin raw) (inPrefix : i.val < vs.length) :
    ∃ r : Captured start t, r.slot=i :=
  ⟨capture vs bound start initial t classes ⟨i.val,inPrefix⟩,Fin.ext rfl⟩

@[expose] def address {start : Classes u v} {t : Fibre start ends}
    (base : ℕ) (rs : List (Captured start t)) (i : ℕ) : ℕ :=
  ((rs[i-base]?).map (fun r => r.slot.val)).getD 0

omit [Fact (2<u)] [Fact (2<v)] in
private theorem selected_map {X Y : Type} (f : X → Y) (xs : List X) (mask : List Bool) :
    selected (xs.map f) mask = (selected xs mask).map f := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih =>
    cases mask with
    | nil => rfl
    | cons b bs =>
      cases b
      · exact ih bs
      · exact congrArg (List.cons (f x)) (ih bs)

omit [Fact (2<u)] [Fact (2<v)] in
private theorem selected_sublist {X : Type} (xs : List X) (mask : List Bool) :
    (selected xs mask).Sublist xs := by
  induction xs generalizing mask with
  | nil => exact .slnil
  | cons x xs ih =>
    cases mask with
    | nil => exact List.nil_sublist _
    | cons b bs =>
      cases b
      · exact (ih bs).cons _
      · exact (ih bs).cons_cons _

/-- The numbered original ledger is the preserved acquisition prefix.
The same physical mask filters its captured raw class payloads. -/
def aligned {start : Classes u v} {t : Fibre start ends} (l : Ledger (u*v))
    (base : ℕ) (rs : List (Captured start t))
    (order : (rs.map (fun r=>r.slot.val)).Pairwise (·<·))
    (numbered : l.original.map ReachedRow.index=List.range' base l.original.length)
    (payload : l.original.map (fun r=>r.row.original)=rs.map (fun r=>r.row)) :
    Aligned start t (address base rs) l := by
  have size : l.original.length=rs.length := by
    simpa only [List.length_map] using congrArg List.length payload
  have original : archive rs = l.original.map (fun r=>(address base rs r.index,r.row.original)) := by
    apply List.ext_getElem
    · simpa only [archive,List.length_map] using size.symm
    · intro i hl hr
      have left : i < rs.length := by simpa only [archive,List.length_map] using hl
      have right : i < l.original.length := by simpa only [List.length_map] using hr
      have number : (l.original[i]'right).index = base+i := by
        have same := List.getElem_of_eq numbered (i:=i) (by simpa only [List.length_map] using right)
        simpa only [List.getElem_map,List.getElem_range',Nat.one_mul] using same
      have row : (l.original[i]'right).row.original = (rs[i]'left).row := by
        have same := List.getElem_of_eq payload (i:=i) (by simpa only [List.length_map] using right)
        simpa only [List.getElem_map] using same
      simp only [archive,List.getElem_map,number,row]
      simp [address,List.getElem?_eq_getElem left]
  refine ⟨selected rs l.mask,?_,?_⟩
  · rw [← selected_map]
    exact order.sublist (selected_sublist _ _)
  · unfold archive
    rw [← selected_map]
    change selected (archive rs) l.mask = _
    rw [original,selected_map,Ledger.origins,l.selected]

end ReachedNarrowCRTTraceCm

#print axioms ReachedNarrowCRTTraceCm.visited
#print axioms ReachedNarrowCRTTraceCm.aligned
