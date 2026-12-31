/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTReducedSwitch
public import PrivateLedgerColumnCm

@[expose] public section

noncomputable section

namespace Wave3GCRTPhysicalCertificate

open Finset BitTape
open SparseSequentialProducts (coordinates)
open Wave3GCRTEndpointCertificate KalaiCompositeRow RamifiedTranslation
open scoped Classical BigOperators

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw→Classes u v}

def privateSelection {n : ℕ} (privateRow : Fin n→Bool) (x : Fin n→ZMod 2) : Finset (Fin n) :=
  (Finset.univ.filter (fun i=>x i=1)).filter (fun i=>privateRow i=true)

def slotOf {n : ℕ} (privateRow : Fin n→Bool) (rawSlot : Fin n→Fin raw) (i : Fin n) : Option ℕ :=
  if privateRow i then some (rawSlot i).val else none

private theorem parity_column (table : List (List ℕ))
    (privateRow : Fin table.length→Bool) (before : Fin table.length→List ℕ)
    (written : ∀ i,table.get i=PrivateParityColumnCm.tags (privateRow i) (before i))
    (mark : Fin table.length) (isPrivate : privateRow mark=true) :
    ∃ c : PrivateLedgerColumnCm.columns table, (LatePublicSparseErasure.keys id table).get c=0 := by
  have inRow := (PrivateParityColumnCm.private_entry (privateRow mark) (before mark)).mpr isPrivate
  rw [←written mark] at inRow
  have inTable : 0∈table.flatten :=
    List.mem_flatten.mpr ⟨table.get mark,List.get_mem table mark,inRow⟩
  have inKeys : 0∈LatePublicSparseErasure.keys id table :=
    (SparseOrderedColumns.mem_ordered id Function.injective_id table.flatten 0).mpr inTable
  exact (List.mem_iff_get.mp inKeys)

theorem marked_certificate (table : List (List ℕ))
    (privateRow : Fin table.length→Bool) (before : Fin table.length→List ℕ)
    (written : ∀ i,table.get i=PrivateParityColumnCm.tags (privateRow i) (before i))
    (mark : Fin table.length) (isPrivate : privateRow mark=true)
    (x : Fin table.length→ZMod 2) (marked : x mark=1)
    (kernel : (PrivateLedgerColumnCm.matrix table).transpose.mulVec x=0)
    (rawSlot : Fin table.length→Fin raw)
    (unique : Set.InjOn rawSlot {i | privateRow i=true})
    (visited : Finset (Fin raw)) (covered : ∀ i,privateRow i=true → rawSlot i∈visited)
    (pub : A u v)
    (normSquare : pub^2=∏ i : ↥(privateSelection privateRow x),
      ((canonical (ends (rawSlot i.val))).norm : A u v)) :
    ∃ C : Certificate ends (↥(privateSelection privateRow x)),
      C.publicRoot=pub ∧ C.visited=visited ∧ ∀ i,C.source i=rawSlot i.val := by
  let chosen := Finset.univ.filter (fun i=>x i=1)
  have indicators : (fun i => if i∈chosen then (1:ZMod 2) else 0)=x := by
    funext i
    by_cases one : x i=1
    · simp [chosen,one]
    · have low := ZMod.val_lt (x i)
      have zero : (x i).val=0 := by
        by_contra notzero
        apply one
        exact ZMod.val_injective 2 ((show (x i).val=1 by omega).trans
          (show (1:ZMod 2).val=1 by decide).symm)
      have off : x i=0 := ZMod.val_injective 2 (by simpa using zero)
      simp [chosen,off]
  obtain ⟨col,zero⟩ := parity_column table privateRow before written mark isPrivate
  have markIn : mark∈privateSelection privateRow x := by simp [privateSelection,marked,isPrivate]
  have kernel' : (PrivateLedgerColumnCm.matrix table).transpose.mulVec
      (fun i => if i∈chosen then 1 else 0)=0 := by rwa [indicators]
  have even := PrivateLedgerColumnCm.kernel_even table privateRow before written col zero chosen kernel'
  have eligible (i : ↥(privateSelection privateRow x)) : privateRow i.val=true :=
    (Finset.mem_filter.mp i.property).2
  refine ⟨⟨⟨fun i=>rawSlot i.val,?_⟩,visited,fun i=>covered i.val (eligible i),
    ⟨mark,markIn⟩,?_ ,pub,normSquare⟩,rfl,rfl,fun _=>rfl⟩
  · intro a b h
    exact Subtype.ext (unique (eligible a) (eligible b) h)
  · rw [Fintype.card_coe]
    exact even

private theorem chosen_positions {n : ℕ} (x : Fin n→ZMod 2) :
    Pick.chosen (List.finRange n) (coordinates x) =
      (List.finRange n).filterMap (fun i=>if x i=1 then some i else none) := by
  have zip : (List.finRange n).zip (coordinates x) =
      (List.finRange n).map (fun i => (i,(i.val,x i))) := by
    apply List.ext_getElem
    · simp [coordinates]
    · intro i _ _
      simp [coordinates]
  rw [Pick.chosen,zip,List.filterMap_map]
  rfl

/-- The sparse reply enumerates the same private slot set that was
certified against the augmented physical matrix. -/
theorem chosen_slots {n : ℕ} (privateRow : Fin n→Bool) (x : Fin n→ZMod 2)
    (rawSlot : Fin n→Fin raw) (reply : Pick.Answer) (same : reply=some (coordinates x))
    (a : ℕ) :
    a∈((SelectedRationalRootsCm.chosen (List.finRange n) reply).filterMap (slotOf privateRow rawSlot)) ↔
      ∃ i : ↥(privateSelection privateRow x),(rawSlot i.val).val=a := by
  subst reply
  have read : Pick.chosen (List.finRange n) (coordinates x) =
      (List.finRange n).filterMap (fun i => if x i=1 then some i else none) := by
    exact chosen_positions x
  change a∈(Pick.chosen (List.finRange n) (coordinates x)).filterMap (slotOf privateRow rawSlot) ↔ _
  rw [read,List.mem_filterMap]
  constructor
  · rintro ⟨i,hit,slot⟩
    obtain ⟨j,_,chosenAt⟩ := List.mem_filterMap.mp hit
    have selected : x j=1 := by by_contra off; simp [off] at chosenAt
    have sameId : j=i := by simpa [selected] using chosenAt
    subst i
    have marked : privateRow j=true := by cases flag : privateRow j <;> simp [slotOf,flag] at slot ⊢
    have h : (rawSlot j).val=a := by simpa [slotOf,marked] using slot
    exact ⟨⟨j,by simp [privateSelection,selected,marked]⟩,h⟩
  · rintro ⟨⟨i,hit⟩,e⟩
    have marked : privateRow i=true := (Finset.mem_filter.mp hit).2
    have selected : x i=1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).2
    exact ⟨i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,by simp [selected]⟩,
      by simp [slotOf,marked,e]⟩

/-- The ordered database reply preserves chronological private slots. -/
theorem chosen_slots_ordered {n : ℕ} (privateRow : Fin n→Bool) (x : Fin n→ZMod 2)
    (rawSlot : Fin n→Fin raw) (reply : Pick.Answer) (same : reply=some (coordinates x))
    (chronological : ∀ {i j}, i<j → privateRow i=true → privateRow j=true →
      (rawSlot i).val<(rawSlot j).val) :
    ((SelectedRationalRootsCm.chosen (List.finRange n) reply).filterMap
      (slotOf privateRow rawSlot)).Pairwise (·<·) := by
  subst reply
  change ((Pick.chosen (List.finRange n) (coordinates x)).filterMap
    (slotOf privateRow rawSlot)).Pairwise (·<·)
  rw [chosen_positions x,List.filterMap_filterMap]
  apply List.Pairwise.filterMap _ _ ((List.sortedLT_finRange n).pairwise)
  intro i j next a ha b hb
  have selectedI : x i=1 := by by_contra off; simp [off] at ha
  have selectedJ : x j=1 := by by_contra off; simp [off] at hb
  have privateI : privateRow i=true := by cases e : privateRow i <;> simp [selectedI,slotOf,e] at ha ⊢
  have privateJ : privateRow j=true := by cases e : privateRow j <;> simp [selectedJ,slotOf,e] at hb ⊢
  have addressI : (rawSlot i).val=a := by simpa [selectedI,slotOf,privateI] using ha
  have addressJ : (rawSlot j).val=b := by simpa [selectedJ,slotOf,privateJ] using hb
  rw [←addressI,←addressJ]
  exact chronological next privateI privateJ

end Wave3GCRTPhysicalCertificate

#print axioms Wave3GCRTPhysicalCertificate.marked_certificate
#print axioms Wave3GCRTPhysicalCertificate.chosen_slots
#print axioms Wave3GCRTPhysicalCertificate.chosen_slots_ordered
