/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRawArchiveCm
public import GroupedAuxPoolCm

@[expose] public section

/-! Keep the actual reached block boundaries alongside the physical
reverse archive. The indexed producer sees the reverse chronological
outcomes and exactly their corresponding raw trees. -/
noncomputable section
namespace NarrowGroupedStripChronologyCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open NarrowGroupedStripRawArchiveCm (RawGroup)
open FreshAuxPoolCm (Slot archive)
open GroupedAuxPoolCm (Trace)

set_option maxRecDepth 28500
set_option maxHeartbeats 4700000

structure Receipt (N M n size : ℕ) [NeZero N] (header config : List Cell) where
  outcomes : List (Outcome N (Accepted n))
  rows : List T
  read : RawGroup N M n size outcomes
  related : List.Forall₂ (OutcomeR N (Strong n)) outcomes rows
  out : Store Slot Cell
  coins : List Bool
  paid : ℕ
  drew : AddressPoolCm.block.Exec (GroupedAuxPoolCm.activated header config size) out coins paid
  stored : out archive=LiveSharedPoolCm.archiveRows rows []
  room : ℕ
  fits : ∀ i,(out i).length≤room

variable {N M n size : ℕ} [NeZero N] {h cfg : List Cell}

def price (x : Receipt N M n size h cfg) :=
  GroupedAuxPoolCm.loadFee h cfg size+1+x.paid+1+FreshAuxPoolCm.saveFee (x.out archive) x.room+2

theorem archive_append (a b : List T) (prior : List Cell) :
    LiveSharedPoolCm.archiveRows (a++b) prior =
      LiveSharedPoolCm.archiveRows b (LiveSharedPoolCm.archiveRows a prior) := by
  simp only [LiveSharedPoolCm.archiveRows,List.reverse_append,List.flatMap_append,List.append_assoc]

theorem trace (xs : List (Receipt N M n size h cfg)) (prior : List Cell) (w : Stream)
    (cover : Draw.Covers w 0 (xs.flatMap Receipt.coins)) :
    Trace h cfg size xs.length prior (LiveSharedPoolCm.archiveRows (xs.flatMap Receipt.rows) prior) w
      (xs.flatMap Receipt.coins) (xs.map price).sum := by
  induction xs generalizing prior w with
  | nil => exact .stop prior w
  | cons x xs ih =>
    change Draw.Covers w 0 (x.coins++xs.flatMap Receipt.coins) at cover
    obtain ⟨first,last⟩ := Draw.covers_append.mp cover
    have fresh : Draw.Covers (Fair.drop x.coins.length w) 0 (xs.flatMap Receipt.coins) := by
      apply (Fair.covers_drop _ _ _ _).mpr
      simpa only [Nat.zero_add,Nat.add_zero] using last
    have tail := ih (x.out archive++prior) (Fair.drop x.coins.length w) fresh
    have single : LiveSharedPoolCm.archiveRows x.rows [] ++ prior=LiveSharedPoolCm.archiveRows x.rows prior := by
      simp only [LiveSharedPoolCm.archiveRows,List.append_nil]
    rw [List.flatMap_cons,archive_append]
    refine Trace.step (rest:=xs.flatMap Receipt.coins) (later:=(xs.map price).sum) x.drew x.fits first ?_
    rw [x.stored,single] at tail ⊢
    exact tail

private theorem relation_app {α β : Type} {R : α→β→Prop} {a b : List α} {x y : List β}
    (left : List.Forall₂ R a x) (right : List.Forall₂ R b y) : List.Forall₂ R (a++b) (x++y) := by
  induction left with
  | nil => exact right
  | cons valid _ ih => exact .cons valid ih

private theorem relation_reverse {α β : Type} {R : α→β→Prop} {a : List α} {x : List β}
    (ordered : List.Forall₂ R a x) : List.Forall₂ R a.reverse x.reverse := by
  induction ordered with
  | nil => exact .nil
  | cons valid _ ih => simpa only [List.reverse_cons] using relation_app ih (.cons valid .nil)

theorem rows (xs : List (Receipt N M n size h cfg)) :
    List.Forall₂ (OutcomeR N (Strong n))
      (xs.flatMap Receipt.outcomes).reverse (xs.flatMap Receipt.rows).reverse := by
  apply relation_reverse
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact relation_app x.related ih

theorem groups (xs : List (Receipt N M n size h cfg)) :
    ∀ rs∈xs.map Receipt.outcomes,RawGroup N M n size rs := by
  intro rs mem
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  exact eq ▸ x.read

theorem chronological (xs : List (Receipt N M n size h cfg)) (w : Stream)
    (cover : Draw.Covers w 0 (xs.flatMap Receipt.coins)) :
    let raw := FieldArchiveDecodeCm.archive ((xs.flatMap Receipt.rows).reverse.map (fun y=>T.pair y .nil))
    GroupedAuxPoolCm.block.Exec
      (GroupedAuxPoolCm.store (FreshAuxPoolCm.idle h cfg xs.length []) size)
      (GroupedAuxPoolCm.store (FreshAuxPoolCm.idle h cfg 0 raw) size)
      (xs.flatMap Receipt.coins) ((xs.map price).sum+1) ∧
    Draw.Covers w 0 (xs.flatMap Receipt.coins) := by
  intro raw
  have replay := GroupedAuxPoolCm.reached (trace xs [] w cover)
  have equal : raw=LiveSharedPoolCm.archiveRows (xs.flatMap Receipt.rows) [] := by
    unfold raw LiveSharedPoolCm.archiveRows FieldArchiveDecodeCm.archive
    rw [List.flatMap_map,List.append_nil]
    rfl
  rw [equal]
  exact replay

end NarrowGroupedStripChronologyCm

#print axioms NarrowGroupedStripChronologyCm.chronological
#print axioms NarrowGroupedStripChronologyCm.rows
