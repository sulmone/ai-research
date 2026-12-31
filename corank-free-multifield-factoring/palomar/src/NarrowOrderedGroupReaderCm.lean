/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOneGroupReaderCm

@[expose] public section

/-! Traverse the actual ordered groups on a single finite fair prefix.
Opening an address consumes only its own rational and algebraic bits.
The preserved archive is in the original reverse chronological order. -/
noncomputable section
namespace NarrowOrderedGroupReaderCm

open BitTape
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader (execute_bind)
open FairCursorLaw (mapped)
open NarrowAddressRunsCm (Group requests)
open NarrowOneGroupReaderCm (Ready)
open NarrowPaidGroupCensusCm (Actual)
open NarrowCarrierRankWalkCm (rawBudget)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6800000

structure Plan {N : ℕ} (entry : BitXCode.T) (cap L C rawRoom : ℕ) where
  group : Group N
  ready : Ready entry cap L C group
  raw : rawBudget group.head.request.s.V group.head.request.s.q ≤ rawRoom

variable {N : ℕ} {entry : BitXCode.T} {cap L C rawRoom : ℕ} {bulk : Bool}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (bulk : Bool) :
    List (@Plan N entry cap L C rawRoom) → Reader (List Cell)
  | [] => .done []
  | a::rest => (NarrowOneGroupReaderCm.reader a.ready rh grh bulk).bind fun head=>
    mapped (reader rh grh bulk rest) (fun out=>out++NarrowCensusFieldsCm.archives head)

theorem reached {plans : List (@Plan N entry cap L C rawRoom)} {word tail : List Bool} {w : Stream} {out : List Cell}
    (covered : Draw.Covers w 0 word) (hit : (reader rh grh bulk plans).read word=some (out,tail)) :
    ∃ used wire,word=used++tail ∧ Actual entry bulk cap L C rawRoom rh grh (plans.map Plan.group) out w used wire := by
  induction plans generalizing word tail w out with
  | nil =>
    simp only [reader,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨[],0,rfl,.done w⟩
  | cons a plans ih =>
    simp only [reader,mapped,execute_bind] at hit
    cases one : (NarrowOneGroupReaderCm.reader a.ready rh grh bulk).read word with
    | none => simp [one] at hit
    | some x =>
      obtain ⟨rows,next⟩ := x
      simp only [one,execute_bind] at hit
      cases rest : (reader rh grh bulk plans).read next with
      | none => simp [rest] at hit
      | some y =>
        obtain ⟨new,finish⟩ := y
        simp only [rest,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        obtain ⟨first,last,eq,⟨head⟩⟩ := NarrowOneGroupReaderCm.reached a.ready covered one
        rw [eq] at covered
        have restCovered := (Draw.covers_append.mp covered).2
        have after : Draw.Covers (Fair.drop (first++last).length w) 0 next :=
          (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero,Nat.zero_add] using restCovered)
        obtain ⟨used,wire,eq',ran⟩ := ih after rest
        exact ⟨(first++last)++used,_,by rw [eq,eq']; simp only [List.append_assoc],.next head a.raw ran⟩

theorem mounted {plans : List (@Plan N entry cap L C rawRoom)} {prior out : List Cell}
    {word tail : List Bool} {w : Stream}
    (covered : Draw.Covers w 0 word) (hit : (reader rh grh bulk plans).read word=some (out,tail)) :
    ∃ used work wire,word=used++tail ∧
      (NarrowGroupQueueCm.block entry bulk).Exec
        (NarrowGroupQueueCm.start (requests cap (plans.map Plan.group)) prior)
        (NarrowGroupQueueCm.start [] (out++prior)) used (work+1) ∧ Draw.Covers w 0 used ∧
      work ≤ plans.length*(rawRoom*(NarrowRationalCallbackFareCm.fare entry bulk N L C+2))+wire+
        (NarrowAddressRunsCm.joined (plans.map Plan.group)).length*
          NarrowActualCensusChargesCm.perField cap (NarrowRationalCarrierWidthCm.room N L) L
            (NarrowUniformCarrierFareCm.fare entry N L (NarrowRationalCarrierWidthCm.room N L)) := by
  obtain ⟨used,wire,eq,seen⟩ := reached covered hit
  obtain ⟨work,ran,fair,fit⟩ := NarrowPaidGroupCensusCm.reached (prior:=prior) seen
  exact ⟨used,work,wire,eq,ran,fair,by simpa only [List.length_map] using fit⟩

end NarrowOrderedGroupReaderCm

#print axioms NarrowOrderedGroupReaderCm.reached
#print axioms NarrowOrderedGroupReaderCm.mounted
