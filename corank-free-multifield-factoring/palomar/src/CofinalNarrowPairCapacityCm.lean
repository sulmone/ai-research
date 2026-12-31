/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNarrowHistoryOrdinalCm
public import CofinalStockTicketCapacityCm

@[expose] public section

/-! Count the successful native narrow pairs by their actual target
keys. The descending disjoint band intervals preserve uniqueness. -/
noncomputable section
namespace CofinalNarrowPairCapacityCm

open BitTape Filter
open CorrectedRuntimeBandQueueCm (Job)
open ReachedNarrowPairRuleFramesCm (Pair)
open ReachedNarrowCRTCommitRulesCm (Selected)
open CofinalNativeCommitOrdinalCm (selected_target)
open BandDemandTargetMountCm (keys key_order)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7800000

def parents (pairs : List Pair) := pairs.map (fun p=>p.source.parent)

theorem retained_sublist {items : List NarrowSourceRepliesCm.Item} (selected : List (Selected items))
    (targets : List ℕ) (ordered : (selected.map Selected.target).Sublist targets) :
    (parents (selected.map Selected.archives)).Sublist targets := by
  have same : parents (selected.map Selected.archives)=selected.map Selected.target := by
    rw [parents,List.map_map]
    apply List.map_congr_left
    intro item _
    exact selected_target item
  rw [same]
  exact ordered

structure InBand (j : Job) (pairs : List Pair) : Prop where
  unique : (parents pairs).Nodup
  interval : ∀ p∈parents pairs,j.lower<p ∧ p≤j.upper

theorem one_band {items : List NarrowSourceRepliesCm.Item} (selected : List (Selected items))
    (j : Job) (requests : List (List ℕ)) (ordered : (selected.map Selected.target).Sublist (keys requests))
    (inside : ∀ p∈keys requests,j.lower<p ∧ p≤j.upper) : InBand j (selected.map Selected.archives) := by
  have small := retained_sublist selected (keys requests) ordered
  have unique : (keys requests).Nodup := (key_order requests).imp Nat.ne_of_lt
  exact ⟨List.Nodup.sublist small unique,fun p h=>inside p (small.subset h)⟩

/-- Use the reached numerical ladder, with one actual batch at each
job in descending order. -/
inductive Scheduled (base : ℕ) : ℕ→List Job→List Pair→Prop
  | done : Scheduled base base [] []
  | next {top : ℕ} {j : Job} {jobs : List Job} {head tail : List Pair}
      (upper : j.upper=top) (ordered : j.lower≤j.upper)
      (actual : InBand j head) (rest : Scheduled base j.lower jobs tail) :
      Scheduled base top (j::jobs) (head++tail)

theorem distinct {base top : ℕ} {jobs : List Job} {pairs : List Pair} (s : Scheduled base top jobs pairs) :
    (parents pairs).Nodup ∧ ∀ p∈parents pairs,0<p ∧ p≤top := by
  induction s with
  | done=>simp [parents]
  | @next top j jobs head tail upper ordered actual rest ih=>
    have split : parents (head++tail)=parents head++parents tail := List.map_append
    rw [split]
    constructor
    · rw [List.nodup_append]
      refine ⟨actual.unique,ih.1,?_⟩
      intro p hp q hq same
      have first := (actual.interval p hp).1
      have later := (ih.2 q hq).2
      omega
    · intro p hp
      rcases List.mem_append.mp hp with inHead|inTail
      · have bounds := actual.interval p inHead
        exact ⟨(Nat.zero_le _).trans_lt bounds.1,bounds.2.trans_eq upper⟩
      · have bounds := ih.2 p inTail
        exact ⟨bounds.1,bounds.2.trans (ordered.trans_eq upper)⟩

theorem count {base top : ℕ} {jobs : List Job} {pairs : List Pair} (s : Scheduled base top jobs pairs) :
    pairs.length≤top := by
  obtain ⟨unique,range⟩ := distinct s
  have subset : (parents pairs).toFinset⊆Finset.Icc 1 top := by
    intro p h
    have bound := range p (List.mem_toFinset.mp h)
    exact Finset.mem_Icc.mpr ⟨bound.1,bound.2⟩
  have cards := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique, Nat.card_Icc, Nat.add_sub_cancel, parents, List.length_map] at cards
  exact cards

theorem wide_disjoint {N base top : ℕ} {jobs : List Job} {pairs : List Pair}
    (run : Scheduled base top jobs pairs) (room : top≤N)
    (slot : ℕ) (present : slot<2*pairs.length) : base+slot<WideAuxJobInputCm.origin base N := by
  have paid := (count run).trans room
  unfold WideAuxJobInputCm.origin
  omega

end CofinalNarrowPairCapacityCm

#print axioms CofinalNarrowPairCapacityCm.retained_sublist
#print axioms CofinalNarrowPairCapacityCm.count
