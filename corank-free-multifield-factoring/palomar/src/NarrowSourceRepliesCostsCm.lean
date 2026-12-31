/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceRepliesCm

@[expose] public section

/-! The native regrouping charge is linear in source labels and in the
number of small source/bulk pairing calls. -/
noncomputable section
namespace NarrowSourceRepliesCostsCm

open BitTape
open BulkMarkedRadixCm (Entry keys)
open BandShellRequestsCm (Request labels)
open NarrowSourceRepliesCm (Item localReplies exactHits fee)
open NarrowSourceRepliesFencesCm (lastTicket span)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

theorem local_count (w : ℕ) (es : List Entry) (i : ℕ) (r : Request) :
    (localReplies w es i r).length≤(labels r).length := by
  unfold localReplies SparseSequentialJoin.attach
  exact (List.length_filterMap_le _ _).trans (by simp [keys])

theorem tickets {w i : ℕ} {es : List Entry} {items : List Item}
    (actual : exactHits w es i items) :
    (items.map Item.tickets).sum ≤ span (items.map Item.source) := by
  induction items generalizing i with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have head : r.tickets≤(labels r.source).length := by
      rw [actual.1]
      exact local_count w es i r.source
    have tail := ih (i:=lastTicket i r.source) actual.2.2.2
    simpa only [span,List.map_cons,List.sum_cons] using Nat.add_le_add head tail

theorem linear {w b i cap : ℕ} {es : List Entry} {items : List Item}
    (actual : exactHits w es i items)
    (pairing : ∀ s∈items,NarrowSourceRepliesPairCm.fee w s.source.archive.tree
      (s.bulk.map BandArchiveRationalParityCm.Archive.tree)≤cap) :
    fee w b items ≤ span (items.map Item.source)*(5*w+2*b+30)+
      items.length*(3*w+13+cap)+1 := by
  have rowCharge (s : Item) (m : s∈items) :
      s.fee w b+2 ≤ s.tickets*(5*w+2*b+30)+(3*w+13+cap) := by
    have paidRow := pairing s m
    unfold Item.fee BulkMatchedSelectCm.fee BulkMatchedSelectCm.charge
    omega
  have split (rs : List Item) (h : ∀ s∈rs,s.fee w b+2 ≤ s.tickets*(5*w+2*b+30)+(3*w+13+cap)) :
      (rs.map (Item.fee w b)).sum+2*rs.length≤
        (rs.map Item.tickets).sum*(5*w+2*b+30)+rs.length*(3*w+13+cap) := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have first := h r List.mem_cons_self
      have rest := ih (fun s m=>h s (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add 2,Nat.mul_one,one_mul]
      omega
  have perLabels := Nat.mul_le_mul_right (5*w+2*b+30) (tickets actual)
  have paid := split items rowCharge
  unfold fee
  omega

end NarrowSourceRepliesCostsCm

#print axioms NarrowSourceRepliesCostsCm.linear
