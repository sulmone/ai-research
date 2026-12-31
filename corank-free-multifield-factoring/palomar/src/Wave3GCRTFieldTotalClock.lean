/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTRecoveryResidency
public import Wave3GCRTRecoveryExactClock
public import Batteries.Tactic.OpenPrivate
public import MultiFieldFoldCm

@[expose] public section

noncomputable section

namespace Wave3GCRTFieldTotalClock

open BitTape
open BitTape.Order.Stream (words)
open MainInternalChildLoop (Outcome)
open Wave3GCRTItineraryVolumeClock (rowFee itinerary_exact)
open Wave3GCRTRecoveryExactClock (fieldWork)

set_option maxRecDepth 26000

/-- The unread packet suffix is precisely the original headers and factor
words, with one delimiter per actual packet. -/
theorem stream_length {N : ℕ} (ps : List (MultiFieldFoldCm.Packet N)) :
    (MultiFieldFoldCm.stream ps).length = (ps.map (fun p=>p.prefix.length)).sum +
      (ps.map (fun p=>(words p.factors).length)).sum + ps.length := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    simp only [MultiFieldFoldCm.stream,List.flatMap_cons,List.length_append,
      MultiFieldFoldCm.Packet.entry,CoefficientPrefixCm.encode,List.length_reverse,
      List.length_nil,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem factor_count {N : ℕ} (ps : List (MultiFieldFoldCm.Packet N)) :
    (ps.map (fun p=>p.factors.length+1)).sum=
      (ps.map (fun p=>p.factors.length)).sum+ps.length := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

/-- The reached field continuation is linear in actual serialized row,
header and coefficient volumes and quadratic in total selected atoms
plus actual field count. The fold's clearing pass uses those same words. -/
theorem field_ceiling {N : ℕ} [NeZero N] {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (budget w constant : ℕ) (jobs : List (AlignedItineraryCm.Job N rows reply))
    (privateRoot : ZMod N) (y : Outcome N (ZMod N)) (scratch : ReachedRecoverStageCm.Scratch)
    (priced : ∀ j∈jobs,j.packet.cost budget+MultiFieldFoldCm.advanceCost N+3 ≤
      constant*(j.packet.factors.length+1)^2) :
    fieldWork budget w jobs privateRoot y scratch ≤
      jobs.length*(rowFee w rows.length (Pick.chosen rows (reply.getD [])).length reply+1) +
      21*(rows.map (fun r=>(jobs.map (fun j=>(r.coefficients j.field).length)).sum)).sum +
      14*rows.length*jobs.length +
      3*(jobs.map (fun j=>j.packet.prefix.length)).sum +
      12*(jobs.map (fun j=>(words j.packet.factors).length)).sum +
      constant*((jobs.map (fun j=>j.packet.factors.length)).sum+jobs.length)^2 +
      MultiFieldFactorCm.finishCost privateRoot y +
      CompactFactorReturnCm.price N scratch.index scratch.limit scratch.clock
        (MultiFieldFactorCm.result budget privateRoot y) + 7 := by
  let packets := jobs.reverse.map AlignedItineraryCm.Job.packet
  have perPacket : ∀ p∈packets,p.cost budget+MultiFieldFoldCm.advanceCost N+3 ≤
      constant*(p.factors.length+1)^2 := by
    intro p member
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp member
    exact priced j (List.mem_reverse.mp h)
  have fold := Wave3GCRTRecoveryPacketClock.actual_fold_ceiling budget constant packets perPacket
  have sum_eq (f : MultiFieldFoldCm.Packet N → ℕ) :
      (packets.map f).sum=(jobs.map (fun j=>f j.packet)).sum := by
    rw [show packets.map f=(jobs.map (fun j=>f j.packet)).reverse by simp [packets], List.sum_reverse]
  rw [stream_length, factor_count, sum_eq, sum_eq, sum_eq, show packets.length=jobs.length by simp [packets]] at fold
  dsimp only [packets] at fold
  have itinerary := itinerary_exact jobs w
  rw [Wave3GCRTRecoveryResidency.actual_view_volume] at itinerary
  unfold fieldWork
  dsimp only
  simp only [Nat.mul_assoc] at itinerary
  rw [itinerary]
  simp only [Nat.mul_add, Nat.mul_assoc] at itinerary ⊢
  omega

end Wave3GCRTFieldTotalClock

#print axioms Wave3GCRTFieldTotalClock.stream_length
#print axioms Wave3GCRTFieldTotalClock.field_ceiling
