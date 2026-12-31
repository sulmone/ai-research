/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedExpandedFieldCm

@[expose] public section

/-! A successful physical itinerary squares to the incoming square
times the exact signed field atoms of the same selected rows. -/
noncomputable section
namespace SignedFieldItinerarySquareCm

open BitTape
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedFieldPacketCm (occurrences unitTerm)
open Wave3GCRTFieldPacketLink (atAtom packetValue every_packet_returns)
open SelectedExpandedFieldCm (SignedRow selected)

set_option maxHeartbeats 1100000
set_option maxRecDepth 29000

theorem reached {N : ℕ} [NeZero N] {aligned : List MultiFieldAlignmentCm.Row}
    {reply : Pick.Answer} (budget : ℕ) (jobs : List (AlignedItineraryCm.Job N aligned reply))
    (rows : List SignedRow) (point : AlignedItineraryCm.Job N aligned reply → ZMod N)
    (read : AlignedItineraryCm.Job N aligned reply → StampedAtom → (ZMod N)ˣ)
    (incoming recovered : ZMod N)
    (fold : MultiFieldFoldCm.outcome budget (jobs.map (·.packet)) incoming = .row recovered)
    (linked : ∀ j ∈ jobs, ExpandedSignedFieldPacketCm.Link j.packet (point j) (selected rows j.field reply))
    (coherent : ∀ j ∈ jobs, ∀ atom ∈ occurrences (selected rows j.field reply),
      (read j atom.1 : ZMod N) = atAtom (point j) atom.1.atom) :
    recovered^2 = incoming^2 *
      (jobs.map (fun j => (((selected rows j.field reply).map (unitTerm (read j))).prod : (ZMod N)ˣ).val)).prod := by
  have square := Wave3GCRTRecoveredSquare.outcome_atoms_square budget _ incoming recovered fold
  change recovered^2 = incoming^2 * (((jobs.map (·.packet)).map packetValue).prod) at square
  rw [square, List.map_map]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro j mem
  have packet := every_packet_returns budget _ incoming recovered fold j.packet (List.mem_map_of_mem mem)
  obtain ⟨b, hit⟩ := packet
  exact ExpandedSignedFieldPacketCm.value_at_root (linked j mem) (read j) (coherent j mem) budget b hit

end SignedFieldItinerarySquareCm

#print axioms SignedFieldItinerarySquareCm.reached
