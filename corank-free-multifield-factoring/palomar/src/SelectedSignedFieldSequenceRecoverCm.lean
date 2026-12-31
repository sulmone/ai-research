/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedSignedFieldSequenceCm
public import SignedFieldItinerarySquareCm

public section

/-! The selected signed field packet sequence feeds the actual
Hensel/GCD fold. A successful fold has the signed square of precisely
the selected atoms at its reached field points. -/
noncomputable section
namespace SelectedSignedFieldSequenceRecoverCm

open BitTape BitTape.Order BitTape.PreHit.Main
open BitTape.Pick.Scalar (num)
open SelectedSignedFieldPacketCm (Recipe)
open SelectedExpandedFieldCm (SignedRow selected)
open ExpandedSignedFieldPacketCm (occurrences unitTerm)
open PhysicalSignedPeelingCm (StampedAtom)
open Wave3GCRTFieldPacketLink (atAtom packetValue every_packet_returns)
open ExpandedRadixRecoveryCm (injection sub overlay_at)
open scoped Classical

set_option maxHeartbeats 1300000
set_option maxRecDepth 29000

abbrev Itinerary := SelectedSignedFieldSequenceCm.Tape
abbrev Factor := MultiFieldFactorCm.Tape
abbrev Tape := Itinerary ⊕ Factor

@[expose] def bank (i : Store Itinerary Cell) (f : Store Factor Cell) : Store Tape Cell := Sum.elim i f

private def itineraryLink := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)

@[expose] def source : Factor := .inl (.inl .src)
@[expose] def factorAt : Tape := .inr MultiFieldFactorCm.factorSlot
@[expose] def statusAt : Tape := .inr (.inr .status)

private def factorPort (i : Factor) : Tape :=
  if i = source then .inl SelectedSignedFieldSequenceCm.packetAt else .inr i

private def factorLink := injection factorPort (by
  intro i j h
  by_cases a : i = source <;> by_cases b : j = source <;> simp_all [factorPort])

def block (loader : Block Itinerary) := (itineraryLink.subcall (SelectedSignedFieldSequenceCm.block loader)).seq
  (factorLink.subcall MultiFieldFactorCm.block)

@[expose] def parked {N : ℕ} (rational a : ZMod N) : Store Factor Cell :=
  MultiFieldFactorCm.bank (MultiFieldFoldCm.start [] a) (num N.size rational.val) [] []

theorem reached_square {N : ℕ} [NeZero N] (A : ℕ) (recipes : List (Recipe N))
    (rows : List SignedRow) (reply : Pick.Answer) (point : Recipe N → ZMod N)
    (read : Recipe N → StampedAtom → (ZMod N)ˣ) (incoming recovered : ZMod N)
    (fold : MultiFieldFoldCm.outcome A (SelectedSignedFieldSequenceCm.packets recipes rows reply)
      incoming = .row recovered)
    (linked : ∀ recipe ∈ recipes, ExpandedSignedFieldPacketCm.Link (recipe.packet rows reply)
      (point recipe) (selected rows recipe.field reply))
    (coherent : ∀ recipe ∈ recipes, ∀ o ∈ occurrences (selected rows recipe.field reply),
      (read recipe o.1 : ZMod N) = atAtom (point recipe) o.1.atom) :
    recovered^2 = incoming^2 *
      (recipes.reverse.map (fun r => ((((selected rows r.field reply).map (unitTerm (read r))).prod :
        (ZMod N)ˣ) : ZMod N))).prod := by
  let packets := SelectedSignedFieldSequenceCm.packets recipes rows reply
  have square := Wave3GCRTRecoveredSquare.outcome_atoms_square A packets incoming recovered fold
  change recovered^2 = incoming^2 * (packets.map packetValue).prod at square
  rw [square]
  congr 1
  apply congrArg List.prod
  unfold packets SelectedSignedFieldSequenceCm.packets
  rw [List.map_map]
  apply List.map_congr_left
  intro recipe mem
  have contains : recipe.packet rows reply ∈ packets := List.mem_map_of_mem mem
  obtain ⟨b, hit⟩ := every_packet_returns A packets incoming recovered fold _ contains
  have original := List.mem_reverse.mp mem
  exact ExpandedSignedFieldPacketCm.value_at_root (linked recipe original) (read recipe)
    (coherent recipe original) A b hit

theorem exec {N : ℕ} [NeZero N] {initial reached : Store Itinerary Cell} {assembly : ℕ}
    {loader : Block Itinerary} {recipes : List (Recipe N)} {rows : List SignedRow} {A w : ℕ}
    {reply : Pick.Answer}
    (schedule : SelectedSignedFieldSequenceCm.Schedule loader rows A w reply recipes initial reached [] assembly)
    (rational incoming : ZMod N) (big : 1 < N) :
    let packets := SelectedSignedFieldSequenceCm.packets recipes rows reply
    let y := MultiFieldFoldCm.outcome A packets incoming
    ∃ carry final, (block loader).Exec (bank initial (parked rational incoming)) final
      (assembly+1+(MultiFieldFoldCm.bill A packets + 1 + MultiFieldFactorCm.finishCost rational y)) ∧
      final factorAt = MultiFieldFactorCm.output A rational carry y MultiFieldFactorCm.factorSlot ∧
      final statusAt = MultiFieldFactorCm.output A rational carry y (.inr .status) ∧
      ∀ d, MultiFieldFactorCm.result A rational y = some d → BitXHeap.Safe N d := by
  intro packets y
  obtain ⟨assembled, output⟩ := SelectedSignedFieldSequenceCm.exec schedule
  have packetTape : reached SelectedSignedFieldSequenceCm.packetAt = MultiFieldFoldCm.stream packets := by
    simpa only [List.append_nil] using output
  let first := bank initial (parked rational incoming)
  let ready := bank reached (parked rational incoming)
  have one := itineraryLink.subrun assembled (m := first) (s := ready) (fun _ => rfl) (fun _ => rfl) (by
    rintro (i|i) h
    · have published := itineraryLink.forward i (.inl i) rfl
      rw [published] at h
      cases h
    · rfl)
  obtain ⟨carry, run⟩ := MultiFieldFactorCm.exec A packets rational incoming big
  have two := sub factorLink factorPort (fun _ => rfl) (m := ready) run (by
    intro i
    by_cases atSource : i = source
    · subst i
      rw [factorPort, ite_eq_left rfl]
      exact packetTape.symm
    · rw [factorPort, ite_eq_right atSource]
      rcases i with ((i|i)|i)
      · cases i <;> first | rfl | exact (atSource rfl).elim
      · cases i <;> rfl
      · cases i <;> rfl)
  refine ⟨carry, _, one.seq two, ?_, ?_, fun d => MultiFieldFactorCm.safe A rational y d⟩
  · exact overlay_at factorLink _ _ (i := MultiFieldFactorCm.factorSlot)
      (by simp [factorLink, injection, factorPort, source, factorAt, MultiFieldFactorCm.factorSlot])
  · exact overlay_at factorLink _ _ (i := .inr .status)
      (by simp [factorLink, injection, factorPort, source, statusAt])

end SelectedSignedFieldSequenceRecoverCm

#print axioms SelectedSignedFieldSequenceRecoverCm.reached_square
#print axioms SelectedSignedFieldSequenceRecoverCm.exec
