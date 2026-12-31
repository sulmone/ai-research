/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidGroupCensusCm
public import Batteries.Tactic.OpenPrivate
public import NarrowCarrierRankWalkCm
import all NarrowCarrierRankWalkCm
import all NarrowCensusStartCm
import all BandCandidateCm

public section

/-! Account for the original group opening, literal field-frame copies
and exact cleanup of the current clipped census. -/
noncomputable section
namespace NarrowGroupWireFareCm

open BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (width)
open NarrowAddressRunsCm (Group requests)
open NarrowCensusFieldMountCm (entries)
open NarrowGroupedStripTranscriptCm (clearCap)
open NarrowCarrierRankWalkCm (header fuel)
open NarrowGroupedStripSpentCm (spare)
open NarrowPaidGroupCensusCm (Read)
open NarrowRationalCarrierWidthCm (room)
open NarrowReachedGroupBillsCm (opening)
open private fuel_num from NarrowCarrierRankWalkCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

@[expose] def inputRoom (L C : ℕ) := L+4*C+2
@[expose] def headerRoom (L C : ℕ) := L+8*C+6
def seedFare (L C : ℕ) :=
  TreeIO.cubic NarrowCensusStartCm.program (40*(inputRoom L C+headerRoom L C)+
    (L+2)^BitYSeed.exp fuel_num.fast+65)

def control (N L C cap groups : ℕ) :=
  6*inputRoom L C+6*(groups*(L+1))+seedFare L C+headerRoom L C+cap*room N L+50

variable {N : ℕ} {entry : T} {cap L C : ℕ} {bulk : Bool} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {g : Group N} {w : Stream} {first last : List Bool} {ys : List (List T)}

theorem cleanup (a : Read entry bulk cap L C rh grh g w first last ys) (pending : List Cell) :
    clearCap g cap a.rational.paid.answers ys pending ≤ headerRoom L C+cap*room N L := by
  let kept := a.rational.paid
  have request : width (Trial.request g.head.ctx g.head.request) ≤ L := by
    rw [a.rational.same]
    exact a.rational.ready.2.1
  have stored := kept.stored
  have m : ∀ x∈entries 0 kept.answers,width x ≤ room N L := by
    intro x member
    rw [←stored] at member
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
    exact NarrowUniformGroupWorkCm.carried a.group r hr
  have count : (entries 0 kept.answers).length ≤ cap :=
    (NarrowActualCensusChargesCm.entries_count 0 kept.answers).trans_le kept.fit
  have bound := (NarrowReachedGroupBillsCm.archive_width _ _ m).trans (Nat.mul_le_mul_right _ count)
  have capSize : (spare cap kept.answers).size ≤ C :=
    (Nat.size_le_size (Nat.sub_le _ _)).trans a.rational.slots
  have rank := Genus.width_num (fuel g.head.request.s)
  have slots := Genus.width_num (spare cap kept.answers)
  have zero : width (num 0)≤1 := by decide
  have headerBound : width (header (Trial.request g.head.ctx g.head.request)
      (fuel g.head.request.s) 0 (spare cap kept.answers)) ≤ headerRoom L C := by
    unfold header headerRoom
    simp only [TreeIO.pair_width]
    have countWidth := a.rational.counts
    omega
  apply (NarrowGroupedStripCleanupCm.cap g cap kept.answers ys pending).trans
  exact Nat.add_le_add headerBound bound

theorem opening_bound (a : Read entry bulk cap L C rh grh g w first last ys) (pending : List Cell) :
    opening g.head.ctx g.head.request cap g.raw (clearCap g cap a.rational.paid.answers ys pending)≤
      control N L C cap g.raw.length := by
  let R := g.head.request
  let req := Trial.request g.head.ctx R
  have request : width req ≤ L := by
    unfold req R
    rw [a.rational.same]
    exact a.rational.ready.2.1
  have sizes := a.rational.ready.2.2.1.1
  have strip : BitYPublic.Floor.Strip.size R.s ≤ L := by change BitYPublic.Floor.Strip.size R.s+_+_+_ ≤ L at sizes; omega
  have headerFit : width (NarrowCensusStartCm.input g.head.ctx R cap) ≤ inputRoom L C := by
    have capWidth := Genus.width_num cap
    have slots := a.rational.slots
    change width (.pair req (num cap)) ≤ _
    rw [TreeIO.pair_width]
    unfold inputRoom
    omega
  have startFit : width (header req 0 (fuel R.s) cap) ≤ headerRoom L C := by
    have zero : width (num 0)≤1 := by decide
    have counter := Genus.width_num (fuel R.s)
    have bound : (fuel R.s).size ≤ C := a.rational.counts
    have capWidth := Genus.width_num cap
    have slots := a.rational.slots
    unfold header headerRoom
    simp only [TreeIO.pair_width]
    omega
  have visits : NarrowCensusStartCm.visits R.s≤(L+2)^BitYSeed.exp fuel_num.fast+25 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right strip 2) _) _
  have seed : TreeIO.bill NarrowCensusStartCm.program (NarrowCensusStartCm.input g.head.ctx R cap)
      (header req 0 (fuel R.s) cap) true (NarrowCensusStartCm.visits R.s) ≤ seedFare L C := by
    unfold seedFare
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    omega
  have fields : ∀ x∈g.raw,width x ≤ L := by
    intro x seen
    rw [←a.templates] at seen
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp seen
    exact f.ready.2.1.trans (a.widths f h).1
  have copies := BitTape.Packing.batch_length id g.raw fields
  have clean := cleanup a pending
  unfold opening control NarrowGroupSliceCm.cost NarrowPaidGroupCm.fare
  simp only [TreeIO.tape_len]
  dsimp only [R,req] at headerFit seed ⊢
  omega

theorem seed_rate {X : ℕ→Type} {L C : Cost X} (l : Rate 0 L) (c : Rate 0 C) :
    Rate 0 (fun N x=>seedFare (L N x) (C N x)) := by
  let k := Rate.c (X:=X)
  have input : Rate 0 (fun N x=>inputRoom (L N x) (C N x)) := (l.add ((k 4).left c)).add (k 2)
  have output : Rate 0 (fun N x=>headerRoom (L N x) (C N x)) := (l.add ((k 8).left c)).add (k 6)
  have gas := ((((k 40).left (input.add output)).add ((l.add (k 2)).pow (BitYSeed.exp fuel_num.fast))).add (k 65))
  simpa only [seedFare,zero_add] using TreeIO.cubic_rate NarrowCensusStartCm.program gas

end NarrowGroupWireFareCm

#print axioms NarrowGroupWireFareCm.cleanup
#print axioms NarrowGroupWireFareCm.opening_bound
#print axioms NarrowGroupWireFareCm.seed_rate
