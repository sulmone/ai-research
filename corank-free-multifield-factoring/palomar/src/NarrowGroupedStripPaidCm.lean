/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidGroupCm
public import NarrowGroupedStripSpentCm
public import Batteries.Tactic.OpenPrivate
import all NarrowPaidGroupCm

@[expose] public section

/-! Replay a reached paid group with its exact remaining counter.
The physical block and its tape ports are unchanged. -/
noncomputable section
namespace NarrowGroupedStripPaidCm

open BitTape BitXCode BitTape.Packing
open TreeIO (state tape)
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (fuel header storage)
open NarrowCensusFieldMountCm (entries)
open NarrowCensusFieldsCm (idle archives)
open NarrowPaidGroupCm (block initial fare)
open private init initPort census censusPort from NarrowPaidGroupCm

set_option maxRecDepth 32500
set_option maxHeartbeats 4400000

theorem reached {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap localFare : ℕ}
    {answers : List (Option (T×T))} {first last : List Bool} {w : Stream}
    {fields : List T} {groups : List (List T)} {work : ℕ} (prior : List Cell)
    (transcript : NarrowCarrierRankWalkCm.Transcript entry (Trial.request ctx R) bulk localFare 0 cap answers first)
    (length : answers.length=fuel R.s) (fit : answers.countP Option.isSome≤cap)
    (covered : Draw.Covers w 0 first)
    (screen : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry) (entries 0 answers)
      fields groups (Fair.drop first.length w) last work) :
    let spare := NarrowGroupedStripSpentCm.spare cap answers
    let kept := FieldArchiveDecodeCm.archive (entries 0 answers)
      let done := storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false kept
      (NarrowPaidGroupCm.block entry bulk).Exec (initial ctx R cap (batch id fields) prior)
        (idle done [] (archives groups++prior)) (first++last)
        (fare ctx R cap (fuel R.s*(localFare+2)) work) ∧ Draw.Covers w 0 (first++last) := by
  have scanned := NarrowGroupedStripSpentCm.completed transcript length fit
  let spare := NarrowGroupedStripSpentCm.spare cap answers
  let kept := FieldArchiveDecodeCm.archive (entries 0 answers)
  let old := storage (header (Trial.request ctx R) 0 (fuel R.s) cap) true []
  let done := storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false kept
  let ready := idle old (batch id fields) prior
  let settled := idle done (batch id fields) prior
  have fuelReady := init.subrun (NarrowCensusStartCm.reached ctx R cap)
    (m:=initial ctx R cap (batch id fields) prior) (s:=ready)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (((i|(i|i))|_)|_) off
      · have bad := off.symm.trans (init.forward i (initPort i) rfl)
        cases bad
      · rfl
      · rfl
      · rfl
      · rfl)
  have head := census.drawRun scanned (m:=ready) (s:=settled)
    (by intro i; rw [show (fuel R.s != 0)=true from NarrowCensusStartCm.active R.s];rfl)
    (fun _=>rfl) (by
      rintro ((i|_)|_) off
      · have bad := off.symm.trans (census.forward i (censusPort i) rfl)
        cases bad
      · rfl
      · rfl)
  obtain ⟨tail,fair⟩ := NarrowCensusFieldsCm.reached done rfl prior screen
  have later : Draw.Covers w (0+first.length) last := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fair)
  exact ⟨by simpa only [NarrowPaidGroupCm.block,fare,List.nil_append,Nat.add_assoc] using
    (fuelReady.draw.seq head).seq tail,Draw.covers_append.mpr ⟨covered,later⟩⟩


end NarrowGroupedStripPaidCm

#print axioms NarrowGroupedStripPaidCm.reached
