/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusStartCm
public import NarrowCensusFieldsScreenCm
import all NarrowCarrierRankWalkCm
import all ReachedBandCarrierScreenCm
import all NarrowCensusStartCm
import all NarrowCensusFieldsCm

public section

/-! Start a capped rational census from the actual group request.
Replay its accepted rank tape across all fields in that group. -/
noncomputable section
namespace NarrowPaidGroupCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowCarrierRankWalkCm (fuel header storage)
open BitYSource.Rank (Request)
open NarrowCensusFieldMountCm (entries exact_archive)
open NarrowCensusFieldsCm (Tape idle archives)

set_option maxRecDepth 34000
set_option maxHeartbeats 5300000

private def censusPort (i : NarrowCarrierRankWalkCm.Tape) : Tape := .inl (.inl i)
private def initPort (i : Pair.Port) : Tape := censusPort (.inl i)

private def init := injection initPort (fun _ _ h=>Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
private def census := injection censusPort (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))

def block (entry : T) (bulk : Bool) :=
  ((init.subcall NarrowCensusStartCm.block).draw.seq (census.drawSub (NarrowCarrierRankWalkCm.loop entry bulk))).seq
    (NarrowCensusFieldsCm.block (ReachedBandCarrierScreenCm.block entry))

@[expose] def initial {N : ℕ} (ctx : T) (R : Request N) (cap : ℕ) (fields prior : List Cell) : Store Tape Cell :=
  idle (NarrowCarrierRankWalkCm.bank (TreeIO.state (NarrowCensusStartCm.input ctx R cap) true) (fun _=>[]) [])
    fields prior

@[expose] def fare {N : ℕ} (ctx : T) (R : Request N) (cap scanWork fieldWork : ℕ) :=
  TreeIO.bill NarrowCensusStartCm.program (NarrowCensusStartCm.input ctx R cap)
    (header (Trial.request ctx R) 0 (fuel R.s) cap) true (NarrowCensusStartCm.visits R.s)+1+
    (scanWork+1)+1+(fieldWork+1)

theorem reached {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap localFare : ℕ}
    {answers : List (Option (T×T))} {first last : List Bool} {w : Stream}
    {fields : List T} {groups : List (List T)} {work : ℕ} (prior : List Cell)
    (transcript : NarrowCarrierRankWalkCm.Transcript entry (Trial.request ctx R) bulk localFare 0 cap answers first)
    (length : answers.length=fuel R.s) (fit : answers.countP Option.isSome≤cap)
    (covered : Draw.Covers w 0 first)
    (screen : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry) (entries 0 answers)
      fields groups (Fair.drop first.length w) last work) :
    ∃ spare, let kept := FieldArchiveDecodeCm.archive (entries 0 answers)
      let done := storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false kept
      (block entry bulk).Exec (initial ctx R cap (batch id fields) prior)
        (idle done [] (archives groups++prior)) (first++last)
        (fare ctx R cap (fuel R.s*(localFare+2)) work) ∧ Draw.Covers w 0 (first++last) := by
  obtain ⟨spare,scanned⟩ := NarrowCarrierRankWalkCm.complete_census transcript length fit
  rw [exact_archive,List.append_nil] at scanned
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
  exact ⟨spare,by simpa only [block,fare,List.nil_append,Nat.add_assoc] using
    (fuelReady.draw.seq head).seq tail,Draw.covers_append.mpr ⟨covered,later⟩⟩

end NarrowPaidGroupCm

#print axioms NarrowPaidGroupCm.reached
