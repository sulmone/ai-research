/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCarrierRankWalkCm
public import NarrowCensusFieldMountCm
import all NarrowCarrierRankWalkCm
import all NarrowCarrierSweepCm

@[expose] public section

/-! The paid rational census returns the exact remaining physical cap.
Its output archive preserves the reached accepted ranks. -/
noncomputable section
namespace NarrowGroupedStripSpentCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (Transcript storage header packet loop lap live remaining archiveOf allAccepted fuel)

set_option maxRecDepth 28500
set_option maxHeartbeats 4600000

def spare (cap : ℕ) (answers : List (Option (T×T))) := cap-answers.countP Option.isSome

private theorem spare_next (cap : ℕ) (a : Option (T×T)) (rest : List (Option (T×T))) :
    spare cap (a::rest)=spare (remaining a cap) rest := by
  cases a <;> simp [spare,remaining] ; omega

theorem exact {e request : T} {bulk : Bool} {localFare start cap : ℕ}
    {answers : List (Option (T×T))} {coins : List Bool}
    (ran : Transcript e request bulk localFare start cap answers coins) (prior : List Cell) :
    (loop e bulk).Exec (storage (header request start answers.length cap) (answers.length != 0) prior)
      (storage (header request (start+answers.length) 0 (spare cap answers)) false (archiveOf start cap prior answers))
      coins (answers.length*(localFare+2)+1) := by
  suffices all : (lap e bulk).Travel live (storage (header request start answers.length cap) (answers.length != 0) prior)
      (storage (header request (start+answers.length) 0 (spare cap answers)) false (archiveOf start cap prior answers))
      coins (answers.length*(localFare+2)) by
    exact all.exit rfl
  induction ran generalizing prior with
  | done i cap =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,spare,List.countP_nil,Nat.sub_zero,archiveOf]
    exact Draw.Runs.refl _ _
  | @step i cap work answer rest bits later screen paid following ih =>
    obtain ⟨step,ran,bound⟩ := NarrowCarrierRankWalkCm.lap_exec prior screen
    have active : storage (header request i (rest.length+1) cap) true prior live≠[] := by nofun
    have head := (ran.mono (bound.trans paid)).travel (i:=live) active
    have tail := ih (NarrowCarrierRankWalkCm.retainedCells (NarrowCarrierRankWalkCm.kept i answer cap) prior)
    have joined := head.trans tail
    have number : i+1+rest.length=i+(rest.length+1) := by omega
    have cost : localFare+2+rest.length*(localFare+2)=(rest.length+1)*(localFare+2) := by rw [Nat.succ_mul,Nat.add_comm]
    rw [number,cost] at joined
    simpa only [List.length_cons,archiveOf,spare_next,show (rest.length+1 != 0)=true by simp] using joined

theorem completed {N : ℕ} {e ctx : T} {R : Request N} {bulk : Bool} {localFare cap : ℕ}
    {answers : List (Option (T×T))} {coins : List Bool}
    (ran : Transcript e (Trial.request ctx R) bulk localFare 0 cap answers coins)
    (length : answers.length=fuel R.s) (fits : answers.countP Option.isSome≤cap) :
    (loop e bulk).Exec
      (storage (header (Trial.request ctx R) 0 (fuel R.s) cap) (fuel R.s != 0) [])
      (storage (header (Trial.request ctx R) (fuel R.s) 0 (spare cap answers)) false
        (FieldArchiveDecodeCm.archive (NarrowCensusFieldMountCm.entries 0 answers)))
      coins (fuel R.s*(localFare+2)+1) := by
  have run := exact ran []
  rw [NarrowCarrierRankWalkCm.no_truncation fits,NarrowCensusFieldMountCm.exact_archive,List.append_nil,
    length,Nat.zero_add] at run
  exact run

end NarrowGroupedStripSpentCm

#print axioms NarrowGroupedStripSpentCm.completed
