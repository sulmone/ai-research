/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripTranscriptCm
public import Batteries.Tactic.OpenPrivate
public import NarrowGroupQueueCm
import all NarrowCensusFieldMountCm
import all NarrowCensusFieldsCm

@[expose] public section

/-! Only the census header and current rational census archive can
contribute to group cleanup. Neither the pending queue nor the
retained output archive is charged. -/
noncomputable section
namespace NarrowGroupedStripCleanupCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width tape)
open NarrowAddressRunsCm (Group)
open NarrowGroupedStripSpentCm (spare)
open NarrowCensusFieldMountCm (entries)
open NarrowCarrierRankWalkCm (header fuel storage)
open NarrowGroupQueueCm (workStore preserve)
open private blankFrames from NarrowCensusFieldMountCm

set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def envelope {N : ℕ} (g : Group N) (cap : ℕ) (answers : List (Option (T×T))) :=
  width (header (Trial.request g.head.ctx g.head.request) (fuel g.head.request.s) 0 (spare cap answers))+
    (FieldArchiveDecodeCm.archive (entries 0 answers)).length

theorem local_length {N : ℕ} (g : Group N) (cap : ℕ) (answers : List (Option (T×T)))
    (ys : List (List T)) (pending prior : List Cell) (i : NarrowGroupQueueCm.Tape)
    (off : preserve i=false) :
    (workStore g (spare cap answers) answers ys pending prior i).length≤envelope g cap answers := by
  rw [NarrowGroupedStripQueueCm.scratch_only g _ answers ys pending prior i off]
  rcases i with (i|((c|(k|(p|b)))|u))
  · cases i
    · have impossible : preserve NarrowGroupQueueCm.more=false := off
      simp [preserve] at impossible
    all_goals exact Nat.zero_le _
  · rcases c with (j|(q|v))
    · cases j
      · change (tape (header (Trial.request g.head.ctx g.head.request) (fuel g.head.request.s) 0 (spare cap answers))).length≤_
        rw [TreeIO.tape_len]
        exact Nat.le_add_right _ _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_add_left _ _
  · cases k <;> exact Nat.zero_le _
  · cases p <;> try exact Nat.zero_le _
    have impossible : preserve NarrowGroupQueueCm.output=false := off
    simp [preserve] at impossible
  · cases b <;> exact Nat.zero_le _
  · exact Nat.zero_le _

theorem cap {N : ℕ} (g : Group N) (cap : ℕ) (answers : List (Option (T×T))) (ys : List (List T))
    (pending : List Cell) : NarrowGroupedStripTranscriptCm.clearCap g cap answers ys pending≤envelope g cap answers := by
  unfold NarrowGroupedStripTranscriptCm.clearCap
  apply Finset.sup_le
  intro i _
  cases off : preserve i
  · simpa only [off,Bool.false_eq_true,ite_false] using local_length g cap answers ys pending [] i off
  · simp only [ite_true,Nat.zero_le]

end NarrowGroupedStripCleanupCm

#print axioms NarrowGroupedStripCleanupCm.cap
