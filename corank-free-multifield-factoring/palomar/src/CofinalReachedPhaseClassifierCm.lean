/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TaggedBoundedPhaseCm
public import ReachedNarrowDriverCm
public import ReachedBandPrivateDriverCm
public import PrivateMixedErasureDriverCm
public import PrivateMixedDriverTailCm
import all ReachedBandPrivateDriverCm
import all ReachedNarrowDriverCm

public section

/-! Resolve the late timeout phase from the reached control, and decode
completed failures from the actual narrow and recovery status cell. -/
noncomputable section
namespace CofinalReachedPhaseClassifierCm

open BitTape BitXCode
open BatchStageTraceCm (Phase)

set_option maxRecDepth 40000
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 155000

/-- A machine sequence retains the exact two program counters. -/
@[expose] def sequence {I : Type} {p q : Draw.Block I} (left : p.PC→Phase) (right : q.PC→Phase) :
    (p.seq q).PC→Phase := Sum.elim left right

/-- The dispatch tick belongs to the stage whose guard is being read. -/
@[expose] def branch {Q R : Type} (dispatch : Phase) (left : Q→Phase) (right : R→Phase) :
    Draw.Choice.PC Q R→Phase
  | some (some (.inl q))=>left q
  | some (some (.inr r))=>right r
  | _=>dispatch

/-- Only the reached recovery branch has reconstruction control.
Quota checks and canonical sparse-reply checks are sparse work. -/
def recoveryActive : PrivateMixedDriverTailCm.fixedBlock.PC→Phase
  | .inr (some (some (.inl (some (some (.inl _))))))=>.reconstruction
  | _=>.sparse

def erasureActive : PrivateMixedErasureDriverCm.fixedBlock.PC→Phase
  | .inl _=>.sparse
  | .inr q=>recoveryActive q

def afterBandActive : ReachedBandPrivateDriverCm.fixedBlock.PC→Phase :=
  branch .auxiliary erasureActive (fun _=>.auxiliary)

def narrowActive : ReachedNarrowDriverCm.fixedBlock.PC→Phase :=
  branch .auxiliary (fun pc=>match pc with
    | .inl _=>.auxiliary
    | .inr q=>afterBandActive q) afterBandActive

@[expose] def tailRead (onEmpty : Phase) (tag : Option Cell) : Phase :=
  match tag with
  | some (.bit false)=>.auxiliary
  | some .mark=>.sparse
  | some .sep=>.sparse
  | some .last=>.reconstruction
  | _=>onEmpty

@[expose] def rejected (onEmpty : Phase) (v : View ReachedBandPrivateDriverCm.Tape Cell) : Phase :=
  tailRead onEmpty (v ReachedBandPrivateDriverCm.tagAt)

theorem later_miss (onEmpty : Phase) (s : Store ReachedBandPrivateDriverCm.Tape Cell)
    (tag : s ReachedBandPrivateDriverCm.tagAt=[.bit false]) : rejected onEmpty (peek s)=.auxiliary := by
  simp [rejected,peek,tag,tailRead]

theorem short (onEmpty : Phase) (s : Store ReachedBandPrivateDriverCm.Tape Cell)
    (tag : s ReachedBandPrivateDriverCm.tagAt=[PrivateMixedDriverTailCm.Exit.short.tag]) :
    rejected onEmpty (peek s)=.sparse := by
  simp [rejected,peek,tag,tailRead,PrivateMixedDriverTailCm.Exit.tag]

theorem sparse_failed (onEmpty : Phase) (s : Store ReachedBandPrivateDriverCm.Tape Cell)
    (tag : s ReachedBandPrivateDriverCm.tagAt=[PrivateMixedDriverTailCm.Exit.sparseFailed.tag]) :
    rejected onEmpty (peek s)=.sparse := by
  simp [rejected,peek,tag,tailRead,PrivateMixedDriverTailCm.Exit.tag]

theorem recovery_finished (onEmpty : Phase) (s : Store ReachedBandPrivateDriverCm.Tape Cell)
    (answer : Option ℕ)
    (tag : s ReachedBandPrivateDriverCm.tagAt=[(PrivateMixedDriverTailCm.Exit.recovered answer).tag]) :
    rejected onEmpty (peek s)=.reconstruction := by
  simp [rejected,peek,tag,tailRead,PrivateMixedDriverTailCm.Exit.tag]

/-- Once the whole driver supplies the enclosing PC cases and actual
status-head routing, the stamped classifier has literal completed agreement. -/
@[expose] def tags (C : BoundedBatchCm.Checked) (active : C.raw.PC→Phase)
    (read : View (BoundedBatchCm.Internal C.raw) Cell→Phase) : BoundedPhaseLawCm.Tags C :=
  ⟨active,fun m=>read (peek m)⟩

theorem exact_completed (C : BoundedBatchCm.Checked) (active : C.raw.PC→Phase)
    (read : View (BoundedBatchCm.Internal C.raw) Cell→Phase) :
    TaggedBoundedPhaseCm.agreesAtDone C (tags C active read) (TaggedBoundedPhaseCm.completedReader C read) := by
  apply TaggedBoundedPhaseCm.completed_agrees C (tags C active read) read
  intros
  rfl

end CofinalReachedPhaseClassifierCm

#print axioms CofinalReachedPhaseClassifierCm.later_miss
#print axioms CofinalReachedPhaseClassifierCm.sparse_failed
#print axioms CofinalReachedPhaseClassifierCm.recovery_finished
#print axioms CofinalReachedPhaseClassifierCm.exact_completed
