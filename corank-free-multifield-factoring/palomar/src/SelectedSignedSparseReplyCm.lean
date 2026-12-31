/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedSignedFieldPacketCm
public import ReachedExpandedRadixCm
import all LedgerSelectedRowsCm
import all PrivateRadixCompletionCm

public section

/-! Supply the selected field compiler with the validated reply and
status from the reached expanded solver, preserving both resident cells
for the remaining field jobs. -/
noncomputable section
namespace SelectedSignedSparseReplyCm

open BitTape BitTape.PreHit.Main
open ExpandedRadixRecoveryCm (injection)
open SelectedExpandedFieldCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)
open scoped Classical

set_option maxHeartbeats 1100000
set_option maxRecDepth 29000

abbrev Sparse := ExpandedSparseCm.Tape
abbrev Field := SelectedSignedFieldPacketCm.Tape
abbrev Tape := Sparse ⊕ Field

@[expose] def bank (s : Store Sparse Cell) (f : Store Field Cell) : Store Tape Cell := Sum.elim s f

@[expose] def answer : Field := .inl (.inl (some .answer))
@[expose] def status : Field := .inl (.inl (some .status))

private theorem separate : answer ≠ status := by nofun

@[expose] def parked (s : Store Field Cell) : Store Field Cell :=
  fun i => if i = answer ∨ i = status then [] else s i

private def beforeStatus (s : Store Field Cell) : Store Field Cell :=
  fun i => if i = status then [] else s i

private def copyAnswer := Block.copy (.inl ReachedExpandedRadixCm.answerAt : Tape) (.inr answer)
  Sum.inl_ne_inr
private def copyStatus := Block.copy (.inl ReachedExpandedRadixCm.statusAt : Tape) (.inr status)
  Sum.inl_ne_inr
private def fieldLink := injection (J := Tape) Sum.inr (fun _ _ => Sum.inr.inj)

def prepare := copyAnswer.seq copyStatus
def block := prepare.seq (fieldLink.subcall SelectedSignedFieldPacketCm.block)

@[expose] def copyCost (s : Store Sparse Cell) :=
  3*(s ReachedExpandedRadixCm.answerAt).length+4+1+
    (3*(s ReachedExpandedRadixCm.statusAt).length+4)

theorem prepare_exec (s : Store Sparse Cell) (f : Store Field Cell)
    (a : f answer = s ReachedExpandedRadixCm.answerAt)
    (b : f status = s ReachedExpandedRadixCm.statusAt) :
    prepare.Exec (bank s (parked f)) (bank s f) (copyCost s) := by
  have copied := Block.copy_exec (.inl ReachedExpandedRadixCm.answerAt : Tape) (.inr answer)
    Sum.inl_ne_inr (m := bank s (parked f)) (s := bank s (beforeStatus f))
    rfl (by simp [bank, parked]) (by simpa only [bank, Sum.elim_inl, Sum.elim_inr, beforeStatus, ite_eq_right separate] using a)
    (by
      rintro (i|i) h
      · rfl
      · have off : i ≠ answer := fun e => h (congrArg Sum.inr e)
        by_cases atStatus : i = status
        · simp [bank, parked, beforeStatus, atStatus]
        · simp [bank, parked, beforeStatus, off, atStatus])
  have flag := Block.copy_exec (.inl ReachedExpandedRadixCm.statusAt : Tape) (.inr status)
    Sum.inl_ne_inr (m := bank s (beforeStatus f)) (s := bank s f)
    rfl (by simp [bank, beforeStatus]) b (by
      rintro (i|i) h
      · rfl
      · have off : i ≠ status := fun e => h (congrArg Sum.inr e)
        simp [bank, beforeStatus, off])
  exact copied.seq flag

theorem exec {N : ℕ} (s : Store Sparse Cell) (r : Recipe N) (rs : List SignedRow) (A w : ℕ)
    (reply : Pick.Answer) (tail : List Cell)
    (replyTape : s ReachedExpandedRadixCm.answerAt = Validate.binary w reply)
    (replyStatus : s ReachedExpandedRadixCm.statusAt = [.bit reply.isSome]) :
    let f := SelectedSignedFieldPacketCm.start r rs w reply tail
    ∃ output, block.Exec (bank s (parked f)) (bank s output)
      (copyCost s+1+SelectedSignedFieldPacketCm.price r rs A w reply) ∧
      output SelectedSignedFieldPacketCm.packetAt = (r.packet rs reply).entry ++ tail := by
  intro f
  have prepared := prepare_exec s f (by exact replyTape.symm) (by exact replyStatus.symm)
  obtain ⟨out, packed, result⟩ := SelectedSignedFieldPacketCm.exec r rs A w reply tail
  have run := fieldLink.subrun packed (m := bank s f) (s := bank s out)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|i) h
      · rfl
      · have hit := fieldLink.forward i (.inr i) rfl
        rw [hit] at h
        cases h)
  exact ⟨out, prepared.seq run, result⟩

end SelectedSignedSparseReplyCm

#print axioms SelectedSignedSparseReplyCm.exec
