/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedSignedViewArchiveCm
public import SelectedSignedSparseReplyCm
import all LedgerSelectedRowsCm
import all ReachedSignedViewArchiveCm

public section

/-! Construct the field loader's actual picker tape from the sealed
post-peel rows and install the reached sparse reply at that entry. -/
noncomputable section
namespace ReachedSignedFieldLoadCm

open BitTape BitXCode
open PostPeelSignedArchiveCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

abbrev Views := ReachedSignedViewArchiveCm.Tape
abbrev Sparse := SelectedSignedSparseReplyCm.Sparse
abbrev Field := SelectedSignedSparseReplyCm.Field
abbrev Stage := SelectedSignedSparseReplyCm.Tape
abbrev Tape := Views ⊕ Stage

@[expose] def bank (views : Store Views Cell) (stage : Store Stage Cell) : Store Tape Cell := Sum.elim views stage

@[expose] def pickerData : Field := .inl (.inl (some .data))
@[expose] def packetAt : Tape := .inr (.inr SelectedSignedFieldPacketCm.packetAt)

private def viewLink : Link Views Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h; cases h; rfl; cases h

private def stageLink : Link Stage Tape where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h; cases h; cases h; rfl

private def packetLink : Link Field Tape where
  toSlot i := some (.inr (.inr i))
  fromSlot | .inr (.inr i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h; cases h; cases h; cases h; rfl

private def dataMove := Block.move (.inl ReachedSignedViewArchiveCm.dataAt : Tape)
  (.inr (.inr pickerData)) (by nofun)

def prepare := ((viewLink.subcall ReachedSignedViewArchiveCm.block).seq dataMove).seq
  (stageLink.subcall SelectedSignedSparseReplyCm.prepare)

def block := prepare.seq (packetLink.subcall SelectedSignedFieldPacketCm.block)

@[expose] def blank (f : Store Field Cell) : Store Field Cell :=
  fun i => if i = pickerData then [] else SelectedSignedSparseReplyCm.parked f i

@[expose] def views {N : ℕ} (r : Recipe N) (rows : List SignedRow) :=
  ReachedSignedViewArchiveCm.bank (ReachedSignedViewRowCm.start (TreeIO.tape (num r.field)) [] [])
    (PostPeelSignedArchiveCm.stream rows).reverse []

@[expose] def initial {N : ℕ} (s : Store Sparse Cell) (r : Recipe N) (rows : List SignedRow)
    (w : ℕ) (reply : BitTape.Pick.Answer) (tail : List Cell) :=
  bank (views r rows) (SelectedSignedSparseReplyCm.bank s (blank (SelectedSignedFieldPacketCm.start r rows w reply tail)))

@[expose] def price {N : ℕ} (s : Store Sparse Cell) (r : Recipe N) (rows : List SignedRow) :=
  ReachedSignedViewArchiveCm.price r.field rows + 1 +
    (4*(ReachedSignedViewArchiveCm.payload r.field rows).length+7) + 1 +
    SelectedSignedSparseReplyCm.copyCost s

theorem loaded {N : ℕ} (s : Store Sparse Cell) (r : Recipe N) (rows : List SignedRow)
    (w : ℕ) (reply : BitTape.Pick.Answer) (tail : List Cell)
    (replyTape : s ReachedExpandedRadixCm.answerAt = BitTape.Validate.binary w reply)
    (replyStatus : s ReachedExpandedRadixCm.statusAt = [.bit reply.isSome]) :
    let f := SelectedSignedFieldPacketCm.start r rows w reply tail
    prepare.Exec (initial s r rows w reply tail)
      (bank (views r rows) (SelectedSignedSparseReplyCm.bank s f)) (price s r rows) := by
  intro f
  let kept := views r rows
  let data := ReachedSignedViewArchiveCm.payload r.field rows
  let materialized := ReachedSignedViewArchiveCm.bank
    (ReachedSignedViewRowCm.start (TreeIO.tape (num r.field)) [] [])
    (PostPeelSignedArchiveCm.stream rows).reverse data
  let a := bank materialized (SelectedSignedSparseReplyCm.bank s (blank f))
  let b := bank kept (SelectedSignedSparseReplyCm.bank s (SelectedSignedSparseReplyCm.parked f))
  have build := viewLink.subrun (ReachedSignedViewArchiveCm.exec r.field rows)
    (m := initial s r rows w reply tail) (s := a) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h
      · cases h
      · rfl)
  have fieldPayload : SelectedSignedSparseReplyCm.parked f pickerData = data := by
    unfold data
    rw [ReachedSignedViewArchiveCm.payload, ReachedSignedViewArchiveCm.exact_rows]
    rfl
  have moved := Block.move_exec (.inl ReachedSignedViewArchiveCm.dataAt : Tape) (.inr (.inr pickerData)) (by nofun)
    (m := a) (s := b) rfl (by simp [a, bank, SelectedSignedSparseReplyCm.bank, blank]) rfl fieldPayload (by
      rintro (i|(i|i)) h k
      · rcases i with (i|i)
        · rfl
        · cases i
          · rfl
          · exact (h rfl).elim
      · rfl
      · have off : i ≠ pickerData := fun eq => k (congrArg (fun v => (.inr (.inr v) : Tape)) eq)
        simp [a, b, bank, SelectedSignedSparseReplyCm.bank, blank, off])
  have pinned := stageLink.subrun
    (SelectedSignedSparseReplyCm.prepare_exec s f replyTape.symm replyStatus.symm)
    (m := b) (s := bank kept (SelectedSignedSparseReplyCm.bank s f)) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h
      · rfl
      · cases h)
  exact (build.seq moved).seq pinned

theorem exec {N : ℕ} (s : Store Sparse Cell) (r : Recipe N) (rows : List SignedRow)
    (A w : ℕ) (reply : BitTape.Pick.Answer) (tail : List Cell)
    (replyTape : s ReachedExpandedRadixCm.answerAt = BitTape.Validate.binary w reply)
    (replyStatus : s ReachedExpandedRadixCm.statusAt = [.bit reply.isSome]) :
    ∃ final, block.Exec (initial s r rows w reply tail) final
      (price s r rows+1+SelectedSignedFieldPacketCm.price r rows A w reply) ∧
      final packetAt = (r.packet rows reply).entry ++ tail := by
  have ready := loaded s r rows w reply tail replyTape replyStatus
  obtain ⟨out, packed, exact⟩ := SelectedSignedFieldPacketCm.exec r rows A w reply tail
  have run := packetLink.subrun packed
    (m := bank (views r rows) (SelectedSignedSparseReplyCm.bank s (SelectedSignedFieldPacketCm.start r rows w reply tail)))
    (s := bank (views r rows) (SelectedSignedSparseReplyCm.bank s out))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|i)) h
      · rfl
      · rfl
      · cases h)
  exact ⟨_, ready.seq run, exact⟩

end ReachedSignedFieldLoadCm

#print axioms ReachedSignedFieldLoadCm.loaded
#print axioms ReachedSignedFieldLoadCm.exec
