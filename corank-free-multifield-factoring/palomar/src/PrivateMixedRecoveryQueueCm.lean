/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedSignedHandoffCm

public section

/-! Walk a reached physical recipe queue against the same signed rows
and sparse reply. Each paid lap prepends the actual field packet. -/
noncomputable section
namespace PrivateMixedRecoveryQueueCm

open BitTape
open PostPeelSignedArchiveCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)
open PrivateMixedSignedHandoffCm (Producer Sparse Loader packetPort archivePort)

set_option maxRecDepth 35000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 100000

abbrev Field := PrivateMixedSignedHandoffCm.Port
abbrev Tape := Field ⊕ Unit

@[expose] def bank (stage : Store Field Cell) (jobs : List Cell) : Store Tape Cell :=
  Sum.elim stage (fun _=>jobs)

@[expose] def jobsAt : Tape := .inr ()
@[expose] def packetsAt : Tape := .inl packetPort
@[expose] def archiveAt : Tape := .inl archivePort

private def fieldLink : Link Field Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|_) _ h; cases h; rfl; cases h

def lap (load : Block Tape) := load.seq (fieldLink.subcall PrivateMixedSignedHandoffCm.block)
def block (load : Block Tape) := (lap load).loop jobsAt

@[expose] def packets {N : ℕ} (rs : List (Recipe N)) (rows : List SignedRow) (reply : Pick.Answer) :=
  rs.reverse.map (fun r=>r.packet rows reply)

/-- The only caller-supplied operations are physical reads of the
reached recipe jobs and reset of the recipe's local start state. -/
inductive Trace {N : ℕ} (load : Block Tape) (prod : Store Producer Cell) (sparse : Store Sparse Cell)
    (rows : List SignedRow) (A w : ℕ) (reply : Pick.Answer) :
    List (Recipe N) → Store Tape Cell → Store Tape Cell → List Cell → ℕ → Prop
  | done {s : Store Tape Cell} {tail : List Cell} :
      s jobsAt=[] → s packetsAt=tail → s archiveAt=(PostPeelSignedArchiveCm.stream rows).reverse →
      Trace load prod sparse rows A w reply [] s s tail 1
  | next {job : Recipe N} {todo : List (Recipe N)} {s t : Store Tape Cell}
      {tail pending : List Cell} {pCost later : ℕ} {out : Store Loader Cell} :
      s jobsAt≠[] →
      load.Exec s (bank (PrivateMixedSignedHandoffCm.bank prod sparse
        (ReachedSignedFieldLoadCm.initial sparse job rows w reply tail)) pending) pCost →
      PrivateMixedSignedHandoffCm.block.Exec
        (PrivateMixedSignedHandoffCm.bank prod sparse (ReachedSignedFieldLoadCm.initial sparse job rows w reply tail))
        (PrivateMixedSignedHandoffCm.bank prod sparse out)
        (ReachedSignedFieldLoadCm.price sparse job rows+1+SelectedSignedFieldPacketCm.price job rows A w reply) →
      PrivateMixedSignedHandoffCm.bank prod sparse out packetPort=(job.packet rows reply).entry++tail →
      Trace load prod sparse rows A w reply todo (bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending)
        t ((job.packet rows reply).entry++tail) later →
      Trace load prod sparse rows A w reply (job::todo) s t tail
        (pCost+1+(ReachedSignedFieldLoadCm.price sparse job rows+1+
          SelectedSignedFieldPacketCm.price job rows A w reply)+2+later)

theorem append_one {N : ℕ} (load : Block Tape) (prod : Store Producer Cell) (sparse : Store Sparse Cell)
    (rows : List SignedRow) (A w : ℕ) (reply : Pick.Answer) (job : Recipe N) (s : Store Tape Cell)
    (tail pending : List Cell) {pCost : ℕ}
    (loaded : load.Exec s (bank (PrivateMixedSignedHandoffCm.bank prod sparse
      (ReachedSignedFieldLoadCm.initial sparse job rows w reply tail)) pending) pCost)
    (signed : prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state prod sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state prod sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    ∃ out, (lap load).Exec s (bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending)
        (pCost+1+(ReachedSignedFieldLoadCm.price sparse job rows+1+
          SelectedSignedFieldPacketCm.price job rows A w reply)) ∧
      bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending packetsAt = (job.packet rows reply).entry++tail ∧
      bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending archiveAt =
        (PostPeelSignedArchiveCm.stream rows).reverse := by
  obtain ⟨out,run,packet,archive⟩ :=
    PrivateMixedSignedHandoffCm.reached prod sparse job rows A w reply tail signed answer status
  have mounted := fieldLink.subrun run
    (m:=bank (PrivateMixedSignedHandoffCm.bank prod sparse
      (ReachedSignedFieldLoadCm.initial sparse job rows w reply tail)) pending)
    (s:=bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  exact ⟨out,loaded.seq mounted,packet,archive⟩

theorem reached {N : ℕ} {load : Block Tape} {prod : Store Producer Cell} {sparse : Store Sparse Cell}
    {rows : List SignedRow} {A w : ℕ} {reply : Pick.Answer} {jobs : List (Recipe N)}
    {s t : Store Tape Cell} {tail : List Cell} {paid : ℕ}
    (trace : Trace load prod sparse rows A w reply jobs s t tail paid) :
    (block load).Exec s t paid ∧
      t packetsAt=MultiFieldFoldCm.stream (packets jobs rows reply)++tail ∧
      t archiveAt=(PostPeelSignedArchiveCm.stream rows).reverse := by
  induction trace with
  | done stop exactPacket signed =>
    exact ⟨Block.exit (lap load) stop,exactPacket,signed⟩
  | @next job jobs s t tail pending pCost later out active loaded run _ rest ih =>
    have mounted := fieldLink.subrun run
      (m:=bank (PrivateMixedSignedHandoffCm.bank prod sparse
        (ReachedSignedFieldLoadCm.initial sparse job rows w reply tail)) pending)
      (s:=bank (PrivateMixedSignedHandoffCm.bank prod sparse out) pending)
      (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
    refine ⟨(loaded.seq mounted).iter active ih.1, ?_, ih.2.2⟩
    simpa only [packets,List.reverse_cons,List.map_append,List.map_singleton,MultiFieldFoldCm.stream,
      List.flatMap_append,List.flatMap_singleton,List.append_assoc] using ih.2.1

end PrivateMixedRecoveryQueueCm

#print axioms PrivateMixedRecoveryQueueCm.append_one

#print axioms PrivateMixedRecoveryQueueCm.reached
