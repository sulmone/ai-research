/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRecipeResetCm
public import Batteries.Tactic.OpenPrivate
import all PrivateMixedSignedHandoffCm
import all ReachedSignedFieldLoadCm

@[expose] public section

/-! Consume the ordered native recipe stream with the concrete reset
and actual signed-field loader. Every packet uses the same sparse reply. -/
noncomputable section
namespace ReachedPrivateRecoveryQueueCm

open BitTape
open PrivateRecipeResetPortsCm (Context)
open PrivateRecipeResetCm (Stable carry localArchive)
open PrivateMixedRecoveryQueueCm (jobsAt packetsAt archiveAt Trace)
open PrivateMixedSignedHandoffCm (Loader packetPort)
open ReachedResidentRecipeWireCm (wire)
open PostPeelSignedArchiveCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)
open private link wired unchanged from PrivateMixedSignedHandoffCm
open private packetLink from ReachedSignedFieldLoadCm

set_option maxRecDepth 37000
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 100000

def jobs {N : ℕ} (rs : List (Recipe N)) := rs.flatMap (fun r=>wire ⟨N,r⟩)

def block := PrivateMixedRecoveryQueueCm.block PrivateRecipeResetCm.block

private theorem field {N : ℕ} (c : Context) (job : Recipe N) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) (tail : List Cell)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    let initial := ReachedSignedFieldLoadCm.initial c.sparse job rows w reply tail
    ∃ (out : Store Loader Cell), PrivateMixedSignedHandoffCm.block.Exec
      (PrivateMixedSignedHandoffCm.bank c.prod c.sparse initial)
      (PrivateMixedSignedHandoffCm.bank c.prod c.sparse out)
      (ReachedSignedFieldLoadCm.price c.sparse job rows+1+SelectedSignedFieldPacketCm.price job rows A w reply) ∧
      out ReachedSignedFieldLoadCm.packetAt=(job.packet rows reply).entry++tail ∧ Stable c out := by
  intro initial
  let views := ReachedSignedFieldLoadCm.views job rows
  let joint (f : Store SelectedSignedFieldPacketCm.Tape Cell) :=
    ReachedSignedFieldLoadCm.bank views (SelectedSignedSparseReplyCm.bank c.sparse f)
  have loaded := ReachedSignedFieldLoadCm.loaded c.sparse job rows w reply tail answer status
  obtain ⟨out,packed,exactPacket⟩ := SelectedSignedFieldPacketCm.exec job rows A w reply tail
  have ran := packetLink.subrun packed
    (m:=joint (SelectedSignedFieldPacketCm.start job rows w reply tail)) (s:=joint out)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; rfl; cases h)
  have sub := link.subrun (loaded.seq ran)
    (m:=PrivateMixedSignedHandoffCm.bank c.prod c.sparse initial)
    (s:=PrivateMixedSignedHandoffCm.bank c.prod c.sparse (joint out))
    (wired c.prod c.sparse initial signed.symm (fun _=>rfl))
    (wired c.prod c.sparse (joint out) signed.symm (fun _=>rfl))
    (unchanged c.prod c.sparse initial (joint out) rfl (fun _=>rfl))
  exact ⟨_,sub,exactPacket,⟨sealed.symm,fun _=>rfl⟩⟩

theorem trace {N : ℕ} (c : Context) (rs : List (Recipe N)) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) (old : Store Loader Cell) (tail : List Cell)
    (stable : Stable c old) (packets : old ReachedSignedFieldLoadCm.packetAt=tail)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    ∃ (done : Store Loader Cell) (paid : ℕ),
      Trace PrivateRecipeResetCm.block c.prod c.sparse rows A w reply rs (carry c old (jobs rs))
        (carry c done []) tail paid ∧ Stable c done := by
  induction rs generalizing old tail with
  | nil => exact ⟨old,1,.done rfl packets signed,stable⟩
  | cons job rest ih =>
    obtain ⟨reset,loaded⟩ :=
      PrivateRecipeResetCm.loaded c old stable job rows w reply (jobs rest) tail sealed packets
    obtain ⟨out,ran,newTail,same⟩ := field c job rows A w reply tail signed sealed answer status
    obtain ⟨done,later,restRun,doneStable⟩ := ih out ((job.packet rows reply).entry++tail) same newTail
    have active : carry c old (jobs (job::rest)) jobsAt≠[] := by
      change wire ⟨N,job⟩++jobs rest≠[]
      simp [wire,BitTape.Order.Params.piece]
    exact ⟨done,_,.next active loaded ran newTail restRun,doneStable⟩

theorem reached {N : ℕ} (c : Context) (rs : List (Recipe N)) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) (old : Store Loader Cell) (tail : List Cell)
    (stable : Stable c old) (packets : old ReachedSignedFieldLoadCm.packetAt=tail)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    ∃ (done : Store Loader Cell) (paid : ℕ),
      block.Exec (carry c old (jobs rs)) (carry c done []) paid ∧
      carry c done [] packetsAt=MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets rs rows reply)++tail ∧
      carry c done [] archiveAt=(PostPeelSignedArchiveCm.stream rows).reverse ∧ Stable c done := by
  obtain ⟨done,paid,proved,reused⟩ := trace c rs rows A w reply old tail stable packets signed sealed answer status
  obtain ⟨ran,stored,archives⟩ := PrivateMixedRecoveryQueueCm.reached proved
  exact ⟨done,paid,ran,stored,archives,reused⟩

end ReachedPrivateRecoveryQueueCm

#print axioms ReachedPrivateRecoveryQueueCm.reached
