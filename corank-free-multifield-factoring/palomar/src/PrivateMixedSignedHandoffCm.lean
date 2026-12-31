/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedSparsePortCm
public import ReachedSignedFieldLoadCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedFieldLoadCm
import all PrivateMixedSparsePortCm

public section

/-! Field recovery reads the sealed signed archive and the canonical
sparse reply from the same pair of live tapes. -/
noncomputable section
namespace PrivateMixedSignedHandoffCm

open BitTape
open PostPeelSignedArchiveCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)
open private packetLink from ReachedSignedFieldLoadCm

set_option maxRecDepth 35000
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 100000

abbrev Live := PrivateMixedSparsePortCm.Port
abbrev Producer := PrivateMixedLedgersCm.Port
abbrev Sparse := ExpandedSparseCm.Tape
abbrev Loader := ReachedSignedFieldLoadCm.Tape
abbrev Port := Live ⊕ Loader

local instance : DecidableEq Live := Classical.decEq _

private def recovery : Live := PrivateMixedSparsePortCm.recoveryPort
private def archive : Loader := .inl ReachedSignedViewArchiveCm.archiveAt

private def link : Link Loader Port where
  toSlot
    | .inl (.inr false) => some (.inl recovery)
    | .inr (.inl s) => some (.inl (.inr (.inr (.inr (.inl s)))))
    | p => some (.inr p)
  fromSlot
    | .inl (.inr (.inr (.inr (.inl s)))) => some (.inr (.inl s))
    | .inl p => if p=recovery then some archive else none
    | .inr (.inl (.inr false)) | .inr (.inr (.inl _)) => none
    | .inr p => some p
  forward := by
    rintro ((v|b)|(s|f)) p h
    · cases h; rfl
    · cases b
      · cases h
        change (if recovery=recovery then some archive else none)=some archive
        simp
      · cases h; rfl
    · cases h; rfl
    · cases h; rfl
  backward := by
    rintro (p|((v|b)|(s|f))) i h
    · rcases p with p|p
      · change (if (Sum.inl p : Live)=recovery then some archive else none)=some i at h
        by_cases e : (Sum.inl p : Live)=recovery
        · simp [e] at h
          subst i
          rw [e]
          rfl
        · simp [e] at h
      · rcases p with _|(_|(s|_))
        · simp [recovery, PrivateMixedSparsePortCm.recoveryPort] at h
        · simp [recovery, PrivateMixedSparsePortCm.recoveryPort] at h
        · cases h; rfl
        · simp [recovery, PrivateMixedSparsePortCm.recoveryPort] at h
    · cases h; rfl
    · cases b <;> cases h; rfl
    · cases h
    · cases h; rfl

@[expose] def bank (prod : Store Producer Cell) (sparse : Store Sparse Cell) (loader : Store Loader Cell) :
    Store Port Cell := Sum.elim (PrivateMixedSparsePortCm.state prod sparse [] [.bit true]) loader

def block := link.subcall ReachedSignedFieldLoadCm.block
@[expose] def packetPort : Port := .inr ReachedSignedFieldLoadCm.packetAt
def archivePort : Port := .inl recovery

private theorem wired (prod : Store Producer Cell) (sparse : Store Sparse Cell) (loader : Store Loader Cell)
    (sealed : loader archive=prod PrivateMixedLedgersCm.signedPort)
    (reply : ∀ i, loader (.inr (.inl i))=sparse i) (p : Loader) :
    loader p=link.get (bank prod sparse loader) p := by
  rcases p with (v|b)|(s|f)
  · rfl
  · cases b
    · exact sealed
    · rfl
  · exact reply s
  · rfl

private theorem unchanged (prod : Store Producer Cell) (sparse : Store Sparse Cell) (a b : Store Loader Cell)
    (same : a archive=b archive) (replies : ∀ s, a (.inr (.inl s))=b (.inr (.inl s)))
    (p : Port) (inert : link.fromSlot p=none) :
    bank prod sparse a p=bank prod sparse b p := by
  rcases p with _|((v|flag)|(s|f))
  · rfl
  · cases inert
  · cases flag
    · exact same
    · cases inert
  · exact replies s
  · cases inert

theorem reached {N : ℕ} (prod : Store Producer Cell) (sparse : Store Sparse Cell) (r : Recipe N)
    (rows : List SignedRow) (A w : ℕ) (reply : Pick.Answer) (tail : List Cell)
    (signed : prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state prod sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state prod sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    let initial := ReachedSignedFieldLoadCm.initial sparse r rows w reply tail
    ∃ (out : Store Loader Cell), block.Exec (bank prod sparse initial) (bank prod sparse out)
      (ReachedSignedFieldLoadCm.price sparse r rows+1+SelectedSignedFieldPacketCm.price r rows A w reply) ∧
      bank prod sparse out packetPort = (r.packet rows reply).entry++tail ∧
      bank prod sparse out archivePort = (PostPeelSignedArchiveCm.stream rows).reverse := by
  intro initial
  let views := ReachedSignedFieldLoadCm.views r rows
  let joint (f : Store SelectedSignedFieldPacketCm.Tape Cell) :=
    ReachedSignedFieldLoadCm.bank views (SelectedSignedSparseReplyCm.bank sparse f)
  have loaded := ReachedSignedFieldLoadCm.loaded sparse r rows w reply tail answer status
  obtain ⟨out,packed,exactPacket⟩ := SelectedSignedFieldPacketCm.exec r rows A w reply tail
  have ran := packetLink.subrun packed
    (m:=joint (SelectedSignedFieldPacketCm.start r rows w reply tail)) (s:=joint out)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; rfl; cases h)
  have sub := link.subrun (loaded.seq ran)
    (m:=bank prod sparse initial) (s:=bank prod sparse (joint out))
    (wired prod sparse initial signed.symm (fun _=>rfl))
    (wired prod sparse (joint out) signed.symm (fun _=>rfl))
    (unchanged prod sparse initial (joint out) rfl (fun _=>rfl))
  exact ⟨_,sub,exactPacket,signed⟩

end PrivateMixedSignedHandoffCm

#print axioms PrivateMixedSignedHandoffCm.reached
