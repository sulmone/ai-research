/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTargetChoiceCm
public import NarrowPairedLedgerCommitCm
import all NarrowPairedLedgerCommitCm
import all PrivateRowChronologyCm

public section

/-! A target reads the actual joined reply tape and commits at most
one complete pair to the signed-peeling ledgers. -/
noncomputable section
namespace NarrowTargetJoinedCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item archive)
open CorrectedArchiveFrameCm (Request request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)

set_option maxRecDepth 33600
set_option maxHeartbeats 5600000

abbrev Join := BulkMatchedOrdinaryCm.Tape
abbrev Commit := NarrowPairedLedgerCommitCm.Tape
abbrev Tape := Join ⊕ (Walk.Port ⊕ Commit)

@[expose] def bank (j : Store Join Cell) (w : Store Walk.Port Cell) (c : Store Commit Cell) : Store Tape Cell :=
  Sum.elim j (Sum.elim w c)

@[expose] def replyPort : Tape := .inr (.inr NarrowPairedLedgerCommitCm.replyPort)

private def flipPort : Bool → Tape
  | false => .inl BulkMatchedOrdinaryCm.resultAt
  | true => .inr (.inl .src)

private def flip := injection flipPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)

private def choicePort : Walk.Port → Tape
  | .ctx => replyPort
  | p => .inr (.inl p)

private def choice := injection choicePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)

private def toCommit (p : Commit) : Tape := .inr (.inr p)
private def commit := injection toCommit (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))

private def next := (flip.subcall PrivateRowChronologyCm.flush).seq (choice.subcall NarrowTargetChoiceCm.block)

def block := next.seq (commit.subcall NarrowPairedLedgerCommitCm.block)

@[expose] def drained (j : Store Join Cell) : Store Join Cell :=
  fun p=>if p=BulkMatchedOrdinaryCm.resultAt then [] else j p

@[expose] def pending (j : Store Join Cell) (s : Store FreshSetupEntryCm.Tape Cell) (prior keys : List Cell) :
    Store Tape Cell :=
  bank j (fun _=>[]) (NarrowPairedLedgerCommitCm.state s (tape .nil) [] prior keys)

@[expose] def selected (j : Store Join Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (raw flag prior keys : List Cell) : Store Tape Cell :=
  bank (drained j) (fun _=>[]) (NarrowPairedLedgerCommitCm.state s raw flag prior keys)

private theorem read_replies (j : Store Join Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (prior keys : List Cell) (items : List Item) (M : ℕ) (room : 15≤M)
    (fit : ∀ x∈items,TreeIO.width x.reply≤M) (saved : j BulkMatchedOrdinaryCm.resultAt=(archive items).reverse) :
    ∃ work, next.Exec (pending j s prior keys)
      (selected j s (tape (NarrowTargetChoiceCm.first items .nil)) [] prior keys) work := by
  let staged := bank (drained j) (Walk.bank (archive items) [] [] [] [])
    (NarrowPairedLedgerCommitCm.state s (tape .nil) [] prior keys)
  have reverse := PrivateRowChronologyCm.flush_exec (archive items) []
  rw [List.append_nil] at reverse
  have flipped := flip.subrun reverse (m:=pending j s prior keys) (s:=staged)
    (by intro b;cases b; exact saved.symm; rfl)
    (by intro b;cases b <;> rfl)
    (by
      rintro (i|(p|p)) off
      · have ne : i≠BulkMatchedOrdinaryCm.resultAt := fun eq=>by
          subst i
          have bad := off.symm.trans (flip.forward false _ rfl)
          cases bad
        simp [pending,staged,bank,drained,ne]
      · cases p <;> try rfl
        have bad := off.symm.trans (flip.forward true _ rfl)
        cases bad
      · rfl)
  have picked := choice.subrun (NarrowTargetChoiceCm.reached items M room fit) (m:=staged)
    (s:=selected j s (tape (NarrowTargetChoiceCm.first items .nil)) [] prior keys)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (i|(p|p)) off
      · rfl
      · cases p <;> try rfl
        have bad := off.symm.trans (choice.forward .src _ rfl)
        cases bad
      · rcases p with ((((_|k)|_)|_)|_)
        all_goals try rfl
        cases k <;> try rfl
        have bad := off.symm.trans (choice.forward .ctx _ rfl)
        cases bad)
  exact ⟨_,flipped.seq picked⟩

theorem accepted (j : Store Join Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (items : List Item) (M : ℕ) (room : 15≤M)
    (fit : ∀ x∈items,TreeIO.width x.reply≤M)
    (saved : j BulkMatchedOrdinaryCm.resultAt=(archive items).reverse)
    (src bulk : Request) (old : List Public) (srcBound bulkBound : ℕ) (keys : List Cell)
    (pair : NarrowTargetChoiceCm.first items .nil=PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree .nil)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src), (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk), (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort=tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort=tape (CorrectedArchiveBookMountCm.savedBook bulk)) :
    let added := old ++ [.archive (request src) srcBound srcFit,.archive (request bulk) bulkBound bulkFit]
    let log := (Packing.segment (PairedBandKeyCm.record src bulk)).reverse++keys
    ∃ cost, block.Exec (pending j s (stream old).reverse keys)
      (selected j s [] [.bit true] (stream added).reverse log) cost := by
  intro added log
  let reply := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree .nil
  obtain ⟨_,ra⟩ := read_replies j s (stream old).reverse keys items M room fit saved
  rw [pair] at ra
  obtain ⟨_,rb⟩ := NarrowPairedLedgerCommitCm.accepted s src bulk old srcBound bulkBound keys
    srcFit bulkFit sourceBook bulkBook
  have committed := commit.subrun rb (m:=selected j s (tape reply) [] (stream old).reverse keys)
    (s:=selected j s [] [.bit true] (stream added).reverse log) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|(i|i)) off
      · rfl
      · rfl
      · have bad := off.symm.trans (commit.forward i (toCommit i) rfl)
        cases bad)
  exact ⟨_,ra.seq committed⟩

theorem missed (j : Store Join Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (items : List Item) (M : ℕ) (room : 15≤M)
    (fit : ∀ x∈items,TreeIO.width x.reply≤M)
    (saved : j BulkMatchedOrdinaryCm.resultAt=(archive items).reverse)
    (miss : ∀ x∈items,x.reply=.nil) (prior keys : List Cell) :
    ∃ cost, block.Exec (pending j s prior keys) (selected j s [] [] prior keys) cost := by
  obtain ⟨_,ra⟩ := read_replies j s prior keys items M room fit saved
  rw [(NarrowTargetChoiceCm.misses items).mpr miss] at ra
  obtain ⟨_,rb⟩ := NarrowPairedLedgerCommitCm.missed s prior keys
  have committed := commit.subrun rb (m:=selected j s (tape .nil) [] prior keys)
    (s:=selected j s [] [] prior keys) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|(i|i)) off
      · rfl
      · rfl
      · have bad := off.symm.trans (commit.forward i (toCommit i) rfl)
        cases bad)
  exact ⟨_,ra.seq committed⟩

end NarrowTargetJoinedCm

#print axioms NarrowTargetJoinedCm.accepted
#print axioms NarrowTargetJoinedCm.missed
