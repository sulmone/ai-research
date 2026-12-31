/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandKeyCm
public import BulkMatchedOrdinaryCm
public import Batteries.Tactic.OpenPrivate
public import PairedBandLedgerCm
import all PairedBandLedgerCm

public section

/-! Commit a reply from the sequential band join on the same two
raw archive trees. An empty reply leaves the ledger and log intact. -/
noncomputable section
namespace NarrowPairedLedgerCommitCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CorrectedArchiveFrameCm (Request request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 33000
set_option maxHeartbeats 5100000

abbrev Tape := PairedBandKeyCm.Port
abbrev Base := PairedBandLedgerCm.Port

local instance : DecidableEq Tape := Classical.decEq _
open private x from PairedBandLedgerCm

private def ledger := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
def replyPort : Tape := .inl x
@[expose] def keyPort : Tape := .inr ()
@[expose] def flagPort : Tape := .inl (.inl (.inl (.inr .second)))

private def present (v : View Tape Cell) := v replyPort == some (.bit false)

def block := Rational.Branch.choose present
  (PairedBandKeyCm.block.seq (ledger.subcall PairedBandLedgerCm.block))
  (Block.clear replyPort)

@[expose] def state (s : Store FreshSetupEntryCm.Tape Cell) (raw flag prior keys : List Cell) : Store Tape Cell :=
  PairedBandKeyCm.bank (PairedBandLedgerCm.bank
    (CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s raw [] [] flag) prior) []) keys

theorem accepted_counted (s : Store FreshSetupEntryCm.Tape Cell) (src bulk : Request)
    (old : List Public) (srcBound bulkBound : ℕ) (keys : List Cell)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src), (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk), (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk)) :
    let reply := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree .nil
    let added := old ++ [.archive (request src) srcBound srcFit,.archive (request bulk) bulkBound bulkFit]
    let logged := (Packing.segment (PairedBandKeyCm.record src bulk)).reverse++keys
    block.Exec (state s (tape reply) [] (stream old).reverse keys)
      (state s [] [.bit true] (stream added).reverse logged)
      (PairedBandKeyCm.fee src bulk .nil+1+PairedBandLedgerCm.fee s src bulk .nil+2) := by
  intro reply added logged
  have key := PairedBandKeyCm.recorded s src bulk .nil (stream old).reverse keys
  have appendRun := PairedBandLedgerCm.appended s src bulk .nil old srcBound bulkBound
    srcFit bulkFit sourceBook bulkBook
  have mounted := ledger.subrun appendRun (m:=state s (tape reply) [] (stream old).reverse logged)
    (s:=state s [] [.bit true] (stream added).reverse logged) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := h.symm.trans (ledger.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have seen : present (peek (state s (tape reply) [] (stream old).reverse keys))=true := rfl
  exact Rational.Branch.choose_yes (cond:=present) seen (key.seq mounted)

theorem accepted (s : Store FreshSetupEntryCm.Tape Cell) (src bulk : Request)
    (old : List Public) (srcBound bulkBound : ℕ) (keys : List Cell)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src), (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk), (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk)) :
    let reply := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree .nil
    let added := old ++ [.archive (request src) srcBound srcFit,.archive (request bulk) bulkBound bulkFit]
    let logged := (Packing.segment (PairedBandKeyCm.record src bulk)).reverse++keys
    ∃ work, block.Exec (state s (tape reply) [] (stream old).reverse keys)
      (state s [] [.bit true] (stream added).reverse logged) work := by
  intro reply added logged
  exact ⟨_,accepted_counted s src bulk old srcBound bulkBound keys srcFit bulkFit sourceBook bulkBook⟩

theorem missed_counted (s : Store FreshSetupEntryCm.Tape Cell) (prior keys : List Cell) :
    block.Exec (state s (tape .nil) [] prior keys) (state s [] [] prior keys) 5 := by
  have erased : (Block.clear replyPort).Exec (state s (tape .nil) [] prior keys) (state s [] [] prior keys) 3 :=
    Block.clear_exec _ rfl rfl (by
      rintro ((((_|j)|_)|_)|_) h
      · rfl
      · cases j <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl
      · rfl)
  exact Rational.Branch.choose_no (cond:=present) (show present (peek (state s (tape .nil) [] prior keys))=false from rfl) erased

theorem missed (s : Store FreshSetupEntryCm.Tape Cell) (prior keys : List Cell) :
    ∃ work, block.Exec (state s (tape .nil) [] prior keys) (state s [] [] prior keys) work :=
  ⟨_,missed_counted s prior keys⟩

end NarrowPairedLedgerCommitCm

#print axioms NarrowPairedLedgerCommitCm.accepted
#print axioms NarrowPairedLedgerCommitCm.missed
