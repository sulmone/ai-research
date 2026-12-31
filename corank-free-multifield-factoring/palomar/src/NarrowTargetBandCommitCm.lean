/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTargetJoinedCm
public import NarrowJoinedWitnessCm

public section

/-! Turn one covered target in the actual bulk join into a native
pair-ledger append and a retained certificate. -/
noncomputable section
namespace NarrowTargetBandCommitCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CorrectedArchiveFrameCm (Request request)
open BandArchiveRationalParityCm (Archive)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open NarrowSourceRepliesCm (Item archive exactHits)
open BandShellRequestsCm (labels)

set_option maxRecDepth 34000
set_option maxHeartbeats 5500000

abbrev Tape := NarrowTargetJoinedCm.Tape
abbrev Join := NarrowTargetJoinedCm.Join

private def join := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

def block := (join.subcall BulkMatchedOrdinaryCm.block).seq NarrowTargetJoinedCm.block

structure Evidence (s : Store FreshSetupEntryCm.Tape Cell) (source bulk : Archive) where
  src : Request
  dst : Request
  sameSource : src.archive=source
  sameBulk : dst.archive=bulk
  srcBound : ℕ
  dstBound : ℕ
  srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src),
    (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound
  dstFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request dst),
    (Wave3GCRTParityLabels.code pe.1).size ≤ dstBound
  sourceBook : s CompactSourcePlanCm.bookPort=tape (CorrectedArchiveBookMountCm.savedBook src)
  bulkBook : s CompactSourcePlanCm.bookPort=tape (CorrectedArchiveBookMountCm.savedBook dst)

@[expose] def Evidence.rows {s : Store FreshSetupEntryCm.Tape Cell} {source bulk : Archive}
    (e : Evidence s source bulk) : List Public :=
  [.archive (request e.src) e.srcBound e.srcFit,.archive (request e.dst) e.dstBound e.dstFit]

theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (old : List Public) (keys : List Cell)
    (start done : Store Join Cell) (items : List Item) (w M target : ℕ)
    {es : List BulkMarkedRadixCm.Entry} {stage : ℕ}
    (paired : BulkMatchedOrdinaryCm.block.Exec start done stage)
    (replies : done BulkMatchedOrdinaryCm.resultAt=(archive items).reverse)
    (shape : ∀ x ∈ items,x.source.archive.parent=target)
    (valid : ∀ x ∈ items,x.good) (exact : exactHits w es 0 items)
    (coverage : ∃ x ∈ items,∃ l ∈ labels x.source,∃ e ∈ es,e.tag=l)
    (ready : ∀ x ∈ items,∀ bulk ∈ x.bulk.toList,Nonempty (Evidence s x.source.archive bulk))
    (room : 15 ≤ M) (fits : ∀ x ∈ items,TreeIO.width x.reply ≤ M) :
    ∃ x ∈ items,∃ bulk,∃ e : Evidence s x.source.archive bulk,∃ work,
      x.bulk=some bulk ∧ e.src.archive.parent=target ∧ PairedBandShellCm.Match x.source bulk ∧
      block.Exec (NarrowTargetJoinedCm.pending start s (stream old).reverse keys)
        (NarrowTargetJoinedCm.selected done s [] [.bit true] (stream (old++e.rows)).reverse
          ((Packing.segment (PairedBandKeyCm.record e.src e.dst)).reverse++keys)) work := by
  obtain ⟨x,mem,bulk,someBulk,picked,matched⟩ := NarrowJoinedWitnessCm.selected exact valid coverage
  obtain ⟨e⟩ := ready x mem bulk (by simp [someBulk])
  have wire : NarrowTargetChoiceCm.first items .nil=
      PairedBandShellCm.pairReply e.src.archive.tree e.dst.archive.tree .nil := by
    simpa only [e.sameSource,e.sameBulk] using picked
  obtain ⟨_,committed⟩ := NarrowTargetJoinedCm.accepted done s items M room fits replies
    e.src e.dst old e.srcBound e.dstBound keys wire e.srcFit e.dstFit e.sourceBook e.bulkBook
  have completed := join.subrun paired
    (m:=NarrowTargetJoinedCm.pending start s (stream old).reverse keys)
    (s:=NarrowTargetJoinedCm.pending done s (stream old).reverse keys)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · have bad := off.symm.trans (join.forward i (.inl i) rfl)
        cases bad
      · rfl)
  exact ⟨x,mem,bulk,e,_,someBulk,(by rw [e.sameSource]; exact shape x mem),matched,completed.seq committed⟩

end NarrowTargetBandCommitCm

#print axioms NarrowTargetBandCommitCm.reached
