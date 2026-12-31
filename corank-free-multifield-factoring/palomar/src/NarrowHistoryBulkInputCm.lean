/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBulkJoinInputCm
public import BitTapeModMount
import all BitTapeModMount
import all NarrowBulkJoinInputCm
import all BulkMarkedBatchJoinCm

public section

/-! Use the history callback's actual bulk slots and original numerical
width. All temporary ticket tapes are empty at entry and return. -/
noncomputable section
namespace NarrowHistoryBulkInputCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open NarrowHistoryDensePortsCm (History Tape)
open NarrowHistoryDenseSearchCm (armed)

set_option maxRecDepth 38500
set_option maxHeartbeats 7300000
set_option synthInstance.maxSize 130000

abbrev Bulk := BulkMatchedOrdinaryCm.Tape
abbrev Wide := Tape ⊕ (Walk.Port ⊕ Tickets.Stack)

@[expose] def bulkAt (p : Bulk) : Tape := .inr (.inl (.inl (.inl (.inl (.inl p)))))
@[expose] def sourceAt : Tape := bulkAt (.inr (.inl .src))
@[expose] def ordinaryAt : Tape := bulkAt (.inl (.inl .src))
@[expose] def requestsAt : Tape := bulkAt (.inl BulkMarkedBatchJoinCm.requestPort)
@[expose] def numericAt : Tape := bulkAt NarrowBulkJoinInputCm.widthSlot

private def mountedPort : NarrowBulkJoinInputCm.Tape→Wide
  | .inl i=>.inl (.inl i)
  | .inr (.inl i)=>.inl (bulkAt i)
  | .inr (.inr i)=>.inr i

private def mounted := injection mountedPort (by
  rintro (a|(a|a)) (b|(b|b)) h <;> cases h <;> rfl)

private def inside := mounted.subcall NarrowBulkJoinInputCm.block
def block := BitTape.Mod.Mount.hide inside

theorem bulk_wire (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell) (bulk : Store Bulk Cell)
    (w : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool) (p : Bulk) :
    armed h s bulk w ps old ks bad (bulkAt p)=bulk p := by rfl

theorem width_wire (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell) (bulk : Store Bulk Cell)
    (w : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool) :
    armed h s bulk w ps old ks bad numericAt=bulk NarrowBulkJoinInputCm.widthSlot := by rfl

private theorem aside (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (before after : Store Bulk Cell) (w : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool)
    (p : Wide) (missing : mounted.fromSlot p=none) :
    Block.fill (Walk.Port ⊕ Tickets.Stack) (armed h s before w ps old ks bad) p =
      Block.fill (Walk.Port ⊕ Tickets.Stack) (armed h s after w ps old ks bad) p := by
  rcases p with ((i|((d|q)|w'))|tmp)
  · rfl
  · rcases d with (((b|(a|c))|d)|e)
    · have on := mounted.forward (.inr (.inl b)) (.inl (bulkAt b)) rfl
      change mounted.fromSlot (.inl (bulkAt b))=none at missing
      rw [on] at missing
      cases missing
    · rfl
    · rfl
    · rfl
    · rfl
  · rfl
  · rfl
  · rfl

/-- The source and ordinary tapes begin on native bulk input ports.
Only the mounted bulk before-store changes on the history carrier. -/
theorem reached (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (targetWidth w M : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool)
    (ordinary : List BulkMarkedReportBatchCm.Report) (rs : List NarrowSourceTicketBatchCm.Report)
    (prior : List Cell)
    (fits : ∀ r∈rs,r.w=w ∧ NarrowSourceTicketBatchCm.visits r≤M ∧
      TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧ TreeIO.width (num w)≤M ∧
      (NarrowSourceTicketBatchCm.output r).length≤M) :
    let base := NarrowBulkJoinInputCm.base (batch (fun r=>BandShellRequestsCm.input r.shell) rs)
      (batch BulkMarkedReportBatchCm.input ordinary) prior [] [] (tape (num w))
    let full := NarrowBulkJoinInputCm.before w ordinary (rs.map NarrowSourceTicketBatchCm.Report.shell) prior
    block.Exec (armed h s base targetWidth ps old ks bad)
      (armed h s full targetWidth ps old ks bad) (NarrowBulkJoinInputCm.price w M rs) := by
  intro base full
  let src := batch (fun r=>BandShellRequestsCm.input r.shell) rs
  let bulk := batch BulkMarkedReportBatchCm.input ordinary
  have reached := NarrowBulkJoinInputCm.reached h w M ordinary rs prior fits
  have stitched := mounted.subrun reached
    (m:=Block.fill (Walk.Port ⊕ Tickets.Stack) (armed h s base targetWidth ps old ks bad))
    (s:=Block.fill (Walk.Port ⊕ Tickets.Stack) (armed h s full targetWidth ps old ks bad))
    (by
      rintro (i|(i|(i|j)))
      · rfl
      · exact (bulk_wire h s base targetWidth ps old ks bad i).symm
      · cases i <;> rfl
      · cases j <;> rfl)
    (by
      rintro (i|(i|(i|j)))
      · rfl
      · exact (bulk_wire h s full targetWidth ps old ks bad i).symm
      · cases i <;> rfl
      · cases j <;> rfl)
    (aside h s base full targetWidth ps old ks bad)
  exact BitTape.Mod.Mount.hide_exec stitched

end NarrowHistoryBulkInputCm

#print axioms NarrowHistoryBulkInputCm.reached
#print axioms NarrowHistoryBulkInputCm.bulk_wire
