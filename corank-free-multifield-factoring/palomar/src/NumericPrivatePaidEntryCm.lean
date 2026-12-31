/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateStationBillCm
public import NumericPrivatePlanBillCm
public import NumericPrivateArchiveBillCm
public import CofinalPrivateHistoryReceiptCm
public import Batteries.Tactic.OpenPrivate
public import NumericPrivateEntryCm
import all NumericPrivateEntryCm
import all PlannedPrivateEntryCm
import all ScheduledPrivateFactorCm

public section

/-! Expose the literal cost of the planned numerical private entry,
including the actual cap on completion and its bypass on an early factor. -/
noncomputable section
namespace NumericPrivatePaidEntryCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query raw)
open CofinalPrivateHistoryPlanCm (History)
open NumericPrivateEntryCm (Tape bank)
open private station acquire cap idle from NumericPrivateEntryCm

set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

def cutStage := Draw.Block.choose NumericPrivateEntryCm.completed
  (cap.subcall PrivateArchiveCapMountCm.block).draw idle

@[expose] def current (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (archived : Store NumericFullPrivateAcquisitionCm.Tape Cell) : Store Tape Cell :=
  bank (PrivateStationMountCm.bank
    (PrivatePlanMountCm.bank archived (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] []))
    publicState) (fun _ => [])

@[expose] def price (q : Query) (knobs probe rest : T) (padding limit acquisition after : ℕ) : ℕ :=
  let p := PlannedPrivateEntryCm.plan q knobs probe rest
  NumericPrivatePlanBillCm.Decode.price q.N p padding limit + 1 +
    ((NumericPrivateStationBillCm.price q.N + 1 + (NumericPrivatePlanBillCm.readyPrice q knobs probe rest + 1 +
      acquisition)) + 1 + after)

theorem literal (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    {archived : Store NumericFullPrivateAcquisitionCm.Tape Cell} {coins : List Bool} {acquisition paid : ℕ}
    (actual : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (raw q) (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps)
      archived coins acquisition)
    (out : Store Tape Cell)
    (cut : cutStage.Exec
      (current q knobs probe rest (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff) archived)
      out [] paid) :
    PlannedPrivateEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff))
      out coins (price q knobs probe rest padding limit acquisition paid) := by
  let p := PlannedPrivateEntryCm.plan q knobs probe rest
  let input := CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff
  let target := NumericPrivateEntryCm.start q knobs probe rest input
  have decoder := NumericPrivatePlanBillCm.Decode.prepare_exec q.N p padding limit cutoff target
    (fun _ => rfl) rfl rfl rfl
  let initial := NumericPrivatePlanMountCm.literal q knobs probe rest
  let prepared := bank (PrivateStationMountCm.bank initial input) (fun _ => [])
  have installed := NumericPrivateStationBillCm.install q.N initial input rfl rfl rfl rfl rfl
  have boot := station.subrun installed (m := target) (s := prepared)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have loaded := NumericPrivatePlanBillCm.reached q knobs probe rest actual
  have slot := acquire.drawRun loaded (m := prepared) (s := current q knobs probe rest input archived)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have entry : NumericPrivateEntryCm.block.Exec target out coins
      ((NumericPrivateStationBillCm.price q.N + 1 + (NumericPrivatePlanBillCm.readyPrice q knobs probe rest + 1 +
        acquisition)) + 1 + paid) := by
    simpa only [NumericPrivateEntryCm.block,cutStage,List.nil_append,List.append_nil] using (boot.draw.seq slot).seq cut
  simpa only [PlannedPrivateEntryCm.block,price,p,target,input,OriginalScheduledPrivateCm.starts_blank,
    List.nil_append] using decoder.draw.seq entry

@[expose] def archive (q : Query) (I : Reduced q.N) (history : History) :=
  NumericFullPrivateAcquisitionCm.finish q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps
    I history.last history.rows

theorem completed_cut (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.N) (history : History) :
    cutStage.Exec (current q knobs probe rest publicState (archive q I history))
      (CofinalPrivateHistoryTraceCm.result q knobs probe rest publicState I history) []
      (NumericPrivateArchiveBillCm.price q history.rows + 2) := by
  let rows := history.rows
  let stored := archive q I history
  let source := current q knobs probe rest publicState stored
  let final := CofinalPrivateHistoryTraceCm.result q knobs probe rest publicState I history
  have asked : stored PrivateArchiveCapMountCm.numerical = TreeIO.tape (PrivateArrayQuotaMountCm.output q) := rfl
  have stores : stored PrivateArchiveCapMountCm.ledger = (PrivateArchiveCapCm.stream rows).reverse := by
    change (ChronologicalPrivateSlotCm.privateStream rows).reverse = _
    simp [ChronologicalPrivateSlotCm.privateStream,PrivateArchiveCapCm.stream,
      PrivateArchiveCapCm.encode,BitTape.Packing.batch,List.flatMap_map]
  have trimmed := NumericPrivateArchiveBillCm.exec stored q rows asked stores
  have erase := cap.subrun trimmed (m := source) (s := final)
    (by rintro (_ | i); rfl; cases i <;> rfl) (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (((_ | b) | _) | _) h
      · cases h
      · cases b <;> rfl
      · rfl
      · cases h)
  have active : NumericPrivateEntryCm.completed (peek source) = true := by
    rcases history with ⟨rows,last⟩
    cases last <;> rfl
  exact Draw.Block.choose_yes (D := idle) (cond := NumericPrivateEntryCm.completed) active erase.draw

theorem early_cut (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (I : Reduced q.N) (d : ℕ) (rows : List TenScreenPrivateParityCm.Row) :
    let found := NumericFullPrivateAcquisitionCm.found q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps
      I d rows
    cutStage.Exec (current q knobs probe rest publicState found)
      (NumericPrivateEarlyFactorCm.state q knobs probe rest I d rows publicState) [] 3 := by
  intro found
  let final := NumericPrivateEarlyFactorCm.state q knobs probe rest I d rows publicState
  have off : NumericPrivateEntryCm.completed (peek final) = false := rfl
  have stay : idle.Exec final final [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := (cap.subcall PrivateArchiveCapMountCm.block).draw)
    (cond := NumericPrivateEntryCm.completed) off stay

end NumericPrivatePaidEntryCm

#print axioms NumericPrivatePaidEntryCm.literal
#print axioms NumericPrivatePaidEntryCm.completed_cut
#print axioms NumericPrivatePaidEntryCm.early_cut
