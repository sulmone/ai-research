/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainStockReceiptCm
public import CofinalActualBookRationalOrderCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainStockReceiptCm
import all InitialMainSignedLedgerCm
import all CappedPrivateDescendantBatchCm

@[expose] public section

/-! Keep the stock rational certificate on the original Main signed
row built by the very same capped callback and chronological walk. -/
noncomputable section
namespace CofinalMainSignedStockTraceCm

open BitTape BitXCode BitYCost
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place)
open BitTape.Private.Entry (Setting)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantWalkCm (Trace context source receipt)
open InitialMainSignedLedgerCm (ReachedRow walk lapPrice)
open RetimedMainCallbackCm (Plan)
open FifthOwnRationalPopulation (rationalCutoff)
open CofinalMainStockReceiptCm (StockRecord)
open private validated from CofinalMainStockReceiptCm
open private lap lap_run from InitialMainSignedLedgerCm
open private load copy rotate walkLink from CappedPrivateDescendantBatchCm

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 174000

variable {N k : ℕ}

theorem walked {P : Draw.Block Pair.Port}
    (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N ≤ rationalCutoff N)
    (occurrence : ℕ) (field ctx : T) (lo hi Q r C W : ℕ) (pos : 0<N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W (MainHybridReaderCm.source c a))
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W (MainHybridReaderCm.source c a) i rows receipts coins tail work)
    (ledger : List Cell) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧
      (∀ v∈completed,StockRecord (rationalCutoff N) v.answer) ∧ coins=used++tail ∧
      (walk occurrence P field).Exec (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse++ledger))
        used ((completed.map ReachedRow.work).sum+1) := by
  suffices runs : ∀ ledger,∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧
      (∀ v∈completed,StockRecord (rationalCutoff N) v.answer) ∧ coins=used++tail ∧
      (lap occurrence P field).Travel Reg.src (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse++ledger))
        used (completed.map ReachedRow.work).sum by
    obtain ⟨completed,used,rows,indices,captured,stock,rest,ran⟩ := runs ledger
    exact ⟨completed,used,rows,indices,captured,stock,rest,ran.exit rfl⟩
  induction trace with
  | done i tail =>
    intro ledger
    exact ⟨[],[],rfl,rfl,rfl,by simp,rfl,Draw.Runs.refl _ _⟩
  | @next i row rest receipts coins middle tail o later fits hit trace ih =>
    intro ledger
    let actual : ReachedRow N := ⟨i,row,result Q r row o,lapPrice occurrence field ctx lo hi i Q r C W row o+2⟩
    obtain ⟨used,initial,first⟩ :=
      lap_run occurrence field ctx lo hi i Q r C W row rest ledger pos fits fieldRead serve hit
    obtain ⟨completed,after,found,order,paired,valid,suffix,ran⟩ :=
      ih ((Packing.segment (actual.output occurrence lo hi)).reverse++ledger)
    have active : (place (context N lo hi ctx i) (source (row::rest)) ledger) Reg.src≠[] := by
      change Packing.segment row.archive++source rest≠[]
      simp [Packing.segment]
    have joined := (first.travel (i:=Reg.src) active).trans ran
    refine ⟨actual::completed,used++after,?_,?_,?_,?_,by rw [initial,suffix,List.append_assoc],?_⟩
    · simp only [List.map_cons,actual,found]
    · simp only [List.map_cons,actual,order,List.length_cons,List.range'_succ]
    · simp only [List.map_cons,actual,paired,ReachedRow.receipt,receipt]
    · intro v accepted
      rcases List.mem_cons.mp accepted with rfl|later
      · exact validated row (CofinalMainStockReceiptCm.scanned c a geometry cut row.factors hit)
      · exact valid v later
    · simpa only [source,batch,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,
        List.map_cons,List.sum_cons,actual,ReachedRow.output,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined

theorem reached {P : Draw.Block Pair.Port}
    (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (cut : RetimedMainFloorOverrideCm.rational N ≤ rationalCutoff N)
    (m : Store InitialMainSignedLedgerCm.Cap Cell) (occurrence : ℕ) (field ctx : T) (lo hi Q r C W : ℕ)
    (pos : 0<N) (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W (MainHybridReaderCm.source c a))
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W (MainHybridReaderCm.source c a) i rows receipts coins tail work)
    (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger)=
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧
      (∀ v∈completed,StockRecord (rationalCutoff N) v.answer) ∧ coins=used++tail ∧
      (InitialMainSignedLedgerCm.block occurrence P field).Exec
        (CappedPrivateDescendantBatchCm.input m N lo hi ctx i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse++ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
  have loaded := load m lo hi ctx i rows ledger saved
  obtain ⟨completed,used,aligned,ordered,reported,all,suffix,scanned⟩ :=
    walked c a geometry cut occurrence field ctx lo hi Q r C W pos fieldRead serve trace ledger
  have mounted := walkLink.drawRun scanned
    (m:=CappedPrivateDescendantBatchCm.bank m (place (context N lo hi ctx i) (source rows) ledger) [])
    (s:=CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
      ((batch (ReachedRow.output occurrence lo hi) completed).reverse++ledger))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨completed,used,aligned,ordered,reported,all,suffix,
    by simpa only [InitialMainSignedLedgerCm.block,List.nil_append] using loaded.draw.seq mounted⟩

theorem installed {N base : ℕ} (l : PrivateMixedDriverTailCm.Ledger N)
    (wide narrow : List PrivateCompletionMaskCm.Certificate)
    (numbered : l.original.map ReachedRow.index=List.range' 0 l.original.length)
    (stock : ∀ v∈l.original,StockRecord (rationalCutoff N) v.answer)
    (mask : l.mask=SuccessfulDescendantMaskCm.mask
      (CofinalActualBookRationalOrderCm.mainRecords l) (WideCompletionGateCm.qualified l.report wide narrow)
      base (rationalCutoff N)) :
    CofinalActualBookRationalOrderCm.MainReceipt l base wide narrow where
  numbered := numbered
  stock := by
    intro t found
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp found
    exact stock v h
  mask := mask

theorem installed_from_mask {N base : ℕ} (l : PrivateMixedDriverTailCm.Ledger N)
    (wide narrow : List PrivateCompletionMaskCm.Certificate)
    (numbered : l.original.map ReachedRow.index=List.range' 0 l.original.length)
    (stock : ∀ v∈l.original,StockRecord (rationalCutoff N) v.answer)
    (seen : l.resident.erasure WideQualifiedMaskCm.maskPort=
      bits (SuccessfulDescendantMaskCm.mask
        (CofinalActualBookRationalOrderCm.mainRecords l) (WideCompletionGateCm.qualified l.report wide narrow)
        base (rationalCutoff N))) :
    CofinalActualBookRationalOrderCm.MainReceipt l base wide narrow := by
  have injective : Function.Injective Cell.bit := fun _ _ h=>Cell.bit.inj h
  exact installed l wide narrow numbered stock
    (List.map_injective_iff.mpr injective (l.actualMask.symm.trans seen))

end CofinalMainSignedStockTraceCm

#print axioms CofinalMainSignedStockTraceCm.reached
#print axioms CofinalMainSignedStockTraceCm.installed

#print axioms CofinalMainSignedStockTraceCm.installed_from_mask
