/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainPaidSignedLedgerCm
public import CofinalMainSignedMountCm

@[expose] public section

/-! Mount the original reached Main callback with its measured charge
and preserve the actual signed ledger and numbered reports. -/
noncomputable section
namespace CofinalPaidMainMountCm

open BitTape BitXCode
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (engine fixed)
open MainSettledSettingCm (coordinates)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open CofinalMainSignedMountCm (Cofinal capStore capPort readyStore finishStore)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6400000

theorem served {N k S U W top : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ → ℕ → ℕ}
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1 ≤ W) (outputFits : Private.Source.output N (desk N U) (fuel N) ≤ W) :
    MainPaidFactorScanCm.Served engine a.key N W (top+fixed W (fuel N)) (MainHybridReaderCm.source c a) := by
  intro p prime small bits tail answer reached
  exact MainHybridRunCm.run ready paid prime small inputFits outputFits reached

theorem from_rows {N k S U W top : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ → ℕ → ℕ}
    {tag levels probes : T} (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1 ≤ W) (outputFits : Private.Source.output N (desk N U) (fuel N) ≤ W)
    (pos : 0 < N) (source : Store Cofinal Cell) (lo hi : ℕ) (ledger : List Cell)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool}
    (fit : ∀ row ∈ rows,row.original.endpoint.a ≤ N)
    (saved : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse)
    (read : (MainJoinedSignedDriverCm.readRows c a lo hi i rows).read coins = some (receipts,tail)) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool) (numbered : List (Record N)),
      completed.map ReachedRow.row = rows ∧ completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧ receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧ (∀ t ∈ numbered,CertifiedRecord t.2) ∧
      (∀ row ∈ completed,MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top+fixed W (fuel N)) (MainHybridReaderCm.source c a) row) ∧ coins = used ++ tail ∧
      CofinalMainSignedMountCm.block.Exec (readyStore source N lo hi i a.key ledger)
        (finishStore source N lo hi (i+rows.length) a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
  obtain ⟨_,trace⟩ := MainJoinedSignedDriverCm.observed_trace c a lo hi W rows fit read
  have base : (capStore source) (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse := saved
  obtain ⟨completed,used,aligned,order,reported,measure,suffix,ran⟩ := MainPaidSignedLedgerCm.run
    (capStore source) 0 coordinates a.key lo hi a.s.Q a.s.r 20 W (top+fixed W (fuel N)) pos
    (MainHybridSignedLedgerCm.coordinates_read mounted) (served ready paid inputFits outputFits) trace ledger base
  obtain ⟨numbered,printed,indices,correct⟩ := MainHybridNumberedFactorProofCm.recorded c a ready.geometry trace
  exact ⟨completed,used,numbered,aligned,order,reported,printed,indices.trans order.symm,correct,measure,suffix,
    CofinalMainSignedMountCm.native_exec source N lo hi i rows.length a.key ledger _ ran⟩

end CofinalPaidMainMountCm

#print axioms CofinalPaidMainMountCm.served
#print axioms CofinalPaidMainMountCm.from_rows
