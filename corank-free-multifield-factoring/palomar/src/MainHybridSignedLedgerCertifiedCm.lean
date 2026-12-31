/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridSignedLedgerCm
public import MainHybridNumberedFactorProofCm

@[expose] public section

/-! At the live signed-ledger block the same chronological output
receipts carry the proved rational factor certificates. -/
noncomputable section
namespace MainHybridSignedLedgerCertifiedCm

open BitTape BitXCode BitYCost
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting)
open MainSettledSettingCm (coordinates)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (Trace)
open InitialMainSignedLedgerCm (ReachedRow)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open BitReachedDescentCharge (perLaunchBudget)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5700000

variable {k N S U W top : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ→ℕ→ℕ}
variable {tag levels probes : T}

theorem reached (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : Private.Source.output N (desk N U) (fuel N)≤W)
    (budget : top+fixed W (fuel N)≤perLaunchBudget N)
    (m : Store InitialMainSignedLedgerCm.Cap Cell) (lo hi : ℕ) (pos : 0 < N)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace coordinates a.key lo hi a.s.Q a.s.r 20 W (MainHybridReaderCm.source c a)
      i rows receipts coins tail work) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool) (numbered : List (Record N)),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=numbered.map (frame lo hi) ∧
      numbered.map Prod.fst=completed.map ReachedRow.index ∧ (∀ t∈numbered,CertifiedRecord t.2) ∧
      coins=used++tail ∧
      MainHybridSignedLedgerCm.block.Exec (CappedPrivateDescendantBatchCm.input m N lo hi a.key i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi a.key (i+rows.length)
          ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
  obtain ⟨completed,used,row,ordinal,receipt,spent,step⟩ :=
    MainHybridSignedLedgerCm.reached mounted ready paid inputFits outputFits budget m lo hi pos trace ledger saved
  obtain ⟨numbered,printed,order,certified⟩ := MainHybridNumberedFactorProofCm.recorded c a ready.geometry trace
  exact ⟨completed,used,numbered,row,ordinal,receipt.trans printed,order.trans ordinal.symm,certified,spent,step⟩

end MainHybridSignedLedgerCertifiedCm

#print axioms MainHybridSignedLedgerCertifiedCm.reached
