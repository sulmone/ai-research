/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideUniformDemandAppendCm
public import CofinalWinningDriverCm
public import CofinalHistoryJobsMountCm
public import WideNarrowPeelingCm
import all CofinalWideUniformDemandAppendCm
import all CofinalHistoryJobsMountCm
import all CofinalMainReceiptMountCm
import all WideNarrowReceiptCm
import all ExactAuxPlanMountCm
import all WideRelaxedAuxSourceCm

@[expose] public section

/-! The reached Wide replies supply the first Narrow demand scan.
The band-limit context is read from the preserved Stage-2 `boundsPort` register
(`CofinalWinningSurveyMountCm.firstBoundsAt = .inr (.inl CofinalMainSignedContextCm.boundsPort)`),
which carries `TreeIO.tape (BandLowerDependenciesCm.bounds lo hi)` directly rather than
the wrapped `Survey.state (bounds lo hi) 0 0` register. -/
noncomputable section
namespace CofinalWideFirstHistoryCm

open BitTape
open CofinalWinningDriverCm (Tape)
open CofinalWideUniformDemandAppendCm (write)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8700000
set_option synthInstance.maxSize 172000

local instance : DecidableEq Tape := Classical.decEq _

def rawSource : Tape :=
  .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt WideReachedMainErasureCm.replyPort))))

def contextSource : Tape :=
  .inr (.inl CofinalMainSignedContextCm.boundsPort)

def ledger : Tape := .inr CofinalMainReceiptMountCm.historyAt

def install : Block Tape := CofinalWideUniformDemandAppendCm.block 1 rawSource contextSource ledger

theorem extended {N : ℕ} (lo hi room : ℕ) (rs : List (WideNarrowReceiptCm.Receipt N))
    (m : Store Tape Cell)
    (raw : m rawSource=(Packing.batch WideNarrowReceiptCm.Receipt.signed rs).reverse)
    (context : m contextSource=TreeIO.tape (BandLowerDependenciesCm.bounds lo hi))
    (fit : ∀ r∈rs,(WideNarrowHistoryCm.Job.mk lo hi r).room≤room) :
    install.Exec m (write m ledger ((WideNarrowHistoryCm.output lo hi rs).reverse++m ledger))
      (CofinalWideUniformDemandAppendCm.cost lo hi room rs) := by
  simpa only [install,CofinalWideUniformDemandAppendCm.block,CofinalWideUniformDemandAppendCm.inside] using
    CofinalWideUniformDemandAppendCm.reached lo hi room rs rawSource contextSource ledger m raw context fit

theorem survey_receipt {N : ℕ} (lo hi : ℕ) (main : List (CappedPrivateDescendantDemandCm.Record N))
    (wide : List (WideNarrowReceiptCm.Receipt N)) :
    (HistoryDemandLiveInputCm.bank
      (fun i=>if i=HistoryDemandLiveInputCm.mainLedger then
        (WideNarrowHistoryCm.output lo hi wide).reverse++
          (Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) main).reverse
        else [])
      (fun _=>[]) []) (.inl HistoryDemandLiveInputCm.mainLedger) =
      (Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) (main++wide.map WideNarrowReceiptCm.Receipt.record)).reverse := by
  simp [HistoryDemandLiveInputCm.bank,WideNarrowHistoryCm.output,Packing.batch,List.flatMap_append,List.reverse_append]

end CofinalWideFirstHistoryCm

#print axioms CofinalWideFirstHistoryCm.extended
#print axioms CofinalWideFirstHistoryCm.survey_receipt
