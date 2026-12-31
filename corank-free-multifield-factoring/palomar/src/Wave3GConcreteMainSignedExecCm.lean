/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainResidentFeedCm
public import CofinalPaidMainSchedulerCm
public import CofinalPublicReceiptCostCm
public import CofinalOversampleMainTrimCm
public import CofinalPrepareReceiptsCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainSignedSchedulerCm

@[expose] public section

/-! Concrete execution steps for Main signed scheduling and post-Main
receipt preparation, composing the resident feed (which clears the
Stage-1 setup payload on `Compact.Stack.d`), the paid scheduler,
the public receipt cost, the oversample trim and the receipt preparer. -/
noncomputable section
namespace Wave3GConcreteMainSignedExecCm

open BitTape BitXCode BitYBackend
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting)
open ExpandedRadixRecoveryCm (drawSub)
open ProbePlanNumbersCm (Query saved)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open MainSettledSettingCm (coordinates)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainSignedSchedulerCm (Tape preludePort beforeMain admitted)
open TreeIO (tape)
open CofinalMainSignedSchedulerCm (link)
open private idle from CofinalMainSignedSchedulerCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 135000

/-- Feed the resident Main entry registers from the reached grouped band
packet and the original packed index (clearing `Compact.Stack.d`), then
run the paid Main scheduler. The caller supplies the resident stage
execution on the fed store instead of a raw `resident.Exec`. -/
theorem paid_main_with_feed {k S U W top : ℕ} {q : Query} {c : Plan q.N}
    {a : Setting k q.N} {cost : ℕ→ℕ→ℕ} {tag levels probes : T}
    (setup : Draw.Block PrivateThenSetupCm.Setup)
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size+1≤W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N)≤W)
    (m : Store Tape Cell) {start source : Store CofinalGroupedAndWideCm.Tape Cell}
    {prior : List Bool} {opening keyWork : ℕ} (w : Stream)
    (initial : ∀ i,m (preludePort i)=start i)
    (opened : (CofinalGroupedAndWideCm.block setup).Exec start source prior opening)
    (left : Draw.Covers w 0 prior)
    (live : admitted (peek (beforeMain m source))=true)
    (lo hi : ℕ) (ledger : List Cell)
    (p : CofinalAuxInputCm.Plan) (N k' limit : ℕ)
    (sourceBands : (beforeMain m source) CofinalMainResidentFeedCm.bands =
      tape (CofinalAuxInputCm.output p).left)
    (argFree : (beforeMain m source) (.inr (.inr .arg))=[])
    (resultFree : (beforeMain m source) (.inr (.inr .first))=[])
    (flagFree : (beforeMain m source) (.inr (.inr .second))=[])
    (original : CofinalMainResidentFeedCm.readyWith (beforeMain m source) []
      (CofinalMainOptionsCm.word .x)=Compact.bin N)
    (scheduled : CofinalMainResidentFeedCm.readyWith (beforeMain m source) []
      (CofinalMainOptionsCm.word .j)=Compact.bin (BitYBatch.pack k' limit))
    (residentStage : let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
      CofinalMainResidentStageCm.block.Exec
        (CofinalMainOptionsCm.output
          (CofinalMainResidentFeedCm.readyWith (beforeMain m source) encoded) k')
        (CofinalMainResidentFeedCm.readyWith
          (CofinalMainSignedContextCm.start source a.key lo hi ledger) encoded) keyWork)
    (plan : source savedPlanPort=tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {bits tail : List Bool}
    (fit : ∀ row∈rows,row.original.endpoint.a≤q.N)
    (savedRows : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse)
    (right : Draw.Covers (Fair.drop prior.length w) 0 bits)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read bits=some (receipts,tail)) :
    ∃ (feedWork : ℕ) (completed : List (ReachedRow q.N)) (used : List Bool)
      (numbered : List (Record q.N)),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧ receipts=numbered.map (frame lo hi) ∧
      numbered.map Prod.fst=completed.map ReachedRow.index ∧ (∀ t∈numbered,CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top+fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      bits=used++tail ∧ Draw.Covers w 0 (prior++used) ∧
      (CofinalMainSignedSchedulerCm.block setup CofinalMainResidentFeedCm.block).Exec m
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD source)
            q.N lo hi rows.length a.key
            ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
        (prior++used) (opening+1+(feedWork+1+
          (CofinalMainSignedContextCm.fare q a.key lo hi+1+
            (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)))+2)) := by
  obtain ⟨feedWork, key⟩ := CofinalMainResidentFeedCm.installed
    (m := beforeMain m source)
    (out := CofinalMainSignedContextCm.start source a.key lo hi ledger)
    p N k' limit sourceBands argFree resultFree flagFree original scheduled residentStage
  rw [CofinalMainResidentFeedCm.clearMainD_start] at key
  let source' := CofinalMainResidentFeedCm.clearSourceD source
  have plan' : source' savedPlanPort = tape (saved q) :=
    (CofinalMainResidentFeedCm.clearSourceD_other source (by nofun)).trans plan
  have savedRows' : source' (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse :=
    (CofinalMainResidentFeedCm.clearSourceD_other source (by nofun)).trans savedRows
  obtain ⟨completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,measured,suffix,ran⟩ :=
    CofinalPaidMainMountCm.from_rows mounted ready paid inputFits outputFits q.positive
      source' lo hi ledger fit savedRows' observed
  have normalized : CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore source' q.N lo hi 0 a.key ledger)
      (CofinalMainSignedMountCm.finishStore source' q.N lo hi rows.length a.key
        ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
      used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
    simpa only [Nat.zero_add] using ran
  have onTape := CofinalMainSignedContextCm.native_after_plan source' q a.key lo hi ledger _ plan' normalized
  have next := key.draw.seq onTape
  have enter := Draw.Block.choose_yes (D:=idle) (cond:=admitted) live next
  have front := drawSub link preludePort (fun _=>rfl) (m:=m) opened (fun i=>(initial i).symm)
  have usedCover : Draw.Covers (Fair.drop prior.length w) 0 used := by
    rw [suffix] at right
    exact (Draw.covers_append.mp right).1
  have covers : Draw.Covers w 0 (prior++used) :=
    Draw.covers_append.mpr ⟨left,by simpa only [Nat.zero_add,Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp usedCover⟩
  exact ⟨feedWork,completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,measured,
    suffix,covers,by simpa only [CofinalMainSignedSchedulerCm.block,List.nil_append] using front.seq enter⟩

end Wave3GConcreteMainSignedExecCm

#print axioms Wave3GConcreteMainSignedExecCm.paid_main_with_feed
