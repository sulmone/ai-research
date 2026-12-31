/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPaidMainMountCm
public import CofinalMainSignedSchedulerCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainSignedSchedulerCm

@[expose] public section

/-! Carry measured Main row work through the original reached
cofinal scheduler and retain the actual fair suffix. -/
noncomputable section
namespace CofinalPaidMainSchedulerCm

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
set_option maxHeartbeats 6900000
set_option synthInstance.maxSize 135000

theorem reached {k S U W top : ℕ} {q : Query} {c : Plan q.N} {a : Setting k q.N}
    {cost : ℕ→ℕ→ℕ} {tag levels probes : T}
    (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Tape)
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size+1≤W) (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N)≤W)
    (m : Store Tape Cell) {start source : Store CofinalGroupedAndWideCm.Tape Cell}
    {prior : List Bool} {opening keyWork : ℕ} (w : Stream)
    (initial : ∀ i,m (preludePort i)=start i)
    (opened : (CofinalGroupedAndWideCm.block setup).Exec start source prior opening)
    (left : Draw.Covers w 0 prior)
    (live : admitted (peek (beforeMain m source))=true)
    (lo hi : ℕ) (ledger : List Cell)
    (key : resident.Exec (beforeMain m source)
      (CofinalMainSignedContextCm.start source a.key lo hi ledger) keyWork)
    (plan : source savedPlanPort=tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {bits tail : List Bool}
    (fit : ∀ row∈rows,row.original.endpoint.a≤q.N)
    (savedRows : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse)
    (right : Draw.Covers (Fair.drop prior.length w) 0 bits)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read bits=some (receipts,tail)) :
    ∃ (completed : List (ReachedRow q.N)) (used : List Bool) (numbered : List (Record q.N)),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧ receipts=numbered.map (frame lo hi) ∧
      numbered.map Prod.fst=completed.map ReachedRow.index ∧ (∀ t∈numbered,CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top+fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      bits=used++tail ∧ Draw.Covers w 0 (prior++used) ∧
      (CofinalMainSignedSchedulerCm.block setup resident).Exec m
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore source q.N lo hi rows.length a.key
            ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
        (prior++used) (opening+1+(keyWork+1+
          (CofinalMainSignedContextCm.fare q a.key lo hi+1+
            (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)))+2)) := by
  obtain ⟨completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,measured,suffix,ran⟩ :=
    CofinalPaidMainMountCm.from_rows mounted ready paid inputFits outputFits q.positive
      source lo hi ledger fit savedRows observed
  have normalized : CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore source q.N lo hi 0 a.key ledger)
      (CofinalMainSignedMountCm.finishStore source q.N lo hi rows.length a.key
        ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
      used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
    simpa only [Nat.zero_add] using ran
  have onTape := CofinalMainSignedContextCm.native_after_plan source q a.key lo hi ledger _ plan normalized
  have next := key.draw.seq onTape
  have enter := Draw.Block.choose_yes (D:=idle) (cond:=admitted) live next
  have front := drawSub link preludePort (fun _=>rfl) (m:=m) opened (fun i=>(initial i).symm)
  have usedCover : Draw.Covers (Fair.drop prior.length w) 0 used := by
    rw [suffix] at right
    exact (Draw.covers_append.mp right).1
  have covers : Draw.Covers w 0 (prior++used) :=
    Draw.covers_append.mpr ⟨left,by simpa only [Nat.zero_add,Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp usedCover⟩
  exact ⟨completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,measured,suffix,covers,
    by simpa only [CofinalMainSignedSchedulerCm.block,List.nil_append] using front.seq enter⟩

def price (opening resident context load rowSum : ℕ) :=
  opening + resident + context + load + rowSum + 7

theorem price_exact (opening resident context load rowSum : ℕ) :
    opening+1+(resident+1+(context+1+(load+1+(rowSum+1)))+2) =
      price opening resident context load rowSum := by
  unfold price
  omega

theorem rate {X : ℕ → Type} {a : ℝ} {opening resident context load rowSum : Cost X}
    (openRate : Rate a opening) (residentRate : Rate a resident) (contextRate : Rate a context)
    (loadRate : Rate a load) (rowRate : Rate a rowSum) :
    Rate a (fun N x => price (opening N x) (resident N x) (context N x) (load N x) (rowSum N x)) :=
  (((((openRate.add residentRate).add contextRate).add loadRate).add rowRate).add ((Rate.c 7).widen openRate.sign))

end CofinalPaidMainSchedulerCm

#print axioms CofinalPaidMainSchedulerCm.reached
#print axioms CofinalPaidMainSchedulerCm.price_exact
#print axioms CofinalPaidMainSchedulerCm.rate
