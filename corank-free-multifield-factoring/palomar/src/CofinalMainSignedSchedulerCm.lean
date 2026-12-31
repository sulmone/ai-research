/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainResidentReadCm
public import CofinalMainSourcePortsCm
public import CofinalMainPrivateRowsCm

public section

/-! Follow the grouped-and-wide cofinal prelude with the native Main
signed block on the next fair suffix. The resident-key and bounds
producer is the explicit deterministic phase between the two. -/
noncomputable section
namespace CofinalMainSignedSchedulerCm

open BitTape BitXCode
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting)
open ExpandedRadixRecoveryCm (injection drawSub overlay)
open ProbePlanNumbersCm (Query saved)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open BitReachedDescentCharge (perLaunchBudget)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open TreeIO (tape)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 135000

abbrev Tape := CofinalMainSignedContextCm.Tape

@[expose] def preludePort (p : CofinalGroupedAndWideCm.Tape) : Tape := .inl (.inl p)

@[expose] def link := injection preludePort (fun _ _ eq=>Sum.inl.inj (Sum.inl.inj eq))

@[expose] def beforeMain (initial : Store Tape Cell) (cofinal : Store CofinalGroupedAndWideCm.Tape Cell) :
    Store Tape Cell := overlay link initial cofinal

@[expose] def admitted (v : View Tape Cell) : Bool :=
  CofinalGroupedAndWideCm.admitted (fun p=>v (preludePort p))

private def idle : Draw.Block Tape := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw

def block (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Tape) : Draw.Block Tape :=
  (link.drawSub (CofinalGroupedAndWideCm.block setup)).seq
    (Draw.Block.choose admitted (resident.draw.seq CofinalMainSignedContextCm.block) idle)

theorem reached {k S U W top : ℕ} {q : Query} {c : Plan q.N} {a : Setting k q.N}
    {cost : ℕ→ℕ→ℕ} {tag levels probes : T}
    (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Tape)
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size+1≤W) (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N)≤W)
    (budget : top+fixed W (fuel q.N)≤perLaunchBudget q.N)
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
      bits=used++tail ∧ Draw.Covers w 0 (prior++used) ∧
      (block setup resident).Exec m
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore source q.N lo hi rows.length a.key
            ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
        (prior++used) (opening+1+(keyWork+1+
          (CofinalMainSignedContextCm.fare q a.key lo hi+1+
            (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)))+2)) := by
  obtain ⟨completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,suffix,ran⟩ :=
    CofinalMainSignedMountCm.from_rows mounted ready paid inputFits outputFits budget q.positive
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
    Draw.covers_append.mpr ⟨left,by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp usedCover⟩
  exact ⟨completed,used,numbered,rowsEq,order,recorded,printed,numberedOrder,certified,suffix,covers,
    by simpa only [block,List.nil_append,Nat.zero_add] using front.seq enter⟩

end CofinalMainSignedSchedulerCm

#print axioms CofinalMainSignedSchedulerCm.reached
