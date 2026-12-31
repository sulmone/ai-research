/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGroupedAndWideCm
public import MainJoinedSignedDriverCm

public section

/-! The native Main signed batch reads the capped private archive
in place on the cofinal carrier. Its queue registers are local to
the continuation. -/
noncomputable section
namespace CofinalMainSignedMountCm

open BitTape BitXCode
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place)
open BitTape.Private.Entry (Setting)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (context)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open BitReachedDescentCharge (perLaunchBudget)
open RetimedMainCallbackCm (Plan)
open InitialMainSignedLedgerCm (ReachedRow Cap)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33500
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 130000

abbrev Cofinal := CofinalGroupedAndWideCm.Tape
abbrev Queue := Reg ⊕ Unit
abbrev Tape := Cofinal ⊕ Queue
abbrev Driver := CappedPrivateDescendantBatchCm.Port

@[expose] def mainPort (i : PrivateThenSetupCm.Tape) : Cofinal :=
  .inl (GroupedAuxAfterMainCm.mainPort i)

@[expose] def capPrivate : Cap → PlannedPrivateEntryCm.Tape
  | .inl i => .inl (.inl (.inl i))
  | .inr i => .inr i

@[expose] def capPort (i : Cap) : Cofinal := mainPort (.inl (capPrivate i))

@[expose] def archivePort : Tape := .inl (capPort (.inl PrivateArchiveCapMountCm.ledger))
@[expose] def contextPort : Tape := .inr (.inl .ctx)
@[expose] def signedPort : Tape := .inr (.inl .rev)

@[expose] def phasePort (i : FreshSetupPhaseCm.Tape) : Cofinal :=
  mainPort (PrivateThenSetupCm.setupPort (.inl (.inl (.inr i))))

@[expose] def savedPlanPort : Cofinal := mainPort FreshAuxAfterMainCm.saved

private theorem capPrivate_injective : Function.Injective capPrivate := by
  rintro (i|i) (j|j) h <;> cases h <;> rfl

private theorem capPort_injective : Function.Injective capPort := by
  intro i j h
  exact capPrivate_injective (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))))

@[expose] def driverPort : Driver → Tape
  | .inl i => .inl (capPort i)
  | .inr i => .inr i

private theorem driverPort_injective : Function.Injective driverPort := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (capPort_injective (Sum.inl.inj h))
  · cases h
  · cases h
  · cases h; rfl

def driver := injection driverPort driverPort_injective

def block : Draw.Block Tape := driver.drawSub MainHybridSignedLedgerCm.block

@[expose] def bank (source : Store Cofinal Cell) (scratch : Store Queue Cell) : Store Tape Cell :=
  Sum.elim source scratch

@[expose] def capStore (source : Store Cofinal Cell) : Store Cap Cell := fun i => source (capPort i)

@[expose] def readyStore (source : Store Cofinal Cell) (N lo hi i : ℕ) (key : T) (ledger : List Cell) :
    Store Tape Cell :=
  bank source (Sum.elim (place (context N lo hi key i) [] ledger) (fun _=>[]))

@[expose] def finishStore (source : Store Cofinal Cell) (N lo hi i : ℕ) (key : T) (ledger : List Cell) :
    Store Tape Cell :=
  readyStore source N lo hi i key ledger

theorem archive_tape (source : Store Cofinal Cell) (N lo hi i : ℕ) (key : T) (ledger : List Cell) :
    readyStore source N lo hi i key ledger archivePort =
      source (mainPort (.inl (capPrivate (.inl PrivateArchiveCapMountCm.ledger)))) := by rfl

theorem signed_tape (source : Store Cofinal Cell) (N lo hi i : ℕ) (key : T) (ledger : List Cell) :
    finishStore source N lo hi i key ledger signedPort = ledger := by rfl

theorem driver_input (source : Store Cofinal Cell) (N lo hi i : ℕ) (key : T) (ledger : List Cell) :
    ∀ p, CappedPrivateDescendantBatchCm.input (capStore source) N lo hi key i ledger p =
      readyStore source N lo hi i key ledger (driverPort p) := by
  rintro (p|p)
  · rfl
  · cases p <;> rfl

theorem native_exec (source : Store Cofinal Cell) (N lo hi i n : ℕ) (key : T)
    (ledger newest : List Cell) {coins : List Bool} {work : ℕ}
    (ran : MainHybridSignedLedgerCm.block.Exec
      (CappedPrivateDescendantBatchCm.input (capStore source) N lo hi key i ledger)
      (CappedPrivateDescendantBatchCm.output (capStore source) N lo hi key (i+n) newest) coins work) :
    block.Exec (readyStore source N lo hi i key ledger)
      (finishStore source N lo hi (i+n) key newest) coins work := by
  apply driver.drawRun ran
  · intro p
    simpa only [Link.get,driver,injection,Option.elim] using driver_input source N lo hi i key ledger p
  · intro p
    change CappedPrivateDescendantBatchCm.output (capStore source) N lo hi key (i+n) newest p=
      finishStore source N lo hi (i+n) key newest (driverPort p)
    rcases p with p|p
    · rfl
    · cases p <;> rfl
  · rintro (p|p) missing
    · rfl
    · have on := driver.forward (.inr p) (.inr p) rfl
      rw [on] at missing
      cases missing

theorem from_rows {N k S U W top : ℕ} {cost : ℕ→ℕ→ℕ} {c : Plan N} {a : Setting k N}
    {tag levels probes : T} (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : Private.Source.output N (desk N U) (fuel N)≤W)
    (budget : top+fixed W (fuel N)≤perLaunchBudget N) (pos : 0<N)
    (source : Store Cofinal Cell) (lo hi : ℕ) (ledger : List Cell)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool}
    (fit : ∀ row∈rows,row.original.endpoint.a≤N)
    (saved : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse)
    (read : (MainJoinedSignedDriverCm.readRows c a lo hi i rows).read coins=some (receipts,tail)) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool) (numbered : List (Record N)),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧ receipts=numbered.map (frame lo hi) ∧
      numbered.map Prod.fst=completed.map ReachedRow.index ∧ (∀ t∈numbered,CertifiedRecord t.2) ∧
      coins=used++tail ∧
      block.Exec (readyStore source N lo hi i a.key ledger)
        (finishStore source N lo hi (i+rows.length) a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
  obtain ⟨completed,used,numbered,aligned,numberedOrder,seen,printed,ids,certified,suffix,ran⟩ :=
    MainJoinedSignedDriverCm.executed mounted ready paid inputFits outputFits budget
      (capStore source) lo hi pos ledger fit saved read
  exact ⟨completed,used,numbered,aligned,numberedOrder,seen,printed,ids,certified,suffix,
    native_exec source N lo hi i rows.length a.key ledger _ ran⟩

end CofinalMainSignedMountCm

#print axioms CofinalMainSignedMountCm.native_exec
#print axioms CofinalMainSignedMountCm.from_rows
