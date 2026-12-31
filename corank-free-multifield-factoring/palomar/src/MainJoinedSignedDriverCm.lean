/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridSignedLedgerCertifiedCm
public import MainHybridFairReaderCm
public import MainStreamedDebitCm

@[expose] public section

/-! Observe the live Main roots in chronological capped-private order.
The observed retained receipts give the actual signed-ledger execution
and the same unread fair-bit suffix. -/
noncomputable section
namespace MainJoinedSignedDriverCm

open BitTape BitXCode
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting)
open BitTape.Private.FactorScan (tree)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (map_mean)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainStreamedDebitCm (parse SoundSource signedReader signed_failure)
open RetimedMainCallbackCm (Plan)
open MainHybridFairReaderCm (root root_eq)
open MainSettledSettingCm (coordinates)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantWalkCm (Trace receipt)
open InitialMainSignedLedgerCm (ReachedRow)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open BitReachedDescentCharge (perLaunchBudget)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open PrivateWordProduct (Records)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6500000

variable {N k : ℕ}

def readRows (c : Plan N) (a : Setting k N) (lo hi : ℕ) : ℕ → List (Row N) → Reader (List T)
  | _,[] => .done []
  | i,row::rows => (parse (root c a) row.factors).bind fun o =>
      (readRows c a lo hi (i+1) rows).bind fun saved =>
        .done (receipt lo hi i a.s.Q a.s.r row o :: saved)

def failedReceipt (r : T) : ℝ :=
  if r.left.right.left = T.tag 0 then 1 else 0

def failures (receipts : List T) : ℝ := (receipts.map failedReceipt).sum

def incomplete (receipts : List T) : ℝ := if 0 < failures receipts then 1 else 0

theorem receipt_failed (lo hi i Q r : ℕ) (row : Row N) (o : Outcome N Records) :
    failedReceipt (receipt lo hi i Q r row o) = MainStreamedDebitCm.failed (result Q r row o) := by
  unfold failedReceipt receipt PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output
  cases result Q r row o <;>
    simp [BitTape.Private.FactorScan.tree,T.left,T.right,T.tag,MainStreamedDebitCm.failed,Outcome.failedFlag]

theorem observed_trace (c : Plan N) (a : Setting k N) (lo hi W : ℕ) :
    ∀ (rows : List (Row N)), (∀ row∈rows,row.original.endpoint.a≤N) →
      ∀ {i : ℕ} {bits tail : List Bool} {receipts : List T},
      (readRows c a lo hi i rows).read bits=some (receipts,tail) →
      ∃ work, Trace coordinates a.key lo hi a.s.Q a.s.r 20 W (MainHybridReaderCm.source c a)
        i rows receipts bits tail work := by
  intro rows
  induction rows with
  | nil =>
    intro _ i bits tail receipts hit
    change some ([],bits)=some (receipts,tail) at hit
    cases hit
    exact ⟨0,Trace.done i bits⟩
  | cons row rows ih =>
    intro fit i bits tail receipts hit
    rw [readRows,execute_bind] at hit
    cases first : (parse (root c a) row.factors).read bits with
    | none =>
      simp only [first] at hit
      cases hit
    | some packet =>
      obtain ⟨o,middle⟩ := packet
      simp only [first,execute_bind] at hit
      cases next : (readRows c a lo hi (i+1) rows).read middle with
      | none =>
        simp only [next] at hit
        cases hit
      | some packet =>
        obtain ⟨saved,rest⟩ := packet
        simp only [next,Reader.read,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        have first' : BitDirectPrivateSlots.primes (MainHybridReaderCm.source c a) row.factors bits=some (o,middle) := by
          simpa only [MainStreamedDebitCm.read_eq,root_eq] using first
        obtain ⟨work,trace⟩ := ih (fun row h=>fit row (List.mem_cons_of_mem _ h)) next
        exact ⟨_,Trace.next (fit row List.mem_cons_self) first' trace⟩

private theorem row_debit (c : Plan N) (a : Setting k N) (lo hi i : ℕ) (row : Row N)
    (fits : row.original.endpoint.a≤N)
    (sound : SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors)
    {ε : ℝ} (ε0 : 0≤ε)
    (good : ∀ pe∈row.factors,(root c a pe.1).mean MainStreamedDebitCm.failed≤ε) :
    (parse (root c a) row.factors).mean (fun o=>failedReceipt (receipt lo hi i a.s.Q a.s.r row o)) ≤
      (N.size:ℝ)*ε := by
  have exactSound : SoundSource a.s.Q a.s.r (fun p=>(root c a p).read) row.factors := by
    simpa only [root_eq] using sound
  have paid := MainStreamedDebitCm.capped_debit a.s.Q a.s.r 0 i row (root c a) exactSound ε0 fits good
  rw [signedReader,map_mean] at paid
  simp_rw [signed_failure] at paid
  simpa only [receipt_failed] using paid

theorem debit (c : Plan N) (a : Setting k N) (lo hi : ℕ)
    {ε : ℝ} (ε0 : 0≤ε) :
    ∀ (rows : List (Row N)), (∀ row∈rows,row.original.endpoint.a≤N) →
      (∀ row∈rows, SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors) →
      (∀ row∈rows,∀ pe∈row.factors,(root c a pe.1).mean MainStreamedDebitCm.failed≤ε) →
      ∀ i, (readRows c a lo hi i rows).mean failures≤(rows.length:ℝ)*((N.size:ℝ)*ε) := by
  intro rows
  induction rows with
  | nil =>
    intro _ _ _ i
    simp [readRows,Reader.mean,failures]
  | cons row rows ih =>
    intro fit sound good i
    let p := parse (root c a) row.factors
    let next := readRows c a lo hi (i+1) rows
    let bill := fun o=>failedReceipt (receipt lo hi i a.s.Q a.s.r row o)
    have first := row_debit c a lo hi i row (fit row List.mem_cons_self)
      (sound row List.mem_cons_self) ε0 (good row List.mem_cons_self)
    have later := ih
      (fun r mem=>fit r (List.mem_cons_of_mem _ mem))
      (fun r mem=>sound r (List.mem_cons_of_mem _ mem))
      (fun r mem=>good r (List.mem_cons_of_mem _ mem)) (i+1)
    have meanExact : (readRows c a lo hi i (row::rows)).mean failures =
        p.mean bill+next.mean failures := by
      have suffixMean (o : Outcome N Records) :
          (next.bind fun saved=>.done (receipt lo hi i a.s.Q a.s.r row o::saved)).mean failures =
            bill o+next.mean failures := by
        rw [mean_bind]
        change next.mean (fun saved=>bill o+failures saved)=_
        rw [mean_add,mean_const]
      rw [readRows,mean_bind]
      change p.mean (fun o=>(next.bind fun saved=>.done (receipt lo hi i a.s.Q a.s.r row o::saved)).mean failures)=_
      simp_rw [suffixMean]
      exact (mean_add p bill (fun _=>next.mean failures)).trans
        (congrArg (fun x=>p.mean bill+x) (mean_const p _))
    rw [meanExact]
    exact (add_le_add first later).trans_eq (by
      simp only [List.length_cons,Nat.cast_succ]
      ring)

private theorem failure_indicator_le (receipts : List T) : incomplete receipts ≤ failures receipts := by
  have count (r : T) : failedReceipt r=(if r.left.right.left=T.tag 0 then 1 else 0 : ℕ) := by
    unfold failedReceipt
    split <;> norm_num
  let bad := fun r : T=>if r.left.right.left=T.tag 0 then (1:ℕ) else 0
  have cast : failures receipts=(((receipts.map bad).sum:ℕ):ℝ) := by
    unfold failures
    rw [Nat.cast_list_sum,List.map_map]
    have same : failedReceipt = fun r => (bad r:ℝ) := funext count
    exact congrArg (fun xs : List ℝ => xs.sum) (congrArg (fun f : T→ℝ => receipts.map f) same)
  rw [incomplete,cast]
  split
  · rename_i positive
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp positive)
  · exact Nat.cast_nonneg _

theorem failure_probability (c : Plan N) (a : Setting k N) (lo hi i : ℕ) (rows : List (Row N))
    (fit : ∀ row∈rows,row.original.endpoint.a≤N)
    (sound : ∀ row∈rows,SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors)
    {ε : ℝ} (ε0 : 0≤ε)
    (good : ∀ row∈rows,∀ pe∈row.factors,(root c a pe.1).mean MainStreamedDebitCm.failed≤ε) :
    (readRows c a lo hi i rows).mean incomplete≤(rows.length:ℝ)*((N.size:ℝ)*ε) :=
  (PrintedDovetailRound.mean_mono _ failure_indicator_le).trans (debit c a lo hi ε0 rows fit sound good i)

theorem finite_prefix (c : Plan N) (a : Setting k N) (lo hi i : ℕ) (rows : List (Row N))
    (fit : ∀ row∈rows,row.original.endpoint.a≤N)
    (sound : ∀ row∈rows,SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors)
    {ε : ℝ} (ε0 : 0≤ε)
    (good : ∀ row∈rows,∀ pe∈row.factors,(root c a pe.1).mean MainStreamedDebitCm.failed≤ε)
    (drawBound suffix : ℕ) (time : (readRows c a lo hi i rows).depth≤drawBound)
    (pay : List Bool→ℝ) (cap : ∀ xs,pay xs≤1) :
    uniform (drawBound+suffix) (fun bits=>match (readRows c a lo hi i rows).read bits with
      | none => 0
      | some (receipts,rest) => incomplete receipts*pay (rest.take suffix)) ≤
      (rows.length:ℝ)*((N.size:ℝ)*ε) := by
  have suffixBound (receipts : List T) :
      uniform suffix (fun rest => incomplete receipts * pay rest) ≤ incomplete receipts := by
    have nonneg : 0 ≤ incomplete receipts := by
      unfold incomplete
      split <;> norm_num
    calc
      _ ≤ uniform suffix (fun _ => incomplete receipts) :=
        FairCursorLaw.uniform_mono suffix _ _ (fun xs _=>mul_le_of_le_one_right nonneg (cap xs))
      _ = _ := uniform_const suffix _
  calc
    _ = (readRows c a lo hi i rows).mean
        (fun receipts => uniform suffix (fun rest => incomplete receipts * pay rest)) :=
      by
        refine Eq.trans ?_ (uniform_suffix (readRows c a lo hi i rows) drawBound suffix time
          (fun receipts rest => incomplete receipts * pay rest))
        apply congrArg (uniform (drawBound + suffix))
        funext bits
        cases (readRows c a lo hi i rows).read bits with
        | none => rfl
        | some packet => cases packet; rfl
    _ ≤ _ := (PrintedDovetailRound.mean_mono _ suffixBound).trans
      (failure_probability c a lo hi i rows fit sound ε0 good)

theorem executed {S U W top : ℕ} {cost : ℕ→ℕ→ℕ} {c : Plan N} {a : Setting k N}
    {tag levels probes : T} (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : Private.Source.output N (desk N U) (fuel N)≤W)
    (budget : top+fixed W (fuel N)≤perLaunchBudget N)
    (m : Store InitialMainSignedLedgerCm.Cap Cell) (lo hi : ℕ) (pos : 0<N) (ledger : List Cell)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool}
    (fit : ∀ row∈rows,row.original.endpoint.a≤N)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row=>FullPrivateParityCm.augmented row.retained)).reverse)
    (read : (readRows c a lo hi i rows).read coins=some (receipts,tail)) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool) (numbered : List (Record N)),
      completed.map ReachedRow.row=rows ∧ completed.map ReachedRow.index=List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi)=receipts ∧ receipts=numbered.map (frame lo hi) ∧
      numbered.map Prod.fst=completed.map ReachedRow.index ∧ (∀ t∈numbered,CertifiedRecord t.2) ∧
      coins=used++tail ∧
      MainHybridSignedLedgerCm.block.Exec (CappedPrivateDescendantBatchCm.input m N lo hi a.key i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi a.key (i+rows.length)
          ((batch (ReachedRow.output 0 lo hi) completed).reverse++ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) := by
  obtain ⟨_,trace⟩ := observed_trace c a lo hi W rows fit read
  obtain ⟨completed,used,matched,order,reported,suffix,run⟩ := MainHybridSignedLedgerCm.reached
    mounted ready paid inputFits outputFits budget m lo hi pos trace ledger saved
  obtain ⟨numbered,printed,ids,valid⟩ := MainHybridNumberedFactorProofCm.recorded c a ready.geometry trace
  exact ⟨completed,used,numbered,matched,order,reported,printed,ids.trans order.symm,valid,suffix,run⟩

end MainJoinedSignedDriverCm

#print axioms MainJoinedSignedDriverCm.observed_trace
#print axioms MainJoinedSignedDriverCm.failure_probability
#print axioms MainJoinedSignedDriverCm.finite_prefix
#print axioms MainJoinedSignedDriverCm.executed
