module

public import MainSettledAccessorCm
public import InitialMainSignedLedgerCm
public import FairStoppedSuffix
import all FairStoppedSuffix
public import CappedPrivateDescendantSlotCm

@[expose] public section

/-! Pay the actual ordered private factor read. Reached accepted
descendants feed the signed-row view using the same suffix. -/
noncomputable section
namespace MainStreamedDebitCm

open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateFactorSearchLoop (consReturned)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open CappedPrivateDescendantSlotCm (Row result accepted)
open FifthRationalLedger (evalAtom rationalValue fieldValue)
open BitXCode (T)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 3000000

variable {N : ℕ}

def failed {A : Type} (o : Outcome N A) : ℝ := if o.failedFlag then 1 else 0

def parse (src : ℕ → Reader (Outcome N Word)) : SmallPart.Factors → Reader (Outcome N Records)
  | [] => .done (.row [])
  | e::rest => (src e.1).bind fun o =>
    match o with
    | .failed => .done .failed
    | .factor d proper => .done (.factor d proper)
    | .row w => mapped (parse src rest) (consReturned e w)

theorem read_eq (src : ℕ → Reader (Outcome N Word)) (fs : SmallPart.Factors) :
    (parse src fs).read = primes (fun p => (src p).read) fs := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    funext bits
    rw [parse, execute_bind, primes]
    cases hit : (src e.1).read bits with
    | none => rfl
    | some pair =>
      obtain ⟨o,suffix⟩ := pair
      cases o <;> simp only [Option.bind_some, Reader.read]
      rw [SmallFactorStreamedTrials.read_map, ih]
      unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead
      cases primes (fun p => (src p).read) fs suffix <;> rfl

private theorem unchanged {A : Type} (r : Reader A) (f g : A → ℝ)
    (equal : ∀ {bits tail x}, r.read bits = some (x,tail) → f x=g x) :
    r.mean f = r.mean g := by
  induction r with
  | done x => exact equal (bits:=[]) (tail:=[]) rfl
  | draw l r left right =>
    simp only [Reader.mean]
    rw [left (fun {bits tail x} h => equal (bits:=false::bits) h),
      right (fun {bits tail x} h => equal (bits:=true::bits) h)]

/-- Reached child readers need no separate coin book. Their available
debits add along the one-stream factor traversal. -/
theorem debit (src : ℕ→Reader (Outcome N Word)) (fs : SmallPart.Factors)
    {ε : ℝ} (nonnegative : 0≤ε)
    (each : ∀ e∈fs, (src e.1).mean failed ≤ ε) :
    (parse src fs).mean failed ≤ fs.length*ε := by
  induction fs with
  | nil => simp [parse, failed, Reader.mean, Outcome.failedFlag]
  | cons e fs ih =>
    have next := ih (fun f hit => each f (List.mem_cons_of_mem _ hit))
    have remain : 0≤(fs.length:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) nonnegative
    rw [parse, mean_bind]
    have charging (o : Outcome N Word) :
        ((match o with
          | .failed => Reader.done (.failed : Outcome N Records)
          | .factor d proper => Reader.done (.factor d proper)
          | .row w => mapped (parse src fs) (consReturned e w)).mean failed) ≤
          failed o + fs.length*ε := by
      cases o with
      | failed => simp only [failed, Reader.mean, Outcome.failedFlag, ite_true]; linarith
      | factor d proper =>
        simpa only [failed, Reader.mean, Outcome.failedFlag, Bool.false_eq_true, ite_false, zero_add] using remain
      | row w =>
        rw [map_mean]
        have same : (fun z : Outcome N Records => failed (consReturned e w z)) = failed := by
          funext z
          cases z <;> rfl
        rw [same]
        simpa [failed, Outcome.failedFlag] using next
    have joined := PrintedDovetailRound.mean_mono (src e.1) charging
    rw [mean_add, mean_const] at joined
    have first := each e List.mem_cons_self
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

def Sound (N Q r p : ℕ) (w : Word) : Prop :=
  (∀ a ∈ w, IsUnit (evalAtom N Q r a)) ∧ rationalValue N Q w * fieldValue N Q r w = (p:ZMod N)

private theorem records_value (Q r : ℕ) (records : Records)
    (checked : ∀ e∈records, Sound N Q r e.1.1 e.2) :
    PrivateWordProduct.value N Q r records = (SmallPart.value (records.map Prod.fst):ZMod N) := by
  induction records with
  | nil => simp [PrivateWordProduct.value, SmallPart.value]
  | cons e es ih =>
    have head := (checked e List.mem_cons_self).2
    have tail := ih (fun f mem => checked f (List.mem_cons_of_mem _ mem))
    change (rationalValue N Q e.2*fieldValue N Q r e.2)^e.1.2 *
        PrivateWordProduct.value N Q r es =
      (SmallPart.value (e.1::es.map Prod.fst):ZMod N)
    rw [head, tail]
    simp only [SmallPart.value, Nat.cast_mul, Nat.cast_pow]

def SoundSource (Q r : ℕ) (src : Trial N) (fs : SmallPart.Factors) : Prop :=
  ∀ e ∈ fs, ∀ {bits tail : List Bool} {w : Word}, src e.1 bits=some (.row w,tail) →
    Sound N Q r e.1 w

/-- On reached local word identities, the physical class-row check
adds no failures beyond the actual descendant searches. -/
theorem checked_result (Q r : ℕ) (row : Row N) (src : Trial N)
    (sound : SoundSource Q r src row.factors) {bits tail : List Bool} {o : Outcome N Records}
    (hit : primes src row.factors bits=some (o,tail)) : result Q r row o=o := by
  cases o with
  | failed => rfl
  | factor d proper => rfl
  | row rs =>
    obtain ⟨labels, origins⟩ := BitYSparse.primes_origin src row.factors bits tail rs hit
    have valid : ∀ e ∈ rs, Sound N Q r e.1.1 e.2 := by
      intro e mem
      obtain ⟨coins, rest, found⟩ := origins e mem
      have proper : e.1 ∈ row.factors := labels ▸ List.mem_map_of_mem (f:=Prod.fst) mem
      exact sound e.1 proper found
    have value := records_value Q r rs valid
    rw [labels,row.norm] at value
    have passes : accepted Q r row rs = true := by
      apply (BitPrivateRowVerify.passes_iff _ _ _ _ _ _).mpr
      exact ⟨labels, (fun e mem => (valid e mem).1), value⟩
    exact ite_eq_left passes

def signed (field i : ℕ) : Outcome N Records → Outcome N InitialMainSignedRowCm.SignedRow
  | .failed => .failed
  | .factor d proper => .factor d proper
  | .row rs => .row (InitialMainSignedRowCm.signedRow field i rs)

theorem signed_failure (field i : ℕ) (r : Outcome N Records) :
    failed (signed field i r) = failed r := by cases r <;> rfl

def signedReader (Q r field i : ℕ) (row : Row N)
    (src : ℕ→Reader (Outcome N Word)) : Reader (Outcome N InitialMainSignedRowCm.SignedRow) :=
  mapped (parse src row.factors) (fun o => signed field i (result Q r row o))

theorem signed_read (Q r field i : ℕ) (row : Row N) (src : ℕ→Reader (Outcome N Word))
    (bits : List Bool) :
    (signedReader Q r field i row src).read bits =
      (primes (fun p => (src p).read) row.factors bits).map
        (fun z => (signed field i (result Q r row z.1),z.2)) := by
  rw [signedReader, SmallFactorStreamedTrials.read_map, read_eq]
  unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead
  cases primes (fun p => (src p).read) row.factors bits <;> rfl

theorem initial_debit (Q r field i : ℕ) (row : Row N) (src : ℕ→Reader (Outcome N Word))
    (sound : SoundSource Q r (fun p => (src p).read) row.factors)
    {ε : ℝ} (nonnegative : 0≤ε)
    (each : ∀ e ∈ row.factors, (src e.1).mean failed ≤ ε) :
    (signedReader Q r field i row src).mean failed ≤ row.factors.length*ε := by
  rw [signedReader, map_mean]
  have verify : (parse src row.factors).mean (fun o => failed (signed field i (result Q r row o))) =
      (parse src row.factors).mean failed := by
    apply unchanged
    intro bits tail o reached
    have hit : primes (fun p => (src p).read) row.factors bits=some (o,tail) := by
      rw [←read_eq]
      exact reached
    rw [checked_result Q r row _ sound hit, signed_failure]
  exact verify.le.trans (debit src row.factors nonnegative each)

/-- The same initial signed view limits the per-row debit by the
binary length of its actual capped norm. -/
theorem capped_debit (Q r field i : ℕ) (row : Row N) (src : ℕ→Reader (Outcome N Word))
    (sound : SoundSource Q r (fun p => (src p).read) row.factors)
    {ε : ℝ} (nonnegative : 0≤ε) (normBound : row.original.endpoint.a≤N)
    (each : ∀ e ∈ row.factors, (src e.1).mean failed ≤ ε) :
    (signedReader Q r field i row src).mean failed ≤ (N.size:ℝ)*ε := by
  have prod := PrivateFactorSearchLoop.lengthPrice row.factors row.legal
  rw [row.norm] at prod
  have labelBound : row.factors.length ≤ row.original.endpoint.a.size :=
    ((Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp (prod.trans_lt (Nat.lt_size_self _))).le
  exact (initial_debit Q r field i row src sound nonnegative each).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (labelBound.trans (Nat.size_le_size normBound))) nonnegative)

end MainStreamedDebitCm

#print axioms MainStreamedDebitCm.checked_result
#print axioms MainStreamedDebitCm.capped_debit
