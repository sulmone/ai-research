module

public import WideReachedFrameDebitCm

public section

/-! Materialize a finite averaging type for the reached child readers.
The abstract common depth is a proof bound. The physical interpreter
still reads only the bits each child actually reaches. -/
noncomputable section
namespace WideReachedChildBookCm

open Finset FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedProductMeanDraft (avg avg_const avg_prod)
open MainInternalChildLoop (Tape Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open BitAuxiliaryNumberSchedule (Frame)
open ReachedAuxiliarySource (inPrimeInterval interval_iff)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 4800000

private theorem boolMean (p : Bool → ℝ) : avg p = (p false+p true)/2 := by
  simp [avg,add_comm]

private theorem tapeNonempty (d : ℕ) : Nonempty (Tape Bool d) :=
  MainInternalRecursiveExecution.tapeNonempty Bool d

@[expose] def sample {α : Type} (fallback : α) : Reader α → (n : ℕ) → Tape Bool n → α
  | .done a, _, _ => a
  | .draw _ _, 0, _ => fallback
  | .draw l r, n+1, (coin,t) => if coin then sample fallback r n t else sample fallback l n t

theorem sample_mean {α : Type} (fallback : α) (reader : Reader α) (n : ℕ)
    (room : reader.depth ≤ n) (pay : α → ℝ) :
    reader.mean pay = avg (fun t : Tape Bool n => pay (sample fallback reader n t)) := by
  induction reader generalizing n with
  | done a =>
    let inhabited := tapeNonempty n
    exact (avg_const _ _).symm
  | draw l r il ir =>
    cases n with
    | zero => simp [Reader.depth] at room
    | succ n =>
      have room' : l.depth≤n ∧ r.depth≤n := by simpa [Reader.depth] using room
      rw [Reader.mean,il n room'.1,ir n room'.2]
      let f (b : Bool) (t : Tape Bool n) := pay (if b then sample fallback r n t else sample fallback l n t)
      calc
        _ = avg (fun b => avg (f b)) := (boolMean _).symm
        _ = avg (fun t : Bool × Tape Bool n => f t.1 t.2) := (avg_prod f).symm
        _ = _ := rfl

variable {N : ℕ}

@[expose] def reader (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
  if inPrimeInterval c.field.S.base c.field.S.first.child q then
    RelaxedTerminalReaderCm.descendReader c (.internal q s) (BitTape.Public.lookup q rows)
  else .done .failed

theorem reader_eq (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q) :
    (reader c rows q s).read = c.children rows q s := by
  unfold reader Mount.children
  split
  · exact RelaxedTerminalReaderCm.descend_eq _ _ _
  · rfl

private def maxSlope (c : Mount N) (rows : List Frame) (q : ℕ) : ℕ :=
  if positive : 0 < q then
    letI : NeZero q := ⟨positive.ne'⟩
    univ.sup (fun s : ZMod q => (reader c rows q s).depth)
  else 0

def depth (c : Mount N) (rows : List Frame) : ℕ :=
  (range (c.field.S.first.child+1)).sup (maxSlope c rows)

theorem fits (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q) : (reader c rows q s).depth ≤ depth c rows := by
  by_cases live : inPrimeInterval c.field.S.base c.field.S.first.child q = true
  · obtain ⟨prime,_,below⟩ := (interval_iff c.field.rh c.field.grh _ _ _).mp live
    have hq : q ∈ range (c.field.S.first.child+1) := mem_range.mpr (Nat.lt_succ_iff.mpr below)
    apply le_trans _ (Finset.le_sup hq)
    unfold maxSlope
    rw [dite_eq_left prime.pos]
    let accepted : NeZero q := ⟨prime.ne_zero⟩
    exact Finset.le_sup (f := fun t : ZMod q => (reader c rows q t).depth) (Finset.mem_univ s)
  · rw [reader,ite_eq_right live]
    exact Nat.zero_le _

abbrev Book (c : Mount N) (rows : List Frame) := Tape Bool (depth c rows)

def book (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q) (t : Book c rows) :=
  sample .failed (reader c rows q s) (depth c rows) t

theorem law (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q) (pay : Outcome N Word → ℝ) :
    (reader c rows q s).mean pay = avg (fun t => pay (book c rows q s t)) :=
  by
    simpa only [book] using (sample_mean (Outcome.failed : Outcome N Word)
      (reader c rows q s) (depth c rows) (fits c rows q s) pay)

end WideReachedChildBookCm

#print axioms WideReachedChildBookCm.law
