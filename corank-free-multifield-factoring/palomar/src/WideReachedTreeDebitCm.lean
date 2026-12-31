module

public import WideReachedGateCm
public import WideReachedChildBookCm
import all RelaxedTerminalReaderCm

@[expose] public section

/-! The exact mounted wide recursion pays its failure debit when each
reached clean carrier has the local count bounds and its marked children
meet the same local contract. The reader itself retains Brown's stopping. -/
noncomputable section
namespace WideReachedTreeDebitCm

open Finset FifthIncoming FairStoppedSuffix
open ReachedProductMeanDraft (avg)
open MainInternalChildLoop (Outcome ordered)
open MainInternalDepthFirst (budgetScale)
open MainInternalRequestLoop (Word)
open FifthPrintedGateWiring (accepts)
open AuxiliaryExecutedArguments (rational algebraic)
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryExecutedFrameGate (Numeric)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open ReachedAuxiliarySource (inPrimeInterval)
open WideReachedGateCm (rationalPoints ordinaryPoints admissibleMode)
open WideReachedFrameQuotaCm (Prices)
open WideReachedTrialLawCm (domain)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 5700000

variable {N : ℕ}

def failure (o : Outcome N Word) : ℝ := if o.failedFlag then 1 else 0

structure Resident (c : Mount N) : Prop where
  positive : 0 < N
  Q : c.field.Q ∈ fieldPrimes c.field.S.height
  r : c.field.r ∈ offsets c.field.S.height
  base : 8 ≤ c.field.S.base
  inverse : 0 < c.field.S.inverse
  rational : Numeric N c.rational

structure Local (c : Mount N) (R : Frame) (m : Mode) (K : Finset FieldIncidences.Point) : Prop where
  prime : m.prime.Prime
  admissible : admissibleMode c.field.Q c.field.r m
  box : 16 ≤ c.field.S.height * R.width
  algebraicBudget : Numeric N R.child
  rationalSubset : rationalPoints c R m ⊆ domain c R m
  ordinarySubset : ordinaryPoints c R m ⊆ rationalPoints c R m
  cleanSubset : K ⊆ ordinaryPoints c R m
  arguments : ∀ v ∈ K, rational m.tag c.field.Q c.field.r v ≤ N^3 ∧ algebraic m.parent c.field.F v ≤ N^3
  price : Prices c.field.S.inverse (domain c R m) (rationalPoints c R m) (ordinaryPoints c R m) K

def Good (c : Mount N) (m : Mode) : List Frame → Prop
  | [] => False
  | R :: rows => ∃ K, Local c R m K ∧ ∀ v ∈ K, ∀ fs,
      accepts R.child (algebraic m.parent c.field.F v) fs →
      ∀ q ∈ ordered c.field.S.base c.field.bad fs,
        inPrimeInterval c.field.S.base c.field.S.first.child q = true ∧
        Good c (.internal q (FifthSourceIncidence.pointSlope q v)) (BitTape.Public.lookup q rows)
termination_by rows => rows.length
decreasing_by exact (BitTape.Public.suffix q rows).length_le.trans_lt (by simp)

private theorem child_card (c : Mount N) (rows : List Frame) (q : ℕ) (s : ZMod q)
    (debit : (WideReachedChildBookCm.reader c rows q s).mean failure ≤ 1/(budgetScale N : ℝ)) :
    budgetScale N * ((univ : Finset (WideReachedChildBookCm.Book c rows)).filter
      (fun t => (WideReachedChildBookCm.book c rows q s t).failedFlag=true)).card ≤
      Fintype.card (WideReachedChildBookCm.Book c rows) := by
  let inhabit := MainInternalRecursiveExecution.tapeNonempty Bool (WideReachedChildBookCm.depth c rows)
  rw [WideReachedChildBookCm.law,avg] at debit
  have count : (∑ t : WideReachedChildBookCm.Book c rows, failure (WideReachedChildBookCm.book c rows q s t)) =
      (((univ : Finset (WideReachedChildBookCm.Book c rows)).filter
        (fun t => (WideReachedChildBookCm.book c rows q s t).failedFlag=true)).card : ℝ) := by
    unfold failure
    rw [←Finset.sum_filter]
    simp
  rw [count] at debit
  have cpos : 0 < (Fintype.card (WideReachedChildBookCm.Book c rows) : ℝ) := by positivity
  have pos : 0 < (budgetScale N : ℝ) := by unfold budgetScale; positivity
  have paid := (div_le_div_iff₀ cpos pos).mp debit
  rw [one_mul,mul_comm] at paid
  exact_mod_cast paid

theorem descend (c : Mount N) (resident : Resident c) (m : Mode) (rows : List Frame) (ready : Good c m rows) :
    (RelaxedTerminalReaderCm.descendReader c m rows).mean failure ≤ 1/(budgetScale N : ℝ) := by
  induction size : rows.length using Nat.strong_induction_on generalizing m rows with
  | ind n ih =>
    cases rows with
    | nil => rw [Good] at ready; exact ready.elim
    | cons R rows =>
      rw [Good] at ready
      obtain ⟨K,cell,child⟩ := ready
      let book := WideReachedChildBookCm.book c rows
      let read := WideReachedChildBookCm.reader c rows
      let occupied := MainInternalRecursiveExecution.tapeNonempty Bool (WideReachedChildBookCm.depth c rows)
      have next (v : FieldIncidences.Point) (hv : v ∈ K) (fs : SmallPart.Factors)
          (accepted : accepts R.child (algebraic m.parent c.field.F v) fs)
          (q : ℕ) (hq : q ∈ ordered c.field.S.base c.field.bad fs) :
          budgetScale N * ((univ : Finset (WideReachedChildBookCm.Book c rows)).filter
            (fun t => (book q (FifthSourceIncidence.pointSlope q v) t).failedFlag=true)).card ≤
            Fintype.card (WideReachedChildBookCm.Book c rows) := by
        obtain ⟨live,good⟩ := child v hv fs accepted q hq
        let s := FifthSourceIncidence.pointSlope q v
        have limited := (BitTape.Public.suffix q rows).length_le.trans_lt
          (show rows.length < n by rw [←size]; simp)
        apply child_card c rows q s
        rw [WideReachedChildBookCm.reader,ite_eq_left live]
        exact ih _ limited _ _ good rfl
      have gates := WideReachedGateCm.gates c R m book resident.positive resident.base cell.prime
        cell.admissible resident.Q resident.r resident.rational cell.algebraicBudget
        (cell.cleanSubset.trans cell.ordinarySubset) cell.cleanSubset cell.arguments next
      rw [RelaxedTerminalReaderCm.descendReader]
      exact WideReachedFrameDebitCm.debit c R m rows cell.prime.pos resident.Q resident.r cell.box
        resident.inverse read book (WideReachedChildBookCm.law c rows)
        cell.rationalSubset cell.ordinarySubset cell.cleanSubset gates cell.price

theorem source (c : Mount N) (resident : Resident c) (p : ℕ)
    (live : inPrimeInterval c.field.S.base c.field.S.first.parent p = true)
    (ready : Good c (.source p) (c.field.S.first::c.field.S.tail)) :
    (RelaxedTerminalReaderCm.rootReader c p).mean failure ≤ 1/(budgetScale N : ℝ) := by
  rw [RelaxedTerminalReaderCm.rootReader,ite_eq_left live]
  exact descend c resident _ _ ready

end WideReachedTreeDebitCm

#print axioms WideReachedTreeDebitCm.source
