/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedTreeDebitCm
public import WideRetimedMainQueueCm
public import Batteries.Tactic.OpenPrivate
import all RelaxedTerminalReaderCm

@[expose] public section

/-! A finite book for the exact reached wide queue. The book pads the
whole queue once and every callback reads the actual unused suffix. -/
noncomputable section
namespace WideReachedQueueBookCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader)
open MainInternalDepthFirst (budgetScale)
open ReachedProductMeanDraft (avg)
open private deepest drawLength complete from RelaxedTerminalReaderCm
open scoped Classical

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

variable {N : ℕ}

def reader (c : Mount N) : List ℕ → Reader (List (Outcome N Word))
  | [] => .done []
  | p::ps => (rootReader c p).bind (fun o=>mapped (reader c ps) (List.cons o))

def failures (out : List (Outcome N Word)) : ℕ :=
  (out.filter fun o=>o.failedFlag).length

def unusable : Outcome N Word → Bool
  | .row _ => false
  | .failed | .factor _ _ => true

def misses (out : List (Outcome N Word)) : ℕ :=
  (out.filter unusable).length

def foundFactor (out : List (Outcome N Word)) : Prop :=
  ∃ o∈out, ∃ d proper, o=.factor d proper

private theorem mean_mono {α : Type} (r : Reader α) {f g : α→ℝ} (le : ∀ x,f x≤g x) :
    r.mean f≤r.mean g := by
  induction r with
  | done x => exact le x
  | draw l r hl hr => unfold Reader.mean; linarith only [hl,hr]

theorem mean_failures (c : Mount N) (ps : List ℕ) :
    (reader c ps).mean (fun out=>(failures out:ℝ)) =
      (ps.map (fun p=>(rootReader c p).mean WideReachedTreeDebitCm.failure)).sum := by
  induction ps with
  | nil => simp [reader, failures, Reader.mean]
  | cons p ps tail =>
    have counts (o : Outcome N Word) (out : List (Outcome N Word)) :
        (failures (o::out):ℝ)=WideReachedTreeDebitCm.failure o+(failures out:ℝ) := by
      cases o <;> simp [failures,WideReachedTreeDebitCm.failure,Outcome.failedFlag,add_comm]
    rw [reader,mean_bind]
    simp_rw [map_mean,counts,mean_add,mean_const,tail]
    rfl

theorem mean_bound (c : Mount N) (ps : List ℕ)
    (debit : ∀ p∈ps,(rootReader c p).mean WideReachedTreeDebitCm.failure≤1/(budgetScale N:ℝ)) :
    (reader c ps).mean (fun out=>(failures out:ℝ))≤(ps.length:ℝ)/(budgetScale N:ℝ) := by
  rw [mean_failures,div_eq_mul_inv,←one_div]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := debit p List.mem_cons_self
    have tail := ih (fun q hq=>debit q (List.mem_cons_of_mem _ hq))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith only [head,tail]

theorem misses_of_no_factor {out : List (Outcome N Word)} (none : ¬foundFactor out) :
    misses out=failures out := by
  unfold misses failures
  congr 1
  apply List.filter_congr
  intro o mem
  cases o with
  | row _ => rfl
  | failed => rfl
  | factor d proper => exact (none ⟨_,mem,d,proper,rfl⟩).elim

private theorem depth_bind_le {α β : Type} (r : Reader α) (k : α→Reader β) (K : ℕ)
    (bound : ∀ x,(k x).depth≤K) : (r.bind k).depth≤r.depth+K := by
  induction r with
  | done x => simpa only [Reader.bind,Reader.depth,zero_add] using bound x
  | draw l r lo hi =>
    simp only [Reader.bind,Reader.depth]
    omega

private theorem rootDepth {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (p : ℕ) (fits : p.size≤W) :
    (rootReader c p).depth≤RelaxedDescentCm.price c W algCost := by
  obtain ⟨coins,o,len,ran⟩ := deepest (rootReader c p)
  rw [RelaxedTerminalReaderCm.root_eq] at ran
  obtain ⟨used,eq,_,go⟩ := RelaxedDescentCm.run ready algCost reports p fits ran
  rw [List.append_nil] at eq
  rw [←len,eq]
  exact drawLength go

theorem depth_bound {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀ p∈ps,p.size≤W) :
    (reader c ps).depth≤ps.length*RelaxedDescentCm.price c W algCost := by
  induction ps with
  | nil => simp only [reader,Reader.depth,List.length_nil,zero_mul,le_refl]
  | cons p ps ih =>
    have tail := ih (fun q hq=>fits q (List.mem_cons_of_mem _ hq))
    have head := rootDepth ready algCost reports p (fits p List.mem_cons_self)
    unfold reader
    have be := depth_bind_le (rootReader c p) (fun o=>mapped (reader c ps) (List.cons o))
      (ps.length*RelaxedDescentCm.price c W algCost) (fun o=>by
        apply (depth_bind_le (reader c ps) (fun os=>.done (o::os)) 0 (fun _=>le_rfl)).trans
        simpa only [Nat.add_zero] using tail)
    have paid := add_le_add head (le_refl (ps.length*RelaxedDescentCm.price c W algCost))
    exact be.trans (paid.trans_eq (by simp only [List.length_cons,Nat.succ_mul,add_comm]))

abbrev Book (c : Mount N) (ps : List ℕ) := Tape Bool (reader c ps).depth

def outcome (c : Mount N) (ps : List ℕ) (book : Book c ps) : List (Outcome N Word) :=
  WideReachedChildBookCm.sample [] (reader c ps) (reader c ps).depth book

theorem book_misses (c : Mount N) (ps : List ℕ)
    (debit : ∀ p∈ps,(rootReader c p).mean WideReachedTreeDebitCm.failure≤1/(budgetScale N:ℝ)) :
    avg (fun b : Book c ps=>if misses (outcome c ps b)>0 ∧ ¬foundFactor (outcome c ps b) then (1:ℝ) else 0)≤
      (ps.length:ℝ)/(budgetScale N:ℝ) := by
  unfold outcome
  rw [←WideReachedChildBookCm.sample_mean [] (reader c ps) (reader c ps).depth le_rfl
    (fun out=>if misses out>0 ∧ ¬foundFactor out then (1:ℝ) else 0)]
  apply le_trans _ (mean_bound c ps debit)
  apply mean_mono
  intro out
  split
  · rename_i h
    have pos : 0< failures out := misses_of_no_factor h.2 ▸ h.1
    exact Nat.one_le_cast.mpr pos
  · exact Nat.cast_nonneg _

private theorem sample_read {α : Type} (fallback : α) (r : Reader α) (n : ℕ) (t : Tape Bool n)
    {a : α} {tail : List Bool} (hit : r.read (MainInternalFreshTape.toList n t)=some (a,tail)) :
    WideReachedChildBookCm.sample fallback r n t=a := by
  induction r generalizing n with
  | done a₀ => exact congrArg Prod.fst (Option.some.inj hit)
  | draw l r hl hr =>
    cases n with
    | zero => simp [MainInternalFreshTape.toList,Reader.read] at hit
    | succ n =>
      obtain ⟨b,rest⟩ := t
      cases b
      · exact hl n rest hit
      · exact hr n rest hit

theorem book_read (c : Mount N) (ps : List ℕ) (book : Book c ps) :
    ∃ tail,(reader c ps).read (MainInternalFreshTape.toList _ book)=some (outcome c ps book,tail) := by
  let r := reader c ps
  let bits := MainInternalFreshTape.toList r.depth book
  obtain ⟨out,tail,hit⟩ := complete r bits (by rw [MainInternalFreshTape.toListLength])
  exact ⟨tail,by rw [show outcome c ps book=out from sample_read [] r r.depth book hit]; exact hit⟩

end WideReachedQueueBookCm

#print axioms WideReachedQueueBookCm.mean_bound
#print axioms WideReachedQueueBookCm.depth_bound
#print axioms WideReachedQueueBookCm.book_misses
#print axioms WideReachedQueueBookCm.book_read
