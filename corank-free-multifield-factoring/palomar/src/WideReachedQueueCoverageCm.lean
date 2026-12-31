/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueArchiveCm

@[expose] public section

/-! A successful reached queue covers every actual target. A missing
certificate without a discovered divisor is charged to a book miss. -/
noncomputable section
namespace WideReachedQueueCoverageCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open WideReachedQueueBookCm (Book outcome misses foundFactor)
open WideReachedQueueArchiveCm (Item items certificates)
open PrivateCompletionMaskCm (Certificate covered)
open ReachedProductMeanDraft (avg)
open RelaxedTerminalReaderCm (rootReader)
open MainInternalDepthFirst (budgetScale)
open scoped Classical

set_option maxRecDepth 22000
set_option maxHeartbeats 6100000

variable {N : ℕ}

theorem covered_of_record {cs : List Certificate} {p : ℕ}
    (present : ∃ c∈cs,c.1=p) : covered cs p=true := by
  induction cs with
  | nil => obtain ⟨c,h,_⟩:=present; cases h
  | cons c cs ih =>
    by_cases eq : p=c.1
    · simp [covered,PrivateCompletionMaskCm.find,eq]
    · obtain ⟨a,mem,tag⟩ := present
      have rest : a∈cs := (List.mem_cons.mp mem).resolve_left (fun same=>eq (same ▸ tag.symm))
      simpa only [covered,PrivateCompletionMaskCm.find,ite_eq_right eq] using ih ⟨a,rest,tag⟩

theorem all_targets (occurrence i : ℕ) (ps : List ℕ) (outs : List (Outcome N Word))
    (align : outs.length=ps.length) (full : misses outs=0) :
    ∀ p∈ps,∃ c∈certificates (items occurrence i ps outs),c.1=p := by
  induction ps generalizing i outs with
  | nil => intro p mem; cases mem
  | cons p ps ih =>
    cases outs with
    | nil => simp at align
    | cons reply rest =>
      have len : rest.length=ps.length := Nat.succ.inj align
      cases reply with
      | failed => simp [misses,WideReachedQueueBookCm.unusable] at full
      | factor d proper => simp [misses,WideReachedQueueBookCm.unusable] at full
      | row w =>
        have next : misses rest=0 := by simpa only [misses,List.filter_cons,WideReachedQueueBookCm.unusable,Bool.false_eq_true,ite_false] using full
        intro q mem
        rcases List.mem_cons.mp mem with first|later
        · subst q
          exact ⟨(p,WideAuxSignedCm.output occurrence i p (.row w : Outcome N Word)),List.mem_cons_self,rfl⟩
        · obtain ⟨cert,found,same⟩ := ih (i+1) rest len next q later
          exact ⟨cert,List.mem_cons_of_mem _ found,same⟩

theorem qualified_target (occurrence i : ℕ) (ps : List ℕ) (outs : List (Outcome N Word))
    (align : outs.length=ps.length) (full : misses outs=0) (narrow : List Certificate)
    (report : List Bool) (clear : ¬LaterBandTargetLatchCm.missed report) :
    ∀ p∈ps,covered (WideCompletionGateCm.qualified report (certificates (items occurrence i ps outs)) narrow) p=true := by
  intro p hp
  obtain ⟨c,hc,tag⟩ := all_targets occurrence i ps outs align full p hp
  apply covered_of_record
  exact ⟨c,by simpa only [WideCompletionGateCm.qualified,WideCompletionGateCm.eligible,ite_eq_right clear] using
    List.mem_append_left narrow hc,tag⟩

theorem book_uncovered (c : Mount N) (ps : List ℕ) (occurrence i : ℕ)
    (debit : ∀ p∈ps,(rootReader c p).mean WideReachedTreeDebitCm.failure≤1/(budgetScale N:ℝ)) :
    avg (fun b : Book c ps=>
      let out := outcome c ps b
      if (∃p∈ps,covered (certificates (items occurrence i ps out)) p=false) ∧ ¬foundFactor out
      then (1:ℝ) else 0)≤(ps.length:ℝ)/(budgetScale N:ℝ) := by
  apply le_trans _ (WideReachedQueueBookCm.book_misses c ps debit)
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  dsimp only
  split
  · rename_i missing
    have nz : 0< misses (outcome c ps b) := by
      apply Nat.pos_of_ne_zero
      intro all
      obtain ⟨tail,read⟩ := WideReachedQueueBookCm.book_read c ps b
      have len := WideReachedQueueExecCm.read_length c ps read
      obtain ⟨p,mem,bad⟩ := missing.1
      have success := covered_of_record (all_targets occurrence i ps (outcome c ps b) len all p mem)
      rw [bad] at success
      exact Bool.noConfusion success
    rw [ite_eq_left ⟨nz,missing.2⟩]
  · split <;> norm_num

end WideReachedQueueCoverageCm

#print axioms WideReachedQueueCoverageCm.qualified_target
#print axioms WideReachedQueueCoverageCm.book_uncovered
