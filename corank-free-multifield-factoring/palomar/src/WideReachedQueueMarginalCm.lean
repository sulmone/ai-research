/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueCoverageCm

@[expose] public section

/-! Each queued target reads its actual suffix. Its marginal reply
has the corresponding root law, even when all targets share the field. -/
noncomputable section
namespace WideReachedQueueMarginalCm

open BitTape
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader)
open WideReachedQueueBookCm (Book reader outcome foundFactor)
open WideReachedQueueArchiveCm (items certificates)
open PrivateCompletionMaskCm (covered)
open ReachedProductMeanDraft (avg)
open scoped Classical

set_option maxRecDepth 23000
set_option maxHeartbeats 4200000

variable {N : ℕ}

theorem mean_at (c : Mount N) (ps : List ℕ) (j : ℕ) {p : ℕ} (key : ps[j]?=some p)
    (pay : Outcome N Word→ℝ) :
    (reader c ps).mean (fun out=>(out[j]?).elim 0 pay)=(rootReader c p).mean pay := by
  induction ps generalizing j with
  | nil => simp at key
  | cons q qs ih =>
    rw [reader,Reader.mean_bind]
    cases j with
    | zero =>
      have eq : q=p := Option.some.inj key
      subst p
      simp only [map_mean,List.getElem?_cons_zero,Option.elim,Reader.mean_const]
    | succ j =>
      have rest : qs[j]?=some p := key
      simp only [map_mean,List.getElem?_cons_succ]
      rw [ih j rest,Reader.mean_const]

theorem archived {ps : List ℕ} {outs : List (Outcome N Word)} {j p : ℕ} {w : Word}
    (key : ps[j]?=some p) (row : outs[j]?=some (.row w)) (occurrence i : ℕ) :
    ∃ cert∈certificates (items occurrence i ps outs),cert.1=p := by
  induction ps generalizing outs j i with
  | nil => simp at key
  | cons q qs ih =>
    cases outs with
    | nil => simp at row
    | cons o os =>
      cases j with
      | zero =>
        have eq : q=p := Option.some.inj key
        have outEq : o=.row w := Option.some.inj row
        subst p o
        exact ⟨(q,WideAuxSignedCm.output occurrence i q (.row w : Outcome N Word)),List.mem_cons_self,rfl⟩
      | succ j =>
        obtain ⟨cert,mem,same⟩ := ih key row (i+1)
        cases o with
        | failed => exact ⟨cert,mem,same⟩
        | factor d proper => exact ⟨cert,mem,same⟩
        | row w => exact ⟨cert,List.mem_cons_of_mem _ mem,same⟩

theorem miss (c : Mount N) (ps : List ℕ) (j : ℕ) {p : ℕ} (key : ps[j]?=some p) (occurrence i : ℕ) :
    avg (fun b : Book c ps=>
      let out := outcome c ps b
      if covered (certificates (items occurrence i ps out)) p=false ∧ ¬foundFactor out then (1:ℝ) else 0)≤
      (rootReader c p).mean WideReachedTreeDebitCm.failure := by
  rw [←mean_at c ps j key]
  rw [WideReachedChildBookCm.sample_mean [] (reader c ps) (reader c ps).depth le_rfl]
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  change _ ≤ (((outcome c ps b)[j]?).elim 0 WideReachedTreeDebitCm.failure)
  have enough : j<ps.length := (List.getElem?_eq_some_iff.mp key).choose
  obtain ⟨tail,ran⟩ := WideReachedQueueBookCm.book_read c ps b
  have length := WideReachedQueueExecCm.read_length c ps ran
  have inside : j<(outcome c ps b).length := length ▸ enough
  let o := (outcome c ps b)[j]
  have found : (outcome c ps b)[j]?=some o := List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
  rw [found]
  dsimp only [Option.elim]
  split
  · rename_i missing
    cases eq : o with
    | failed => simp [WideReachedTreeDebitCm.failure,Outcome.failedFlag]
    | factor d proper => exact (missing.2 ⟨o,List.getElem_mem inside,d,proper,eq⟩).elim
    | row w =>
      have head := WideReachedQueueCoverageCm.covered_of_record
        (archived key (found.trans (congrArg some eq)) occurrence i)
      rw [missing.1] at head
      exact Bool.noConfusion head
  · simp [WideReachedTreeDebitCm.failure]
    split <;> norm_num

end WideReachedQueueMarginalCm

#print axioms WideReachedQueueMarginalCm.mean_at
#print axioms WideReachedQueueMarginalCm.miss
