/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueMarginalCm
public import WideReachedErasureRetentionCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRadixTableCm

@[expose] public section

/-! Transfer root marginals to the exact qualified wide+narrow table.
A certificate supplied by the narrow tape has zero completion debit. -/
noncomputable section
namespace WideReachedErasureMarginalsCm

open BitTape
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader)
open WideReachedTreeDebitCm (Resident Good)
open WideReachedQueueBookCm (Book outcome foundFactor)
open WideReachedQueueArchiveCm (items certificates)
open MainInternalDepthFirst (budgetScale)
open PrivateCompletionMaskCm (Certificate covered)
open WideReachedErasureRetentionCm (marginal)
open WideReachedErasureWeightedCm (misses)
open ReachedProductMeanDraft (avg)
open private find_mem from PrivateRadixTableCm
open scoped Classical

set_option maxRecDepth 22000
set_option maxHeartbeats 4300000

variable {N : ℕ}

def table (c : Mount N) (ps : List ℕ) (occurrence i : ℕ) (narrow : List Certificate) (report : List Bool) (b : Book c ps) :=
  WideCompletionGateCm.qualified report (certificates (items occurrence i ps (outcome c ps b))) narrow

theorem wide_kept (wide narrow : List Certificate) (report : List Bool) {p : ℕ}
    (clear : ¬LaterBandTargetLatchCm.missed report) (present : covered wide p=true) :
    covered (WideCompletionGateCm.qualified report wide narrow) p=true := by
  obtain ⟨value,hit⟩ := Option.isSome_iff_exists.mp present
  have found := find_mem _ _ hit
  apply WideReachedQueueCoverageCm.covered_of_record
  exact ⟨(p,value),by simpa only [WideCompletionGateCm.qualified,WideCompletionGateCm.eligible,ite_eq_right clear]
    using List.mem_append_left narrow found,rfl⟩

theorem reached (c : Mount N) (ps : List ℕ) {p : ℕ} (member : p∈ps) (occurrence i : ℕ)
    (narrow : List Certificate) (report : List Bool) (clear : ¬LaterBandTargetLatchCm.missed report) :
    marginal (table c ps occurrence i narrow report) (fun b=>foundFactor (outcome c ps b)) p≤
      (rootReader c p).mean WideReachedTreeDebitCm.failure := by
  obtain ⟨j,key⟩ := List.mem_iff_getElem?.mp member
  apply le_trans _ (WideReachedQueueMarginalCm.miss c ps j key occurrence i)
  unfold marginal avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  by_cases e : foundFactor (outcome c ps b)
  · simp [e]
  · by_cases matched : covered (certificates (items occurrence i ps (outcome c ps b))) p=true
    · have kept := wide_kept (certificates (items occurrence i ps (outcome c ps b))) narrow report clear matched
      simp [e,table,misses,matched,kept]
    · have absent : covered (certificates (items occurrence i ps (outcome c ps b))) p=false :=
        Bool.eq_false_iff.mpr matched
      simp [e,absent,misses]
      split <;> norm_num

theorem narrow (c : Mount N) (ps : List ℕ) (occurrence i : ℕ) (narrow : List Certificate)
    (report : List Bool) {p : ℕ} (included : covered narrow p=true) :
    marginal (table c ps occurrence i narrow report) (fun b=>foundFactor (outcome c ps b)) p=0 := by
  have yes (b : Book c ps) : covered (table c ps occurrence i narrow report b) p=true :=
    WideReachedErasureLawCm.narrow_stays report _ _ included
  simp [marginal,avg,misses,yes]

theorem paid_or_bad (c : Mount N) (ps : List ℕ) {p : ℕ} (member : p∈ps) (occurrence i : ℕ)
    (narrow : List Certificate) (report : List Bool) (clear : ¬LaterBandTargetLatchCm.missed report)
    (resident : Resident c) (live : ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true) :
    marginal (table c ps occurrence i narrow report) (fun b=>foundFactor (outcome c ps b)) p≤
      (if Good c (.source p) (c.field.S.first::c.field.S.tail) then 1/(budgetScale N:ℝ) else 1) := by
  split
  · rename_i good
    exact (reached c ps member occurrence i narrow report clear).trans
      (WideReachedTreeDebitCm.source c resident p live good)
  · unfold marginal avg
    apply div_le_of_le_mul₀ (Nat.cast_nonneg (Fintype.card (Book c ps)))
    · norm_num
    · have total : (∑ _ : Book c ps, (1:ℝ)) = (Fintype.card (Book c ps):ℝ) := by simp
      rw [one_mul,←total]
      apply Finset.sum_le_sum
      intro b _
      unfold misses
      split
      · norm_num
      · split <;> norm_num

end WideReachedErasureMarginalsCm

#print axioms WideReachedErasureMarginalsCm.reached
#print axioms WideReachedErasureMarginalsCm.paid_or_bad
