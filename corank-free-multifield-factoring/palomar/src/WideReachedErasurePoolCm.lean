/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureMarginalsCm
public import WideReachedErasureKeysCm

@[expose] public section

/-! Mix the exact suffix law over the common resident field. Bounds
on each target's bad-field mass transfer to the actual retained count. -/
noncomputable section
namespace WideReachedErasurePoolCm

open BitTape
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Resident Good)
open WideReachedQueueBookCm (Book outcome foundFactor)
open WideReachedErasureMarginalsCm (table)
open WideReachedErasureRetentionCm (marginal)
open ReachedProductMeanDraft (avg)
open CappedPrivateDescendantDemandCm (Record requests)
open MainInternalDepthFirst (budgetScale)
open PrivateCompletionMaskCm (Certificate covered)
open scoped Classical

set_option maxRecDepth 23000
set_option maxHeartbeats 5350000

private theorem mono {Ω : Type} [Fintype Ω] {f g : Ω→ℝ} (le : ∀ a,f a≤g a) : avg f≤avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _=>le a)) (Nat.cast_nonneg _)

private theorem meanList {Ω : Type} [Fintype Ω] (ps : List ℕ) (pay : Ω→ℕ→ℝ) :
    avg (fun a=>(ps.map (pay a)).sum)=(ps.map (fun p=>avg (fun a=>pay a p))).sum := by
  induction ps with
  | nil => simp [avg]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    unfold avg
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,add_div]

private theorem meanDiv {Ω : Type} [Fintype Ω] (f : Ω→ℝ) (q : ℝ) :
    avg (fun a=>f a/q)=avg f/q := by
  unfold avg
  rw [←Finset.sum_div,div_div,div_div,mul_comm q]

variable {N : ℕ} {Ω : Type} [Fintype Ω]

def bad (mount : Ω→Mount N) (p : ℕ) (a : Ω) : ℝ :=
  if Good (mount a) (.source p) ((mount a).field.S.first::(mount a).field.S.tail) then 0 else 1

theorem key {ps : List ℕ} (mount : Ω→Mount N) (occurrence ordinal : ℕ)
    (narrow : Ω→List Certificate) (report : Ω→List Bool)
    (clear : ∀ a,¬LaterBandTargetLatchCm.missed (report a)) (resident : ∀ a,Resident (mount a))
    {p : ℕ} (member : p∈ps)
    (live : ∀ a,ReachedAuxiliarySource.inPrimeInterval (mount a).field.S.base (mount a).field.S.first.parent p=true) :
    avg (fun a=>marginal (table (mount a) ps occurrence ordinal (narrow a) (report a))
      (fun b=>foundFactor (outcome (mount a) ps b)) p)≤avg (bad mount p)+1/(budgetScale N:ℝ) := by
  have nonneg : (0:ℝ)≤1/(budgetScale N:ℝ) := by positivity
  apply le_trans (mono (g:=fun a=>bad mount p a+1/(budgetScale N:ℝ)) _) _
  · intro a
    have charge := WideReachedErasureMarginalsCm.paid_or_bad (mount a) ps member occurrence ordinal
      (narrow a) (report a) (clear a) (resident a) (live a)
    apply charge.trans
    unfold bad
    split <;> linarith only [nonneg]
  · unfold avg
    rw [Finset.sum_add_distrib,add_div]
    apply add_le_add_right
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    by_cases h : (Fintype.card Ω:ℝ)=0
    · simpa only [h,zero_mul,div_zero] using nonneg
    · rw [mul_comm, mul_div_cancel_right₀ _ h]

theorem below (mount : Ω→Mount N) (occurrence ordinal top lower want margin : ℕ) (main : List (Record N))
    (narrow : Ω→List Certificate) (report : Ω→List Bool) (clear : ∀ a,¬LaterBandTargetLatchCm.missed (report a))
    (resident : ∀ a,Resident (mount a)) (positive : 0 < margin)
    (surplus : want+margin≤(MainOutcomeBitsCm.flags main).count true)
    (completed : ∀ a p,HistoryDemandClosureCm.MainOffered main p → lower<p → p≤top → covered (narrow a) p=true)
    (live : ∀ a p,p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main →
      ReachedAuxiliarySource.inPrimeInterval (mount a).field.S.base (mount a).field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,avg (bad mount p)≤δ) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    let qs := (requests lower hi main).flatten
    avg (fun a=>
      avg (fun b : Book (mount a) ps=>if
        (SuccessfulDescendantMaskCm.mask main (table (mount a) ps occurrence ordinal (narrow a) (report a) b) lower hi).count true < want ∧
          ¬foundFactor (outcome (mount a) ps b) then (1:ℝ) else 0))≤
      (qs.length:ℝ)*(δ+1/(budgetScale N:ℝ))/margin := by
  intro hi ps qs
  let pay := fun a p=>marginal (table (mount a) ps occurrence ordinal (narrow a) (report a))
    (fun b=>foundFactor (outcome (mount a) ps b)) p
  apply le_trans (mono (g:=fun a=>(qs.map (pay a)).sum/margin) _) _
  · intro a
    exact WideReachedErasureRetentionCm.below main lower hi want margin
      (table (mount a) ps occurrence ordinal (narrow a) (report a))
      (fun b=>foundFactor (outcome (mount a) ps b)) positive surplus
  · rw [meanDiv,meanList]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have localDebit : ∀ p∈qs,avg (fun a=>pay a p)≤δ+1/(budgetScale N:ℝ) := by
      intro p listed
      by_cases query : p∈ps
      · exact (key mount occurrence ordinal narrow report clear resident query
          (fun a=>live a p query)).trans (add_le_add_left (badTail p query) _)
      · have each (a : Ω) : pay a p=0 := by
          rcases WideReachedErasureKeysCm.partition main lower top (narrow a) (completed a) p listed with actual|already
          · exact (query actual).elim
          · exact WideReachedErasureMarginalsCm.narrow (mount a) ps occurrence ordinal (narrow a) (report a) already
        have zero : avg (fun a=>pay a p)=0 := by simp [avg,each]
        rw [zero]
        positivity
    generalize eq : qs=keys at localDebit ⊢
    clear eq
    induction keys with
    | nil => simp
    | cons p ps ih =>
      have first := localDebit p List.mem_cons_self
      have rest := ih (fun q hq=>localDebit q (List.mem_cons_of_mem _ hq))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      linarith only [first,rest]

end WideReachedErasurePoolCm

#print axioms WideReachedErasurePoolCm.key
#print axioms WideReachedErasurePoolCm.below
