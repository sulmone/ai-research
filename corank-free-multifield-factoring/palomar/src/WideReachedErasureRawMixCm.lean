/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasurePoolCm
public import FiniteExpectation
import all FiniteExpectation

@[expose] public section

/-! Transfer the retained-count law through the actual finite field
probabilities. A rejected field is handled by the setup phase. -/
noncomputable section
namespace WideReachedErasureRawMixCm

open BitTape FiniteExpectation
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

set_option maxRecDepth 24500
set_option maxHeartbeats 3900000

variable {N : ℕ} {Ω : Type}

def bad (observation : Ω→Option (Mount N)) (p : ℕ) (a : Ω) : ℝ :=
  match observation a with
  | none => 0
  | some c => if Good c (.source p) (c.field.S.first::c.field.S.tail) then 0 else 1

def pay (observation : Ω→Option (Mount N)) (ps : List ℕ) (occurrence ordinal : ℕ)
    (narrow : Ω→List Certificate) (report : Ω→List Bool) (a : Ω) (p : ℕ) : ℝ :=
  match observation a with
  | none => 0
  | some c => marginal (table c ps occurrence ordinal (narrow a) (report a))
      (fun b=>foundFactor (outcome c ps b)) p

def minimum (observation : Ω→Option (Mount N)) (ps : List ℕ) (occurrence ordinal : ℕ)
    (narrow : Ω→List Certificate) (report : Ω→List Bool) (main : List (Record N)) (lo hi want : ℕ) (a : Ω) : ℝ :=
  match observation a with
  | none => 0
  | some c => avg (fun b : Book c ps=>if
      (SuccessfulDescendantMaskCm.mask main (table c ps occurrence ordinal (narrow a) (report a) b) lo hi).count true < want ∧
        ¬foundFactor (outcome c ps b) then (1:ℝ) else 0)

private theorem list_mean (P : Law Ω) (keys : List ℕ) (cost : Ω→ℕ→ℝ) :
    P.mean (fun a=>(keys.map (cost a)).sum)=(keys.map (fun p=>P.mean (fun a=>cost a p))).sum := by
  induction keys with
  | nil => simp only [List.map_nil,List.sum_nil,Law.mean_const]
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Law.mean_add,ih]

private theorem div_mean (P : Law Ω) (f : Ω→ℝ) (q : ℝ) :
    P.mean (fun a=>f a/q)=P.mean f/q := by
  simp only [div_eq_inv_mul,Law.mean_scale]

theorem key (P : Law Ω) (observation : Ω→Option (Mount N)) (ps : List ℕ) (occurrence ordinal : ℕ)
    (narrow : Ω→List Certificate) (report : Ω→List Bool) (clear : ∀ a∈P.support,¬LaterBandTargetLatchCm.missed (report a))
    (resident : ∀ a∈P.support,∀ c,observation a=some c → Resident c) {p : ℕ} (member : p∈ps)
    (live : ∀ a∈P.support,∀ c,observation a=some c →
      ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true) :
    P.mean (fun a=>pay observation ps occurrence ordinal narrow report a p)≤
      P.mean (bad observation p)+1/(budgetScale N:ℝ) := by
  have floor : (0:ℝ)≤1/(budgetScale N:ℝ) := by positivity
  rw [←P.mean_const (1/(budgetScale N:ℝ)),←P.mean_add]
  apply P.mono
  intro a reaches
  cases ob : observation a with
  | none => simpa only [pay,bad,ob,zero_add] using floor
  | some c =>
    have atRoot := WideReachedErasureMarginalsCm.paid_or_bad c ps member occurrence ordinal
      (narrow a) (report a) (clear a reaches) (resident a reaches c ob) (live a reaches c ob)
    simp only [pay,bad,ob]
    apply atRoot.trans
    split <;> linarith only [floor]

theorem below (P : Law Ω) (observation : Ω→Option (Mount N)) (occurrence ordinal top lower want margin : ℕ)
    (main : List (Record N)) (narrow : Ω→List Certificate) (report : Ω→List Bool)
    (clear : ∀ a∈P.support,¬LaterBandTargetLatchCm.missed (report a))
    (resident : ∀ a∈P.support,∀ c,observation a=some c → Resident c) (positive : 0 < margin)
    (surplus : want+margin≤(MainOutcomeBitsCm.flags main).count true)
    (completed : ∀ a∈P.support,∀ p,HistoryDemandClosureCm.MainOffered main p → lower<p → p≤top → covered (narrow a) p=true)
    (live : ∀ a∈P.support,∀ c,observation a=some c →
      ∀ p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
      ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
      P.mean (bad observation p)≤δ) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    let qs := (requests lower hi main).flatten
    P.mean (minimum observation ps occurrence ordinal narrow report main lower hi want)≤
      (qs.length:ℝ)*(δ+1/(budgetScale N:ℝ))/margin := by
  intro hi ps qs
  let bill := pay observation ps occurrence ordinal narrow report
  apply le_trans (P.mono (g:=fun a=>(qs.map (bill a)).sum/margin) _) _
  · intro a reaches
    cases ob : observation a with
    | none =>
      have none : bill a=(fun _=>0) := funext fun p=>by simp only [bill,pay,ob]
      rw [none]
      simp [minimum,ob]
    | some c =>
      have some : bill a=marginal (table c ps occurrence ordinal (narrow a) (report a))
          (fun b=>foundFactor (outcome c ps b)) := funext fun p=>by simp only [bill,pay,ob]
      rw [some]
      simpa only [minimum,ob] using WideReachedErasureRetentionCm.below main lower hi want margin
        (table c ps occurrence ordinal (narrow a) (report a)) (fun b=>foundFactor (outcome c ps b)) positive surplus
  · rw [div_mean,list_mean]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have localDebit : ∀ p∈qs,P.mean (fun a=>bill a p)≤δ+1/(budgetScale N:ℝ) := by
      intro p listed
      by_cases query : p∈ps
      · exact (key P observation ps occurrence ordinal narrow report clear resident query
          (fun a ha c ob=>live a ha c ob p query)).trans (add_le_add_left (badTail p query) _)
      · have each (a : Ω) (ha : a∈P.support) : bill a p=0 := by
          rcases WideReachedErasureKeysCm.partition main lower top (narrow a) (completed a ha) p listed with actual|already
          · exact (query actual).elim
          cases ob : observation a with
          | none => simp only [bill,pay,ob]
          | some c =>
            have known := WideReachedErasureMarginalsCm.narrow c ps occurrence ordinal (narrow a) (report a) already
            simpa only [bill,pay,ob] using known
        rw [P.congr each,P.mean_const]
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

end WideReachedErasureRawMixCm

#print axioms WideReachedErasureRawMixCm.key
#print axioms WideReachedErasureRawMixCm.below
