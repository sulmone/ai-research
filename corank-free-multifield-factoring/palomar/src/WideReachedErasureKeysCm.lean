/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideMainDemandCm

@[expose] public section

/-! Every physical stock request comes from an original rational
factor. Split the same queries at the reached narrow upper bound. -/
noncomputable section
namespace WideReachedErasureKeysCm

open BitTape
open CappedPrivateDescendantDemandCm (Record requests)
open HistoryDemandSurveyCm (mainKeys)
open PrivateDescendantTagsCm (keys recordKeys wordKeys)
open PrivateWordProduct (Records)

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

variable {N : ℕ}

theorem keys_interval {lo hi p : ℕ} {r : Record N} (mem : p∈mainKeys lo hi r) :
    lo<p ∧ p≤hi ∧ HistoryDemandClosureCm.MainOffered [r] p := by
  obtain ⟨i,out⟩ := r
  cases out with
  | failed => cases mem
  | factor d proper => cases mem
  | row rs =>
    obtain ⟨record,hr,viaWord⟩ := List.mem_flatMap.mp mem
    obtain ⟨atom,ha,viaRat⟩ := List.mem_flatMap.mp viaWord
    obtain ⟨above,below,factor⟩ := (BandLowerDependenciesCm.prime_mem lo hi p atom.rational).mp viaRat
    exact ⟨above,below,(i,.row rs),List.mem_cons_self,List.mem_flatMap.mpr
      ⟨record,hr,List.mem_flatMap.mpr
        ⟨atom,ha,(BandLowerDependenciesCm.prime_mem 0 p p atom.rational).mpr ⟨by omega,le_rfl,factor⟩⟩⟩⟩

theorem request_interval {lo hi p : ℕ} {main : List (Record N)}
    (got : p∈(requests lo hi main).flatten) :
    lo<p ∧ p≤hi ∧ HistoryDemandClosureCm.MainOffered main p := by
  obtain ⟨ks,inList,found⟩ := List.mem_flatten.mp got
  obtain ⟨r,old,eq⟩ := List.mem_map.mp inList
  have mem : p∈mainKeys lo hi r := by simpa only [mainKeys,eq] using found
  obtain ⟨above,below,fromSingle⟩ := keys_interval mem
  obtain ⟨s,same,hit⟩ := fromSingle
  rw [List.mem_singleton.mp same] at hit
  exact ⟨above,below,r,old,hit⟩

theorem partition (main : List (Record N)) (lower narrowTop : ℕ)
    (narrow : List PrivateCompletionMaskCm.Certificate)
    (completed : ∀ p,HistoryDemandClosureCm.MainOffered main p → lower<p → p≤narrowTop →
      PrivateCompletionMaskCm.covered narrow p=true) :
    ∀ p∈(requests lower (FifthOwnRationalPopulation.rationalCutoff N) main).flatten,
      p∈WideMainDemandCm.primes narrowTop (FifthOwnRationalPopulation.rationalCutoff N) main ∨
      PrivateCompletionMaskCm.covered narrow p=true := by
  intro p got
  obtain ⟨above,below,seen⟩ := request_interval got
  by_cases hi : narrowTop<p
  · exact Or.inl (WideMainDemandCm.stock_inputs main seen hi below)
  · exact Or.inr (completed p seen above (Nat.le_of_not_gt hi))

end WideReachedErasureKeysCm

#print axioms WideReachedErasureKeysCm.partition
