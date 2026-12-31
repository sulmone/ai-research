/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedMainErasureCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRadixTableCm

@[expose] public section

/-! Charge an actual retained-row miss to a reached wide root failure.
The narrow certificate coverage is the remaining cross-phase premise. -/
noncomputable section
namespace WideReachedErasureLawCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateCompletionMaskCm (Certificate covered)
open WideReachedQueueBookCm (Book outcome foundFactor)
open WideReachedQueueArchiveCm (items certificates)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Resident Good)
open ReachedProductMeanDraft (avg)
open MainInternalDepthFirst (budgetScale)
open private find_mem from PrivateRadixTableCm
open scoped Classical

set_option maxRecDepth 31000
set_option maxHeartbeats 7000000

variable {N : ℕ}

theorem exact_mask (rs : List (Record N)) (cs : List Certificate) (lower : ℕ)
    (complete : ∀ p∈(requests lower (FifthOwnRationalPopulation.rationalCutoff N) rs).flatten,covered cs p=true) :
    SuccessfulDescendantMaskCm.mask rs cs lower (FifthOwnRationalPopulation.rationalCutoff N)=MainOutcomeBitsCm.flags rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    let keys := PrivateDescendantTagsCm.keys lower (FifthOwnRationalPopulation.rationalCutoff N) r.2
    have head : keys.all (covered cs)=true :=
      List.all_eq_true.mpr fun p hp=>complete p (by
        change p∈keys ++ (requests lower (FifthOwnRationalPopulation.rationalCutoff N) rs).flatten
        exact List.mem_append_left _ hp)
    have next := ih (fun p hp=>complete p (by
      change p∈keys ++ (requests lower (FifthOwnRationalPopulation.rationalCutoff N) rs).flatten
      exact List.mem_append_right _ hp))
    change ((MainOutcomeBitsCm.successful r.2 &&
      keys.all (covered cs))::SuccessfulDescendantMaskCm.mask rs cs lower
        (FifthOwnRationalPopulation.rationalCutoff N))=(MainOutcomeBitsCm.successful r.2::MainOutcomeBitsCm.flags rs)
    rw [head,Bool.and_true,next]

theorem narrow_stays (report : List Bool) (wide narrow : List Certificate) {p : ℕ} (yes : covered narrow p=true) :
    covered (WideCompletionGateCm.qualified report wide narrow) p=true := by
  obtain ⟨w,some⟩ := Option.isSome_iff_exists.mp yes
  exact WideReachedQueueCoverageCm.covered_of_record
    ⟨(p,w),List.mem_append_right _ (find_mem _ _ some),rfl⟩

theorem output_misses (c : Mount N) (lo hi lower occurrence ordinal : ℕ) (main : List (Record N))
    (narrow : List Certificate) (report : List Bool) (clear : ¬LaterBandTargetLatchCm.missed report)
    (partition : ∀ p∈(requests lower (FifthOwnRationalPopulation.rationalCutoff N) main).flatten,
      p∈WideMainDemandCm.primes lo hi main ∨ covered narrow p=true)
    (resident : Resident c)
    (live : ∀ p∈WideMainDemandCm.primes lo hi main,
      ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true)
    (localGood : ∀ p∈WideMainDemandCm.primes lo hi main,Good c (.source p) (c.field.S.first::c.field.S.tail)) :
    let ps := WideMainDemandCm.primes lo hi main
    avg (fun b : Book c ps=>
      let out := outcome c ps b
      let cs := WideCompletionGateCm.qualified report (certificates (items occurrence ordinal ps out)) narrow
      if SuccessfulDescendantMaskCm.mask main cs lower (FifthOwnRationalPopulation.rationalCutoff N)≠
          MainOutcomeBitsCm.flags main ∧ ¬foundFactor out then (1:ℝ) else 0)≤
      (ps.length:ℝ)/(budgetScale N:ℝ) := by
  intro ps
  apply le_trans _ (WideReachedMainErasureCm.covered_book c lo hi occurrence ordinal main narrow report clear
    (fun p hp=>WideReachedTreeDebitCm.source c resident p (live p hp) (localGood p hp)))
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  dsimp only
  split
  · rename_i lose
    rw [ite_eq_left]
    refine ⟨?_,lose.2⟩
    by_contra no
    apply lose.1
    apply exact_mask
    intro p seen
    rcases partition p seen with h|h
    · by_contra noCover
      cases someCover : covered
        (WideCompletionGateCm.qualified report (certificates (items occurrence ordinal ps (outcome c ps b))) narrow) p
      · exact no ⟨p,h,someCover⟩
      · exact noCover someCover
    · exact narrow_stays _ _ _ h
  · split <;> norm_num

end WideReachedErasureLawCm

#print axioms WideReachedErasureLawCm.output_misses
