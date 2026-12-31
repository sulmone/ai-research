/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOneGroupReaderCm

@[expose] public section

/-! Apply the original recognition loss to the report nodes that the
reached grouped reader actually runs. -/
noncomputable section
namespace NarrowExactOrdinaryMissCm

open Filter Real BitTape BitXCode
open FairStoppedSuffix (Reader)
open FairCursorLaw (map_mean)
open FifthPrintedGateWiring (Report accepts)
open NarrowGroupedStripRationalSoundCm (job)
open NarrowRationalReadStepCm (flags)
open NarrowRationalReaderReachedCm (atRank)
open BitYSource.Rank (Request)

set_option autoImplicit false
set_option maxRecDepth 32500
set_option maxHeartbeats 5450000

def loss (N : ℕ) : ℝ := (6*(N.size:ℝ))/(2:ℝ)^(128*N.size)

def failed {α : Type} (r : Option α) : ℝ := if r.isSome then 0 else 1

theorem ordinary (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀ r : BandScreenCm.Request,r.fast=false → r.cutoff=y →
      0<r.cofactor → r.cofactor ≤ r.N^3 → SmoothIntervals.smooth y r.cofactor →
      (NarrowAlgebraicReaderReachedCm.reader rh grh r).mean (NarrowReportMissCm.missed y r.cofactor) ≤ loss r.N := by
  filter_upwards [NarrowReportMissCm.uniform rh grh lpp] with y bounded
  intro r ordinary cutoff positive cube smooth
  simp only [NarrowAlgebraicReaderReachedCm.reader,ordinary,Bool.false_eq_true,ite_false,cutoff,loss]
  exact bounded r.N r.cofactor positive cube smooth

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀ {N : ℕ} (R : Request N) (bulk : Bool) (field i : ℕ),
      R.params.y=y → Trial.got R i=true → (job R bulk i).valid=true →
      0<(job R bulk i).quotient.cofactor → (job R bulk i).quotient.cofactor ≤ N^3 →
      SmoothIntervals.smooth y (job R bulk i).quotient.cofactor →
      (atRank rh grh R bulk field i).mean failed ≤ loss N := by
  filter_upwards [NarrowReportMissCm.uniform rh grh lpp] with y bounded
  intro N R bulk field i cutoff got valid positive cube smooth
  let j := job R bulk i
  have marks (r : Report) : failed (NarrowGroupedStripRankReplayCm.answer bulk field R i (flags j r) r)=
      NarrowReportMissCm.missed y j.quotient.cofactor r := by
    have flagCutoff : j.quotient.cutoff=y := cutoff
    change (if (NarrowGroupedStripRankReplayCm.answer bulk field R i
      (BitPrivatePointInput.acceptTest j.quotient.cutoff j.quotient.cofactor r.factors) r).isSome then (0:ℝ) else 1)=_
    rw [flagCutoff]
    by_cases good : accepts y j.quotient.cofactor r.factors
    · have yes := (BitPrivatePointInput.accept_test rh grh _ _ _).mpr good
      simp [NarrowGroupedStripRankReplayCm.answer,yes,NarrowReportMissCm.missed,good]
    · have no : BitPrivatePointInput.acceptTest y j.quotient.cofactor r.factors=false :=
        Bool.eq_false_iff.mpr (fun h=>good ((BitPrivatePointInput.accept_test rh grh _ _ _).mp h))
      simp [NarrowGroupedStripRankReplayCm.answer,no,NarrowReportMissCm.missed,good]
  unfold atRank
  simp only [got,valid,ite_true,map_mean]
  have hmean : (NarrowRationalReaderReachedCm.report rh grh R bulk i).mean
      (fun x => failed (NarrowGroupedStripRankReplayCm.answer bulk field R i (flags j x) x)) =
      (NarrowRationalReaderReachedCm.report rh grh R bulk i).mean
      (NarrowReportMissCm.missed y j.quotient.cofactor) := by
    congr 1
    funext x
    exact marks x
  rw [hmean]
  simpa only [NarrowRationalReaderReachedCm.report,cutoff,loss,j] using
    bounded N j.quotient.cofactor positive cube smooth

end NarrowExactOrdinaryMissCm

#print axioms NarrowExactOrdinaryMissCm.ordinary
#print axioms NarrowExactOrdinaryMissCm.marked
