/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaleAndMountBandPlanCm
public import HistoryDemandInitialCoverageCm
public import RetimedMainCallbackCm

@[expose] public section

/-! Adjacent rational endpoints survive exact numerical rounding.
Record the stock Main cutoff separately from the ladder endpoint. -/
noncomputable section
namespace ReachedBandEndpointsCm

open BitTape BitXCode
open TreeIO (tape)
open ScaleBandJobCm (Coefficient Spec job)
open Stage3NumericMountCm (Query)
open CorrectedRuntimeBandQueueCm (Job)
open HistoryDemandInitialCoverageCm (coeff rounded_mono rounded_glue)

set_option maxRecDepth 29000
set_option maxHeartbeats 3500000

inductive RationalLadder (base : Coefficient) : Coefficient → List Spec → Prop
  | stop : RationalLadder base base []
  | next {top : Coefficient} {x : Spec} {xs : List Spec}
      (edge : coeff x.targetUpper = coeff top)
      (decreases : coeff x.targetLower ≤ coeff x.targetUpper)
      (rational : coeff x.rational ≤ coeff x.targetLower)
      (tail : RationalLadder base x.targetLower xs) :
      RationalLadder base top (x::xs)

inductive NumericalLadder (base : ℕ) : ℕ → List Job → Prop
  | stop : NumericalLadder base base []
  | next {top : ℕ} {j : Job} {jobs : List Job}
      (edge : j.upper = top)
      (decreases : j.lower ≤ j.upper)
      (rational : j.band.rational ≤ j.lower)
      (tail : NumericalLadder base j.lower jobs) :
      NumericalLadder base top (j::jobs)

theorem scaled (q : Query) {base top : Coefficient} {xs : List Spec}
    (valid : RationalLadder base top xs) :
    NumericalLadder (base.cutoff q.N) (top.cutoff q.N) (ScaleBandPlanCm.jobs q xs) := by
  induction valid with
  | stop => exact .stop
  | next link down report tail ih =>
    exact .next (rounded_glue q.N _ _ link) (rounded_mono q.N _ _ down)
      (rounded_mono q.N _ _ report) ih

theorem mounted (path : List Bool) (q : Query) (raw : T) {base top : Coefficient} (xs : List Spec)
    (chosen : RunBandPlanCm.follow path (.pair (num q.N) raw) = ScaleBandPlanCm.coefficients q xs)
    (valid : RationalLadder base top xs)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (prior history provenance : List Cell) :
    (ScaleAndMountBandPlanCm.block path).Exec
      (RunBandPlanCm.bank (CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance)
        RunBandPlanCm.emptyPair (tape (.pair (num q.N) raw)))
      (RunBandPlanCm.bank (CorrectedRuntimeBandQueueCm.input c s is (ScaleBandPlanCm.jobs q xs) prior history provenance)
        RunBandPlanCm.emptyPair (tape (ScaleBandPlanCm.output q xs))) (ScaleAndMountBandPlanCm.fee path q raw xs) ∧
    NumericalLadder (base.cutoff q.N) (top.cutoff q.N) (ScaleBandPlanCm.jobs q xs) :=
  ⟨ScaleAndMountBandPlanCm.ready path q raw xs chosen c s is prior history provenance, scaled q valid⟩

theorem covered_interval {base top : ℕ} {jobs : List Job} (schedule : NumericalLadder base top jobs)
    (p : ℕ) (above : base<p) (within : p≤top) :
    ∃ j ∈ jobs, j.lower<p ∧ p≤j.upper := by
  induction schedule with
  | stop => omega
  | next edge down rational tail ih =>
    rename_i top j rest
    by_cases first : j.lower<p
    · exact ⟨j,List.mem_cons_self,first,edge.symm ▸ within⟩
    · obtain ⟨k, inJobs, lo, hi⟩ := ih (by omega)
      exact ⟨k,List.mem_cons_of_mem _ inJobs,lo,hi⟩

theorem main_stock_above (N : ℕ) (x : Coefficient) (positive : 0<FifthWindowCase.timeBits N) :
    x.cutoff N < FifthOwnRationalPopulation.rationalCutoff N := by
  let k := FifthWindowCase.timeBits N
  have current := ScheduledThresholdCm.exponent_le N x.numerator x.denominator x.positive x.bounded
  have stock : 1024 * k ≤ FifthOwnRationalPopulation.rationalBits N := by
    have bound : ((1024*k : ℕ) : ℝ) ≤ (1024:ℝ)*k/(83/100) := by
      push_cast
      apply le_div_iff₀ (by norm_num : (0:ℝ)<83/100) |>.mpr
      have hk : (0:ℝ)≤k := Nat.cast_nonneg k
      nlinarith only [hk]
    unfold FifthOwnRationalPopulation.rationalBits
    have rounds := Nat.ceil_mono bound
    simpa only [Nat.ceil_natCast] using rounds
  unfold ScaleBandJobCm.Coefficient.cutoff ScheduledThresholdCm.cutoff FifthOwnRationalPopulation.rationalCutoff
  exact Nat.pow_lt_pow_right (by decide) (show ScheduledThresholdCm.exponent N x.numerator x.denominator <
    FifthOwnRationalPopulation.rationalBits N by change 0 < k at positive; change _ ≤ 4*k at current; omega)

end ReachedBandEndpointsCm

#print axioms ReachedBandEndpointsCm.mounted
#print axioms ReachedBandEndpointsCm.main_stock_above
