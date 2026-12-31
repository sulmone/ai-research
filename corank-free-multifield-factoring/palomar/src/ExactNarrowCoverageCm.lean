/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCommonBaseCm
public import ExactAuxJobListCm
public import WideAuxHandoffCm
import all ExactAuxJobCodecCm

@[expose] public section

/-! Cover every nonbase wide residual by the actual compiled narrow
queue. This compares the rounded endpoints of each reached job. -/
noncomputable section
namespace ExactNarrowCoverageCm

open Filter Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales (alphabet bits time)
open RationalPeelingPlanCm (Step)
open ScaleBandJobCm (Spec)
open CofinalCommonBaseCm (carriesWithBase query)
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (value)

set_option maxRecDepth 28500
set_option maxHeartbeats 4900000

private theorem interval {B m cur top : ℝ} {xs : List Step} (N p : ℕ)
    (chain : PeelingChainValidAt B kappa_u eta_copp m (xs.map Step.real) cur top)
    (above : alphabet kappa_u cur N < p) (below : p ≤ alphabet kappa_u top N) :
    ∃ s ∈ xs, alphabet kappa_u s.lower N < p ∧ p ≤ alphabet kappa_u s.upper N := by
  induction xs generalizing cur with
  | nil =>
    change cur = top at chain
    exact ((not_lt_of_ge below) (chain ▸ above)).elim
  | cons s rest ih =>
    obtain ⟨atLower,_,tail⟩ := chain
    change (s.lower:ℝ) = cur at atLower
    change PeelingChainValidAt B kappa_u eta_copp m (rest.map Step.real) s.upper top at tail
    by_cases now : p ≤ alphabet kappa_u s.upper N
    · exact ⟨s,List.mem_cons_self,atLower ▸ above,now⟩
    · obtain ⟨next,hit,openBand,closedBand⟩ := ih tail (lt_of_not_ge now)
      exact ⟨next,List.mem_cons_of_mem _ hit,openBand,closedBand⟩

private theorem matched {A B : Type} {rel : A → B → Prop} {xs : List A} {ys : List B}
    (linked : List.Forall₂ rel xs ys) {x : A} (seen : x ∈ xs) : ∃ y ∈ ys, rel x y := by
  induction linked with
  | nil => cases seen
  | @cons a b xs ys h rest ih =>
    rcases List.mem_cons.mp seen with rfl | mem
    · exact ⟨b,List.mem_cons_self,h⟩
    · obtain ⟨y,keep,hit⟩ := ih mem
      exact ⟨y,List.mem_cons_of_mem _ keep,hit⟩

private theorem alphabet_eq (q : Stage3NumericMountCm.Query) (c : ScaleBandJobCm.Coefficient)
    (a : ℚ) (eq : value c = a) : ExactAuxJobCodecCm.alphabet q c = alphabet kappa_u a q.N := by
  rw [ExactAuxJobCodecCm.alphabet_exact]
  have same : (c.numerator:ℝ)/c.denominator = (a:ℝ) := by
    simpa only [value,Rat.cast_div,Rat.cast_natCast] using congrArg (fun z : ℚ => (z:ℝ)) eq
  rw [same]

theorem reaches (p : Parameters) {B B' A : ℚ} {margin : ℝ} {xs : List Step}
    (base : value p.base = B')
    (chain : PeelingChainValidAt B kappa_u eta_copp margin (xs.map Step.real) B (103/100))
    (specs : List.Forall₂ (carriesWithBase B A p.base) xs.reverse p.descending)
    (N n : ℕ) (positive : 0 < N)
    (cover : alphabet kappa_u B N ≤ LatePrivateCutoffs.units B' N)
    (above : LatePrivateCutoffs.units B' N < n) (below : n ≤ alphabet kappa_u (103/100) N) :
    let plan := query p N positive
    ∃ j ∈ ExactAuxJobListCm.jobs plan.numeric plan.bands,
      j.lower < n ∧ n ≤ j.upper ∧ j.band.base = LatePrivateCutoffs.units B' N := by
  intro plan
  obtain ⟨step,present,lo,hi⟩ := interval N n chain (cover.trans_lt above) below
  obtain ⟨s,found,old,carry,rfl⟩ := matched specs (List.mem_reverse.mpr present)
  have lower : value old.targetLower = step.lower := carry.1
  have upper : value old.targetUpper = step.upper := carry.2.1
  let c := CofinalCommonBaseCm.widened p.base old
  let job := ExactAuxJobCodecCm.job plan.numeric c
  refine ⟨job,List.mem_map.mpr ⟨c,found,rfl⟩,?_,?_,?_⟩
  · change ExactAuxJobCodecCm.alphabet plan.numeric old.targetLower < n
    rw [alphabet_eq _ _ _ lower]
    exact lo
  · change n ≤ ExactAuxJobCodecCm.alphabet plan.numeric old.targetUpper
    rw [alphabet_eq _ _ _ upper]
    exact hi
  · change p.base.cutoff N = LatePrivateCutoffs.units B' N
    rw [ScaleBandJobCm.Coefficient.exact]
    exact congrArg (fun q : ℚ => LatePrivateCutoffs.units q N) base

end ExactNarrowCoverageCm

#print axioms ExactNarrowCoverageCm.reaches
