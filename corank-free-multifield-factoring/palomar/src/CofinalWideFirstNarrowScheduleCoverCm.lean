/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCommittedKeysCm
public import ExactNarrowCoverageCm
public import WideReachedErasureKeysCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRadixTableCm

@[expose] public section

/-! Every lower Main demand enters the actual compiled band covering
its numerical interval and receives that band's reached certificate. -/
noncomputable section
namespace CofinalWideFirstNarrowScheduleCoverCm

open BitTape
open CorrectedRuntimeBandQueueCm (Job)
open CappedPrivateDescendantDemandCm (Record requests)
open CorrectedPrivateSurveyCm (Public)
open PrivateCompletionMaskCm (Certificate covered)
open BandDemandTargetMountCm (keys)
open ReachedNarrowPairRuleFramesCm (Pair)
open ReachedNarrowCRTCommitRulesCm (Selected kept)
open NarrowSourceRepliesCm (Item)
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (value)
open RationalPeelingPlanCm (Step)
open CofinalCommonBaseCm (carriesWithBase query)
open Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales (alphabet)
open private find_mem from PrivateRadixTableCm

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5200000

structure Band {N : ℕ} (main : List (Record N)) where
  job : Job
  prior : List Public
  certificates : List Certificate
  full : ∀ p ∈ keys (HistoryDemandNumberedCm.requests job.lower job.upper main prior),
    covered certificates p = true

def Band.ofCommit {N : ℕ} (main : List (Record N)) (job : Job) (prior : List Public)
    (items : List Item) (actual : List (Selected items))
    (logged : ∀ p ∈ keys (HistoryDemandNumberedCm.requests job.lower job.upper main prior),
      (NarrowBandTargetLookupCm.first p items).isSome = true →
        ∃ entry ∈ actual, entry.target = p ∧ entry.item.source.archive.parent = p)
    (clear : ∀ b ∈ kept items (keys (HistoryDemandNumberedCm.requests job.lower job.upper main prior)),
      b = true) : Band main :=
  ⟨job,prior,(actual.map Selected.archives).map Pair.record,NarrowCommittedKeysCm.covered logged clear⟩

theorem completed {N : ℕ} (main : List (Record N)) (bands : List (Band main))
    {p : ℕ} (offered : HistoryDemandClosureCm.MainOffered main p)
    (band : ∃ j∈bands.map Band.job, j.lower < p ∧ p ≤ j.upper) :
    covered (bands.flatMap Band.certificates) p = true := by
  obtain ⟨job, scheduled, above, below⟩ := band
  obtain ⟨seen, present, wire⟩ := List.mem_map.mp scheduled
  rw [← wire] at above below
  have asked := HistoryDemandClosureCm.requested main seen.prior (Or.inl offered) above below
  obtain ⟨witness, hit⟩ := Option.isSome_iff_exists.mp (seen.full p asked)
  have member := find_mem _ _ hit
  exact WideReachedQueueCoverageCm.covered_of_record
    ⟨(p,witness),List.mem_flatMap.mpr ⟨seen,present,member⟩,rfl⟩

theorem actual {B B' A : ℚ} {margin : ℝ} {steps : List Step}
    (parameters : Parameters) (base : value parameters.base = B')
    (chain : PeelingChainValidAt B kappa_u eta_copp margin (steps.map Step.real) B (103/100))
    (specs : List.Forall₂ (carriesWithBase B A parameters.base) steps.reverse parameters.descending)
    (N : ℕ) (positive : 0<N) (covers : alphabet kappa_u B N ≤ LatePrivateCutoffs.units B' N)
    (main : List (Record N)) (bands : List (Band main)) (hi : ℕ)
    (physical : let plan := query parameters N positive
      bands.map Band.job = ExactAuxJobListCm.jobs plan.numeric plan.bands) :
    ∀ p∈(requests (LatePrivateCutoffs.units B' N) hi main).flatten,
      p ≤ alphabet kappa_u (103/100) N → covered (bands.flatMap Band.certificates) p=true := by
  intro p mem top
  obtain ⟨above, _, offered⟩ := WideReachedErasureKeysCm.request_interval mem
  obtain ⟨job, seen, lower, upper, _⟩ :=
    ExactNarrowCoverageCm.reaches parameters base chain specs N p positive covers above top
  exact completed main bands offered ⟨job, physical.symm ▸ seen, lower, upper⟩

end CofinalWideFirstNarrowScheduleCoverCm

#print axioms CofinalWideFirstNarrowScheduleCoverCm.completed
#print axioms CofinalWideFirstNarrowScheduleCoverCm.actual
