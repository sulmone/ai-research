/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalReachedStockCapacityCm
public import ReachedBandEndpointsCm

@[expose] public section

/-! The actual numbered Main and public demand survey constrains every
dense key to the current generated interval. The reached numerical
ladder then bounds all surviving narrow pair ordinals. -/

noncomputable section
namespace CofinalNarrowSurveyLadderCm

open BitTape
open CorrectedRuntimeBandQueueCm (Job)
open CorrectedPrivateSurveyCm (Public)
open CappedPrivateDescendantDemandCm (Record)
open ReachedNarrowPairRuleFramesCm (Pair)
open ReachedNarrowCRTCommitRulesCm (Selected)
open ReachedBandEndpointsCm (NumericalLadder)
open CofinalNarrowPairCapacityCm (InBand Scheduled)
open HistoryDemandNumberedCm (requests)
open HistoryDemandSurveyCm (mainKeys)
open BandDemandTargetMountCm (keys key_mem)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7900000

private theorem main_interval {N lo hi p : ℕ} {r : Record N} (hit : p∈mainKeys lo hi r) :
    lo<p ∧ p≤hi := by
  rcases r with ⟨i,o⟩
  cases o with
  | failed=>cases hit
  | factor d safe=>cases hit
  | row records=>
    obtain ⟨rec,_,inWord⟩ := List.mem_flatMap.mp hit
    obtain ⟨a,_,inAtom⟩ := List.mem_flatMap.mp inWord
    have chosen := (BandLowerDependenciesCm.prime_mem lo hi p a.rational).mp inAtom
    exact ⟨chosen.1,chosen.2.1⟩

private theorem public_interval {lo hi p : ℕ} {r : Public}
    (hit : p∈CorrectedPublicLowerDemandCm.labels lo hi r) : lo<p ∧ p≤hi := by
  cases r with
  | terminal=>cases hit
  | archive a limit fit=>
    have chosen := (BandLowerDependenciesCm.prime_mem lo hi p a.archive.rational.factors).mp hit
    exact ⟨chosen.1,chosen.2.1⟩

theorem target_interval {N p : ℕ} (j : Job) (main : List (Record N)) (live : List Public)
    (hit : p∈keys (requests j.lower j.upper main live)) : j.lower<p ∧ p≤j.upper := by
  obtain ⟨row,atRows,inRow⟩ := (key_mem _ _).mp hit
  rcases List.mem_append.mp atRows with privateRow|publicRow
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp privateRow
    exact main_interval inRow
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp publicRow
    exact public_interval inRow

theorem accepted_batch {N : ℕ} {items : List NarrowSourceRepliesCm.Item}
    (j : Job) (main : List (Record N)) (live : List Public) (chosen : List (Selected items))
    (accepted : (chosen.map Selected.target).Sublist (keys (requests j.lower j.upper main live))) :
    InBand j (chosen.map Selected.archives) :=
  CofinalNarrowPairCapacityCm.one_band chosen j (requests j.lower j.upper main live)
    accepted (fun _=>target_interval j main live)

theorem reached_ladder {base top : ℕ} {jobs : List Job} {batches : List (List Pair)}
    (generated : NumericalLadder base top jobs) (actual : List.Forall₂ InBand jobs batches) :
    Scheduled base top jobs batches.flatten := by
  induction generated generalizing batches with
  | stop=>cases actual; exact .done
  | next edge down report follow ih=>
    cases actual with
    | cons head tail=>exact .next edge down head (ih tail)

theorem below_wide {N base top : ℕ} {jobs : List Job} {batches : List (List Pair)}
    (generated : NumericalLadder base top jobs) (actual : List.Forall₂ InBand jobs batches)
    (numeric : top≤N) {slot : ℕ} (seen : slot<2*batches.flatten.length) (privateCount : ℕ) :
    privateCount+slot<WideAuxJobInputCm.origin privateCount N := by
  have cap := CofinalNarrowPairCapacityCm.count (reached_ladder generated actual)
  unfold WideAuxJobInputCm.origin
  omega

theorem top_stock (N : ℕ) (top : ScaleBandJobCm.Coefficient) (positive : 0<FifthWindowCase.timeBits N) :
    top.cutoff N≤FifthOwnRationalPopulation.rationalCutoff N :=
  (ReachedBandEndpointsCm.main_stock_above N top positive).le

theorem archive_parity {N base top : ℕ} {jobs : List Job} {batches : List (List Pair)}
    (c : MixedExpandedFlagsCm.Resident) (generated : NumericalLadder base top jobs)
    (actual : List.Forall₂ InBand jobs batches) (numeric : top≤N)
    (order : c.archive.map PairedBandOrdinalCm.archiveAt=
      CofinalNativeCommitOrdinalCm.archives batches.flatten)
    (origin : c.wideBase=WideAuxJobInputCm.origin c.base N)
    (canonical : ∀ p∈batches.flatten,2≤p.source.field ∧ 2≤p.bulk.field)
    (r : OrderedPhysicalPeelCm.Rule PhysicalSignedPeelingCm.StampedAtom)
    (live : r∈ReachedNarrowPairRuleFramesCm.rules c.base batches.flatten)
    (s : ExpandedSignedSplitCm.SignedAtom) (atom : (Sum.inr s.1,s.2)∈r.2) :
    Nonempty (MixedExpandedFlagsCm.Narrow c s) :=
  CofinalNarrowOrdinalParityCm.rule_read c batches.flatten N order origin
    ((CofinalNarrowPairCapacityCm.count (reached_ladder generated actual)).trans numeric) canonical r live s atom

end CofinalNarrowSurveyLadderCm

#print axioms CofinalNarrowSurveyLadderCm.accepted_batch
#print axioms CofinalNarrowSurveyLadderCm.reached_ladder
#print axioms CofinalNarrowSurveyLadderCm.below_wide

#print axioms CofinalNarrowSurveyLadderCm.archive_parity
