/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedRuntimeBandQueueCm

@[expose] public section

/-! When the later-band latch clears, every in-band prime extracted
from a previous reached archive has a matching paired certificate. -/
noncomputable section
namespace PairedLaterRequestCoverageCm

open BitTape BitXCode
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open PairedTargetReceiptCm (Tag)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

def prime (tag : Tag) := tag.prime

theorem completed_targets {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w ws old new report tags coins work}
    (trace : PairedBandTargetQueueCm.Trace s is w ws old new report tags coins work)
    (all : ∀ b ∈ report, b = true) :
    tags.map prime = ws.map Window.prime := by
  induction trace with
  | done => rfl
  | @next w target rest old mid new pending retained used tail report tagged remaining work later
      current fair following ih =>
    have accepted : retained = true := all _ List.mem_cons_self
    have after := ih (fun b hb => all b (List.mem_cons_of_mem _ hb))
    cases current with
    | hit src bulk unread q shell same matched sw bw sf bf sb bb ran =>
      simp only [List.singleton_append, List.map_cons, prime, q, after]
    | exhausted ran => cases accepted

theorem consumed_band {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w j old new report tags coins work limit}
    (trace : PairedRuntimeBandQueueCm.ReachedBand s is w j old new report tags coins work limit)
    (all : ∀ b ∈ report, b = true) :
    tags.map prime = keys (j.requests old) := by
  rw [completed_targets trace.bandTrace all]
  simp [windows, BandTargetWindowFramesCm.atKey, List.map_map, Function.comp_def]

theorem archived_factor {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w j old new report tags coins work limit}
    (trace : PairedRuntimeBandQueueCm.ReachedBand s is w j old new report tags coins work limit)
    (all : ∀ b ∈ report, b = true)
    (r : Wave3GCRTParityRow.Request) (columnWidth p exponent : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries r, (Wave3GCRTParityLabels.code pe.1).size ≤ columnWidth)
    (present : Public.archive r columnWidth fit ∈ old)
    (factor : (p,exponent) ∈ r.archive.rational.factors) (lo : j.lower < p) (hi : p ≤ j.upper) :
    ∃ tag ∈ tags, tag.prime = p := by
  have wanted : p ∈ keys (j.requests old) := by
    apply (BandDemandTargetMountCm.key_mem _ _).mpr
    refine ⟨CorrectedPublicLowerDemandCm.labels j.lower j.upper (.archive r columnWidth fit), ?_, ?_⟩
    · exact List.mem_map_of_mem (f := CorrectedPublicLowerDemandCm.labels j.lower j.upper) present
    · exact (BandLowerDependenciesCm.prime_mem _ _ _ _).mpr ⟨lo, hi, exponent, factor⟩
  rw [← consumed_band trace all] at wanted
  exact List.mem_map.mp wanted

end PairedLaterRequestCoverageCm

#print axioms PairedLaterRequestCoverageCm.archived_factor
