/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTGroupedReportsCm
public import ReachedNarrowCRTCommitRulesCm
public import ReachedNarrowCRTWideRulesCm

@[expose] public section

/-! Charge the actual survivor rule list in the common resident
interpretation, including the first-band eligibility gate. -/
noncomputable section
namespace ReachedNarrowCRTRuleBookCm

open BitTape
open BitYSource.Rank (Request)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateMixedDriverTailCm (Ledger)
open ReachedNarrowCRTLiveSquareCm (read)
open ReachedNarrowCRTGroupedReportsCm (ReportAt)
open ReachedNarrowCRTCommitRulesCm (Selected)
open ReachedNarrowPairRuleFramesCm (Pair)
open NarrowSourceRepliesCm (Item exactHits)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule)
open SignedPeelingSubstitutionCm (value)
open WideCompletionGateCm (eligible)
open LaterBandTargetLatchCm (missed)
open scoped Classical

set_option maxRecDepth 39500
set_option maxHeartbeats 7700000
set_option synthInstance.maxSize 130000

variable {N k : ℕ} [NeZero N]

abbrev Paid (F : Family N k) (t : Rule StampedAtom) : Prop :=
  value (read F) t.2=F.keyValue t.1

/-- The grouped match selects one field. Unrelated ordinary reports in
the band need no address alignment with that field. -/
structure Chart (F : Family N k) (reports : List BulkMarkedReportBatchCm.Report)
    {items : List Item} (selected : Selected items) where
  id : FieldSlot k
  source : Request N
  sourceSeen : ReportAt source false selected.item.source.archive
  sourceQ : source.s.Q=(F.proposal id).Q
  sourceR : source.s.r=(F.proposal id).r
  sourceRough : ∀ p : ℕ,p.Prime→p ≤ source.params.y→¬p∣N
  bulkSeen : ∀ r∈reports,r.shell.archive.field=slotID id →
    ∃ S : Request N,ReportAt S true r.shell.archive ∧ S.s.Q=(F.proposal id).Q ∧
      S.s.r=(F.proposal id).r ∧ (∀ p : ℕ,p.Prime→p ≤ S.params.y→¬p∣N)
  resident : selected.item.source.archive.field=slotID id
  denominator : IsUnit ((F.proposal id).Q : ZMod N)
  prime : selected.item.source.archive.parent.Prime
  targetRough : ¬selected.item.source.archive.parent∣N

theorem selected (F : Family N k) (reports : List BulkMarkedReportBatchCm.Report)
    {items : List Item} {w start : ℕ} (tickets : exactHits w (BulkMarkedBatchJoinCm.entries reports) start items)
    (picked : List (Selected items)) (charts : ∀ x∈picked,Chart F reports x) :
    ∀ pair∈picked.map Selected.archives,∀ i,Paid F (pair.rule i) := by
  intro pair live i
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp live
  let c := charts x mem
  exact ReachedNarrowCRTGroupedReportsCm.selected_paid F c.id i reports tickets x.member x.hit
    x.matched c.sourceSeen c.sourceQ c.sourceR c.sourceRough c.bulkSeen c.resident c.denominator c.prime c.targetRough

/-- The actual rule prefix is paid exactly when it is eligible. The
chronological narrow rules keep the ordinals of their formatted tape. -/
theorem validRules (F : Family N k) (l : Ledger N) (base : ℕ)
    (wide : List (WideRuleProjectionCm.Record N)) (narrow : List Pair)
    (wideWire : l.resident.wide=wide.filterMap WideRuleProjectionCm.Record.replacement)
    (narrowWire : l.resident.narrow=ReachedNarrowPairRuleFramesCm.rules base narrow)
    (widePaid : ¬missed l.report→∀ t∈wide.filterMap WideRuleProjectionCm.Record.replacement,Paid F t)
    (narrowPaid : ∀ pair∈narrow,∀ i,Paid F (pair.rule i)) :
    ∀ t∈ReachedNarrowCRTLiveSquareCm.rules l,Paid F t := by
  intro t mem
  rw [ReachedNarrowCRTLiveSquareCm.rules,wideWire,narrowWire] at mem
  rcases List.mem_append.mp mem with earlier|later
  · by_cases fail : missed l.report
    · simp [eligible,fail] at earlier
    · exact widePaid fail t (by simpa only [eligible,ite_eq_right fail] using earlier)
  · exact ReachedNarrowPairRuleFramesCm.paid F base narrow narrowPaid t later

end ReachedNarrowCRTRuleBookCm

#print axioms ReachedNarrowCRTRuleBookCm.selected
#print axioms ReachedNarrowCRTRuleBookCm.validRules
