/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripOriginCm
public import ReachedNarrowCRTArchiveRulesCm
public import ReachedNarrowBulkRuleOriginCm

@[expose] public section

/-! Recover the full rational cofactor certificate of a selected
grouped archive from its literal reached output and census receipt. -/
noncomputable section
namespace ReachedNarrowCRTGroupedReportsCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open BandArchiveRationalParityCm (Archive)
open NarrowCensusFieldsScreenCm (Carrier Field Batch)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid divisor job accepted)
open NarrowCensusFieldMountCm (entries)
open ReachedNarrowCRTArchiveRulesCm (magnitude)
open NativeMixedLedger (Family FieldSlot slotID)
open SignedPeelingSubstitutionCm (value)
open ReachedNarrowCRTLiveSquareCm (read)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 130000

private theorem factors_injective : Function.Injective BitYPrivate.factorsTree := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b with
    | nil=>rfl
    | cons f b=>cases eq
  | cons e a ih =>
    intro b eq
    cases b with
    | nil=>cases eq
    | cons f b=>
      change T.pair (.pair (num e.1) (num e.2)) (BitYPrivate.factorsTree a) =
        T.pair (.pair (num f.1) (num f.2)) (BitYPrivate.factorsTree b) at eq
      obtain ⟨head,tail⟩ := T.pair.inj eq
      obtain ⟨p,n⟩ := T.pair.inj head
      exact congrArg₂ List.cons (Prod.ext (BitYLocal.num_inj p) (BitYLocal.num_inj n)) (ih tail)

private theorem projections {a b : Archive} (wire : a.tree=b.tree) :
    a.field=b.field ∧ a.point=b.point ∧ a.parent=b.parent ∧ a.rational.factors=b.rational.factors := by
  have field := congrArg (fun t : T=>t.left.left) wire
  have coords := congrArg (fun t : T=>t.left.right.left) wire
  have parent := congrArg (fun t : T=>t.left.right.right.right.left) wire
  have factors := congrArg (fun t : T=>t.right.left) wire
  change T.pair (num a.point.1) (num a.point.2)=T.pair (num b.point.1) (num b.point.2) at coords
  obtain ⟨x,y⟩ := T.pair.inj coords
  exact ⟨BitYLocal.num_inj field,Prod.ext (BitYLocal.num_inj x) (BitYLocal.num_inj y),
    BitYLocal.num_inj parent,factors_injective factors⟩

structure ReportAt {N : ℕ} (R : Request N) (bulk : Bool) (a : Archive) : Prop where
  parent : a.parent=R.s.q
  divides : divisor R bulk∣magnitude R.s.Q R.s.r a
  checked : FifthPrintedGateWiring.accepts R.params.y
    (magnitude R.s.Q R.s.r a/divisor R bulk) a.rational.factors

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N : ℕ} {e : T} {R : Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T×T))} (paid : CertifiedPaid R bulk field i answers)
    {rs : List (Carrier R)} (stored : rs.map Carrier.tree=entries i answers)
    {fields : List (Field e R)} {groups : List (List T)} {fair : Stream} {coins : List Bool}
    (ran : Batch e R rs fields groups fair coins) {a : Archive} (actual : a.tree∈groups.flatten) :
    ReportAt R bulk a := by
  obtain ⟨f,_,c,_,alg,rat,wire,point,raw,valid,printed⟩ :=
    NarrowGroupedStripOriginCm.accepted_origin paid stored ran actual (by nofun)
  let expected := BandArchiveRationalParityCm.fromCandidate false f.id f.request c.ordinal c.rational alg
  have exactWire : a.tree=expected.tree := wire.trans
    (BandArchiveRationalParityCm.fromCandidate_tree false f.id f.request c.ordinal c.rational alg).symm
  obtain ⟨_,samePoint,parent,factors⟩ := projections exactWire
  have v : a.point=(R.job c.ordinal).v := samePoint.trans point
  have q : a.parent=R.s.q := parent.trans (congrArg BitPrivateBudgetedRank.Strip.q f.sameStrip)
  have report : a.rational.factors=rat.factors := factors.trans
    (factors_injective (congrArg T.left raw))
  have validJob := (((job R bulk c.ordinal).valid_iff).mp valid).2
  have verified := (BitPrivatePointInput.accept_test rh grh _ _ _).mp (accepted R bulk c.ordinal rat printed)
  refine ⟨q,?_,?_⟩
  · change divisor R bulk∣BandCandidateCm.rational R.s.Q R.s.r (R.job c.ordinal).v at validJob
    rwa [magnitude,v]
  · change FifthPrintedGateWiring.accepts R.params.y
      (BandCandidateCm.rational R.s.Q R.s.r (R.job c.ordinal).v/divisor R bulk) rat.factors at verified
    rwa [magnitude,v,report]

theorem source_report {N : ℕ} {R : Request N} {a : Archive} (report : ReportAt R false a) :
    a.parent∣magnitude R.s.Q R.s.r a ∧ FifthPrintedGateWiring.accepts R.params.y
      (magnitude R.s.Q R.s.r a/a.parent) a.rational.factors := by
  rw [report.parent]
  simpa only [divisor,Bool.false_eq_true,ite_false] using And.intro report.divides report.checked

theorem marked_report {N : ℕ} {R : Request N} {ordinary : Archive} (report : ReportAt R true ordinary)
    (tag : BandShellRequestsCm.Label) :
    FifthPrintedGateWiring.accepts R.params.y (magnitude R.s.Q R.s.r (BulkMarkedArchiveCm.marked ordinary tag))
      (BulkMarkedArchiveCm.marked ordinary tag).rational.factors := by
  simpa only [magnitude,BulkMarkedArchiveCm.marked,divisor,ite_true,Nat.div_one] using report.checked

theorem paid {N k : ℕ} [NeZero N] (F : Family N k) (j : FieldSlot k) (i : ℕ)
    {R S : Request N} (source : BandShellRequestsCm.Request) (ordinary : Archive)
    (tag : BandShellRequestsCm.Label)
    (sourceReach : ReportAt R false source.archive) (bulkReach : ReportAt S true ordinary)
    (sourceQ : R.s.Q=(F.proposal j).Q) (sourceR : R.s.r=(F.proposal j).r)
    (bulkQ : S.s.Q=(F.proposal j).Q) (bulkR : S.s.r=(F.proposal j).r)
    (resident : source.archive.field=slotID j)
    (matched : PairedBandShellCm.Match source (BulkMarkedArchiveCm.marked ordinary tag))
    (unit : IsUnit ((F.proposal j).Q : ZMod N))
    (prime : source.archive.parent.Prime) (targetRough : ¬source.archive.parent∣N)
    (rough : ∀ p : ℕ,p.Prime → p ≤ max R.params.y S.params.y → ¬p∣N) :
    let t := ReachedNarrowCRTArchiveRulesCm.rule i source.archive (BulkMarkedArchiveCm.marked ordinary tag)
    value (read F) t.2=F.keyValue t.1 := by
  obtain ⟨divides,checkedSource⟩ := source_report sourceReach
  have checkedBulk := marked_report bulkReach tag
  rw [sourceQ,sourceR] at divides checkedSource
  rw [bulkQ,bulkR] at checkedBulk
  exact ReachedNarrowCRTArchiveRulesCm.paid F j i source _ matched resident unit prime targetRough
    divides R.params.y S.params.y checkedSource checkedBulk rough

/-- Use the reached radix ticket result to locate the exact ordinary
bulk origin. Numeric report proofs may be carried independently of the
proof-erased archive frame. -/
theorem selected_paid {N k w start : ℕ} [NeZero N] (F : Family N k) (j : FieldSlot k) (i : ℕ)
    (reports : List BulkMarkedReportBatchCm.Report) {items : List NarrowSourceRepliesCm.Item}
    (tickets : NarrowSourceRepliesCm.exactHits w (BulkMarkedBatchJoinCm.entries reports) start items)
    {item : NarrowSourceRepliesCm.Item} (member : item∈items) {bulk : Archive} (hit : item.bulk=some bulk)
    (matched : PairedBandShellCm.Match item.source bulk)
    {R : Request N} (sourceReach : ReportAt R false item.source.archive)
    (sourceQ : R.s.Q=(F.proposal j).Q) (sourceR : R.s.r=(F.proposal j).r)
    (sourceRough : ∀ p : ℕ,p.Prime → p ≤ R.params.y → ¬p∣N)
    (bulkReach : ∀ r∈reports,r.shell.archive.field=slotID j →
      ∃ S : Request N,ReportAt S true r.shell.archive ∧
      S.s.Q=(F.proposal j).Q ∧ S.s.r=(F.proposal j).r ∧
      (∀ p : ℕ,p.Prime → p ≤ S.params.y → ¬p∣N))
    (resident : item.source.archive.field=slotID j)
    (unit : IsUnit ((F.proposal j).Q : ZMod N))
    (prime : item.source.archive.parent.Prime) (targetRough : ¬item.source.archive.parent∣N) :
    let t := ReachedNarrowCRTArchiveRulesCm.rule i item.source.archive bulk
    value (read F) t.2=F.keyValue t.1 := by
  obtain ⟨r,here,l,tagged,wanted,wire⟩ := ReachedNarrowBulkRuleOriginCm.origin tickets member hit
  have property (s : BandShellRequestsCm.Request) (h : l∈BandShellRequestsCm.labels s) :
      l.field=s.archive.field := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    rfl
  have residentBulk := (property r.shell tagged).symm.trans ((property item.source wanted).trans resident)
  obtain ⟨S,origin,SQ,Sr,roughB⟩ := bulkReach r here residentBulk
  obtain ⟨_,point,_,factors⟩ := projections wire
  have source := source_report sourceReach
  rw [sourceQ,sourceR] at source
  have bulkReport := marked_report origin l
  unfold magnitude at bulkReport
  rw [SQ,Sr,←point,←factors] at bulkReport
  apply ReachedNarrowCRTArchiveRulesCm.paid F j i item.source bulk matched resident unit prime targetRough
    source.1 R.params.y S.params.y source.2 bulkReport
  intro p hp bound
  have split : p ≤ R.params.y ∨ p ≤ S.params.y := by omega
  rcases split with a|b
  · exact sourceRough p hp a
  · exact roughB p hp b

end ReachedNarrowCRTGroupedReportsCm

#print axioms ReachedNarrowCRTGroupedReportsCm.reached
#print axioms ReachedNarrowCRTGroupedReportsCm.paid

#print axioms ReachedNarrowCRTGroupedReportsCm.selected_paid
