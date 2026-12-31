/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalReachedColumnOriginsCm
public import CofinalSplitRankSurplusCm
public import Batteries.Tactic.OpenPrivate
import all CofinalLiveRationalFrontierCm

@[expose] public section

/-! Count columns of the actual materialized retained rows. Use only the
lower Narrow prime cutoff after the all-odd cancellations. -/
noncomputable section
namespace CofinalActualOddColumnSupportCm

open BitTape Finset Filter Polynomial
open BitYBackend (Rate Cost)
open PhysicalSignedPeelingCm (StampedAtom)
open ReachedMixedLedgerCm (Ready)
open PrivateMixedDriverTailCm (Ledger)
open ExpandedLedgerSurveyCm (Record)
open ExpandedSignedSplitCm (SignedAtom atomPart)
open OrderedPhysicalPeelCm (peeled)
open WideCompletionGateCm (eligible)
open PairedBandRuleSemanticsCm (Covered OrderedCoverage)
open Wave3GCRTParityLabels (Column code)
open CofinalTypedTerminalAtomCm (ideal Corrected)
open CofinalOddPeeledColumnWeightCm (Geometry TerminalChecks Below)
open CofinalMultiRuleColumnWeightCm (Run)
open ReachedNarrowMultiRuleFramesCm (Multi rules)
open CofinalReachedColumnOriginsCm (Origin OfField)
open CofinalSparseTerminalCoverCm (ideals rational)
open CofinalResidualColumnCountCm (extra residual reserved probes)
open CofinalFormedSparseQuotaCm (Cover Quota ranked)
open CofinalLiveRationalFrontierCm (PrimeKey)
open private peel_primes from CofinalLiveRationalFrontierCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 183000

structure Fields where
  main : Geometry
  wide : Geometry
  narrowFields : Finset ℕ
  narrowField : ℕ→Geometry

def Fields.terminal (F : Fields) (i : ℕ) := if i=0 then F.main else F.wide
def Fields.live (F : Fields) : Finset ℕ := insert 0 (insert 1 F.narrowFields)

def Fields.low (F : Fields) (i Y : ℕ) :=
  ideals i (F.terminal i).poly Y

def Fields.auxiliary (F : Fields) (A i : ℕ) :=
  let g := F.narrowField i
  CofinalResidualColumnCountCm.narrow i g.poly g.bad A g.probes

def Fields.fixed (F : Fields) (i : ℕ) :=
  let g := F.terminal i
  extra i g.poly g.bad g.probes

def Fields.other (F : Fields) (A : ℕ) :=
  residual (F.fixed 0) (F.fixed 1) F.narrowFields (F.auxiliary A)

def Fields.lowRational (F : Fields) (Y A : ℕ) := rational Y ∪ F.other A

private theorem terminal_mem {F : Fields} {i Y : ℕ} (small : i<2) {k : ℕ} (seen : k∈F.low i Y) :
    k∈F.low 0 Y ∨ k∈F.low 1 Y := by
  have which : i=0 ∨ i=1 := by omega
  exact which.elim (fun h=>Or.inl (h ▸ seen)) (fun h=>Or.inr (h ▸ seen))

private theorem fixed_mem {F : Fields} {i A k : ℕ} (small : i<2) (seen : k∈F.fixed i) :
    k∈F.other A := by
  have which : i=0 ∨ i=1 := by omega
  rcases which with rfl|rfl
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ seen)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ seen))

private theorem aux_mem {F : Fields} {i A k : ℕ} (live : i∈F.narrowFields) (seen : k∈F.auxiliary A i) :
    k∈F.other A :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,live,seen⟩)))

private theorem denominator_mem (F : Fields) (A i : ℕ) (live : i∈F.live) :
    code (.denominator i)∈F.other A := by
  rcases Finset.mem_insert.mp live with rfl|live
  · exact fixed_mem (by decide) (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp live with rfl|live
    · exact fixed_mem (by decide) (Finset.mem_insert_self _ _)
    · exact aux_mem live (Finset.mem_union_right _ (Finset.mem_insert_self _ _))

private theorem absent_ideal_rational (i p Y : ℕ) (s : ZMod p) :
    code (ideal i p s)∉rational Y := by
  rintro mem
  obtain ⟨q,_,eq⟩ := Finset.mem_image.mp mem
  cases Wave3GCRTParityLabels.code_injective eq

structure TerminalEvidence {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (i Y : ℕ) (g : Geometry) : Prop where
  actual : TerminalChecks r i g
  mainZero : ∀ (p : ℕ) (s : ZMod p),p.Prime → Y<p → ¬(p:ℤ)∣g.bad →
    CofinalSignedWordIdealWeightCm.weight i p s r.signed.entries=0
  wideZero : ∀ (p : ℕ) (s : ZMod p),p.Prime → Y<p → ¬(p:ℤ)∣g.bad →
    ∀ x∈eligible report c.wide,CofinalSignedWordIdealWeightCm.weight i p s x.2=0

structure RowEvidence {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (F : Fields) (Y A : ℕ) (r : Ready (N:=N) c field report limit) : Prop where
  main : TerminalEvidence r 0 Y F.main
  wide : TerminalEvidence r 1 Y F.wide
  initial : Below r.signed.entries
  wideFields : ∀ x∈eligible report c.wide,Below x.2
  rationalStart : ∀ e∈r.signed.entries,Covered Y (eligible report c.wide++c.narrow) e.1
  rationalOrder : OrderedCoverage Y (eligible report c.wide++c.narrow)
  originalPrimes : ∀ e∈r.signed.entries,PrimeKey e.1
  replacementPrimes : ∀ x∈eligible report c.wide++c.narrow,∀ e∈x.2,PrimeKey e.1
  denominator : ∀ i z,(Sum.inl (.denominator i),z)∈
    (peeled r.signed (eligible report c.wide++c.narrow)).entries → i∈F.live
  directProbes : ∀ (a : SignedAtom) (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
    a∈atomPart (peeled r.signed (eligible report c.wide++c.narrow)).entries → a.1.field<2 →
    m.input.source.count≤(F.terminal a.1.field).probes
  narrowArchive : ∀ (a : SignedAtom) (m : MixedExpandedFlagsCm.Narrow c.probes a)
    (req : CorrectedArchiveFrameCm.Request),
    a∈atomPart (peeled r.signed (eligible report c.wide++c.narrow)).entries →
    m.request=CorrectedArchiveFrameCm.request req →
    req.archive.field∈F.narrowFields ∧
      MainReturnedNormFactors.ValidNorm (F.narrowField req.archive.field).F
        (CofinalNarrowIdealCoverCm.fullAtom req) ∧
      req.count≤(F.narrowField req.archive.field).probes

private theorem terminal_evidence {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} {F : Fields} {Y A : ℕ} {r : Ready (N:=N) c field report limit}
    (e : RowEvidence F Y A r) {i : ℕ} (h : i<2) : TerminalEvidence r i Y (F.terminal i) := by
  have which : i=0 ∨ i=1 := by omega
  rcases which with rfl|rfl
  · exact e.main
  · exact e.wide

private theorem algebraic_cover {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} {F : Fields} {Y A : ℕ} {r : Ready (N:=N) c field report limit}
    (e : RowEvidence F Y A r) (corrected : Corrected c.probes)
    (ms : List Multi) (actual : Run c.probes A c.probes.base ms) (same : c.narrow=rules c.probes.base ms)
    (k : Column) (flag : SparseParityRuns.weight id (code k) r.expanded.expanded.terms≠0)
    (typed : Wave3GCRTParityLabels.isAlgebraic k) :
    code k∈F.low 0 Y ∨ code k∈F.low 1 Y ∨ code k∈F.other A := by
  have exactBit := flag
  rw [CofinalReachedColumnOriginsCm.typed_weight r k typed] at exactBit
  have found := CofinalReachedColumnOriginsCm.callback_origin r.reached corrected k exactBit
  cases found with
  | direct a visit present small shape =>
    let i := a.1.field
    rcases shape with ⟨p,s,rfl⟩|⟨j,idx,rfl⟩
    · let g := F.terminal i
      have checks := terminal_evidence e small
      have arrived := CofinalOddPeeledColumnWeightCm.terminal_root r corrected ms actual same
        i p Y g small s checks.actual (checks.mainZero p s) (checks.wideZero p s) flag
      rcases arrived with near|exception
      · rcases Finset.mem_union.mp near with root|badCode
        · exact (terminal_mem small root).elim Or.inl (fun h=>Or.inr (Or.inl h))
        · exact (absent_ideal_rational i p Y s badCode).elim
      · exact Or.inr (Or.inr (fixed_mem small
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ exception))))
    · have width := e.directProbes a visit present small
      exact Or.inr (Or.inr (fixed_mem small (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (CofinalResidualColumnCountCm.probe_mem (idx.trans_le width))))))
  | archive a visit present req eq shape weight =>
    let i := req.archive.field
    have attached : a.1.field=i := by
      have stamp := visit.field
      rw [eq] at stamp
      exact stamp
    have auxiliary : 2 ≤ i := attached ▸ visit.canonical
    obtain ⟨active,proved,count⟩ := e.narrowArchive a visit req present eq
    rcases shape with ⟨p,s,rfl⟩|⟨j,idx,rfl⟩
    · have low : p ≤ A := by
        by_contra! high
        exact flag (CofinalOddPeeledColumnWeightCm.narrow r ms actual same e.initial e.wideFields auxiliary high s)
      have root := CofinalOddPeeledColumnWeightCm.narrow_root req A p s low proved weight
      rcases root with below|bad
      · exact Or.inr (Or.inr (aux_mem active (Finset.mem_union_left _ below)))
      · exact Or.inr (Or.inr (aux_mem active (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ bad)))))
    · exact Or.inr (Or.inr (aux_mem active (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (CofinalResidualColumnCountCm.probe_mem (idx.trans_le count)))))))

theorem row_support {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} {F : Fields} {Y A : ℕ} (r : Ready (N:=N) c field report limit)
    (e : RowEvidence F Y A r) (corrected : Corrected c.probes) (ms : List Multi)
    (actual : Run c.probes A c.probes.base ms) (same : c.narrow=rules c.probes.base ms)
    (k : ℕ) (flag : SparseParityRuns.weight id k r.expanded.expanded.terms≠0) :
    k∈F.low 0 Y ∨ k∈F.low 1 Y ∨ k∈F.lowRational Y A := by
  obtain ⟨tag,rfl⟩ := CofinalReachedColumnOriginsCm.numeric_origin r k flag
  cases tag with
  | prime p =>
    obtain ⟨n,hit⟩ := CofinalReachedColumnOriginsCm.rational_origin r corrected (.prime p) flag
    have small := CofinalFinalPivotWeightsCm.final_rational _ r.signed.entries e.rationalStart
      e.rationalOrder (n:=n) hit
    have prime : p.Prime := peel_primes _ r.signed.entries e.originalPrimes e.replacementPrimes _ hit
    exact Or.inr (Or.inr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨small,prime⟩,rfl⟩)))
  | ideal i label =>
    exact (algebraic_cover e corrected ms actual same (.ideal i label) flag trivial).elim
      Or.inl (fun h=>Or.inr (h.elim Or.inl (fun seen=>Or.inr (Finset.mem_union_right _ seen))))
  | character i j =>
    exact (algebraic_cover e corrected ms actual same (.character i j) flag trivial).elim
      Or.inl (fun h=>Or.inr (h.elim Or.inl (fun seen=>Or.inr (Finset.mem_union_right _ seen))))
  | sign =>
    exact Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  | denominator i =>
    obtain ⟨n,hit⟩ := CofinalReachedColumnOriginsCm.rational_origin r corrected (.denominator i) flag
    exact Or.inr (Or.inr (Finset.mem_union_right _ (denominator_mem F A i (e.denominator i n hit))))

def cover {N : ℕ} (l : Ledger N) (F : Fields) (Y A : ℕ)
    (book : Corrected l.resident.probes) (ms : List Multi)
    (mounted : Run l.resident.probes A l.resident.probes.base ms)
    (log : l.resident.narrow=rules l.resident.probes.base ms)
    (every : ∀ r∈l.retained,RowEvidence F Y A r) : Cover l.records where
  main := F.low 0 Y
  wide := F.low 1 Y
  residual := F.lowRational Y A
  marker := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  flags row mem k flag := by
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp mem
    exact row_support r (every r seen) book ms mounted log k flag

end CofinalActualOddColumnSupportCm

#print axioms CofinalActualOddColumnSupportCm.row_support
#print axioms CofinalActualOddColumnSupportCm.cover
