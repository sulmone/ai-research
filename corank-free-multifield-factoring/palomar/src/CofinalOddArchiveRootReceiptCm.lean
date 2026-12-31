/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualOddRankSurplusCm
public import ReachedNarrowBulkRuleOriginCm
public import PhysicalProbeSourceLaw
public import Batteries.Tactic.OpenPrivate
import all PhysicalProbeSourceLaw
import all BulkReportPeelCm

@[expose] public section

/-! Validate the full restored norm of the exact reached Narrow archive
and bound its actual compact probe count from its accepted field. -/
noncomputable section
namespace CofinalOddArchiveRootReceiptCm

open BitTape
open BandArchiveRationalParityCm (Archive fromCandidate)
open BandShellRequestsCm (Label labels)
open MainReturnedNormFactors (ValidNorm)
open FifthPrintedGateWiring (accepts Report)
open FieldIncidences (Form norm)
open BitYSource.Rank (Request)
open CofinalNarrowIdealCoverCm (fullAtom)
open CofinalOddPeeledColumnWeightCm (Geometry)
open NativeInitializedField (Proposal)
open private value legal from BulkReportPeelCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000

theorem source {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (R : Request N) (field i Y : ℕ) (rat alg : Report) (r : CorrectedArchiveFrameCm.Request)
    (exactArchive : r.archive=fromCandidate false field R i rat alg)
    (got : BitTape.Trial.got R i=true)
    (paid : BitPrivatePointInput.acceptTest Y (norm R.F (R.job i).v) alg.factors=true) :
    ValidNorm R.F (fullAtom r) := by
  obtain ⟨prime,coprime⟩ := BandCandidateCm.primitive rh grh R i got
  refine ⟨?_,?_,Y,?_⟩
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,exactArchive,fromCandidate] using coprime
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,exactArchive,fromCandidate] using prime.pos
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,exactArchive,fromCandidate,
      BandArchiveIdealParityCm.factors,Bool.false_eq_true,ite_false] using
      (BitPrivatePointInput.accept_test rh grh _ _ _).mp paid

theorem restore {d Y : ℕ} (F : Form d) (ordinary : BandShellRequestsCm.Request) (tag : Label)
    (emitted : tag∈labels ordinary) (coprime : ordinary.archive.point.1.Coprime ordinary.archive.point.2)
    (positive : 0<ordinary.archive.point.2)
    (full : accepts Y (norm F ordinary.archive.point) ordinary.archive.algebraic.factors)
    (r : CorrectedArchiveFrameCm.Request)
    (physical : r.archive=BulkMarkedArchiveCm.marked ordinary.archive tag) :
    ValidNorm F (fullAtom r) := by
  obtain ⟨p,seen,named⟩ := BandShellRequestsCm.emitted ordinary emitted
  have key : tag.prime=p := (congrArg Label.prime named)
  obtain ⟨_,_,e,hit⟩ := (BandLowerDependenciesCm.prime_mem ordinary.lower ordinary.upper p _).mp seen
  have prime : p.Prime := (full.2.1 (p,e) hit).1
  have each (pe : ℕ×ℕ) (h : pe∈ordinary.archive.algebraic.factors) : pe.1.Prime ∧ 0<pe.2 :=
    ⟨(full.2.1 pe h).1,(full.2.1 pe h).2.2⟩
  let original := ordinary.archive.algebraic.factors
  let removed := BulkReportPeelCm.remove p original
  have factored : SmallPart.value original=p*SmallPart.value removed :=
    value original (fun pe h=>(each pe h).2) ⟨e,hit⟩
  have removed_factors (x : ℕ×ℕ) (mem : x∈removed) :
      x.1.Prime ∧ x.1 ≤ Y ∧ 0<x.2 := by
    obtain ⟨primeX,gain⟩ := legal original each x mem
    have small : x.1 ≤ Y := by
      have originates (q n : ℕ) (hs : (q,n)∈removed) : ∃ k,(q,k)∈original := by
        have origin (fs : SmallPart.Factors) :
            ∀ e∈BulkReportPeelCm.remove p fs,∃ k,(e.1,k)∈fs := by
          induction fs with
          | nil => intro e impossible; cases impossible
          | cons head tail ih =>
            obtain ⟨a,b⟩ := head
            intro e seen
            by_cases identity : p=a
            · by_cases unit : b=1
              · rw [BulkReportPeelCm.remove,ite_eq_left identity,ite_eq_left unit] at seen
                exact ⟨e.2,List.mem_cons_of_mem _ seen⟩
              · rw [BulkReportPeelCm.remove,ite_eq_left identity,ite_eq_right unit] at seen
                rcases List.mem_cons.mp seen with rfl|there
                · exact ⟨b,List.mem_cons_self⟩
                · exact ⟨e.2,List.mem_cons_of_mem _ there⟩
            · rw [BulkReportPeelCm.remove,ite_eq_right identity] at seen
              rcases List.mem_cons.mp seen with rfl|there
              · exact ⟨b,List.mem_cons_self⟩
              · obtain ⟨k,present⟩ := ih e there
                exact ⟨k,List.mem_cons_of_mem _ present⟩
        exact origin original (q,n) hs
      obtain ⟨k,found⟩ := originates x.1 x.2 mem
      exact (full.2.1 (x.1,k) found).2.1
    exact ⟨primeX,small,gain⟩
  have restored : accepts Y (norm F ordinary.archive.point) ((p,1)::removed) := by
    refine ⟨full.1,?_,?_⟩
    · intro q belong
      rcases List.mem_cons.mp belong with rfl|remain
      · exact ⟨prime,(full.2.1 (p,e) hit).2.1,by norm_num⟩
      · exact removed_factors q remain
    · change p^1*SmallPart.value removed=norm F ordinary.archive.point
      rw [pow_one,←factored]
      exact full.2.2
  refine ⟨?_,?_,Y,?_⟩
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,physical,BulkMarkedArchiveCm.marked] using coprime
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,physical,BulkMarkedArchiveCm.marked] using positive
  · simpa only [fullAtom,Wave3GCRTArchiveCorrection.atom,physical,BulkMarkedArchiveCm.marked,
      BandArchiveIdealParityCm.factors,ite_true,key,BulkReportPeelCm.report,removed,original]
      using restored

theorem actual_bulk {d : ℕ} (F : Form d) (reports : List BulkMarkedReportBatchCm.Report)
    (e : BulkMarkedRadixCm.Entry) (arrived : e∈BulkMarkedBatchJoinCm.entries reports)
    (r : CorrectedArchiveFrameCm.Request) (witnessWire : r.archive=e.witness)
    (whole : ∀ o∈reports, ∃ Y,
      o.shell.archive.point.1.Coprime o.shell.archive.point.2 ∧ 0<o.shell.archive.point.2 ∧
        accepts Y (norm F o.shell.archive.point) o.shell.archive.algebraic.factors) :
    ValidNorm F (fullAtom r) := by
  obtain ⟨o,seen,tag,issued,_,archive⟩ := ReachedNarrowBulkRuleOriginCm.ordinary_entry reports e arrived
  obtain ⟨Y,point,positive,accepted⟩ := whole o seen
  exact restore F o.shell tag issued point positive accepted r (witnessWire.trans archive)

theorem degree (g : Geometry) : g.poly.natDegree=g.degree :=
  PhysicalPublicPolynomial.degree g.F g.lead

theorem probe_bound {N n : ℕ} (P : Proposal N n)
    (large : 64 ≤ N.size) (room : 2*(n+2) ≤ N.size) (height : ∀ i,(P.form i).natAbs ≤ N)
    (r : CorrectedArchiveFrameCm.Request) (same : r.count=NativeProbeIdealField.count P) :
    r.count ≤ N.size^8 :=
  same.symm ▸ PhysicalProbeSourceLaw.singleCap P large room height

end CofinalOddArchiveRootReceiptCm

#print axioms CofinalOddArchiveRootReceiptCm.source
#print axioms CofinalOddArchiveRootReceiptCm.actual_bulk
#print axioms CofinalOddArchiveRootReceiptCm.probe_bound
