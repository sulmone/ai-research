/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalFinalPivotWeightsCm
public import CofinalMainStockReceiptCm
public import CofinalTypedTerminalAtomCm
public import CofinalSparseTerminalCoverCm
public import WideErasureCoverageCm
public import Batteries.Tactic.OpenPrivate
import all WideErasureCoverageCm
import all CofinalTypedTerminalAtomCm
import all Stage3NumericMountCm
import all CompactFactorReturnCm
import all ExpandedSignedParityCm
import all ExpandedPublicFrameCm
import all CompactIndexedSourceScanCm

@[expose] public section

/-! A kept Main row already has a physical proof of coverage for its
original high rational keys. Ordered replacement coverage then
controls the rational primes still live in the final sparse frame. -/
noncomputable section
namespace CofinalLiveRationalFrontierCm

open BitTape
open CappedPrivateDescendantDemandCm (Record)
open PrivateWordProduct (Records)
open FifthOwnRationalPopulation (rationalCutoff)
open PrivateCompletionMaskCm (Certificate covered)
open WideCompletionGateCm (qualified eligible)
open SignedPeelingSubstitutionCm (Key Entry peel)
open OrderedPhysicalPeelCm (Rule peeled)
open PhysicalSignedPeelingCm (StampedAtom)
open PairedBandRuleSemanticsCm (Covered OrderedCoverage)
open CofinalTypedTerminalAtomCm (Corrected)
open MixedExpandedFlagsCm (Resident Trace)
open ExpandedSignedSplitCm (SignedAtom)
open ReachedMixedLedgerCm (Ready)
open Wave3GCRTParityLabels (Column code isAlgebraic)
open private cert_target from WideErasureCoverageCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

private theorem keys_complete {N base j : ℕ} (main : List (Record N)) (certs : List Certificate) (data : Records)
    (stored : main[j]?=some (j,.row data))
    (kept : (SuccessfulDescendantMaskCm.mask main certs base (rationalCutoff N))[j]?=some true) :
    (PrivateDescendantTagsCm.keys base (rationalCutoff N) (.row data : MainInternalChildLoop.Outcome N Records)).all
      (covered certs)=true := by
  unfold SuccessfulDescendantMaskCm.mask at kept
  obtain ⟨a,b,_,tags,and⟩ := List.getElem?_zipWith_eq_some.mp kept
  have h : b=true := by cases a <;> cases b <;> simp_all
  rw [h] at tags
  simpa only [DescendantMaskCountCm.decisions,CappedPrivateDescendantDemandCm.requests,List.getElem?_map,
    stored,Option.map_some,Option.some.injEq] using tags

theorem original {N base j field : ℕ} (main : List (Record N))
    (wideCerts narrowCerts : List Certificate) (report : List Bool) (wide narrow : List (Rule StampedAtom))
    (wideTargets : ∀ c∈wideCerts,∃ r∈wide,r.1=.prime c.1)
    (narrowTargets : ∀ c∈narrowCerts,∃ r∈narrow,r.1=.prime c.1)
    (data : Records) (stored : main[j]?=some (j,.row data))
    (stock : CofinalMainStockReceiptCm.StockRecord (rationalCutoff N)
      (.row data : MainInternalChildLoop.Outcome N Records))
    (kept : (SuccessfulDescendantMaskCm.mask main (qualified report wideCerts narrowCerts) base
      (rationalCutoff N))[j]?=some true) :
    ∀ e∈InitialMainSignedRowCm.entries field j data,Covered base (eligible report wide++narrow) e.1 := by
  intro e used
  rcases e with ⟨(k|a),n⟩
  · cases k with
    | sign=>exact Or.inl trivial
    | denominator i=>exact Or.inl trivial
    | prime p=>
      by_cases low : p ≤ base
      · exact Or.inl low
      · obtain ⟨record,there,atom,atomSeen,m,tag,_⟩ := InitialMainSignedRowCm.prime_origin used
        have cap := stock data rfl record there atom atomSeen (p,m) tag
        have seen : p∈PrivateDescendantTagsCm.recordKeys base (rationalCutoff N) data :=
          (PrivateDescendantTagsCm.key_mem base (rationalCutoff N) p data).mpr
            ⟨Nat.lt_of_not_ge low,cap,record,there,atom,atomSeen,m,tag⟩
        have marked := keys_complete main (qualified report wideCerts narrowCerts) data stored kept
        have paid := List.all_eq_true.mp marked p seen
        obtain ⟨r,member,key⟩ := cert_target report wideCerts narrowCerts wide narrow wideTargets narrowTargets paid
        exact Or.inr ⟨r,member,congrArg Sum.inl key.symm⟩
  · exact Or.inl trivial

private theorem algebraic_trace {c : Resident} (corrected : Corrected c)
    {as : List SignedAtom} {ts : List (SparseParityRuns.Entry Column)} {paid : ℕ}
    (trace : Trace c as ts paid) : ∀ e∈ts,isAlgebraic e.1 := by
  induction trace with
  | done=>simp
  | main _ _ mounted rest ih=>
    intro e seen
    exact (List.mem_append.mp seen).elim MainExpandedAtomParityCm.only (ih e)
  | wide _ _ _ mounted rest ih=>
    intro e seen
    exact (List.mem_append.mp seen).elim MainExpandedAtomParityCm.only (ih e)
  | narrow mount rest ih=>
    intro e seen
    rcases List.mem_append.mp seen with front|tail
    · obtain ⟨req,same⟩ := corrected mount.slot mount.request mount.bound mount.fit mount.archived
      unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags at front
      split at front
      · cases front
      · exact CorrectedArchiveFrameCm.archive_only req e (same ▸ front)
    · exact ih e tail

private theorem actual_key {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    {p : ℕ} (live : code (.prime p)∈ExpandedLedgerSurveyCm.row r.expanded) :
    ∃ n,(Sum.inl (.prime p),n)∈(peeled r.signed (eligible report c.wide++c.narrow)).entries := by
  change code (.prime p)∈0::ExpandedRelationParityCm.keys r.expanded.expanded at live
  rcases List.mem_cons.mp live with zero|on
  · exact ((Wave3GCRTParityLabels.code_positive (.prime p)).ne' zero).elim
  · have realBit := (SparseParityRuns.mem_flags id Function.injective_id _ _).mp on
    have some : ∃ e∈r.expanded.expanded.terms,e.1=code (.prime p) := by
      by_contra! absent
      apply realBit
      unfold SparseParityRuns.weight
      have zero := List.map_congr_left (f:=fun e : SparseParityRuns.Entry ℕ=>if id e.1=id (code (.prime p)) then e.2 else 0)
        (l:=r.expanded.expanded.terms) (g:=fun _=>0) (fun e h=>ite_eq_right (absent e h))
      rw [zero]
      simp
    obtain ⟨term,used,exactCode⟩ := some
    let row := peeled r.signed (eligible report c.wide++c.narrow)
    change term∈ExpandedSignedParityCm.rationalTerms (ExpandedSignedSplitCm.rationalPart row.entries)++
      MainExpandedFlagsCm.terms r.terms at used
    rcases List.mem_append.mp used with rational|other
    · obtain ⟨x,part,rfl⟩ := List.mem_map.mp rational
      have tag : x.1=.prime p := by
        apply Wave3GCRTParityLabels.rational_injective
        exact Wave3GCRTParityLabels.code_injective exactCode
      obtain ⟨prior,mem,copied⟩ := List.mem_filterMap.mp part
      rcases prior with ⟨(k|a),n⟩
      · have same : (k,n)=x := Option.some.inj copied
        have head : k=.prime p := (congrArg Prod.fst same).trans tag
        subst k
        exact ⟨n,mem⟩
      · cases copied
    · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp other
      have wrong := algebraic_trace corrected r.reached e mem
      rw [Wave3GCRTParityLabels.code_injective exactCode] at wrong
      exact wrong.elim

theorem final {N field limit base : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (start : ∀ e∈r.signed.entries,Covered base (eligible report c.wide++c.narrow) e.1)
    (frontier : OrderedCoverage base (eligible report c.wide++c.narrow))
    {p : ℕ} (flag : code (.prime p)∈ExpandedLedgerSurveyCm.row r.expanded) : p ≤ base := by
  obtain ⟨n,live⟩ := actual_key r corrected flag
  exact CofinalFinalPivotWeightsCm.final_rational _ r.signed.entries start frontier (n:=n) live

def PrimeKey : Key StampedAtom→Prop
  | .inl (.prime p)=>p.Prime
  | _=>True

private theorem peel_primes (rs : List (Rule StampedAtom)) (es : List (Entry StampedAtom))
    (original : ∀ e∈es,PrimeKey e.1) (emitted : ∀ r∈rs,∀ e∈r.2,PrimeKey e.1) :
    ∀ e∈peel rs es,PrimeKey e.1 := by
  induction rs generalizing es with
  | nil=>exact original
  | cons r tail ih=>
    rcases r with ⟨key,replacement⟩
    rw [peel]
    exact ih _ (SignedPeelingSubstitutionCm.retain key replacement es
      (emitted _ List.mem_cons_self) (fun e mem _=>original e mem))
      (fun rule mem=>emitted rule (List.mem_cons_of_mem _ mem))

theorem ranked_rational {N field limit base : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (start : ∀ e∈r.signed.entries,Covered base (eligible report c.wide++c.narrow) e.1)
    (frontier : OrderedCoverage base (eligible report c.wide++c.narrow))
    (mainPrimes : ∀ e∈r.signed.entries,PrimeKey e.1)
    (rulePrimes : ∀ rule∈eligible report c.wide++c.narrow,∀ e∈rule.2,PrimeKey e.1)
    (f : Polynomial ℤ) {p : ℕ} (flag : code (.prime p)∈ExpandedLedgerSurveyCm.row r.expanded) :
    code (.prime p)∈CofinalSparseTerminalCoverCm.terminal field f base := by
  obtain ⟨n,hit⟩ := actual_key r corrected flag
  have prime : p.Prime := peel_primes _ r.signed.entries mainPrimes rulePrimes _ hit
  exact CofinalSparseTerminalCoverCm.prime_mem f field base p (final r corrected start frontier flag) prime

end CofinalLiveRationalFrontierCm

#print axioms CofinalLiveRationalFrontierCm.original
#print axioms CofinalLiveRationalFrontierCm.final

#print axioms CofinalLiveRationalFrontierCm.ranked_rational
