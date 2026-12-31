/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddCommittedHistoryCm
public import WideNarrowPeelingCm
public import Batteries.Tactic.OpenPrivate
import all WideNarrowPeelingCm

@[expose] public section

/-! The reached multiarchive history and augmented Wide survey give
ordered rational coverage for the actual Wide-then-Narrow peel. -/
noncomputable section
namespace CofinalOddLiveRationalOrderCm

open BitTape
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (Job)
open HistoryDemandClosureCm (Offered MainOffered requested)
open ReachedNarrowMultiRuleFramesCm (Multi rules count)
open PairedBandOrdinalCm (archiveAt)
open NarrowOddCommittedHistoryCm (Added)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open SignedPeelingSubstitutionCm (Entry)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule)
open BandDemandTargetMountCm (keys)
open WideCompletionGateCm (eligible)
open WideNarrowPeelingCm (Hit)
open private prepend from WideNarrowPeelingCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 170000

structure Band {N : ℕ} (main : List (Record N)) (j : Job) (prior new : List Public)
    (ms : List Multi) : Prop where
  offered : ∀ p∈keys (HistoryDemandNumberedCm.requests j.lower j.upper main prior),
    ∃ m∈ms,m.source.parent=p
  archives : new.map archiveAt=(ms.flatMap Multi.archives).map some
  lower : ∀ m∈ms,∀ a∈m.archives,∀ pe∈a.rational.factors,pe.1 ≤ j.lower

theorem from_dense {N : ℕ} (main : List (Record N)) (j : Job) (prior : List Public)
    {cs : List (Option PrivateCompletionMaskCm.Certificate)} {before after keysRead nextKeys : List Cell}
    (actual : Added
      ((keys (HistoryDemandNumberedCm.requests j.lower j.upper main prior)).map
        (fun p=>NarrowOddTargetLookupCm.first p cs)) before after keysRead nextKeys)
    (completed : ∀ p∈keys (HistoryDemandNumberedCm.requests j.lower j.upper main prior),
      ∃ c,NarrowOddTargetLookupCm.first p cs=some c)
    (contracted : ∀ m∈actual.kept,∀ a∈m.archives,∀ pe∈a.rational.factors,pe.1 ≤ j.lower) :
    Band main j prior actual.corrected actual.kept :=
  ⟨fun p h=>NarrowOddCommittedHistoryCm.reached_target actual p h (completed p h),
    actual.sameArchives,contracted⟩

inductive History {N : ℕ} (main : List (Record N)) (base : ℕ) :
    ℕ → List Public → List Multi → Prop
  | done (prior : List Public) : History main base base prior []
  | next {j : Job} {prior new : List Public} {ms rest : List Multi}
      (plan : j.lower ≤ j.upper)
      (latest : Band main j prior new ms)
      (following : History main base j.lower (prior++new) rest) :
      History main base j.upper prior (ms++rest)

private theorem kept_offer {old new : List Public} {p : ℕ} (actual : Offered old p) :
    Offered (old++new) p := by
  obtain ⟨r,seen,req⟩ := actual
  exact ⟨r,List.mem_append_left _ seen,req⟩

theorem eventual {N base top : ℕ} {main : List (Record N)} {prior : List Public} {ms : List Multi}
    (actual : History main base top prior ms) (p : ℕ)
    (origin : MainOffered main p ∨ Offered prior p) (lower : base<p) (upper : p ≤ top) :
    ∃ m∈ms,m.source.parent=p := by
  induction actual with
  | done => omega
  | @next j prior new ms rest ordered band tail ih =>
    by_cases here : j.lower<p
    · obtain ⟨m,hit,same⟩ := band.offered p (requested main prior origin here upper)
      exact ⟨m,List.mem_append_left _ hit,same⟩
    · obtain ⟨m,hit,same⟩ := ih (origin.imp id kept_offer) (Nat.le_of_not_gt here)
      exact ⟨m,List.mem_append_right _ hit,same⟩

private theorem from_archive {N : ℕ} {main : List (Record N)} {j : Job} {prior new : List Public}
    {ms : List Multi} (band : Band main j prior new ms) {m : Multi} (stored : m∈ms)
    {a : BandArchiveRationalParityCm.Archive} (included : a∈m.archives) {p n : ℕ}
    (term : (p,n)∈a.rational.factors) : Offered (prior++new) p := by
  have original : a∈ms.flatMap Multi.archives := List.mem_flatMap.mpr ⟨m,stored,included⟩
  have actual : some a∈new.map archiveAt := band.archives.symm ▸ List.mem_map_of_mem original
  obtain ⟨row,seen,shape⟩ := List.mem_map.mp actual
  exact ⟨row,List.mem_append_right _ seen,a,shape,n,term⟩

theorem rules_append (i : ℕ) (xs ys : List Multi) :
    rules i (xs++ys)=rules i xs++rules (i+count xs) ys := by
  induction xs generalizing i with
  | nil => simp [rules,count]
  | cons m tail ih =>
    simp only [List.cons_append,rules,ih,count,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem rule_parent {i : ℕ} {xs : List Multi} {m : Multi} (found : m∈xs) :
    ∃ r∈rules i xs,r.1=.prime m.source.parent := by
  induction xs generalizing i with
  | nil => cases found
  | cons x tail ih =>
    rcases List.mem_cons.mp found with rfl|later
    · exact ⟨m.rule i,List.mem_cons_self,rfl⟩
    · obtain ⟨r,h,e⟩ := ih (i:=i+x.archives.length) later
      exact ⟨r,List.mem_cons_of_mem _ h,e⟩

private theorem pref {base i : ℕ} {xs : List Multi} (tail : List (Rule StampedAtom))
    (present : ∀ m∈xs,∀ j,∀ e∈(m.rule j).2,Covered base tail e.1)
    (covered : OrderedCoverage base tail) : OrderedCoverage base (rules i xs++tail) := by
  induction xs generalizing i with
  | nil => exact covered
  | cons m rest ih =>
    refine ⟨?_,ih (fun n h=>present n (List.mem_cons_of_mem _ h))⟩
    intro e h
    rcases present m List.mem_cons_self i e h with paid|⟨r,found,code⟩
    · exact Or.inl paid
    · exact Or.inr ⟨r,List.mem_append_right _ found,code⟩

theorem ordered_narrow {N base top : ℕ} {main : List (Record N)} {prior : List Public} {ms : List Multi}
    (actual : History main base top prior ms) (i : ℕ) : OrderedCoverage base (rules i ms) := by
  induction actual generalizing i with
  | done => trivial
  | @next j prior new ms rest bounds band actual ih =>
    rw [rules_append]
    apply pref _ _ (ih _)
    intro m found ord e hit
    rcases e with ⟨(k|a),z⟩
    · cases k with
      | sign => exact Or.inl trivial
      | denominator => exact Or.inl trivial
      | prime p =>
        by_cases small : p ≤ base
        · exact Or.inl small
        · obtain ⟨a,inside,n,term⟩ := NarrowOddRuleWordsCm.rational_origin m.archives ord p z hit
          have below : p ≤ j.lower := band.lower m found a inside (p,n) term
          have offered := from_archive band found inside term
          obtain ⟨x,later,parent⟩ := eventual actual p (Or.inr offered) (Nat.lt_of_not_ge small) below
          obtain ⟨r,mem,identity⟩ := rule_parent (i:=i+count ms) later
          exact Or.inr ⟨r,mem,by rw [identity,parent]⟩
    · exact Or.inl trivial

private theorem expanded_main {N : ℕ} {c : RelaxedDispatchCm.Mount N} {occurrence : ℕ}
    (main : List (Record N)) (wide : List (Hit c occurrence)) (h : Hit c occurrence) (present : h∈wide)
    {p : ℕ} {n : ℤ} (source : (Sum.inl (.prime p),n)∈h.rule.2) (positive : 0<p) :
    MainOffered (main++wide.map (fun h=>h.receipt.record)) p := by
  obtain ⟨r,mem,primes⟩ := WideNarrowPeelingCm.source_demand h main source positive
  have inside : r∈main++wide.map (fun h=>h.receipt.record) := by
    rcases List.mem_append.mp mem with near|added
    · exact List.mem_append_left _ near
    · have eq := List.mem_singleton.mp added
      subst r
      exact List.mem_append_right _ (List.mem_map_of_mem present)
  exact ⟨r,inside,primes⟩

theorem ordered {N base top occurrence : ℕ} {c : RelaxedDispatchCm.Mount N}
    (main : List (Record N)) (wide : List (Hit c occurrence)) (narrow : List Multi)
    (old : List Public) (history : History (main++wide.map (fun h=>h.receipt.record)) base top old narrow)
    (retimed : c.rational ≤ top) (origin : ℕ) (report : List Bool) :
    OrderedCoverage base (eligible report (wide.map Hit.rule)++rules origin narrow) := by
  apply prepend _ _ _ (ordered_narrow history origin)
  intro r active e used
  have mapped : r∈wide.map Hit.rule := by
    unfold eligible at active
    split at active
    · cases active
    · exact active
  obtain ⟨h,present,rfl⟩ := List.mem_map.mp mapped
  rcases e with ⟨(k|a),z⟩
  · cases k with
    | sign => exact Or.inl trivial
    | denominator => exact Or.inl trivial
    | prime p =>
      by_cases small : p ≤ base
      · exact Or.inl small
      · have below := (WideRelaxedAuxSourceCm.low c h.prime occurrence h.ordinal h.reached used).trans retimed
        have offered := expanded_main main wide h present used (by omega)
        obtain ⟨m,found,parent⟩ := eventual history p (Or.inl offered) (Nat.lt_of_not_ge small) below
        obtain ⟨r,mem,same⟩ := rule_parent (i:=origin) found
        exact Or.inr ⟨r,mem,by rw [same,parent]⟩
  · exact Or.inl trivial

end CofinalOddLiveRationalOrderCm

#print axioms CofinalOddLiveRationalOrderCm.from_dense
#print axioms CofinalOddLiveRationalOrderCm.ordered_narrow
#print axioms CofinalOddLiveRationalOrderCm.ordered
