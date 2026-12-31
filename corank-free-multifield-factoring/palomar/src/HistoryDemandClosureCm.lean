/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandNumberedCm
public import PairedLaterRequestCoverageCm
public import PairedBandRuleSemanticsCm
public import PairedBandOrdinalCm

@[expose] public section

/-! Exact descending intervals and retained demand sources give
ordered closure for all emitted paired substitution words. -/
noncomputable section
namespace HistoryDemandClosureCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open PairedBandSubstitutionCm (PairReceipt rule rules)
open PairedBandOrdinalCm (archiveAt archives)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open BandDemandTargetMountCm (keys)
open BandTargetWindowFramesCm (windows)
open CorrectedRuntimeBandQueueCm (Job)

set_option maxRecDepth 33000
set_option maxHeartbeats 5500000

def Offered (rows : List Public) (p : ℕ) : Prop :=
  ∃ r ∈ rows, ∃ a, archiveAt r = some a ∧ ∃ n, (p,n) ∈ a.rational.factors

def MainOffered {N : ℕ} (rows : List (Record N)) (p : ℕ) : Prop :=
  ∃ r ∈ rows, p ∈ HistoryDemandSurveyCm.mainKeys 0 p r

private theorem public_keys (rs : List Public) {p lo hi : ℕ} (source : Offered rs p)
    (lower : lo<p) (upper : p≤hi) :
    ∃ keys ∈ CorrectedPublicLowerDemandCm.requests lo hi rs, p ∈ keys := by
  obtain ⟨r, reached, a, h, n, factor⟩ := source
  cases r with
  | archive r w fit =>
    have same : r.archive = a := Option.some.inj h
    subst a
    refine ⟨CorrectedPublicLowerDemandCm.labels lo hi (.archive r w fit),
      List.mem_map_of_mem (f:=CorrectedPublicLowerDemandCm.labels lo hi) reached, ?_⟩
    exact (BandLowerDependenciesCm.prime_mem lo hi _ _).mpr ⟨lower,upper,n,factor⟩
  | terminal r w fit => cases h

private theorem word_shift (p lo hi : ℕ) (word : MainInternalRequestLoop.Word)
    (offered : p ∈ PrivateDescendantTagsCm.wordKeys 0 p word) (lower : lo<p) (upper : p≤hi) :
    p ∈ PrivateDescendantTagsCm.wordKeys lo hi word := by
  obtain ⟨a, ha, one⟩ := List.mem_flatMap.mp offered
  obtain ⟨_,_,factor⟩ := (BandLowerDependenciesCm.prime_mem 0 p p _).mp one
  exact List.mem_flatMap.mpr ⟨a,ha,(BandLowerDependenciesCm.prime_mem lo hi p _).mpr ⟨lower,upper,factor⟩⟩

private theorem main_keys {N : ℕ} (rs : List (Record N)) {p lo hi : ℕ}
    (source : MainOffered rs p) (lower : lo<p) (upper : p≤hi) :
    ∃ keys ∈ rs.map (HistoryDemandSurveyCm.mainKeys lo hi), p ∈ keys := by
  obtain ⟨⟨i,out⟩, reached, h⟩ := source
  refine ⟨HistoryDemandSurveyCm.mainKeys lo hi (i,out), List.mem_map_of_mem reached, ?_⟩
  cases out with
  | failed => cases h
  | factor => cases h
  | row records =>
    obtain ⟨r, hr, key⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨r, hr, word_shift p lo hi r.2 key lower upper⟩

theorem requested {N : ℕ} (main : List (Record N)) (rs : List Public) {p lo hi : ℕ}
    (source : MainOffered main p ∨ Offered rs p) (lower : lo<p) (upper : p≤hi) :
    p ∈ keys (HistoryDemandNumberedCm.requests lo hi main rs) := by
  apply (BandDemandTargetMountCm.key_mem _ _).mpr
  rcases source with m|r
  · obtain ⟨ks, found, hit⟩ := main_keys main m lower upper
    exact ⟨ks,List.mem_append_left _ found,hit⟩
  · obtain ⟨ks, found, hit⟩ := public_keys rs r lower upper
    exact ⟨ks,List.mem_append_right _ found,hit⟩

def Contracted (lower : ℕ) (pairs : List PairReceipt) : Prop :=
  ∀ p ∈ pairs, ∀ n ∈ p.source.rational.factors ++ p.bulk.rational.factors, n.1 ≤ lower

theorem contracted_of_reports (j : Job) (pairs : List PairReceipt) (cutoff : j.band.rational ≤ j.lower)
    (accepted : ∀ p ∈ pairs, ∃ a b,
      FifthPrintedGateWiring.accepts j.band.rational a p.source.rational.factors ∧
      FifthPrintedGateWiring.accepts j.band.rational b p.bulk.rational.factors) :
    Contracted j.lower pairs := by
  intro p live n factor
  obtain ⟨a,b,source,bulk⟩ := accepted p live
  rcases List.mem_append.mp factor with h|h
  · exact ((source.2.1 n h).2.1).trans cutoff
  · exact ((bulk.2.1 n h).2.1).trans cutoff

inductive Reached {N : ℕ} (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (main : List (Record N)) (base : ℕ) :
    Stream → ℕ → List Public → List PairReceipt → Prop
  | done (w : Stream) (old : List Public) : Reached s is main base w base old []
  | next {w : Stream} {j : Job} {old new : List Public} {pairs later : List PairReceipt}
      {report : List Bool} {tags : List PairedTargetReceiptCm.Tag} {coins : List Bool} {work : ℕ}
      (ordered : j.lower ≤ j.upper)
      (trace : PairedBandTargetQueueCm.Trace s is w
        (windows j.band (keys (HistoryDemandNumberedCm.requests j.lower j.upper main old)))
        [] new report tags coins work)
      (all : ∀ b ∈ report, b=true)
      (made : pairs.map PairReceipt.tag = tags)
      (chronology : new.map archiveAt = archives pairs)
      (contracted : Contracted j.lower pairs)
      (following : Reached s is main base (Fair.drop coins.length w) j.lower (old++new) later) :
      Reached s is main base w j.upper old (pairs++later)

private theorem retained_offer {old new : List Public} {p : ℕ} (h : Offered old p) : Offered (old++new) p := by
  obtain ⟨r, hr, body⟩ := h
  exact ⟨r,List.mem_append_left _ hr,body⟩

theorem eventual_pair {N : ℕ} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {base upper : ℕ} {w old pairs}
    (trace : Reached s is main base w upper old pairs) (p : ℕ)
    (source : MainOffered main p ∨ Offered old p) (large : base<p) (bounded : p≤upper) :
    ∃ pair ∈ pairs, pair.source.parent=p := by
  induction trace with
  | done => omega
  | @next w j old new pairs later report tags coins work ordered ran all made chronology contracted rest ih =>
    by_cases here : j.lower<p
    · have included := requested main old source here bounded
      have keysExact := PairedLaterRequestCoverageCm.completed_targets ran all
      have mapped : tags.map PairedLaterRequestCoverageCm.prime =
          keys (HistoryDemandNumberedCm.requests j.lower j.upper main old) := by
        rw [keysExact]
        simp [windows, BandTargetWindowFramesCm.atKey, List.map_map, Function.comp_def]
      rw [← mapped, ← made, List.map_map] at included
      obtain ⟨r, hit, eq⟩ := List.mem_map.mp included
      exact ⟨r,List.mem_append_left _ hit,eq⟩
    · obtain ⟨r, hit, eq⟩ := ih (source.imp id retained_offer) (by omega)
      exact ⟨r,List.mem_append_right _ hit,eq⟩

private theorem from_pair {rs : List Public} {xs : List PairReceipt} {r : PairReceipt}
    (hist : rs.map archiveAt = archives xs) (hit : r ∈ xs) (p n : ℕ)
    (factor : (p,n) ∈ r.source.rational.factors ∨ (p,n) ∈ r.bulk.rational.factors) :
    Offered rs p := by
  let a := if (p,n) ∈ r.source.rational.factors then r.source else r.bulk
  have both : some a ∈ archives xs := by
    apply List.mem_flatMap.mpr
    refine ⟨r,hit,?_⟩
    by_cases h : (p,n) ∈ r.source.rational.factors <;> simp [a,h]
  rw [← hist] at both
  obtain ⟨row, live, same⟩ := List.mem_map.mp both
  refine ⟨row,live,a,same,n,?_⟩
  by_cases h : (p,n) ∈ r.source.rational.factors
  · simp [a,h]
  · simpa [a,h] using factor.resolve_left h

theorem rules_append (i : ℕ) (xs ys : List PairReceipt) :
    rules i (xs++ys) = rules i xs ++ rules (i+2*xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [rules]
  | cons x xs ih =>
    simp only [List.cons_append, rules, ih, List.length_cons, List.cons.injEq, true_and]
    rw [show i+2*(xs.length+1) = (i+2)+2*xs.length by omega]

private theorem rule_parent {i : ℕ} {xs : List PairReceipt} {r : PairReceipt} (h : r ∈ xs) :
    ∃ z ∈ rules i xs, z.1 = .prime r.source.parent := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rule i r,List.mem_cons_self,rfl⟩
    · obtain ⟨z,hz,eq⟩ := ih h (i:=i+2)
      exact ⟨z,List.mem_cons_of_mem _ hz,eq⟩

private theorem place_head {base i : ℕ} {xs : List PairReceipt}
    (tail : List (OrderedPhysicalPeelCm.Rule PhysicalSignedPeelingCm.StampedAtom))
    (one : ∀ x ∈ xs, ∀ j, ∀ e ∈ (rule j x).2, Covered base tail e.1)
    (covered : OrderedCoverage base tail) : OrderedCoverage base (rules i xs ++ tail) := by
  induction xs generalizing i with
  | nil => exact covered
  | cons x xs ih =>
    refine ⟨?_, ih (fun r hit => one r (List.mem_cons_of_mem _ hit))⟩
    intro e hit
    rcases one x List.mem_cons_self i e hit with ok|⟨z,late,eq⟩
    · exact Or.inl ok
    · exact Or.inr ⟨z,List.mem_append_right _ late,eq⟩

theorem ordered_coverage {N : ℕ} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {base upper : ℕ} {w old pairs}
    (trace : Reached s is main base w upper old pairs) (i : ℕ) :
    OrderedCoverage base (rules i pairs) := by
  induction trace generalizing i with
  | done => trivial
  | @next w j old new pairs later report tags coins work ordered ran all made chronology contracted rest ih =>
    rw [rules_append]
    apply place_head _ _ (ih _)
    intro row live index entry hit
    rcases entry with ⟨label,n⟩
    cases label with
    | inr => exact Or.inl trivial
    | inl key =>
      cases key with
      | sign => exact Or.inl trivial
      | denominator => exact Or.inl trivial
      | prime p =>
        by_cases small : p≤base
        · exact Or.inl small
        · obtain ⟨e, factor, _⟩ := PairedBandRuleSemanticsCm.prime_origin hit
          have below : p≤j.lower := contracted row live (p,e) (List.mem_append.mpr factor)
          obtain ⟨r, matched, value⟩ := eventual_pair rest p
            (Or.inr (by
              obtain ⟨source, sourceMem, body⟩ := from_pair chronology live p e factor
              exact ⟨source,List.mem_append_right _ sourceMem,body⟩)) (by omega) below
          obtain ⟨z, inRules, eq⟩ := rule_parent (i:=i+2*pairs.length) matched
          exact Or.inr ⟨z,inRules,by simp [eq,value]⟩

end HistoryDemandClosureCm

#print axioms HistoryDemandClosureCm.eventual_pair
#print axioms HistoryDemandClosureCm.ordered_coverage
