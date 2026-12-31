/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideRelaxedAuxSourceCm
public import WideNarrowReceiptCm
public import HistoryDemandClosureCm
public import Batteries.Tactic.OpenPrivate
import all HistoryDemandClosureCm

@[expose] public section

/-! Substitute reached wide words first. Every surviving rational
label comes from that actual word and is offered to the narrow
history at the retimed cutoff. -/
noncomputable section
namespace WideNarrowPeelingCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open CappedPrivateDescendantDemandCm (Record)
open PairedBandSubstitutionCm (PairReceipt rules)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open HistoryDemandClosureCm (Reached MainOffered eventual_pair)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open OrderedPhysicalPeelCm (Rule ruleTree)
open FifthSignedSourceWord (RationalKey)
open private rule_parent from HistoryDemandClosureCm

set_option maxRecDepth 34000
set_option maxHeartbeats 4800000

structure Hit {N : ℕ} (c : Mount N) (occurrence : ℕ) where
  ordinal : ℕ
  prime : ℕ
  word : Word
  bits : List Bool
  tail : List Bool
  reached : c.top prime bits = some (.row word,tail)

def Hit.rule {N : ℕ} {c : Mount N} {occurrence : ℕ} (h : Hit c occurrence) :=
  WideAuxSignedCm.rule occurrence h.ordinal h.prime h.word

def Hit.receipt {N : ℕ} {c : Mount N} {occurrence : ℕ} (h : Hit c occurrence) : WideNarrowReceiptCm.Receipt N :=
  ⟨occurrence,h.ordinal,h.prime,.row h.word,.pair (ruleTree atomTree h.rule) .nil⟩

theorem signed_exact {N : ℕ} {c : Mount N} {occurrence : ℕ} (h : Hit c occurrence) :
    h.receipt.signed = WideAuxSignedCm.output occurrence h.ordinal h.prime (.row h.word : Outcome N Word) := by rfl

theorem factor_origin {N : ℕ} {c : Mount N} {occurrence : ℕ} (h : Hit c occurrence) {p : ℕ} {n : ℤ}
    (seen : (.inl (.prime p),n) ∈ h.rule.2) :
    ∃ a ∈ h.word, ∃ e, (p,e) ∈ a.rational := by
  obtain ⟨a, rest, rat, w, head, _, _⟩ := WideRelaxedAuxShapeCm.top c h.prime h.reached
  change (.inl (.prime p),n) ∈ WideAuxSignedCm.terms occurrence h.ordinal h.word at seen
  rw [w] at seen ⊢
  simp only [WideAuxSignedCm.terms, List.mem_append] at seen
  rcases seen with first|later
  · simp only [WideAuxSignedCm.headTerms, head, List.tail_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at first
    rcases first with sign|denom|prime|stamp
    · cases sign
    · cases denom
    · obtain ⟨⟨q,e⟩,hit,eq⟩ := List.mem_map.mp prime
      have qp : q=p := RationalKey.prime.inj (Sum.inl.inj (congrArg Prod.fst eq))
      subst q
      exact ⟨a,List.mem_cons_self,e,head.symm ▸ List.mem_cons_of_mem _ hit⟩
    · cases stamp
  · have hit : (.inl (.prime p),n) ∈ InitialMainSignedRowCm.entries occurrence h.ordinal [((0,1),rest)] := by
      simpa [InitialMainSignedRowCm.entries] using later
    obtain ⟨r,only,b,used,e,leaf,_⟩ := InitialMainSignedRowCm.prime_origin hit
    have eq := List.mem_singleton.mp only
    subst r
    exact ⟨b,List.mem_cons_of_mem _ used,e,leaf⟩

theorem source_demand {N : ℕ} {c : Mount N} {occurrence : ℕ} (h : Hit c occurrence)
    (main : List (Record N)) {p : ℕ} {n : ℤ}
    (seen : (.inl (.prime p),n) ∈ h.rule.2) (pos : 0<p) :
    MainOffered (main++[h.receipt.record]) p := by
  obtain ⟨a,mem,e,factor⟩ := factor_origin h seen
  refine ⟨h.receipt.record,List.mem_append_right _ List.mem_cons_self,?_⟩
  change p ∈ PrivateDescendantTagsCm.recordKeys 0 p [((h.prime,1),h.word)]
  exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_flatMap.mpr ⟨a,mem,
    (BandLowerDependenciesCm.prime_mem _ _ _ _).mpr ⟨pos,le_rfl,e,factor⟩⟩⟩

theorem narrow_cover {N : ℕ} {c : Mount N} {occurrence : ℕ}
    {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {wide : List (Hit c occurrence)} {base top : ℕ} {fair old pairs}
    (trace : Reached s is (main++wide.map (fun h=>h.receipt.record)) base fair top old pairs)
    (retimed : c.rational≤top) (origin : ℕ) (h : Hit c occurrence) (present : h∈wide) :
    ∀ e ∈ h.rule.2, Covered base (rules origin pairs) e.1 := by
  intro e hit
  rcases e with ⟨k,n⟩
  cases k with
  | inr => exact Or.inl trivial
  | inl k =>
    cases k with
    | sign => exact Or.inl trivial
    | denominator => exact Or.inl trivial
    | prime p =>
      by_cases low : p≤base
      · exact Or.inl low
      · have limit := (WideRelaxedAuxSourceCm.low c h.prime occurrence h.ordinal h.reached hit).trans retimed
        have expose := source_demand h main hit (by omega)
        obtain ⟨r, mem, need⟩ := expose
        have identity : r∈main++wide.map (fun h=>h.receipt.record) := by
          rcases List.mem_append.mp mem with original|added
          · exact List.mem_append_left _ original
          · have same := List.mem_singleton.mp added
            subst r
            exact List.mem_append_right _ (List.mem_map_of_mem present)
        obtain ⟨pair, used, named⟩ := eventual_pair trace p (Or.inl ⟨r,identity,need⟩) (by omega) limit
        obtain ⟨replacement, later, key⟩ := rule_parent (i:=origin) used
        exact Or.inr ⟨replacement,later,by simp [key,named]⟩

private theorem prepend {base : ℕ} (wide narrow : List (Rule StampedAtom))
    (reach : ∀ r∈wide, ∀ e∈r.2, Covered base narrow e.1)
    (lower : OrderedCoverage base narrow) : OrderedCoverage base (wide++narrow) := by
  induction wide with
  | nil => exact lower
  | cons r rs ih =>
    refine ⟨?_, ih (fun p hit => reach p (List.mem_cons_of_mem _ hit))⟩
    intro e present
    rcases reach r List.mem_cons_self e present with ok|⟨p,later,eq⟩
    · exact Or.inl ok
    · exact Or.inr ⟨p,List.mem_append_right rs later,eq⟩

theorem ordered {N : ℕ} {c : Mount N} {occurrence : ℕ}
    {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {wide : List (Hit c occurrence)} {base top : ℕ} {fair old pairs}
    (trace : Reached s is (main++wide.map (fun h=>h.receipt.record)) base fair top old pairs)
    (retimed : c.rational≤top) (origin : ℕ) :
    OrderedCoverage base (wide.map Hit.rule ++ rules origin pairs) := by
  apply prepend _ _ _ (HistoryDemandClosureCm.ordered_coverage trace origin)
  intro r reached
  obtain ⟨h, present, rfl⟩ := List.mem_map.mp reached
  exact narrow_cover trace retimed origin h present

end WideNarrowPeelingCm

#print axioms WideNarrowPeelingCm.ordered
