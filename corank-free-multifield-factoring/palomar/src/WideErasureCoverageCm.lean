/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideCompletionGateCm
public import SuccessfulDescendantMaskCm
public import HistoryDemandInitialCoverageCm
public import Batteries.Tactic.OpenPrivate
import all HistoryDemandInitialCoverageCm
import all HistoryDemandClosureCm
import all PrivateRadixTableCm

@[expose] public section

/-! A retained original Main row uses the same eligible wide
certificates as the executable wide rule prefix. -/
noncomputable section
namespace WideErasureCoverageCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateWordProduct (Records)
open PrivateCompletionMaskCm (Certificate covered)
open PairedBandSubstitutionCm (PairReceipt rules)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open HistoryDemandClosureCm (Reached MainOffered eventual_pair rules_append)
open WideCompletionGateCm (qualified eligible)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule)
open SignedPeelingSubstitutionCm (peel)
open private main_origin from HistoryDemandInitialCoverageCm
open private main_keys rule_parent from HistoryDemandClosureCm
open private find_mem from PrivateRadixTableCm

set_option maxRecDepth 31000
set_option maxHeartbeats 4200000

private theorem cert_target (firstReport : List Bool) (wideCerts narrowCerts : List Certificate)
    (wideRules narrowRules : List (Rule StampedAtom))
    (wide : ∀ c∈wideCerts, ∃ r∈wideRules, r.1 = .prime c.1)
    (narrow : ∀ c∈narrowCerts, ∃ r∈narrowRules, r.1 = .prime c.1)
    {p : ℕ} (found : covered (qualified firstReport wideCerts narrowCerts) p = true) :
    ∃ r ∈ eligible firstReport wideRules ++ narrowRules, r.1 = .prime p := by
  obtain ⟨receipt, hit⟩ := Option.isSome_iff_exists.mp found
  have record := find_mem _ _ hit
  rcases List.mem_append.mp record with high|low
  · by_cases bad : LaterBandTargetLatchCm.missed firstReport
    · simp [eligible,bad] at high
    · have live : (p,receipt) ∈ wideCerts := by simpa [eligible,bad] using high
      obtain ⟨r,member,eq⟩ := wide _ live
      exact ⟨r,List.mem_append_left _ (by simpa [eligible,bad] using member),eq⟩
  · obtain ⟨r,member,eq⟩ := narrow _ low
    exact ⟨r,List.mem_append_right _ member,eq⟩

theorem retained_only {N : ℕ} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main extras : List (Record N)} {base lower : ℕ} {fair old later}
    (first : List PairReceipt) (wideRules : List (Rule StampedAtom))
    (wideCerts narrowCerts : List Certificate) (firstReport : List Bool)
    (trace : Reached s is (main++extras) base fair lower old later)
    (i field j : ℕ) (records : Records)
    (observed : main[j]? = some (j,.row records))
    (kept : (bits (SuccessfulDescendantMaskCm.mask main (qualified firstReport wideCerts narrowCerts)
      lower (FifthOwnRationalPopulation.rationalCutoff N)))[j]? = some (.bit true))
    (mainStock : ∀ r∈records, ∀ a∈r.2, ∀ x∈a.rational, x.1≤FifthOwnRationalPopulation.rationalCutoff N)
    (wide : ∀ c∈wideCerts, ∃ r∈wideRules, r.1 = .prime c.1)
    (narrow : ∀ c∈narrowCerts, ∃ r∈rules i first, r.1 = .prime c.1)
    (ordered : OrderedCoverage base (eligible firstReport wideRules ++ rules i (first++later))) :
    ∀ e ∈ peel (eligible firstReport wideRules ++ rules i (first++later))
      (InitialMainSignedRowCm.entries field j records), Allowed base e.1 := by
  apply PairedBandRuleSemanticsCm.no_remaining_descendants _ _ _ _ ordered
  intro e used
  rcases e with ⟨k,n⟩
  cases k with
  | inr => exact Or.inl trivial
  | inl k =>
    cases k with
    | sign => exact Or.inl trivial
    | denominator => exact Or.inl trivial
    | prime p =>
      by_cases small : p≤base
      · exact Or.inl small
      · obtain ⟨r, child, a, inside, m, factor, _⟩ := InitialMainSignedRowCm.prime_origin used
        have hi := mainStock r child a inside (p,m) factor
        have pos : 0<p := by omega
        let certs := qualified firstReport wideCerts narrowCerts
        have original : (j,.row records) ∈ main := by
          obtain ⟨idx,eq⟩ := List.getElem?_eq_some_iff.mp observed
          rw [← eq]
          exact List.getElem_mem idx
        by_cases query : lower<p
        · have maskCell := kept
          simp only [bits, List.getElem?_map] at maskCell
          have cleanCell : (SuccessfulDescendantMaskCm.mask main certs lower
              (FifthOwnRationalPopulation.rationalCutoff N))[j]? = some true := by
            cases h : (SuccessfulDescendantMaskCm.mask main certs lower
                (FifthOwnRationalPopulation.rationalCutoff N))[j]? with
            | none => simp [certs,h] at maskCell
            | some b =>
              exact congrArg some (Cell.bit.inj (Option.some.inj (by simpa [certs,h] using maskCell)))
          simp only [SuccessfulDescendantMaskCm.mask] at cleanCell
          obtain ⟨sa,sb,status,keys,joined⟩ := List.getElem?_zipWith_eq_some.mp cleanCell
          have both : sa=true ∧ sb=true := by cases sa <;> cases sb <;> simp_all
          rw [both.2] at keys
          have complete : (PrivateDescendantTagsCm.keys lower (FifthOwnRationalPopulation.rationalCutoff N)
              (MainInternalChildLoop.Outcome.row (N:=N) records)).all (covered certs)=true := by
            simpa only [DescendantMaskCountCm.decisions, CappedPrivateDescendantDemandCm.requests,
              List.getElem?_map, observed, Option.map_some, Option.some.injEq] using keys
          have offered := main_origin (N:=N) [(j,.row records)] records j p List.mem_cons_self
            ⟨r,child,a,inside,m,factor⟩ pos
          obtain ⟨keys, one, named⟩ := main_keys [(j,.row records)] offered query hi
          have exactKeys : keys = PrivateDescendantTagsCm.keys lower _ (MainInternalChildLoop.Outcome.row (N:=N) records) :=
            List.mem_singleton.mp one
          have paid := List.all_eq_true.mp complete p (exactKeys ▸ named)
          obtain ⟨entry,actual,tag⟩ := cert_target firstReport wideCerts narrowCerts wideRules (rules i first) wide narrow paid
          rw [rules_append, ← List.append_assoc]
          exact Or.inr ⟨entry,List.mem_append_left _ actual,by simp [tag]⟩
        · have offered := main_origin (main++extras) records j p (List.mem_append_left extras original)
            ⟨r,child,a,inside,m,factor⟩ pos
          obtain ⟨accepted,usedPair,target⟩ := eventual_pair trace p (Or.inl offered) (by omega) (by omega)
          obtain ⟨entry,inLater,tag⟩ := rule_parent (i:=i+2*first.length) usedPair
          rw [rules_append]
          exact Or.inr ⟨entry,List.mem_append_right _ (List.mem_append_right _ inLater),by simp [tag,target]⟩

end WideErasureCoverageCm

#print axioms WideErasureCoverageCm.retained_only
