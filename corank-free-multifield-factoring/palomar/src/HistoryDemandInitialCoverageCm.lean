/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandClosureCm
public import ScaleBandJobCm
public import Batteries.Tactic.OpenPrivate
import all HistoryDemandClosureCm

@[expose] public section

/-! Connect the initial signed Main correction to the same retained
demand closure, and preserve contiguous endpoints through rounding. -/
noncomputable section
namespace HistoryDemandInitialCoverageCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record)
open PrivateWordProduct (Records)
open PairedBandSubstitutionCm (rules)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open HistoryDemandClosureCm (Reached MainOffered)
open SignedPeelingSubstitutionCm (peel)
open private rule_parent from HistoryDemandClosureCm

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

private theorem main_origin {N : ℕ} (main : List (Record N)) (records : Records) (ordinal p : ℕ)
    (reached : (ordinal, .row records) ∈ main)
    (origin : ∃ row ∈ records, ∃ a ∈ row.2, ∃ m, (p,m) ∈ a.rational)
    (positive : 0<p) : MainOffered main p := by
  obtain ⟨r, present, a, live, m, factor⟩ := origin
  refine ⟨(ordinal,.row records), reached, ?_⟩
  change p ∈ PrivateDescendantTagsCm.recordKeys 0 p records
  exact List.mem_flatMap.mpr ⟨r,present,List.mem_flatMap.mpr ⟨a,live,
    (BandLowerDependenciesCm.prime_mem 0 p p _).mpr ⟨positive,le_rfl,m,factor⟩⟩⟩

theorem initial_coverage {N : ℕ} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {base upper : ℕ} {w old pairs}
    (trace : Reached s is main base w upper old pairs) (i field j : ℕ) (records : Records)
    (observed : (j,.row records) ∈ main)
    (initialCut : ∀ r ∈ records, ∀ a ∈ r.2, ∀ f ∈ a.rational, f.1 ≤ upper) :
    ∀ e ∈ InitialMainSignedRowCm.entries field j records, Covered base (rules i pairs) e.1 := by
  intro e hit
  rcases e with ⟨label,n⟩
  cases label with
  | inr => exact Or.inl trivial
  | inl k =>
    cases k with
    | sign => exact Or.inl trivial
    | denominator => exact Or.inl trivial
    | prime p =>
      by_cases small : p ≤ base
      · exact Or.inl small
      · obtain ⟨r, source, a, used, m, factor, exp⟩ := InitialMainSignedRowCm.prime_origin hit
        have offered := main_origin main records j p observed ⟨r,source,a,used,m,factor⟩ (by omega)
        obtain ⟨paired, usedPair, target⟩ := HistoryDemandClosureCm.eventual_pair trace p
          (Or.inl offered) (by omega) (initialCut r source a used (p,m) factor)
        obtain ⟨z, usedZ, eq⟩ := rule_parent (i:=i) usedPair
        exact Or.inr ⟨z,usedZ,by simp [eq,target]⟩

theorem retained_only {N : ℕ} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {main : List (Record N)} {base upper : ℕ} {w old pairs}
    (trace : Reached s is main base w upper old pairs) (i field j : ℕ) (records : Records)
    (observed : (j,.row records) ∈ main)
    (initialCut : ∀ r ∈ records, ∀ a ∈ r.2, ∀ f ∈ a.rational, f.1 ≤ upper) :
    ∀ e ∈ peel (rules i pairs) (InitialMainSignedRowCm.entries field j records), Allowed base e.1 :=
  PairedBandRuleSemanticsCm.no_remaining_descendants _ _ _
    (initial_coverage trace i field j records observed initialCut)
    (HistoryDemandClosureCm.ordered_coverage trace i)

def coeff (x : ScaleBandJobCm.Coefficient) : ℚ :=
  ScheduledThresholdCm.coefficient x.numerator x.denominator

theorem rounded_mono (N : ℕ) (x y : ScaleBandJobCm.Coefficient) (h : coeff x ≤ coeff y) :
    x.cutoff N ≤ y.cutoff N := by
  unfold ScaleBandJobCm.Coefficient.cutoff ScheduledThresholdCm.cutoff
  rw [ScheduledThresholdCm.exponent_eq _ _ _ x.positive, ScheduledThresholdCm.exponent_eq _ _ _ y.positive]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by norm_num)

theorem rounded_glue (N : ℕ) (x y : ScaleBandJobCm.Coefficient) (h : coeff x=coeff y) :
    x.cutoff N = y.cutoff N :=
  le_antisymm (rounded_mono N x y h.le) (rounded_mono N y x h.ge)

end HistoryDemandInitialCoverageCm

#print axioms HistoryDemandInitialCoverageCm.retained_only
#print axioms HistoryDemandInitialCoverageCm.rounded_glue
