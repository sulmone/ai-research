/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateFullQuotaOversampleCm
public import TenScreenShortDescentCm
import all FullPrivateParityCm

@[expose] public section

/-! Count the actual represented archive occurrences and keep
their identity through the larger pre-Main physical cap. -/
noncomputable section
namespace CofinalPrivateOversampleEligibleCm

open BitTape Finset
open FairStoppedSuffix (Reader)
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenMask (Mask represented)
open CofinalPrivateScreenDebitCm (eligible missing)
open CofinalPrivateScreenCaptureCm (count)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open NumericPrivatePlanLawCm (screen)
open MainPrivateCounterReserve (debit)
open CofinalPrivateFullQuotaOversampleCm (predicted ceiling)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def representedRow {N : ℕ} (mask : Mask N) (row : TenScreenPrivateParityCm.Row) : Prop :=
  ∃ z∈represented mask, z.a=SmallPart.value row.factors

def tally {N : ℕ} (mask : Mask N) (rows : List TenScreenPrivateParityCm.Row) : ℕ :=
  (rows.filter fun row=>decide (representedRow mask row)).length

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem captured (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (mask : Mask (u*v)) (I : Reduced (u*v)) {n : ℕ} (draws : Fin n→Reduced (u*v))
    (start finish : History) {bits suffix untouched : List Bool}
    (completed : (screens rh grh I draws start).read bits=some (.complete finish,suffix))
    (noMiss : (missing rh grh I draws).read bits=some (false,untouched)) :
    tally mask start.rows+count mask I draws ≤ tally mask finish.rows := by
  induction n generalizing start bits with
  | zero =>
    change some (CofinalIdealPrivatePrefixCm.Result.complete start,bits)=some (.complete finish,suffix) at completed
    cases completed
    simp [count,MainPrivateQuotaRun.count]
  | succ n ih =>
    cases result : BitTape.Private.Endpoint.result I (draws 0) with
    | factor d => simp only [screens,result,Reader.read] at completed; cases completed
    | accepted row =>
      by_cases positive : 0<row.endpoint.a
      · simp only [screens,result,dite_eq_left positive,Reader.execute_bind] at completed
        simp only [missing,result,dite_eq_left positive,Reader.execute_bind] at noMiss
        cases found : (screen rh grh row positive).read bits with
        | none => simp only [found] at completed; cases completed
        | some received =>
          obtain ⟨reply,middle⟩ := received
          rw [found] at completed noMiss
          simp only at completed noMiss
          let z := NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws 0)
          have norm : row.endpoint.a=z.a :=
            congrArg PrivateCanonicalProduct.PairCode.a (NumericPrivateVisitNormCm.endpoint I (draws 0) row result)
          have safe : ¬(eligible (u*v) row.endpoint.a ∧ reply=none) := by
            intro failure
            rw [ite_eq_left failure] at noMiss
            cases noMiss
          rw [ite_eq_right safe] at noMiss
          have more := ih (fun i=>draws i.succ) (start.record row reply) completed noMiss
          have first : tally mask start.rows+debit (z∈represented mask)≤
              tally mask (start.record row reply).rows := by
            cases reply with
            | none =>
              have notMarked : z∉represented mask := fun marked => safe ⟨⟨mask,z,marked,norm.symm⟩,rfl⟩
              simp [CofinalPrivateHistoryPlanCm.History.record,debit,notMarked]
            | some receipt =>
              have checked := found
              rw [screen,ConfigurablePrivateScreenReaderCm.scan_eq] at checked
              have product := (TenScreenShortDescentCm.full_factors rh grh checked).2
              have normEq : SmallPart.value (ScheduledFullPrivateSlotCm.row row receipt).factors=z.a :=
                product.trans norm
              by_cases marked : z∈represented mask
              · have yes : representedRow mask (ScheduledFullPrivateSlotCm.row row receipt) :=
                  ⟨z,marked,normEq.symm⟩
                simp [CofinalPrivateHistoryPlanCm.History.record,tally,debit,marked,yes]
              · simp only [CofinalPrivateHistoryPlanCm.History.record,Option.map_some,Option.toList_some,
                  tally,List.filter_append,List.length_append,debit,ite_eq_right marked,Nat.add_zero]
                exact Nat.le_add_right _ _
          unfold count MainPrivateQuotaRun.count at more ⊢
          rw [Fin.sum_univ_succ]
          change tally mask start.rows+(debit (z∈represented mask)+_) ≤ _
          have hsum : (∑ i : Fin n,
              debit ((fun z => z ∈ represented mask)
                ((fun i => NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I ((fun i => draws i.succ) i)) i))) =
              (∑ i : Fin n,
              debit ((fun z => z ∈ represented mask)
                ((fun i => NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws i)) i.succ))) := by
            rfl
          rw [hsum]
          omega
      · simp only [screens,result,dite_eq_right positive,Reader.read] at completed; cases completed

/-- On the array-wide upper-tail complement the oversample cap
preserves the entire chronology and every represented occurrence. -/
theorem preserved (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<u*v) (B ζ : ℚ) (mask : Mask (u*v)) (I : Reduced (u*v))
    {n : ℕ} (draws : Fin n→Reduced (u*v)) (finish : History) {bits suffix untouched : List Bool}
    (completed : (screens rh grh I draws CofinalPrivateHistoryPlanCm.empty).read bits=
      some (.complete finish,suffix))
    (noMiss : (missing rh grh I draws).read bits=some (false,untouched))
    (upper : predicted I draws ≤ ceiling (u*v) B ζ) :
    finish.rows.take (ceiling (u*v) B ζ)=finish.rows ∧
      count mask I draws ≤ tally mask (finish.rows.take (ceiling (u*v) B ζ)) := by
  have all := CofinalPrivateFullQuotaOversampleCm.completed_count rh grh pos I draws _ finish completed
  have cap : finish.rows.length ≤ ceiling (u*v) B ζ := by
    have h0 : CofinalPrivateHistoryPlanCm.empty.rows.length = 0 := rfl
    rw [h0, Nat.zero_add] at all
    exact all.trans upper
  have same := List.take_of_length_le cap
  refine ⟨same,?_⟩
  rw [same]
  simpa [CofinalPrivateHistoryPlanCm.empty,tally] using captured rh grh mask I draws _ finish completed noMiss

end CofinalPrivateOversampleEligibleCm

#print axioms CofinalPrivateOversampleEligibleCm.captured
#print axioms CofinalPrivateOversampleEligibleCm.preserved
