/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateScreenDebitCm
public import NumericPrivateVisitNormCm

@[expose] public section

/-! On a completed actual screen prefix, absence of the priced screen
failure keeps every represented norm on the same chronological history. -/
noncomputable section
namespace CofinalPrivateScreenCaptureCm

open BitTape Finset
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenMask (Mask represented)
open CofinalPrivateScreenDebitCm (eligible missing)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open NumericPrivatePlanLawCm (screen)
open MainPrivateCounterReserve (debit)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7900000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def count {n : ℕ} (mask : Mask (u*v)) (I : Reduced (u*v))
    (draws : Fin n→Reduced (u*v)) :=
  MainPrivateQuotaRun.count (fun z=>z∈represented mask)
    (fun i=>NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws i))

theorem captured (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (mask : Mask (u*v)) (I : Reduced (u*v)) {n : ℕ} (draws : Fin n→Reduced (u*v))
    (initial final : History) {bits suffix untouched : List Bool}
    (reached : (screens rh grh I draws initial).read bits = some (.complete final,suffix))
    (noMiss : (missing rh grh I draws).read bits = some (false,untouched)) :
    initial.rows.length+count mask I draws≤final.rows.length := by
  induction n generalizing initial bits with
  | zero =>
    change some (CofinalIdealPrivatePrefixCm.Result.complete initial,bits)=some (.complete final,suffix) at reached
    cases reached
    simp [count,MainPrivateQuotaRun.count]
  | succ n ih =>
    cases outcome : BitTape.Private.Endpoint.result I (draws 0) with
    | factor d => simp only [screens,outcome,Reader.read] at reached; cases reached
    | accepted row =>
      by_cases positive : 0<row.endpoint.a
      · simp only [screens,outcome,dite_eq_left positive,Reader.execute_bind] at reached
        simp only [missing,outcome,dite_eq_left positive,Reader.execute_bind] at noMiss
        cases report : (screen rh grh row positive).read bits with
        | none => simp only [report] at reached; cases reached
        | some check =>
          obtain ⟨response,middle⟩ := check
          rw [report] at reached noMiss
          simp only at reached noMiss
          have readyAt (ok : NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws 0) ∈ represented mask) :
              eligible (u*v) row.endpoint.a :=
            ⟨mask,_,ok,(congrArg PrivateCanonicalProduct.PairCode.a
              (NumericPrivateVisitNormCm.endpoint I (draws 0) row outcome)).symm⟩
          have safe : ¬ (eligible (u*v) row.endpoint.a ∧ response=none) := by
            intro failure
            rw [ite_eq_left failure] at noMiss
            cases noMiss
          rw [ite_eq_right safe] at noMiss
          have tail := ih (fun i=>draws i.succ) (initial.record row response) reached noMiss
          have first : debit (NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws 0)∈represented mask)≤
              response.toList.length := by
            by_cases ok : NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (draws 0)∈represented mask
            · cases response with
              | none => exact (safe ⟨readyAt ok,rfl⟩).elim
              | some state => simp [debit,ok]
            · simp [debit,ok]
          unfold count MainPrivateQuotaRun.count at tail ⊢
          rw [Fin.sum_univ_succ]
          have length : (initial.record row response).rows.length =
              initial.rows.length+response.toList.length := by
            cases response <;> simp [CofinalPrivateHistoryPlanCm.History.record]
          simp only at tail ⊢
          omega
      · simp only [screens,outcome,dite_eq_right positive,Reader.read] at reached; cases reached

end CofinalPrivateScreenCaptureCm

#print axioms CofinalPrivateScreenCaptureCm.captured
