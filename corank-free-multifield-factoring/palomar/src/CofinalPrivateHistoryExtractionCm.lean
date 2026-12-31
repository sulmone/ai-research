/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateExtractionCm
public import CofinalPrivateHistoryPlanCm
public import PrivatePlanInputCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivateExtractionCm

@[expose] public section

/-! Extract the same numerical visits for the history-aware private plan.
The completed continuation receives the exact last screen status and rows. -/
noncomputable section
namespace CofinalPrivateHistoryExtractionCm

open BitTape KalaiClassLaw AdaptiveClassDraw
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (zeroCounts)
open NumericPrivatePlanLawCm (screen)
open NumericFullPrivateTraceCm (Trace)
open ScheduledPrivateTraceCm (Visit)
open NumericPrivateExtractionCm
  (Fixed drawBits screenBits bodyBits inputBits parityWidth parity_fits endpoint_screen draw_keeps)
open CofinalPrivateHistoryPlanCm (History body plan empty)
open private public_inverse from NumericPrivateExtractionCm
open scoped Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

inductive Accepted {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (raw : ℕ) (I : Reduced N) (finish : History → Reader Bool)
    (history : History) (remaining : ℕ) (bits tail : List Bool) : Prop
  | completed (vs : List (Visit I)) (after : List Bool) (length : vs.length = remaining)
      (fixed : Fixed vs) (trace : Trace rh grh raw I PrivatePlanInputCm.caps vs bits after)
      (read : (finish (history.after vs)).read after = some (true, tail))
  | factor (vs : List (Visit I)) (beforeFactor : List Bool) (length : vs.length < remaining)
      (fixed : Fixed vs) (trace : Trace rh grh raw I PrivatePlanInputCm.caps vs bits beforeFactor)
      (J : Reduced N) (d : ℕ)
      (draw : NumericPrivateDrawCm.cursor rh grh raw N beforeFactor = (some J, tail))
      (hit : BitTape.Private.Endpoint.result I J = .factor d) (safe : BitXHeap.Safe N d)
      (margin : BitXUncut.margin N ≤ tail.length)

theorem body_extract (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (I : Reduced N) (finish : History → Reader Bool) :
    ∀ (remaining : ℕ) (history : History) {bits tail : List Bool},
      bodyBits rh grh N raw remaining ≤ bits.length →
      AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
        (body rh grh I finish remaining history) bits = (true, tail) →
      Accepted rh grh raw I finish history remaining bits tail := by
  intro remaining
  induction remaining with
  | zero =>
    intro history bits tail _ hit
    obtain ⟨out,after,read,stop⟩ := public_inverse (k := 0) (NumericPrivateDrawCm.cursor rh grh raw N)
      (finish history) AdaptiveClassDraw.Plan.stop hit
    have pair : (out,after) = (true,tail) := stop
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact .completed [] bits rfl (by simp [Fixed]) (.done bits) read
  | succ remaining ih =>
    intro history bits tail room hit
    have bill : BitXUncut.margin N + (remaining + 1) * (drawBits raw N + screenBits rh grh N) ≤
        bits.length := room
    rw [Nat.succ_mul] at bill
    have enough : drawBits raw N ≤ bits.length := by omega
    cases drawn : NumericPrivateDrawCm.cursor rh grh raw N bits with
    | mk reply middle =>
      cases reply with
      | none => simp [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,FairCursorLaw.pureValue] at hit
      | some J =>
        have took := draw_keeps rh grh enough drawn
        have margin : BitXUncut.margin N ≤ middle.length := by omega
        cases endpoint : BitTape.Private.Endpoint.result I J with
        | factor d =>
          have seen : (decide (BitXHeap.Safe N d),middle) = (true,tail) := by
            simpa only [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some,
              endpoint,FairCursorLaw.pureValue] using hit
          have safe : BitXHeap.Safe N d := of_decide_eq_true (congrArg Prod.fst seen)
          have eq : middle = tail := congrArg Prod.snd seen
          cases eq
          exact .factor [] bits (Nat.succ_pos remaining) (by simp [Fixed]) (.done bits) J d drawn endpoint safe margin
        | accepted row =>
          obtain ⟨fits,positive,width⟩ := endpoint_screen rh grh large endpoint
          let next : Option (State row.endpoint.a) → Plan (Reduced N) remaining :=
            fun response => body rh grh I finish remaining (history.record row response)
          have solve : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
              (ReachedPrivatePlan.publicRead (screen rh grh row positive) next) middle = (true,tail) := by
            simpa only [body,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some,
              endpoint,dite_eq_left positive,next] using hit
          obtain ⟨response,after,screened,rest⟩ := public_inverse _ _ _ solve
          have price := LiteralIntervalRetry.consumed _ _ _ _ screened
          have afterRoom : bodyBits rh grh N raw remaining ≤ after.length := by
            unfold bodyBits
            omega
          have report : ConfigurablePrivateScreensCm.scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
              (initial row.endpoint.a positive) middle = some (response,after) := by
            simpa only [screen,ConfigurablePrivateScreenReaderCm.scan_eq] using screened
          let v : Visit I := ⟨0,0,zeroCounts,J,row,endpoint,positive,fits,response,parityWidth response,parity_fits response⟩
          have eligible : v.counts.rows < PrivatePlanInputCm.caps.rows := by
            change zeroCounts.rows < PrivatePlanInputCm.caps.rows
            decide
          have getFixed (vs : List (Visit I)) (fixed : Fixed vs) : Fixed (v :: vs) := by
            intro u member
            rcases List.mem_cons.mp member with rfl | mem
            · exact ⟨rfl,rfl,rfl⟩
            · exact fixed _ mem
          cases ih (history.record row response) afterRoom rest with
          | completed vs last length fixed trace read =>
            have now : Trace rh grh raw I PrivatePlanInputCm.caps (v :: vs) bits last :=
              .step eligible margin drawn report trace
            exact .completed (v :: vs) last (by simp only [List.length_cons,length]) (getFixed vs fixed) now read
          | factor vs beforeFactor length fixed trace K d sampled got safe finalMargin =>
            have now : Trace rh grh raw I PrivatePlanInputCm.caps (v :: vs) bits beforeFactor :=
              .step eligible margin drawn report trace
            exact .factor (v :: vs) beforeFactor (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using length)
              (getFixed vs fixed) now K d sampled got safe finalMargin

theorem plan_extract (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (finish : Reduced N → History → Reader Bool)
    {bits tail : List Bool} (room : inputBits rh grh N raw ≤ bits.length)
    (hit : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits = (true, tail)) :
    ∃ (I : Reduced N) (after : List Bool),
      NumericPrivateDrawCm.cursor rh grh raw N bits = (some I, after) ∧
      BitXUncut.margin N ≤ after.length ∧
      Accepted rh grh raw I (finish I) empty raw after tail := by
  unfold inputBits at room
  have enough : drawBits raw N ≤ bits.length := by omega
  cases drawn : NumericPrivateDrawCm.cursor rh grh raw N bits with
  | mk reply after =>
    cases reply with
    | none => simp [plan,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,FairCursorLaw.pureValue] at hit
    | some I =>
      have took := draw_keeps rh grh enough drawn
      have bodyRoom : bodyBits rh grh N raw raw ≤ after.length := by omega
      have margin : BitXUncut.margin N ≤ after.length := by unfold bodyBits at bodyRoom; omega
      have solved : AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
          (body rh grh I (finish I) raw empty) after = (true,tail) := by
        simpa only [plan,AdaptiveClassTape.execute,FairCursorLaw.chain,drawn,Option.elim_some] using hit
      exact ⟨I,after,rfl,margin,body_extract rh grh large I (finish I) raw empty bodyRoom solved⟩

theorem accepted_word (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} (large : 4 ≤ N) (finish : Reduced N → History → Reader Bool)
    {bits : List Bool} (room : inputBits rh grh N raw ≤ bits.length)
    (won : (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits).1 = true) :
    let tail := (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N)
      (plan rh grh N raw finish) bits).2
    ∃ (I : Reduced N) (after : List Bool),
      NumericPrivateDrawCm.cursor rh grh raw N bits = (some I, after) ∧
      BitXUncut.margin N ≤ after.length ∧
      Accepted rh grh raw I (finish I) empty raw after tail := by
  intro tail
  apply plan_extract rh grh large finish room
  exact Prod.ext won rfl

end CofinalPrivateHistoryExtractionCm

#print axioms CofinalPrivateHistoryExtractionCm.body_extract
#print axioms CofinalPrivateHistoryExtractionCm.plan_extract
#print axioms CofinalPrivateHistoryExtractionCm.accepted_word
