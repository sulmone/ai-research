/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalQuotaGuardPlanCm
public import CofinalPrivateHistoryPlanCm

@[expose] public section

/-! Match the credited plan's class asks to actual screened visits,
including a prefix stopped at a proper factor. -/
noncomputable section
namespace CofinalQuotaPathHistoryCm

open BitTape
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (Cursor)
open AdaptiveClassDraw (Plan)
open CofinalPrivateHistoryPlanCm (History body)
open CofinalQuotaGuardPlanCm (Path guarded)
open NumericPrivatePlanLawCm (screen)
open MainPrivateCounterReserve (debit)

set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

theorem same_asks {E : Type} {p : Cursor (Option E)} {n : ℕ} {tree : Plan E n}
    {bits tail otherTail : List Bool} {asked other : List E}
    (first : Path p tree bits asked tail) (second : Path p tree bits other otherTail) :
    asked=other ∧ tail=otherTail := by
  induction first generalizing other otherTail with
  | stop => cases second; exact ⟨rfl,rfl⟩
  | left _ ih =>
    cases second with
    | left other => exact ih other
  | right _ ih =>
    cases second with
    | right other => exact ih other
  | ask picked _ ih =>
    cases second with
    | ask pickedOther later =>
      obtain ⟨head,rest⟩ := Prod.mk.inj (picked.symm.trans pickedOther)
      cases Option.some.inj head
      cases rest
      obtain ⟨list,suffix⟩ := ih later
      rw [list,suffix]
      exact ⟨rfl,rfl⟩

private theorem read_path {E A : Type} (p : Cursor (Option E)) {n : ℕ}
    (r : Reader A) (next : A→Plan E n) {bits after tail : List Bool} {a : A} {asked : List E}
    (seen : r.read bits=some (a,after)) (path : Path p (next a) after asked tail) :
    Path p (ReachedPrivatePlan.publicRead r next) bits asked tail := by
  induction r generalizing bits with
  | done x =>
    change some (x,bits)=some (a,after) at seen
    cases seen
    exact path
  | draw l r left right =>
    cases bits with
    | nil => cases seen
    | cons first bits =>
      cases first
      · exact .left (left seen)
      · exact .right (right seen)

theorem visits_before {N raw : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {seed : Reduced N} {caps : MainPrivateScreenScan.Caps}
    {visits : List (ScheduledPrivateTraceCm.Visit seed)} {bits after : List Bool}
    (trace : NumericFullPrivateTraceCm.Trace rh grh raw seed caps visits bits after)
    (history : History) (finish : History→Reader Bool) {remaining : ℕ}
    {asked : List (Reduced N)} {tail : List Bool}
    (later : Path (NumericPrivateDrawCm.cursor rh grh raw N)
      (body rh grh seed finish remaining (history.after visits)) after asked tail) :
    Path (NumericPrivateDrawCm.cursor rh grh raw N)
      (body rh grh seed finish (remaining+visits.length) history) bits
      (visits.map ScheduledPrivateTraceCm.Visit.draw++asked) tail := by
  induction trace generalizing history with
  | done =>
    simpa only [List.length_nil,Nat.add_zero,List.map_nil,List.nil_append,History.after,List.foldl_nil] using later
  | @step v visits before mid next after eligible margin sample report previous ih =>
    have seen : (screen rh grh v.row v.positive).read mid=some (v.response,next) := by
      rw [screen,ConfigurablePrivateScreenReaderCm.scan_eq]
      exact report
    have following := ih (history.record v.row v.response) later
    have publicPath := read_path (NumericPrivateDrawCm.cursor rh grh raw N)
      (screen rh grh v.row v.positive)
      (fun reply=>body rh grh seed finish (remaining+visits.length) (history.record v.row reply))
      seen following
    simp only [List.length_cons,Nat.add_succ,body,List.map_cons,List.cons_append]
    apply Path.ask sample
    simpa only [v.endpoint,dite_eq_left v.positive] using publicPath

theorem paid_counts {E K : Type} {p : Cursor (Option E)} {n : ℕ} {tree : Plan E n}
    (mark : K→E→Prop) (cap : K→ℕ) {bits tail : List Bool} {actual : List E}
    (native : Path p tree bits actual tail)
    (accepted : (AdaptiveClassTape.execute p (guarded mark cap tree (fun _=>0)) bits).1=true) :
    ∀ i,(actual.map (fun e=>debit (mark i e))).sum≤cap i := by
  let result := AdaptiveClassTape.execute p (guarded mark cap tree (fun _=>0)) bits
  have won : result=(true,result.2) := Prod.ext accepted rfl
  obtain ⟨observed,path,paid⟩ := CofinalQuotaGuardPlanCm.extract p mark cap tree (fun _=>0)
    (fun _=>Nat.zero_le _) won
  have same := (same_asks native path).1
  intro i
  simpa only [same,zero_add] using paid i

end CofinalQuotaPathHistoryCm

#print axioms CofinalQuotaPathHistoryCm.visits_before
#print axioms CofinalQuotaPathHistoryCm.paid_counts
