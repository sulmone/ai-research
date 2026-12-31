/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePlanLawCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivatePlanLawCm
import all NumericFullPrivateTraceCm

@[expose] public section

/-! Preserve the final reported screen status along with the retained
rows so the Boolean continuation uses the full physical landing store. -/
noncomputable section
namespace CofinalPrivateHistoryPlanCm

open BitTape KalaiClassLaw
open FairStoppedSuffix FairStoppedSuffix.Reader
open AdaptiveClassDraw (Plan)
open NumericPrivatePlanLawCm (PrivateRow screen)
open private publicRead_run from NumericPrivatePlanLawCm
open private rows_cons from NumericFullPrivateTraceCm
open scoped Classical

set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

structure History where
  rows : List PrivateRow
  last : Bool

def empty : History := ⟨[],false⟩

def History.record (history : History) {N : ℕ} (row : PrivateChronological.Row N)
    (response : Option (MainPrivateScreenReports.State row.endpoint.a)) : History :=
  ⟨history.rows++(response.map (ScheduledFullPrivateSlotCm.row row)).toList,response.isSome⟩

def History.after {N : ℕ} {I : Reduced N}
    (history : History) (visits : List (ScheduledPrivateTraceCm.Visit I)) : History :=
  visits.foldl (fun recent v=>recent.record v.row v.response) history

theorem after_rows {N : ℕ} {I : Reduced N}
    (history : History) (visits : List (ScheduledPrivateTraceCm.Visit I)) :
    (history.after visits).rows=history.rows++NumericFullPrivateTraceCm.rows visits := by
  induction visits generalizing history with
  | nil => simp [History.after,NumericFullPrivateTraceCm.rows,ScheduledPrivateTraceCm.kept]
  | cons v rest ih =>
    change ((history.record v.row v.response).after rest).rows=_
    rw [ih,rows_cons]
    exact List.append_assoc _ _ _

def body (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (seed : Reduced N)
    (finish : History→Reader Bool) : (remaining : ℕ)→History→Plan (Reduced N) remaining
  | 0, history=>ReachedPrivatePlan.terminal 0 (finish history)
  | n+1, history=>.ask fun drawn=>
    match BitTape.Private.Endpoint.result seed drawn with
    | .factor d=>.stop (decide (BitXHeap.Safe N d))
    | .accepted row=>
      if positive : 0<row.endpoint.a then
        ReachedPrivatePlan.publicRead (screen rh grh row positive)
          (fun reply=>body rh grh seed finish n (history.record row reply))
      else .stop false

def plan (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N raw : ℕ)
    (finish : Reduced N→History→Reader Bool) : Plan (Reduced N) (raw+1) :=
  .ask fun seed=>body rh grh seed (finish seed) raw empty

theorem receipt (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N raw : ℕ} {seed : Reduced N} {caps : MainPrivateScreenScan.Caps}
    {visits : List (ScheduledPrivateTraceCm.Visit seed)} {before after : List Bool}
    (trace : NumericFullPrivateTraceCm.Trace rh grh raw seed caps visits before after)
    (finish : History→Reader Bool) (history : History) :
    let cursor := NumericPrivateDrawCm.cursor rh grh raw N
    AdaptiveClassTape.execute cursor (body rh grh seed finish visits.length history) before =
      AdaptiveClassTape.execute cursor (ReachedPrivatePlan.terminal 0 (finish (history.after visits))) after := by
  intro cursor
  induction trace generalizing history with
  | done bits => rfl
  | @step v rest before middle tail after eligible margin sample report indexed ih =>
    have read : (screen rh grh v.row v.positive).read middle=some (v.response,tail) := by
      rw [screen,ConfigurablePrivateScreenReaderCm.scan_eq]
      exact report
    simp only [List.length_cons,body,AdaptiveClassTape.execute,FairCursorLaw.chain,cursor,sample,
      Option.elim_some,v.endpoint,dite_eq_left v.positive]
    rw [publicRead_run _ _ _ read]
    exact ih (history.record v.row v.response)

end CofinalPrivateHistoryPlanCm

#print axioms CofinalPrivateHistoryPlanCm.after_rows
#print axioms CofinalPrivateHistoryPlanCm.receipt
