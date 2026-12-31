/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateHistoryPlanCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPrivatePlanAgreement

@[expose] public section

/-! After the ideal class array is fixed, the native ten screens leave
one exact public suffix and a full private history or an early verdict. -/
noncomputable section
namespace CofinalIdealPrivatePrefixCm

open BitTape
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalPrivateHistoryPlanCm (History body)
open ReachedPrivatePlanAgreement (fixed)
open private at_public at_terminal from ReachedPrivatePlanAgreement
open scoped Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 5400000

inductive Result where
  | early (winner : Bool)
  | complete (history : History)

def resume (finish : History→Reader Bool) : Result→Reader Bool
  | .early winner=>.done winner
  | .complete history=>finish history

def screens (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (seed : Reduced N) :
    {n : ℕ}→(Fin n→Reduced N)→History→Reader Result
  | 0,_,history=>.done (.complete history)
  | _+1,draws,history=>
    match BitTape.Private.Endpoint.result seed (draws 0) with
    | .factor d=>.done (.early (decide (BitXHeap.Safe N d)))
    | .accepted row=>
      if positive : 0<row.endpoint.a then
        (NumericPrivatePlanLawCm.screen rh grh row positive).bind fun reply=>
          screens rh grh seed (fun i=>draws i.succ) (history.record row reply)
      else .done (.early false)

private theorem bind_twice {A B C : Type*} (r : Reader A) (f : A→Reader B) (g : B→Reader C) :
    (r.bind f).bind g=r.bind (fun a=>(f a).bind g) := by
  induction r with
  | done => rfl
  | draw _ _ l r => simp only [Reader.bind,l,r]

theorem fixed_body (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N n : ℕ}
    (seed : Reduced N) (finish : History→Reader Bool) (draws : Fin n→Reduced N) (history : History) :
    fixed (body rh grh seed finish n history) draws =
      (screens rh grh seed draws history).bind (resume finish) := by
  induction n generalizing history with
  | zero => exact at_terminal _ _ _
  | succ n ih =>
    cases endpt : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d =>
      simp only [body,fixed,screens,endpt,resume,Reader.bind]
    | accepted row =>
      by_cases pos : 0<row.endpoint.a
      · simp only [body,fixed,screens,endpt,dite_eq_left pos,at_public,bind_twice]
        apply congrArg (Reader.bind (NumericPrivatePlanLawCm.screen rh grh row pos))
        funext reply
        exact ih (fun i=>draws i.succ) (history.record row reply)
      · simp only [body,fixed,screens,endpt,dite_eq_right pos,resume,Reader.bind]

theorem fixed_plan (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N raw : ℕ}
    (finish : Reduced N→History→Reader Bool) (draws : Fin (raw+1)→Reduced N) :
    fixed (CofinalPrivateHistoryPlanCm.plan rh grh N raw finish) draws =
      (screens rh grh (draws 0) (fun i=>draws i.succ) CofinalPrivateHistoryPlanCm.empty).bind
        (resume (finish (draws 0))) :=
  fixed_body rh grh (draws 0) (finish (draws 0)) (fun i=>draws i.succ) CofinalPrivateHistoryPlanCm.empty

end CofinalIdealPrivatePrefixCm

#print axioms CofinalIdealPrivatePrefixCm.fixed_plan
