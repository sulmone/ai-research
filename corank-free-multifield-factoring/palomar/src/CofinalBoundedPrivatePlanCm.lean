/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalQuotaGuardPlanCm
public import CofinalPrivateHistoryPlanCm
public import Wave3GPrivateTenArray64

@[expose] public section

/-! Use the same actual ten visitation counters that define the
admitted ideal array. The guard only limits credited winning words. -/
noncomputable section
namespace CofinalBoundedPrivatePlanCm

open KalaiClassLaw (Reduced)
open KalaiCompositeRow (classEquiv)
open FairStoppedSuffix (Reader)
open AdaptiveClassDraw (Plan)
open ReachedPrivatePlanAgreement (fixed)
open CofinalPrivateHistoryPlanCm (History body)
open Wave3GPrivateTenCenteredVisit (raw capVisits before)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenArray64 (visitRoom)
open MainPrivateQuotaRun (count)
open CofinalQuotaGuardPlanCm (guarded)

set_option maxRecDepth 34000
set_option maxHeartbeats 5100000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def mark (seed : Reduced (u*v)) (i : Fin 10) (draw : Reduced (u*v)) : Prop :=
  classEquiv.symm (classEquiv seed*(classEquiv draw)^2)∈quotaForms (u*v) (before i)

def plan (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool) : Plan (Reduced (u*v)) (raw (u*v) B ζ+1) :=
  .ask fun seed=>guarded (mark (u:=u) (v:=v) seed) (capVisits (u*v) B ζ)
    (body rh grh seed (finish seed) (raw (u*v) B ζ) CofinalPrivateHistoryPlanCm.empty) (fun _=>0)

theorem same_on_admitted (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool) (data : Fin (raw (u*v) B ζ+1)→Reduced (u*v))
    (fits : visitRoom (u:=u) (v:=v) B ζ (classEquiv (data 0)) (fun i=>classEquiv (data i.succ))) :
    fixed (plan (u:=u) (v:=v) B ζ rh grh finish) data=
      fixed (CofinalPrivateHistoryPlanCm.plan rh grh (u*v) (raw (u*v) B ζ) finish) data := by
  change fixed (guarded (mark (u:=u) (v:=v) (data 0)) (capVisits (u*v) B ζ)
    (body rh grh (data 0) (finish (data 0)) (raw (u*v) B ζ) CofinalPrivateHistoryPlanCm.empty) (fun _=>0))
    (fun i=>data i.succ)=_
  apply CofinalQuotaGuardPlanCm.fixed_eq
  intro i
  simpa only [zero_add,mark,MainPrivateQuotaRun.count] using fits i

end CofinalBoundedPrivatePlanCm

#print axioms CofinalBoundedPrivatePlanCm.same_on_admitted
