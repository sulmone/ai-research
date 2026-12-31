/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalBoundedPrivatePlanCm
public import CofinalQuotaPathHistoryCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Recover every credited bounded private path on the original cursor,
with its exact class asks, remaining word and ten quota bounds. -/
noncomputable section
namespace CofinalBoundedPrivateHitCm

open KalaiClassLaw (Reduced)
open FairCursorLaw (Cursor chain pureValue)
open FairStoppedSuffix (Reader)
open Wave3GPrivateTenCenteredVisit (raw capVisits)
open CofinalQuotaGuardPlanCm (Path guarded)
open CofinalBoundedPrivatePlanCm (mark)
open CofinalPrivateHistoryPlanCm (History body empty)
open MainPrivateCounterReserve (debit)

set_option maxRecDepth 34000
set_option maxHeartbeats 5900000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

theorem extract (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (cursor : Cursor (Option (Reduced (u*v)))) (finish : Reduced (u*v)→History→Reader Bool)
    {word tail : List Bool}
    (accepted : AdaptiveClassTape.execute cursor (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh finish) word=
      (true,tail)) :
    ∃ (seed : Reduced (u*v)) (afterShared : List Bool) (asked : List (Reduced (u*v))),
      cursor word=(some seed,afterShared) ∧
      Path cursor (body rh grh seed (finish seed) (raw (u*v) B ζ) empty) afterShared asked tail ∧
      ∀ i,(asked.map (fun draw=>debit (mark (u:=u) (v:=v) seed i draw))).sum ≤ capVisits (u*v) B ζ i := by
  rcases picked : cursor word with ⟨answer,afterShared⟩
  cases answer with
  | none =>
    simp [CofinalBoundedPrivatePlanCm.plan,AdaptiveClassTape.execute,chain,pureValue,picked] at accepted
  | some seed =>
    have won : AdaptiveClassTape.execute cursor
        (guarded (mark (u:=u) (v:=v) seed) (capVisits (u*v) B ζ)
          (body rh grh seed (finish seed) (raw (u*v) B ζ) empty) (fun _=>0)) afterShared=(true,tail) := by
      simpa only [CofinalBoundedPrivatePlanCm.plan,AdaptiveClassTape.execute,chain,picked,Option.elim_some] using accepted
    obtain ⟨asked,ran,bounds⟩ := CofinalQuotaGuardPlanCm.extract cursor (mark (u:=u) (v:=v) seed)
      (capVisits (u*v) B ζ) (body rh grh seed (finish seed) (raw (u*v) B ζ) empty) (fun _=>0)
      (fun _=>Nat.zero_le _) won
    exact ⟨seed,afterShared,asked,rfl,ran,fun i=>by simpa only [zero_add] using bounds i⟩

theorem unguarded (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (cursor : Cursor (Option (Reduced (u*v)))) (finish : Reduced (u*v)→History→Reader Bool)
    {word tail : List Bool}
    (accepted : AdaptiveClassTape.execute cursor (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh finish) word=
      (true,tail)) :
    AdaptiveClassTape.execute cursor (CofinalPrivateHistoryPlanCm.plan rh grh (u*v) (raw (u*v) B ζ) finish)
      word=(true,tail) := by
  obtain ⟨seed,middle,asked,picked,path,paid⟩ := extract (u:=u) (v:=v) B ζ rh grh cursor finish accepted
  simp only [CofinalPrivateHistoryPlanCm.plan,AdaptiveClassTape.execute,chain,picked,Option.elim_some]
  exact path.execute

end CofinalBoundedPrivateHitCm

#print axioms CofinalBoundedPrivateHitCm.extract
#print axioms CofinalBoundedPrivateHitCm.unguarded
