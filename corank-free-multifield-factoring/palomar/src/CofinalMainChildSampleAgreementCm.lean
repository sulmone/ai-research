/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildDeletionMomentCm
public import MainReachedSetupColumnsCm
public import MainSettledSettingCm

@[expose] public section

/-! The setting mounted by the resident Main accessor uses the same
raw sample and the same ordered binary seed as the deletion moment. -/
noncomputable section
namespace CofinalMainChildSampleAgreementCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open BitYSetup.Field (baseForm)
open RoughInitializedSetupPacket (Accepted)
open MainInternalChildLoop (Outcome)
open Wave3GPrivateTenMainInputs (fieldHeight)
open CofinalMainChildDeletionMomentCm (SampleAgreement)
open scoped Polynomial

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 8100000

def nativeSeed (N n : ℕ) (odd : Odd N) (fit : 4 ≤ fieldHeight N) :=
  BitOrderedBaseSeed.seed N n (fieldHeight N) odd fit

theorem native_form (N n : ℕ) (odd : Odd N) (fit : 4 ≤ fieldHeight N) (Q r : ℕ) :
    (nativeSeed N n odd fit).base.form Q r=baseForm N n Q r :=
  rfl

def sample (Q r : ℕ) (xs : List (Option ℤ)) : PhysicalRootedLaw.Tape :=
  ⟨(Q,r),xs⟩

theorem occurrence {N k n σ Q r fields : ℕ} [NeZero N]
    (odd : Odd N) (fit : 4 ≤ fieldHeight N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))} {leaf : Accepted n}
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields bits=some (outs,tail))
    (present : Outcome.row leaf∈outs) (basis numeric probes : T) (K W : ℕ)
    (read : ∀ i,Call basis (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (bounded : ∀ i,(BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ W) :
    let a : Setting k N := MainSettledSettingCm.setting rh grh
      (MainSettledSettingCm.source N leaf basis K W read bounded)
      (MainSettledSettingCm.discriminant N leaf) numeric probes
    SampleAgreement a (nativeSeed N n odd fit).base.form (sample Q r leaf.coefficients) := by
  intro a
  obtain ⟨address,offset,_⟩ := RetimedMainNoisePoolCm.pool_rows pool leaf present
  have complete := MainReachedSetupColumnsCm.accepted_complete pool present
  refine ⟨rfl,address,offset,rfl,?_,complete⟩
  change baseForm N n leaf.Q leaf.r=(nativeSeed N n odd fit).base.form Q r
  rw [address,offset,native_form]

theorem selected {N k n σ Q r fields : ℕ} [NeZero N]
    (odd : Odd N) (fit : 4 ≤ fieldHeight N)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields bits=some (outs,tail))
    (head : AcceptedFieldArchiveCm.accepted outs.reverse=leaf::rest)
    (basis numeric probes : T) (K W : ℕ)
    (read : ∀ i,Call basis (num i.val) (integer (baseForm N n leaf.Q leaf.r i)) K)
    (bounded : ∀ i,(BitYSetup.Field.Guard.read leaf.coefficients i).natAbs.size ≤ W) :
    let a : Setting k N := MainSettledSettingCm.setting rh grh
      (MainSettledSettingCm.source N leaf basis K W read bounded)
      (MainSettledSettingCm.discriminant N leaf) numeric probes
    SampleAgreement a (nativeSeed N n odd fit).base.form (sample Q r leaf.coefficients) := by
  have member : leaf∈AcceptedFieldArchiveCm.accepted outs.reverse := by
    rw [head]
    exact List.mem_cons_self
  obtain ⟨out,seen,keep⟩ := List.mem_filterMap.mp member
  have present : Outcome.row leaf∈outs := by
    cases out with
    | failed => cases keep
    | factor p valid => cases keep
    | row w =>
      have same : w=leaf := Option.some.inj keep
      subst w
      exact List.mem_reverse.mp seen
  exact occurrence odd fit rh grh pool present basis numeric probes K W read bounded

end CofinalMainChildSampleAgreementCm

#print axioms CofinalMainChildSampleAgreementCm.native_form
#print axioms CofinalMainChildSampleAgreementCm.selected
