/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideSetupArchiveWidthRateCm
public import WideReachedContextCodecCm
public import WideDirectResidentBoundCm
public import Batteries.Tactic.OpenPrivate
import all WideSetupReplyBoundCm

@[expose] public section

/-! Build the reached Wide context from the original accepted raw row,
using the actual coefficient sample and the same resident field. -/
noncomputable section
namespace WideContextFromSlotCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR baseForm allBits)
open SharedRootDrawCm (noise slotRun)
open WideSetupReplyBoundCm (coefficientRoom)
open NativeInitializedField (Proposal)
open private field_bits from WideSetupReplyBoundCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3900000

theorem accepted {N n Q r : ℕ} [NeZero N] {bits tail : List Bool} {leaf : Accepted n}
    (hit : slotRun (N:=N) (baseForm N n) Q r bits=some (.row leaf,tail)) :
    leaf.Q=Q ∧ leaf.r=r ∧ leaf.coefficients.length=n+2 ∧
    ∀ i,(leaf.field i).natAbs.size≤coefficientRoom Q r (allBits N n Q r (noise N)) := by
  obtain ⟨xs,draw,formed⟩ := SharedRootDrawCm.slot_reached hit
  have commit : BitNumericalFieldSetup.finish (N:=N) (baseForm N n) (.row (Q,r)) xs=.row leaf := by
    rw [BitNumericalFieldSetup.finish_eq]
    exact formed.symm
  obtain ⟨_,length,lim⟩ := BitYGaussian.vector_out draw
  have sample (i : ℕ) : (BitYSetup.Field.Guard.read xs i).natAbs.size≤allBits N n Q r (noise N) :=
    (lim i).trans (Nat.le_add_left _ _)
  unfold BitNumericalFieldSetup.finish at commit
  cases returned : BitNumericalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | failed => simp [returned] at commit
  | factor d proper => simp [returned] at commit
  | row F =>
    have same : (⟨Q,r,xs,F⟩ : Accepted n)=leaf := Outcome.row.inj (by simpa only [returned] using commit)
    subst leaf
    exact ⟨rfl,rfl,length,field_bits returned sample⟩

def input {N n Q r : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (height count : ℕ) {bits tail : List Bool} {leaf : Accepted n}
    (positive : 0<N) (degree : n+2≤N.size)
    (hit : slotRun (N:=N) (baseForm N n) Q r bits=some (.row leaf,tail))
    (raw : T) (saved : OutcomeR N (Strong n) (.row leaf) raw) : WideReachedContextCodecCm.Input :=
  ⟨rh,grh,⟨N,n,height,1,WideAuxJobInputCm.origin count N,raw,leaf,saved,
    coefficientRoom Q r (allBits N n Q r (noise N)),(accepted hit).2.2.2⟩,positive,degree⟩

theorem eligible {N n Q r : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (height count : ℕ) {bits tail : List Bool} {leaf : Accepted n}
    (positive : 0<N) (degree : n+2≤N.size)
    (hit : slotRun (N:=N) (baseForm N n) Q r bits=some (.row leaf,tail))
    (raw : T) (saved : OutcomeR N (Strong n) (.row leaf) raw) (p : Proposal N n)
    (same : leaf.field=p.form) (large : 64≤N.size) (bounded : ∀ i,(p.form i).natAbs≤N) :
    (WideReachedResidentRowCm.bad (input rh grh height count positive degree hit raw saved).row).natAbs.size≤N.size^3+1 :=
  WideDirectResidentBoundCm.bad_eligible _ p same large bounded

end WideContextFromSlotCm

#print axioms WideContextFromSlotCm.accepted
#print axioms WideContextFromSlotCm.eligible
