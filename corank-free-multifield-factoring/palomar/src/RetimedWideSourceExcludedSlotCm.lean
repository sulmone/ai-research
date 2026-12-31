/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideChildExchangeCm
public import AuxiliaryChildDebit
import all AuxiliaryChildDebit

@[expose] public section

/-! The child prime equal to the entered source tag contributes no
incidence on the actual marked source carrier. -/
noncomputable section
namespace RetimedWideSourceExcludedSlotCm

open Finset FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryActualIncidence (carrier)
open MainParentChildIncidences (tapeForm)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4600000

theorem zero {n q p y M V Q r Y : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q)
    (ad : admissible q Q r s) (div : q∣p) :
    RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) f xs (carrier p y M V Q r) Y 1 0 q s.val=0 := by
  have eq : FieldIncidences.X (tapeForm Q r f xs) (carrier p y M V Q r) Y 1 0 q s.val=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have parent := (mem_filter.mp hv).1
    have child := (mem_filter.mp hv).2
    have base := (mem_filter.mp (mem_filter.mp parent).1).1
    have inCarrier := (AuxiliaryActualIncidence.pointIff s ad v).mpr ⟨base,child.1,child.2.1⟩
    rw [AuxiliaryActualIncidence.dividingTagEmpty s ad div] at inCarrier
    exact Finset.notMem_empty _ inCarrier
  unfold RetimedWideChildExchangeCm.incidence
  rw [eq,Nat.cast_zero]

theorem marked {n q p y M V Y : ℕ} [Fact q.Prime] (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (w : ℝ) (div : q∣p) :
    markedMean u M f (fun Q r (s : ZMod q) xs=>(w*
      RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs (carrier p y M V Q r)
        Y 1 0 q s.val)^2)=0 := by
  have bound := orderedOnMarks (q:=q) u M f (fun Q r s xs=>(w*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs (carrier p y M V Q r) Y 1 0 q s.val)^2) (fun _ _ _ _=>0) (by
    intro Q _ r _ s xs mark
    rw [zero (y:=y) (M:=M) (V:=V) (Y:=Y) (f Q r) xs s mark.1 div,mul_zero]
    norm_num)
  rw [AuxiliaryChildDebit.zeroOnMarks] at bound
  apply le_antisymm bound
  have lower := orderedOnMarks (q:=q) u M f (fun _ _ _ _=>0)
    (fun Q r s xs => (w*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
      (carrier p y M V Q r) Y 1 0 q s.val)^2)
    (fun _ _ _ _ _ _ _=>sq_nonneg _)
  simpa only [AuxiliaryChildDebit.zeroOnMarks] using lower

end RetimedWideSourceExcludedSlotCm

#print axioms RetimedWideSourceExcludedSlotCm.marked
