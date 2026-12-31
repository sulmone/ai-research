/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinaryCountCm
public import WideReachedGateCm

@[expose] public section

/-! Identify the exact ordinary population at the reached wide gate
with the retimed finite observables used by the moment lemmas. -/
noncomputable section
namespace RetimedWideGateCountCm

open AuxiliaryExecutedFrame (Mode)
open MainParentChildIncidences (tapeForm)
open RetimedWideOrdinaryCountCm (hits)
open FifthIncomingPublic (marked)

set_option maxHeartbeats 2900000
set_option maxRecDepth 24000

private theorem moved {d d' : ℕ} (eq : d = d') (f : FieldIncidences.Form d')
    (m : Mode) (Y y M V Q r : ℕ) :
    m.ordinarySet (eq.symm ▸ f) Y y M V Q r = m.ordinarySet f Y y M V Q r := by
  cases eq
  rfl

theorem source {N n : ℕ} (c : RelaxedDispatchCm.Mount N)
    (R : BitAuxiliaryNumberSchedule.Frame) (p : ℕ) (degree : c.field.d = n+2)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (actual : c.field.F = (degree.symm ▸ tapeForm c.field.Q c.field.r f xs)) :
    ((WideReachedGateCm.ordinaryPoints c R (.source p)).card : ℝ) =
      hits p R.child c.rational c.field.S.height R.width c.field.Q c.field.r f (0 : ZMod 1)
        (PhysicalFiniteSampler.decode (n+2) xs) := by
  rw [WideReachedGateCm.ordinaryPoints, actual, moved degree]
  exact RetimedWideOrdinaryCountCm.source _ _ _ _ _ _ _ _ _

theorem internal {N n q : ℕ} [Fact q.Prime] (c : RelaxedDispatchCm.Mount N)
    (R : BitAuxiliaryNumberSchedule.Frame) (s : ZMod q) (degree : c.field.d = n+2)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (actual : c.field.F = (degree.symm ▸ tapeForm c.field.Q c.field.r f xs))
    (mark : marked c.field.Q c.field.r f s xs) (length : xs.length = n+2) :
    ((WideReachedGateCm.ordinaryPoints c R (.internal q s)).card : ℝ) =
      hits 1 R.child c.rational c.field.S.height R.width c.field.Q c.field.r f s
        (PhysicalFiniteSampler.decode (n+2) xs) := by
  rw [WideReachedGateCm.ordinaryPoints, actual, moved degree]
  exact RetimedWideOrdinaryCountCm.internal _ _ _ _ _ _ f xs s mark length

end RetimedWideGateCountCm

#print axioms RetimedWideGateCountCm.source
#print axioms RetimedWideGateCountCm.internal
