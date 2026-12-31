/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPhysicalIdealCoverCm
public import RoughInitializedSetupPacket
import all RoughInitializedSetupPacket

@[expose] public section

/-! The primitive reduction and nonzero leading term come from the
actual accepted rough setup field on each native archive. -/
noncomputable section
namespace CofinalAcceptedPrimitiveFieldCm

open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted finish)
open FieldIncidences (Form)

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 5600000

theorem returned {N n : ℕ} [NeZero N]
    (base : ℕ→ℕ→Form (n+2)) (Q r : ℕ) (coefficients : List (Option ℤ)) {a : Accepted n}
    (written : finish (N:=N) base (.row (Q,r)) coefficients=.row a) :
    PhysicalFieldSetup.ValidField (N:=N) a.Q a.r (base a.Q a.r) a.coefficients a.field := by
  simp only [finish] at written
  cases saw : PhysicalFieldSetup.run (N:=N) Q r (base Q r) coefficients with
  | failed =>
    rw [saw] at written
    cases written
  | factor d proper =>
    rw [saw] at written
    cases written
  | row f =>
    rw [saw] at written
    have same := Outcome.row.inj written
    subst a
    exact PhysicalFieldSetup.returned Q r (base Q r) coefficients f saw

theorem guards {N n : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (base : ℕ→ℕ→Form (n+2)) (Q r : ℕ) (coefficients : List (Option ℤ)) {a : Accepted n}
    (written : finish (N:=N) base (.row (Q,r)) coefficients=.row a) :
    PhysicalFieldSetup.content a.field=1 ∧ a.field (Fin.last (n+2))≠0 := by
  have reached := returned base Q r coefficients written
  refine ⟨reached.primitive,?_⟩
  intro zero
  exact reached.leadUnit.ne_zero (by rw [zero,Int.cast_zero])

end CofinalAcceptedPrimitiveFieldCm

#print axioms CofinalAcceptedPrimitiveFieldCm.returned
#print axioms CofinalAcceptedPrimitiveFieldCm.guards
