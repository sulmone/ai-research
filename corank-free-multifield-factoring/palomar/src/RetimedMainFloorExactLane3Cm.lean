module

public import RetimedMainFloorLawCm
public import Wave3GMainFloorExecuted

@[expose] public section

/-! The checked Lane 3 stopped reader and the physical ordinary floor
use the same resident form, quota, and input stream. -/
noncomputable section
namespace RetimedMainFloorExactLane3Cm

open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open RetimedMainFloorOrdinaryCm (reader completed quota)
open FairCursorLaw (mapped)
open SmallFactorStreamedTrials (transform)
open AuxiliaryExecutedFrame (restore)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 3000000

variable {N k q : ℕ}

theorem once (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (pos : 0 < N) :
    reader c a s h j =
      Wave3GMainFloorExecuted.once (N:=N) (Q:=a.s.Q) (r:=a.s.r) rh grh c.floor
        a.s.f s a.s.xs a.bad := by
  rw [RetimedMainFloorLawCm.analytic_reader c a s h j pos]
  rfl

theorem completed_read (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (pos : 0 < N) :
    (completed c a s h j).read =
      transform ((mapped (Wave3GMainFloorExecuted.run (N:=N) (Q:=a.s.Q) (r:=a.s.r)
        rh grh c.floor a.s.f s a.s.xs a.bad) Prod.snd).read) (restore (.internal q s)) := by
  rw [RetimedMainFloorLawCm.restored_after_retries, once rh grh c a s h j pos]
  rfl

end RetimedMainFloorExactLane3Cm

#print axioms RetimedMainFloorExactLane3Cm.completed_read
