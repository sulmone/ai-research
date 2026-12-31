module

public import RetimedMainFloorExactLane3Cm
public import MainStreamedDebitCm

@[expose] public section

/-! Carry the analytic stopped-floor failure estimate to the actual
physical reader, on the same stream and same marked field. -/
noncomputable section
namespace MainFloorPhysicalDebitCm

open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open RetimedMainFloorOrdinaryCm (completed)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open AuxiliaryExecutedFrame (restore)
open MainStreamedDebitCm (failed)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2950000

private theorem reader_ext {X : Type} (a b : Reader X) (read : a.read=b.read) : a=b := by
  induction a generalizing b with
  | done x =>
    cases b with
    | done y =>
      have eq : some (x, ([] : List Bool)) = some (y, []) := congrFun read []
      have same := (Prod.mk.inj (Option.some.inj eq)).1
      subst y
      rfl
    | draw l r =>
      have bad : some (x, ([] : List Bool)) = none := congrFun read []
      cases bad
  | draw l r left right =>
    cases b with
    | done x =>
      have bad : none = some (x, ([] : List Bool)) := congrFun read []
      cases bad
    | draw ll rr =>
      have hl : l.read=ll.read := funext fun bits => congrFun read (false::bits)
      have hr : r.read=rr.read := funext fun bits => congrFun read (true::bits)
      rw [left ll hl, right rr hr]

variable {N k q : ℕ}

theorem physical_debit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (pos : 0<N) :
    (completed c a s h j).mean failed =
      (Wave3GMainFloorExecuted.run (N:=N) (Q:=a.s.Q) (r:=a.s.r)
        rh grh c.floor a.s.f s a.s.xs a.bad).mean Wave3GMainFloorFrame.failure := by
  let original := Wave3GMainFloorExecuted.run (N:=N) (Q:=a.s.Q) (r:=a.s.r)
    rh grh c.floor a.s.f s a.s.xs a.bad
  have eq : completed c a s h j = mapped (mapped original Prod.snd) (restore (.internal q s)) := by
    apply reader_ext
    rw [SmallFactorStreamedTrials.read_map, RetimedMainFloorExactLane3Cm.completed_read rh grh c a s h j pos]
  rw [eq, map_mean, map_mean]
  apply congrArg original.mean
  funext outcome
  simp only [failed, Wave3GMainFloorFrame.failure, AuxiliaryExecutedFrame.restoreFlag]

theorem physical_budget (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (pos : 0<N)
    (analytic : (Wave3GMainFloorExecuted.run (N:=N) (Q:=a.s.Q) (r:=a.s.r)
      rh grh c.floor a.s.f s a.s.xs a.bad).mean Wave3GMainFloorFrame.failure ≤
      1/(MainInternalDepthFirst.budgetScale N:ℝ)) :
    (completed c a s h j).mean failed ≤ 1/(MainInternalDepthFirst.budgetScale N:ℝ) := by
  rw [physical_debit rh grh c a s h j pos]
  exact analytic

end MainFloorPhysicalDebitCm

#print axioms MainFloorPhysicalDebitCm.physical_debit
#print axioms MainFloorPhysicalDebitCm.physical_budget
