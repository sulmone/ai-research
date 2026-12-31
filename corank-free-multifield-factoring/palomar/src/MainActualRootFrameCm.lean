module

public import MainActualLevelTapeCm
public import RetimedMainTagCm

public section

/-! Complete a ten-window root request from the actual level packet and
its charged high-frame quotas. -/
noncomputable section
namespace MainActualRootFrameCm

open BitXCode BitYCost
open MainRetimedCutRecurrenceCm (plan level root_targets)
open RetimedMainCallbackCm (Plan routes)
open RetimedMainTableCm (levelTree)
open BitYSource.Rank.Region (power power_run)
open BitYArithmetic (powCost)

set_option autoImplicit false
set_option maxRecDepth 27500
set_option maxHeartbeats 3400000

private def body : T :=
  let frame := T.arg.snd.snd.fst
  let offsets := frame.snd.snd.snd
  let floor := power offsets.fst
  let target := power offsets.snd.snd.fst
  let fees := offsets.snd.snd.snd.snd.snd
  let top := frame.fst.mk (frame.snd.fst.mk (frame.snd.snd.fst.mk
    (floor.mk (target.mk fees))))
  T.arg.fst.mk top

def format : T := .pair body .nil

@[expose] def input (N : ℕ) (B : ℚ) (i : Fin 10) :=
  T.pair (num (routes i)) (levelTree (plan N B) (routes i))

@[expose] def fee (N : ℕ) (B : ℚ) (i : Fin 10) :=
  let c := plan N B
  powCost 2 (c.level (routes i)).frame.lower + powCost 2 (c.level (routes i)).frame.cut + 100

theorem computed (N : ℕ) (B : ℚ) (i : Fin 10)
    (high : BitPrivateNumberSchedule.high N (level N B (routes i)) = true) :
    Call format (input N B i) (RetimedMainTagCm.slot (plan N B) i) (fee N B i) := by
  apply Call.body
  have a : Within .arg (.pair (input N B i) format) (input N B i) 2 := .arg
  have frame := a.right.right.left
  have offsets := frame.right.right.right
  have floor := power_run offsets.left
  have child := power_run offsets.right.right.left
  have invoices := offsets.right.right.right.right.right
  have mounted := a.left.mk (frame.left.mk (frame.right.left.mk (frame.right.right.left.mk
    (floor.mk (child.mk invoices)))))
  have value : (RetimedMainTagCm.slot (plan N B) i) =
      T.pair (num (routes i)) (BitYNumber.TopTree ((plan N B).top i)) := rfl
  rw [value]
  let f := ((plan N B).level (routes i)).frame
  let costs := T.pair (num f.raw) (.pair (num f.algebraic) (.pair (num f.candidates) .nil))
  have eq : BitYNumber.TopTree ((plan N B).top i) =
      T.pair (num f.fieldSize) (.pair (num f.width) (.pair (num f.rational)
        (.pair (num (2^f.lower)) (.pair (num (2^f.cut)) costs)))) := by
    unfold BitYNumber.TopTree
    rw [root_targets]
    unfold costs f Plan.top Plan.level plan MainTenQuotaNumeralsCm.numbered
    dsimp only
    rw [ite_eq_left high]
    have same : level N B (routes i) = MainRoutedSchedule.levelBits N (routes i) := by
      rw [level,ite_eq_left (show routes i≤6 by fin_cases i <;> decide)]
    rw [same]
  rw [eq]
  exact mounted.mono (by dsimp only [fee]; omega)

end MainActualRootFrameCm

#print axioms MainActualRootFrameCm.computed
