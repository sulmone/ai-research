/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainActualTagTapeCm
public import MainActualRootFrameCm
public import MainMarkedLevelTapeCm
public import Wave3GMainRoute10
import all MainActualTagTapeCm
import all MainMarkedLevelTapeCm

public section

/-! The physical ten-window scan selects an early level. The paid
corrected level serializer supplies that root's actual frame. -/
noncomputable section
namespace MainMarkedRootTagSelectorCm

open BitTape BitXCode BitYCost Filter
open BitYPre (le_apply)
open MainLevelTapeNumbersCm (Input config B)
open MainRetimedMarkedReserveCm (plan level)
open RetimedMainCallbackCm (Plan routes)
open RetimedMainTagCm (tag slot)
open scoped Topology
open RetimedMainTableCm (levelTree)

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 6200000

private def leTag (bound : ℕ) := (leCode.app .arg).app (.literal (num bound))

private def routeAfterThree : T :=
  .branch (leTag 6) (.literal (num 0)) (.literal (num 1))

private def routeAfterOne : T :=
  .branch (leTag 3) routeAfterThree (.literal (num 2))

private def routeAfterZero : T :=
  .branch (leTag 1) routeAfterOne (.literal (num 3))

private def routeBody : T :=
  .branch (leTag 0) routeAfterZero (.literal (num 5))

def routeProgram : T := .pair routeBody .nil

@[expose] def routeFare : ℕ := 1200

theorem route_call (i : Fin 10) : Call routeProgram (num i.val) (num (routes i)) routeFare := by
  apply Call.body
  let rho := T.pair (num i.val) routeProgram
  have a : Within .arg rho (num i.val) 2 := .arg
  have first := le_apply a (Within.literal (y:=num 0))
  have second := le_apply a (Within.literal (y:=num 1))
  have third := le_apply a (Within.literal (y:=num 3))
  have fourth := le_apply a (Within.literal (y:=num 6))
  have cap (j : ℕ) (small : j≤6) : 38*min i.val.size j.size+42+2≤250 := by
    have h := (min_le_right i.val.size j.size).trans (Nat.size_le_size small)
    have size : (6:ℕ).size=3 := by decide
    omega
  have f := cap 0 (by decide)
  have s := cap 1 (by decide)
  have t := cap 3 (by decide)
  have u := cap 6 (by decide)
  have budget : 4 * 250 + 4 ≤ routeFare := by decide
  by_cases i0 : i.val≤0
  · rw [decide_eq_true i0] at first
    have eq : routes i=5 := by fin_cases i <;> simp_all [routes]
    rw [eq]
    exact (first.yes Within.literal).mono (by omega)
  · rw [decide_eq_false i0] at first
    by_cases i1 : i.val≤1
    · rw [decide_eq_true i1] at second
      have eq : routes i=3 := by fin_cases i <;> simp_all [routes]
      rw [eq]
      exact (first.no (second.yes Within.literal)).mono (by omega)
    · rw [decide_eq_false i1] at second
      by_cases i3 : i.val≤3
      · rw [decide_eq_true i3] at third
        have eq : routes i=2 := by fin_cases i <;> simp_all [routes]
        rw [eq]
        exact (first.no (second.no (third.yes Within.literal))).mono (by omega)
      · rw [decide_eq_false i3] at third
        by_cases i6 : i.val≤6
        · rw [decide_eq_true i6] at fourth
          have eq : routes i=1 := by fin_cases i <;> simp_all [routes]
          rw [eq]
          exact (first.no (second.no (third.no (fourth.yes Within.literal)))).mono (by omega)
        · rw [decide_eq_false i6] at fourth
          have eq : routes i=0 := by fin_cases i <;> simp_all [routes]
          rw [eq]
          exact (first.no (second.no (third.no (fourth.no Within.literal)))).mono (by omega)

private theorem route_bound (i : Fin 10) : routes i≤5 := RetimedMainWidthCm.route_bound i

theorem level_agreement (N : ℕ) (floor : ℚ) (i : Fin 10) :
    levelTree (plan N floor) (routes i) =
      levelTree (MainRetimedCutRecurrenceCm.plan N floor) (routes i) := by
  have h : routes i≤6 := (route_bound i).trans (by decide)
  have h' : routes i+1≤6 := by have z := route_bound i; omega
  unfold levelTree Plan.level plan MainRetimedCutRecurrenceCm.plan MainTenQuotaNumeralsCm.numbered
  dsimp only
  simp only [level,MainRetimedCutRecurrenceCm.level,ite_eq_left h,ite_eq_left h']

private theorem marked_floor (N : ℕ) (floor : ℚ) : (plan N floor).floor = floor := by
  unfold plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem legacy_floor (N : ℕ) (floor : ℚ) :
    (MainRetimedCutRecurrenceCm.plan N floor).floor = floor := by
  unfold MainRetimedCutRecurrenceCm.plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem marked_root (N : ℕ) (floor : ℚ) (i : Fin 10) :
    (plan N floor).root i = MainTenQuotaNumeralsCm.fast N := by
  unfold plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem legacy_root (N : ℕ) (floor : ℚ) (i : Fin 10) :
    (MainRetimedCutRecurrenceCm.plan N floor).root i = MainTenQuotaNumeralsCm.fast N := by
  unfold MainRetimedCutRecurrenceCm.plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem top_agreement (N : ℕ) (floor : ℚ) (i : Fin 10) :
    (plan N floor).top i = (MainRetimedCutRecurrenceCm.plan N floor).top i := by
  unfold Plan.top
  simp only [marked_floor, legacy_floor, marked_root, legacy_root]

theorem root_agreement (N : ℕ) (floor : ℚ) (i : Fin 10) :
    slot (plan N floor) i=slot (MainRetimedCutRecurrenceCm.plan N floor) i := by
  unfold slot
  rw [top_agreement]

theorem high : ∀ᶠ N : ℕ in atTop,∀ (floor : ℚ) (i : Fin 10),
    BitPrivateNumberSchedule.high N (MainRetimedCutRecurrenceCm.level N floor (routes i))=true := by
  filter_upwards [Wave3GMainRoute10.highAtRoute10,eventually_gt_atTop 0] with N high pos
  intro floor i
  have small := route_bound i
  rw [MainRetimedCutRecurrenceCm.level,ite_eq_left (small.trans (by decide))]
  exact (BitPrivateNumberSchedule.high_iff pos _).mpr (high _ small)

def atRoute (s : Input) (i : Fin 10) : Input :=
  {s with j := routes i, indexLe := (route_bound i).trans (by omega)}

private theorem selected_slot (N : ℕ) (floor : ℚ) (p : ℕ) :
    RetimedMainRootCm.selected (plan N floor) p = slot (plan N floor) (tag N p) := by
  have selected : (plan N floor).tag p = tag N p := by
    unfold plan MainTenQuotaNumeralsCm.numbered
    rfl
  unfold RetimedMainRootCm.selected slot
  rw [selected]

private def finish : T :=
  let j := T.arg.snd
  let printed := T.app (.literal MainMarkedLevelTapeCm.program) .arg
  T.app (.literal MainActualRootFrameCm.format) (j.mk printed)

private def body : T :=
  let tagSelector := (T.literal (MainActualTagTapeCm.selector 0).left).mk T.outer.fst
  let picked := T.app tagSelector T.arg
  let chosen := T.app (.literal routeProgram) picked
  T.app (.lam finish) (T.outer.mk chosen)

def selector (header : T) : T := .pair body header

def fare (s : Input) (p : ℕ) :=
  let i := tag s.N p
  MainActualTagTapeCm.fare s.N p + routeFare + MainMarkedLevelTapeCm.fee (atRoute s i) +
    MainActualRootFrameCm.fee s.N (B s) i + 80

theorem read (s : Input) (p : ℕ)
    (early : ∀ i : Fin 10,BitPrivateNumberSchedule.high s.N
      (MainRetimedCutRecurrenceCm.level s.N (B s) (routes i))=true) :
    Call (selector (config s)) (num p) (RetimedMainRootCm.selected (plan s.N (B s)) p) (fare s p) := by
  rw [selected_slot]
  apply Call.body
  let i := tag s.N p
  let j := atRoute s i
  let rho := T.pair (num p) (selector (config s))
  have pp : Within .arg rho (num p) 2 := .arg
  have nums : Within .outer rho (config s) 3 := .outer
  have tagCode : Within ((T.literal (MainActualTagTapeCm.selector 0).left).mk T.outer.fst) rho
      (MainActualTagTapeCm.selector s.N) _ :=
    (Within.literal (y:=(MainActualTagTapeCm.selector 0).left)).mk nums.left
  have tagRead := (MainActualTagTapeCm.read s.N p).run tagCode pp
  have route := (route_call i).run Within.literal tagRead
  have entry : Within (T.outer.mk (T.app (.literal routeProgram)
      (T.app ((T.literal (MainActualTagTapeCm.selector 0).left).mk T.outer.fst) T.arg))) rho
      (MainLevelTapeNumbersCm.input j) _ := nums.mk route
  let env := BitTape.TreeIO.frame finish (MainLevelTapeNumbersCm.input j) rho
  have request : Within .arg env (MainLevelTapeNumbersCm.input j) 2 := .arg
  have frame := (MainMarkedLevelTapeCm.computed j).run Within.literal request
  have exactFrame : levelTree (plan j.N (B j)) j.j =
      levelTree (MainRetimedCutRecurrenceCm.plan s.N (B s)) (routes i) :=
    level_agreement s.N (B s) i
  rw [exactFrame] at frame
  have out := (MainActualRootFrameCm.computed s.N (B s) i (early i)).run Within.literal
    (request.right.mk frame)
  change Within finish env (slot (MainRetimedCutRecurrenceCm.plan s.N (B s)) i) _ at out
  rw [←root_agreement] at out
  exact (Within.app Within.lam entry out).mono (by dsimp only [fare,i,j]; omega)

end MainMarkedRootTagSelectorCm

#print axioms MainMarkedRootTagSelectorCm.read
#print axioms MainMarkedRootTagSelectorCm.high
