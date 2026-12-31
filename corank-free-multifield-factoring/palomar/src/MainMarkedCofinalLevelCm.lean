/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLevelTapeCm
public import MainCofinalLevelMountCm
public import Batteries.Tactic.OpenPrivate
import all MainCofinalLevelMountCm
import all MainMarkedLevelTapeCm
import all MainActualLevelTapeCm

public section

/-! Install the corrected marked level selector on the same saved
cofinal query and settled Main field, keeping the reached probes. -/
noncomputable section
namespace MainMarkedCofinalLevelCm

open BitTape BitXCode BitYCost
open ProbePlanNumbersCm (Query saved)
open MainCofinalLevelMountCm (query)
open MainLevelTapeNumbersCm (B config)
open MainRetimedMarkedReserveCm (plan)
open MainMarkedLevelTapeCm (selector)
open MainActualResidentDispatchCm (numerals)
open private decode from MainCofinalLevelMountCm

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5700000

private def output : T :=
  let arg := T.arg
  let slot := (T.literal (selector .nil).left).mk arg.fst.snd
  let frame := arg.snd.snd.fst
  let base := frame.snd.snd.snd.fst
  let upper := arg.snd.fst
  (arg.fst.fst.mk (slot.mk (base.mk upper))).mk (.literal (.bit true))

private def openFrame : T :=
  let header := T.arg.snd
  let level := T.app (.literal MainMarkedLevelTapeCm.program) (header.mk (.literal (num 1)))
  .app (.lam output) (T.arg.mk level)

def tableProgram : T := .pair (.app (.lam openFrame) decode) .nil

@[expose] def tableFare (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) :=
  MainMarkedLevelTapeCm.fee (query q a b positive lo)+100

theorem levels (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (tail tag : T)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) tail)) :
    let s := query q a b positive lo
    Call tableProgram (.pair tag (saved q))
      (.pair (numerals (plan q.N (B s)) tag (selector (config s))) (.bit true)) (tableFare q a b positive lo) := by
  intro s
  apply Call.body
  let entry := T.pair tag (saved q)
  have arrived : Within .arg (.pair entry tableProgram) entry 2 := .arg
  have source := arrived.right
  have head := source.right.right.right.snd.fst
  change Within _ _ q.tail.right.left _ at head
  rw [rates] at head
  have decoded : Within decode (.pair entry tableProgram) (.pair tag (config s)) _ :=
    arrived.left.mk (source.left.mk (head.left.mk head.right.left))
  let params := T.pair tag (config s)
  let env := BitTape.TreeIO.frame openFrame params (.pair entry tableProgram)
  have arg : Within .arg env params 2 := .arg
  have level := (MainMarkedLevelTapeCm.computed s).run Within.literal (arg.right.mk (Within.literal (y:=num 1)))
  let frameData := T.pair params (RetimedMainTableCm.levelTree (plan q.N (B s)) 1)
  let next := BitTape.TreeIO.frame output frameData env
  have x : Within .arg next frameData 2 := .arg
  have frame := x.right.right.left
  have terminal := frame.right.right.right.left
  have label := x.right.left
  have numeric : Within output next (.pair (numerals (plan q.N (B s)) tag (selector (config s))) (.bit true)) _ :=
    ((x.left.left.mk (((Within.literal (y:=(selector .nil).left)).mk x.left.right).mk
      (terminal.mk label))).mk Within.literal)
  have emit := Within.app Within.lam (arg.mk level) numeric
  exact (Within.app Within.lam decoded emit).mono (by dsimp only [tableFare,s]; omega)

end MainMarkedCofinalLevelCm

#print axioms MainMarkedCofinalLevelCm.levels
