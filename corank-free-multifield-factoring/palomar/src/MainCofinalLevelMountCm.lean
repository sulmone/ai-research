module

public import ProbePlanNumbersCm
public import MainActualLevelTapeCm
public import MainActualResidentDispatchCm
import all MainActualLevelTapeCm

public section

/-! Open the saved Main rates on tape and install the uniform level
selector and its numeric terminal and label bounds. -/
noncomputable section
namespace MainCofinalLevelMountCm

open BitTape BitXCode BitYCost
open ProbePlanNumbersCm (Query)
open MainRetimedCutRecurrenceCm (plan)
open MainActualResidentDispatchCm (numerals)
open MainActualLevelTapeCm (selector computed)
open MainLevelTapeNumbersCm (Input config B)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4900000

private def decode : T :=
  let rates := T.arg.snd.snd.snd.snd.snd.fst
  T.arg.fst.mk (T.arg.snd.fst.mk (rates.fst.mk rates.snd.fst))

private def output : T :=
  let arg := T.arg
  let slot := (T.literal (selector .nil).left).mk arg.fst.snd
  let frame := arg.snd.snd.fst
  let base := frame.snd.snd.snd.fst
  let upper := arg.snd.fst
  (arg.fst.fst.mk (slot.mk (base.mk upper))).mk (.literal (.bit true))

private def openFrame : T :=
  let header := T.arg.snd
  let level := T.app (.literal MainActualLevelTapeCm.program) (header.mk (.literal (num 1)))
  .app (.lam output) (T.arg.mk level)

def program : T := .pair (.app (.lam openFrame) decode) .nil

@[expose] def query (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) : Input :=
  ⟨q.N,a,b,1,q.positive,positive,lo,by omega⟩

@[expose] def fare (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) :=
  MainActualLevelTapeCm.fee (query q a b positive lo)+100

theorem mounted (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (tail tag : T)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) tail)) :
    let s := query q a b positive lo
    Call program (.pair tag (ProbePlanNumbersCm.saved q))
      (.pair (numerals (plan q.N (B s)) tag (selector (config s))) (.bit true)) (fare q a b positive lo) := by
  intro s
  apply Call.body
  let entry := T.pair tag (ProbePlanNumbersCm.saved q)
  have haveEntry : Within .arg (.pair entry program) entry 2 := .arg
  have source := haveEntry.right
  have head := source.right.right.right.snd.fst
  change Within _ _ q.tail.right.left _ at head
  rw [rates] at head
  have decoded : Within decode (.pair entry program) (.pair tag (config s)) _ :=
    haveEntry.left.mk (source.left.mk (head.left.mk head.right.left))
  let params := T.pair tag (config s)
  let env := BitTape.TreeIO.frame openFrame params (.pair entry program)
  have a0 : Within .arg env params 2 := .arg
  have level := (computed s).run Within.literal (a0.right.mk (Within.literal (y:=num 1)))
  let saved := T.pair params (RetimedMainTableCm.levelTree (plan q.N (B s)) 1)
  let next := BitTape.TreeIO.frame output saved env
  have x : Within .arg next saved 2 := .arg
  have frame := x.right.right.left
  have terminal := frame.right.right.right.left
  have label := x.right.left
  have numbers : Within output next
      (.pair (numerals (plan q.N (B s)) tag (selector (config s))) (.bit true)) _ :=
    ((x.left.left.mk (((Within.literal (y:=(selector .nil).left)).mk x.left.right).mk
      (terminal.mk label))).mk Within.literal)
  have emit := Within.app Within.lam (a0.mk level) numbers
  exact (Within.app Within.lam decoded emit).mono (by dsimp only [fare,s]; omega)

end MainCofinalLevelMountCm

#print axioms MainCofinalLevelMountCm.mounted
