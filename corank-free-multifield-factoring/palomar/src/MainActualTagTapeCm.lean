module

public import TenScreenNumericCm
public import RetimedMainTagCm
public import Batteries.Tactic.OpenPrivate

public section

/-! Compute the ten physical windows from the captured input and select
the first matching window for the reached prime. -/
noncomputable section
namespace MainActualTagTapeCm

open BitXCode BitYCost
open BitYPre (le_apply)
open ConfigurablePrivateScreensCm (windowsTree)
open TenScreenNumericCm (window schedule)
open RetimedMainTagCm (inWindow tag)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 4000000

private def indices (js : List (Fin 10)) : T := js.foldr (fun i tail => .pair (num i.val) tail) .nil

private def input (N p : ℕ) (js : List (Fin 10)) : T :=
  .pair (num p) (.pair (windowsTree (js.map (window N))) (indices js))

private def scan : T :=
  let p := T.arg.fst
  let list := T.arg.snd.fst
  let i := T.arg.snd.snd
  let win := list.fst
  let next := T.app .self (p.mk (list.snd.mk i.snd))
  let lower := T.app (T.app leCode p) win.snd.snd.fst
  let upper := T.app (T.app leCode p) win.snd.snd.snd.fst
  .branch list (.literal (num 0)) (.branch lower (.branch upper next i.fst) next)

private def scanner : T := .pair scan .nil

private def lap (p : ℕ) := 152*p.size+350

private theorem scan_call (N p : ℕ) (js : List (Fin 10)) :
    Call scanner (input N p js) (num ((js.find? (inWindow N p)).getD 0).val) (20+js.length*lap p) := by
  induction js with
  | nil =>
    apply Call.body
    have x : Within .arg (.pair (input N p []) scanner) (input N p []) 2 := .arg
    exact (x.right.left.no Within.literal).mono (by simp)
  | cons i js ih =>
    apply Call.body
    let ρ := T.pair (input N p (i::js)) scanner
    have x : Within .arg ρ (input N p (i::js)) 2 := .arg
    have lower := le_apply x.left x.right.left.left.right.right.left
    have upper := le_apply x.left x.right.left.left.right.right.right.left
    have tail := ih.run Within.self (x.left.mk (x.right.left.right.mk x.right.right.right))
    have fl := min_le_left p.size ((window N i).lower).size
    have fu := min_le_left p.size ((window N i).upper).size
    unfold TenScreenNumericCm.window at lower upper
    dsimp only at lower upper
    rw [List.find?_cons]
    by_cases lo : p ≤ 2^(TenScreenNumericCm.bottom N i-1)
    · have none : inWindow N p i = false := by simp [inWindow,Nat.not_lt.mpr lo]
      rw [none]
      rw [decide_eq_true lo] at lower
      exact (x.right.left.yes (lower.yes tail)).mono (by simp only [List.length_cons,Nat.succ_mul]; unfold lap; omega)
    · rw [decide_eq_false lo] at lower
      by_cases hi : p ≤ 2^TenScreenNumericCm.top N i
      · have yes : inWindow N p i = true := by simp [inWindow,Nat.lt_of_not_ge lo,hi]
        rw [yes]
        rw [decide_eq_true hi] at upper
        exact (x.right.left.yes (lower.no (upper.yes x.right.right.left))).mono
          (by simp only [List.length_cons,Nat.succ_mul]; unfold lap; omega)
      · have none : inWindow N p i = false := by simp [inWindow,hi]
        rw [none]
        rw [decide_eq_false hi] at upper
        exact (x.right.left.yes (lower.no (upper.no tail))).mono
          (by simp only [List.length_cons,Nat.succ_mul]; unfold lap; omega)

private def body : T :=
  let windows := T.app (.literal TenScreenNumericCm.code) .outer
  .app (.literal scanner) (T.arg.mk (windows.fst.mk (.literal (indices (List.finRange 10)))))

def selector (N : ℕ) : T := .pair body (num N)

def fare (N p : ℕ) := TenScreenNumericCm.valuePrice N+10*lap p+100

theorem read (N p : ℕ) : Call (selector N) (num p) (num (tag N p).val) (fare N p) := by
  apply Call.body
  let ρ := T.pair (num p) (selector N)
  have here : Within .arg ρ (num p) 2 := .arg
  have config : Within .outer ρ (num N) 3 := .outer
  have loaded := (TenScreenNumericCm.call N).run Within.literal config
  have packed := here.mk (loaded.left.mk (Within.literal (y:=indices (List.finRange 10))))
  change Within _ ρ (input N p (List.finRange 10)) _ at packed
  have screened := (scan_call N p (List.finRange 10)).run Within.literal packed
  exact screened.mono (by simp only [List.length_finRange]; unfold fare; omega)

end MainActualTagTapeCm

#print axioms MainActualTagTapeCm.read
