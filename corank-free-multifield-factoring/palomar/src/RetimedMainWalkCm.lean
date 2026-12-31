module

public import RetimedMainEmitCm

@[expose] public section

/-! Walk the mounted retimed Main levels. An over-cut child enters Brown's
physical frame encoder, and a carry advances the level without using a draw. -/
noncomputable section
namespace RetimedMainWalkCm

open BitTape
open BitTape.Private.Source (dispatchTree)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (emit cost seek walkCost)
open BitYSource (RLevel)
open BitYSource.Climb (test test_run testMax test_le)
open BitXCode (T num predCode succCode num_zero)
open BitYCost (Call Within)
open BitYPre (succ_apply)
open BitYSource.Frame (pred_run)
open RetimedMainCallbackCm (Plan)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N}

def tick : T :=
  let inp := T.outer.fst
  let f := T.outer.snd
  let p := inp.snd.snd.fst
  let s := inp.snd.snd.snd
  let h := T.app predCode inp.fst
  let j := T.app succCode inp.snd.fst
  let c := T.outer.snd.snd
  let key := T.mk (.literal (.pair (.bit true) .nil)) (.mk c.fst (.mk h j))
  let give := T.app (.literal (emit true))
    (.mk key (.mk c.snd.fst (.mk p (.mk s T.arg.snd.fst))))
  let cut := T.arg.snd.fst.snd.snd.snd.snd.snd.fst
  T.branch (test p T.arg.fst) (.literal .nil)
    (.branch (test p cut) give (.app f (.mk h (.mk j inp.snd.snd))))

def walk : T :=
  let level := T.outer.snd.snd
  T.branch T.arg.fst (.literal .nil)
    (.app (.lam tick) (.app level (.app succCode T.arg.snd.fst)))

def walker (a : Setting k N) (L : T) : T :=
  .pair walk (.pair a.key (.pair a.data L))

structure Table (c : Plan N) (L : T) (M : ℕ) : Prop where
  lookup : ∀ j ≤ N.size.size+5, ∃ y, Call L (num j) y M ∧ RLevel (c.level j) y
  fits : ∀ j ≤ N.size.size+5, (c.level j).bits ≤ M ∧
    (c.level j).frame.lower ≤ M ∧ (c.level j).frame.cut ≤ M

private theorem tick_call (degreeFits : a.s.n ≤ M) {L y : T} (tables : Table c L M)
    {h j p : ℕ} (bound : h+1+j ≤ N.size.size+5) (rep : RLevel (c.level (j+1)) y)
    (small : p.size ≤ 3*N.size+1) (s : ZMod p)
    (ih : Call (walker a L) (seek h (j+1) p s.val) (dispatchTree (c.skip a p s h (j+1)))
      (1+(h+1)*walkCost N M)) :
    Within tick (TreeIO.frame tick y (.pair (seek (h+1) j p s.val) (walker a L)))
      (dispatchTree (c.skip a p s (h+1) j))
      (1+(h+1)*walkCost N M+cost N M+2*testMax N M+120*N.size+1200) := by
  let e := TreeIO.frame tick y (.pair (seek (h+1) j p s.val) (walker a L))
  have v : Within .arg e y 2 := .arg
  have f : Within .outer e (.pair (seek (h+1) j p s.val) (walker a L)) 3 := .outer
  have b := v.fst
  rw [show y.left = num (c.level (j+1)).bits from rep.1] at b
  have lim := v.snd.fst.snd.snd.snd.snd.snd.fst
  rw [show _ = num (c.level (j+1)).frame.cut from rep.2.1.2.2.2.2.2.1] at lim
  have x := f.left.right.right.left
  have q := test_run x b
  have d := test_run x lim
  have fuel := pred_run f.left.left
  have level := succ_apply f.left.right.left
  have h₁ := BitYPre.size_self N.size
  have h₂ := BitYPre.size_self (h+1)
  have h₃ := BitYPre.size_self j
  obtain ⟨bits, lower, cut⟩ := tables.fits (j+1) (by omega)
  have bu := test_le (N:=N) small bits
  have du := test_le (N:=N) small cut
  rw [Plan.skip]
  by_cases big : p ≤ 2 ^ (c.level (j+1)).bits
  · rw [ite_eq_left big]
    rw [decide_eq_true big] at q
    by_cases low : p ≤ 2 ^ (c.level (j+1)).frame.cut
    · rw [ite_eq_left low]
      rw [decide_eq_true low] at d
      exact (q.yes (d.yes (ih.run f.right (fuel.mk (level.mk f.left.right.right))))).mono (by omega)
    rw [ite_eq_right low]
    rw [decide_eq_false low] at d
    have key := (Within.literal (y:=T.pair (.bit true) .nil)).mk
      (f.right.right.left.mk (fuel.mk level))
    have args := key.mk (f.right.right.right.left.mk (x.mk (f.left.right.right.right.mk v.snd.fst)))
    have ev := (RetimedMainEmitCm.innerFrame s degreeFits lower cut rep.2.1).run Within.literal args
    exact (q.yes (d.no ev)).mono (by omega)
  rw [ite_eq_right big]
  rw [decide_eq_false big] at q
  exact (q.no Within.literal).mono (by omega)

theorem walk_call (degreeFits : a.s.n ≤ M) {L : T} (tables : Table c L M)
    {h j p : ℕ} (bound : h+j ≤ N.size.size+5) (small : p.size ≤ 3*N.size+1) (s : ZMod p) :
    Call (walker a L) (seek h j p s.val) (dispatchTree (c.skip a p s h j))
      (1+(h+1)*walkCost N M) := by
  induction h generalizing j with
  | zero =>
    apply Call.body
    have u : Within .arg (.pair (seek 0 j p s.val) (walker a L)) (seek 0 j p s.val) 2 := .arg
    have no := u.left
    rw [num_zero] at no
    exact (no.no Within.literal).mono (by unfold walkCost; omega)
  | succ h ih =>
    apply Call.body
    let e := T.pair (seek (h+1) j p s.val) (walker a L)
    have u : Within .arg e (seek (h+1) j p s.val) 2 := .arg
    have z : Within .outer e (.pair a.key (.pair a.data L)) 3 := .outer
    obtain ⟨y, get, rep⟩ := tables.lookup (j+1) (by omega)
    have ev := tick_call degreeFits tables bound rep small s (ih (j:=j+1) (by omega))
    have fetch := get.run z.right.right (succ_apply u.right.left)
    have h₁ := BitYPre.size_self N.size
    have h₂ := BitYPre.size_self j
    exact (u.left.positive (by omega) (Within.app .lam fetch ev)).mono (by
      rw [Nat.succ_mul (h+1)]
      unfold walkCost
      omega)

end RetimedMainWalkCm

#print axioms RetimedMainWalkCm.walk_call
