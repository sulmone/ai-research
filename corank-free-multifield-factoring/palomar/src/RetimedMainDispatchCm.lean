module

public import RetimedMainTagCm
public import RetimedMainTableCm

@[expose] public section

/-! Connect the mounted ten-tag root and the finite same-field level table
to the original private stack's dispatch port. -/
noncomputable section
namespace RetimedMainDispatchCm

open BitTape
open BitTape.Private.Source (dispatchTree childRequest)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (Marked childCost walkCost)
open BitXCode (T num)
open BitYCost (Call Within)
open BitYSource.Climb (test test_run test_le testMax)
open RetimedMainCallbackCm (Plan)

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2700000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N}

def childBody (L : T) (base maxLabel : ℕ) : T :=
  let r := T.outer.fst.fst
  let p := T.outer.fst.snd.fst
  let s := T.outer.fst.snd.snd
  let walk := T.mk (.literal RetimedMainWalkCm.walk)
    (.mk r.snd.fst (.mk .arg (.literal L)))
  let go := T.app walk (.mk r.snd.snd.fst (.mk r.snd.snd.snd (.mk p s)))
  T.branch (test p (.literal (num base)))
    (T.branch (test p (.literal (num maxLabel))) (.literal .nil) go)
    (T.branch r.fst.fst (.literal (.pair .nil .nil)) (.literal .nil))

def child (D L : T) (base maxLabel : ℕ) : T :=
  .pair (.app (.lam (childBody L base maxLabel))
    (.app (.literal D) T.arg.fst.snd.fst)) .nil

def dispatch (D : T) (c : Plan N) : T :=
  let root := RetimedMainRootCm.initial D (RetimedMainTagCm.selector c)
  let next := child D (RetimedMainTableCm.selector c) c.schedule.terminal c.schedule.maxLabel
  .pair (T.branch T.arg.fst.fst.snd (.app (.literal next) .arg) (.app (.literal root) .arg)) .nil

private theorem runChild (degreeFits : a.s.n ≤ M) {L : T} (tables : RetimedMainWalkCm.Table c L M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) (ρ : T) :
    Within (childBody L c.schedule.terminal c.schedule.maxLabel)
      (TreeIO.frame (childBody L c.schedule.terminal c.schedule.maxLabel) a.data
        (.pair (a.childKey inside h j p s) ρ))
      (dispatchTree (c.choose a inside p s h j)) (childCost N M-M-40) := by
  let e := TreeIO.frame (childBody L c.schedule.terminal c.schedule.maxLabel) a.data
    (.pair (a.childKey inside h j p s) ρ)
  have u : Within .arg e a.data 2 := .arg
  have x : Within .outer e (.pair (a.childKey inside h j p s) ρ) 3 := .outer
  have r := x.left.left
  have n := x.left.right.left
  have q := test_run n (Within.literal (y:=num c.schedule.terminal))
  have d := test_run n (Within.literal (y:=num c.schedule.maxLabel))
  have bu := test_le (N:=N) small baseFits
  have du := test_le (N:=N) small labelFits
  unfold Plan.choose
  by_cases lo : p ≤ 2 ^ c.schedule.terminal
  · rw [ite_eq_left lo]
    rw [decide_eq_true lo] at q
    cases inside
    · exact (q.yes (r.left.left.no Within.literal)).mono (by unfold childCost; omega)
    · exact (q.yes (r.left.left.yes Within.literal)).mono (by unfold childCost; omega)
  rw [ite_eq_right lo]
  rw [decide_eq_false lo] at q
  by_cases hi : p ≤ 2 ^ c.schedule.maxLabel
  · rw [ite_eq_left hi]
    rw [decide_eq_true hi] at d
    have sl := x.left.right.right
    rw [BitYPre.residue_pos pos] at sl
    have arg := r.right.right.left.mk (r.right.right.right.mk (n.mk sl))
    have code := (Within.literal (y:=RetimedMainWalkCm.walk)).mk
      (r.right.left.mk (u.mk (Within.literal (y:=L))))
    have go := (RetimedMainWalkCm.walk_call degreeFits tables hj small s).run code arg
    have b := Nat.mul_le_mul_right (walkCost N M) (show h+1 ≤ N.size.size+6 by omega)
    exact (q.no (d.yes go)).mono (by unfold childCost; omega)
  rw [ite_eq_right hi]
  rw [decide_eq_false hi] at d
  exact (q.no (d.no Within.literal)).mono (by unfold childCost; omega)

theorem child_call {D L : T} (get : Call D a.key a.data M)
    (degreeFits : a.s.n ≤ M) (tables : RetimedMainWalkCm.Table c L M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call (child D L c.schedule.terminal c.schedule.maxLabel) (a.childKey inside h j p s)
      (dispatchTree (c.choose a inside p s h j)) (childCost N M) := by
  apply Call.body
  let e := T.pair (a.childKey inside h j p s) (child D L c.schedule.terminal c.schedule.maxLabel)
  have x : Within .arg e (a.childKey inside h j p s) 2 := .arg
  have data := get.run Within.literal x.left.right.left
  exact (Within.app .lam data
    (runChild degreeFits tables baseFits labelFits inside hj small pos s _)).mono
    (by unfold childCost; omega)

theorem root_call {D : T} (marked : a.Marked) (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (get : Call D a.key a.data M) (windowFits : ∀ i,
      TenScreenNumericCm.bottom N i - 1 ≤ M ∧ TenScreenNumericCm.top N i ≤ M)
    (tagged : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p)
    (p : ℕ) (prime : p.Prime) (small : p ≤ N) :
    Call (dispatch D c) (.pair a.key (num p)) (dispatchTree (c.start a p))
      (RetimedMainRootCm.entryPrice N (M+RetimedMainTagCm.price N M)+20) := by
  apply Call.body
  have t : Within .arg (.pair (a.rootKey p) (dispatch D c)) (a.rootKey p) 2 := .arg
  obtain ⟨b,d,f,g,eq⟩ := marked
  have u := t.left
  rw [eq] at u
  exact (u.left.right.yes ((RetimedMainTagCm.root_call c a fits get windowFits tagged p prime small).run
    Within.literal t)).mono (by omega)

theorem next_call {D : T} (get : Call D a.key a.data M)
    (degreeFits : a.s.n ≤ M) (tables : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call (dispatch D c) (a.childKey inside h j p s)
      (dispatchTree (c.choose a inside p s h j)) (childCost N M+20) := by
  apply Call.body
  have t : Within .arg (.pair (a.childKey inside h j p s) (dispatch D c))
        (a.childKey inside h j p s) 2 := .arg
  exact (t.left.left.right.no ((child_call get degreeFits tables baseFits labelFits inside hj
    small pos s).run Within.literal t)).mono (by omega)

end RetimedMainDispatchCm

#print axioms RetimedMainDispatchCm.root_call
#print axioms RetimedMainDispatchCm.next_call
