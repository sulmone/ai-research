module

public import MainSettledSettingCm
public import RetimedMainDispatchCm
public import Batteries.Tactic.OpenPrivate
public import RetimedMainRootCm
import all RetimedMainRootCm

public section

/-! One dispatch program reads the retimed numeric table from the
settled Main field key on every root and child call. -/
noncomputable section
namespace MainResidentDispatchCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (dispatchTree)
open BitTape.Private.Entry.Setting (cost childCost walkCost)
open BitYSource.Climb (test test_run test_le)
open BitYFlagGates (slopeCost)
open RetimedMainCallbackCm (Plan)
open MainSettledSettingCm (carry accessor)
open RetimedMainRootCm (enter selected)
open private enter_call from RetimedMainRootCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N} {probes : T}

@[expose] def numerals (c : Plan N) : T :=
  .pair (RetimedMainTagCm.selector c) (.pair (RetimedMainTableCm.selector c)
    (.pair (num c.schedule.terminal) (num c.schedule.maxLabel)))

@[expose] def Bound (c : Plan N) (a : Setting k N) (probes : T) : Prop :=
  a.key = carry a.data (numerals c) probes

theorem key_call (ready : Bound c a probes) : Call accessor a.key a.data 4 := by
  rw [ready]
  exact Call.body (Within.arg.right.left.mono (by decide))

private def boot : T :=
  let numbers := T.arg.snd.fst.snd.snd.fst
  .app (.lam enter) (.app numbers.fst T.arg.snd.snd)

def root : T :=
  .pair (.app (.lam boot) (.mk (.app (.literal accessor) T.arg.fst) .arg)) .nil

@[expose] def rootFee (N M P : ℕ) := cost N M+slopeCost N (M+M)+P+100*N.size+500

private theorem boot_call (ready : Bound c a probes)
    (fits : BitYSource.Forms.Fits N a.bad a.s M) {p P : ℕ} (prime : p.Prime) (small : p ≤ N) (ρ : T)
    (lookup : Call (RetimedMainTagCm.selector c) (num p) (selected c p) P) :
    Within boot (TreeIO.frame boot (a.startArg p) ρ)
      (dispatchTree (c.start a p)) (cost N M+slopeCost N (M+M)+P+100*N.size+420) := by
  let e := TreeIO.frame boot (a.startArg p) ρ
  have x : Within .arg e (a.startArg p) 2 := .arg
  have old := x.right.left
  rw [ready] at old
  have picked := lookup.run old.right.right.left.left x.right.right
  exact (Within.app Within.lam picked (enter_call fits p prime small (.pair boot ρ))).mono (by omega)

theorem root_call (ready : Bound c a probes)
    (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (windowFits : ∀ i, TenScreenNumericCm.bottom N i-1 ≤ M ∧ TenScreenNumericCm.top N i ≤ M)
    (tagged : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p)
    {p : ℕ} (prime : p.Prime) (small : p≤N) :
    Call root (a.rootKey p) (dispatchTree (c.start a p)) (rootFee N M (RetimedMainTagCm.price N M)) := by
  have size := Nat.size_le_size small
  have lookup : Call (RetimedMainTagCm.selector c) (num p) (selected c p) (RetimedMainTagCm.price N M) := by
    unfold selected
    rw [tagged p prime small]
    exact RetimedMainTagCm.select_call c p (show p.size≤3*N.size+1 by omega) windowFits
  apply Call.body
  have x : Within .arg (.pair (a.rootKey p) root) (a.rootKey p) 2 := .arg
  have data := (key_call ready).run Within.literal x.left
  exact (Within.app Within.lam (data.mk x) (boot_call ready fits prime small _ lookup)).mono
    (by unfold rootFee; omega)

private def childBody : T :=
  let ctx := T.outer.fst.fst
  let p := T.outer.fst.snd.fst
  let s := T.outer.fst.snd.snd
  let key := ctx.snd.fst
  let numbers := key.snd.snd.fst
  let walk := T.mk (.literal RetimedMainWalkCm.walk) (.mk key (.mk .arg numbers.snd.fst))
  let go := T.app walk (.mk ctx.snd.snd.fst (.mk ctx.snd.snd.snd (.mk p s)))
  T.branch (test p numbers.snd.snd.fst)
    (T.branch (test p numbers.snd.snd.snd) (.literal .nil) go)
    (T.branch ctx.fst.fst (.literal (.pair .nil .nil)) (.literal .nil))

def child : T := .pair (.app (.lam childBody)
  (.app (.literal accessor) T.arg.fst.snd.fst)) .nil

@[expose] def childFee (N M : ℕ) := childCost N M+100

private theorem child_rule (ready : Bound c a probes) (degreeFits : a.s.n ≤ M)
    (tables : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) (ρ : T) :
    Within childBody (TreeIO.frame childBody a.data (.pair (a.childKey inside h j p s) ρ))
      (dispatchTree (c.choose a inside p s h j)) (childFee N M-M-40) := by
  let e := TreeIO.frame childBody a.data (.pair (a.childKey inside h j p s) ρ)
  have u : Within .arg e a.data 2 := .arg
  have x : Within .outer e (.pair (a.childKey inside h j p s) ρ) 3 := .outer
  have r := x.left.left
  have n := x.left.right.left
  have numeric := r.right.left
  rw [ready] at numeric
  have table := numeric.right.right.left
  have q := test_run n table.right.right.left
  have d := test_run n table.right.right.right
  have bu := test_le (N:=N) small baseFits
  have du := test_le (N:=N) small labelFits
  unfold Plan.choose
  by_cases lo : p ≤ 2 ^ c.schedule.terminal
  · rw [ite_eq_left lo]
    rw [decide_eq_true lo] at q
    cases inside
    · exact (q.yes (r.left.left.no Within.literal)).mono (by unfold childFee childCost; omega)
    · exact (q.yes (r.left.left.yes Within.literal)).mono (by unfold childFee childCost; omega)
  rw [ite_eq_right lo]
  rw [decide_eq_false lo] at q
  by_cases hi : p ≤ 2 ^ c.schedule.maxLabel
  · rw [ite_eq_left hi]
    rw [decide_eq_true hi] at d
    have sl := x.left.right.right
    rw [BitYPre.residue_pos pos] at sl
    have arg := r.right.right.left.mk (r.right.right.right.mk (n.mk sl))
    have code := (Within.literal (y:=RetimedMainWalkCm.walk)).mk
      (r.right.left.mk (u.mk table.right.left))
    have go := (RetimedMainWalkCm.walk_call degreeFits tables hj small s).run code arg
    have b := Nat.mul_le_mul_right (Setting.walkCost N M) (show h+1 ≤ N.size.size+6 by omega)
    exact (q.no (d.yes go)).mono (by unfold childFee childCost; omega)
  rw [ite_eq_right hi]
  rw [decide_eq_false hi] at d
  exact (q.no (d.no Within.literal)).mono (by unfold childFee childCost; omega)

theorem child_call (ready : Bound c a probes) (degreeFits : a.s.n ≤ M)
    (tables : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call child (a.childKey inside h j p s) (dispatchTree (c.choose a inside p s h j)) (childFee N M) := by
  apply Call.body
  let e := T.pair (a.childKey inside h j p s) child
  have x : Within .arg e (a.childKey inside h j p s) 2 := .arg
  have data := (key_call ready).run Within.literal x.left.right.left
  exact (Within.app Within.lam data
    (child_rule ready degreeFits tables baseFits labelFits inside hj small pos s child)).mono
    (by unfold childFee childCost; omega)

def dispatch : T := .pair (T.branch T.arg.fst.fst.snd
  (.app (.literal child) .arg) (.app (.literal root) .arg)) .nil

theorem root_dispatch (ready : Bound c a probes) (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (windowFits : ∀ i, TenScreenNumericCm.bottom N i-1 ≤ M ∧ TenScreenNumericCm.top N i ≤ M)
    (tagged : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p)
    {p : ℕ} (prime : p.Prime) (small : p≤N) :
    Call dispatch (a.rootKey p) (dispatchTree (c.start a p))
      (rootFee N M (RetimedMainTagCm.price N M)+20) := by
  apply Call.body
  have x : Within .arg (.pair (a.rootKey p) dispatch) (a.rootKey p) 2 := .arg
  have k := x.left
  rw [ready] at k
  exact (k.left.right.yes ((root_call ready fits windowFits tagged prime small).run
    Within.literal x)).mono (by omega)

theorem next_dispatch (ready : Bound c a probes) (degreeFits : a.s.n ≤ M)
    (tables : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) {h j p : ℕ} (hj : h+j ≤ N.size.size+5)
    (small : p.size ≤ 3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Call dispatch (a.childKey inside h j p s) (dispatchTree (c.choose a inside p s h j)) (childFee N M+20) := by
  apply Call.body
  have x : Within .arg (.pair (a.childKey inside h j p s) dispatch) (a.childKey inside h j p s) 2 := .arg
  exact (x.left.left.right.no ((child_call ready degreeFits tables baseFits labelFits inside hj small pos s).run
    Within.literal x)).mono (by omega)

end MainResidentDispatchCm

#print axioms MainResidentDispatchCm.root_dispatch
#print axioms MainResidentDispatchCm.next_dispatch
