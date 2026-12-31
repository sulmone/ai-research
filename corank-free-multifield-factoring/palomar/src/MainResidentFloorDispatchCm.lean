module

public import MainResidentDispatchCm
public import RetimedMainFloorOrdinaryCm

public section

/-! The fixed Main dispatch takes the exact ordinary branch when the
internal frame's actual algebraic report reaches the base. The physical
root/slope, field lookup, and unread tape are shared with ordinary descent. -/
noncomputable section
namespace MainResidentFloorDispatchCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Dispatched dispatchTree childRequest)
open RetimedMainCallbackCm (Plan)
open MainSettledSettingCm (carry)
open RetimedMainFloorOverrideCm (search rational)
open RetimedMainFloorOrdinaryCm (key issued request floorContext quota)
open BitYPre (eq_apply)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

variable {k N q : ℕ}

@[expose] def floorPacket (c : Plan N) : T :=
  .pair (.pair (num (search N c.floor)) (num (rational N))) (num (quota c.floor N))

@[expose] def stored (c : Plan N) (probes : T) := T.pair probes (floorPacket c)

@[expose] def lift (c : Plan N) (a : Setting k N) (probes : T) : Setting k N :=
  {a with key := carry a.data (MainResidentDispatchCm.numerals c) (stored c probes)}

private def carryBody : T :=
  let p := T.arg.fst.snd
  let packed := p.snd.fst.mk (p.snd.snd.mk T.arg.snd)
  (T.arg.fst.fst.mk (p.fst.mk packed)).mk (.literal (.bit true))

def carryCode : T := .pair carryBody .nil

theorem carry_call {c : Plan N} {a : Setting k N} {probes : T}
    (ready : MainResidentDispatchCm.Bound c a probes) :
    Call carryCode (.pair a.key (floorPacket c)) (.pair (lift c a probes).key (.bit true)) 30 := by
  rw [show a.key=carry a.data (MainResidentDispatchCm.numerals c) probes from ready]
  apply Call.body
  let input := T.pair (carry a.data (MainResidentDispatchCm.numerals c) probes) (floorPacket c)
  have x : Within .arg (TreeIO.frame carryBody input .nil) input 2 := .arg
  have carried := x.left.left.mk (x.left.right.left.mk
    (x.left.right.right.left.mk (x.left.right.right.right.mk x.right)))
  exact (carried.mk Within.literal).mono (by decide)

private def convert : T :=
  let original := T.arg.fst
  let ctx := original.fst
  let q := original.snd.fst.fst
  let marked := ((T.literal (.bit true)).mk q).mk ctx.snd
  let request := marked.mk original.snd
  let setup := ctx.snd.fst.snd.snd.snd.snd
  let floorKey := (T.literal (.pair .nil .nil)).mk ((request.mk setup.fst).mk setup.snd)
  .app (.literal RetimedMainFloorOrdinaryCm.dispatch) floorKey

private def patchBody : T :=
  let frame := T.arg
  let req := frame.fst
  let params := req.snd.snd.snd
  let cut := params.snd.snd.snd.fst
  let base := params.snd.snd.snd.snd.fst
  let floor := T.app (T.app eqCode cut) base
  .branch req frame (.branch req.fst.fst.fst frame (.branch floor frame convert))

def patch : T := .pair patchBody .nil

@[expose] def overhead (B : ℚ) (N : ℕ) := 76*(LatePrivateCutoffs.units B N).size+780

theorem failed : Call patch (dispatchTree (.failed : Dispatched N)) .nil 30 := by
  apply Call.body
  exact (Within.arg.fst.no Within.arg).mono (by decide)

theorem empty : Call patch (dispatchTree (.empty : Dispatched N)) (.pair .nil .nil) 30 := by
  apply Call.body
  exact (Within.arg.fst.no Within.arg).mono (by decide)

theorem root_patch (c : Plan N) (a : Setting k N) (p : ℕ) :
    Call patch (dispatchTree (c.start a p)) (dispatchTree (c.start a p)) 30 := by
  apply Call.body
  exact (Within.arg.left.yes (Within.arg.left.left.left.left.no Within.arg)).mono (by decide)

theorem apply_exact {c : Plan N} {a : Setting k N} {probes : T} (s : ZMod q) (h j : ℕ)
    (ready : MainResidentDispatchCm.Bound c a (stored c probes))
    (floor : (c.cut j).next = c.schedule.terminal) :
    Call patch (dispatchTree (c.stage a q s h j)) (dispatchTree (issued c a s h j)) (overhead c.floor N) := by
  apply Call.body
  let ρ := T.pair (dispatchTree (c.stage a q s h j)) patch
  have x : Within .arg ρ (dispatchTree (c.stage a q s h j)) 2 := .arg
  have req := x.left
  have params := req.right.right.right
  have cut := params.right.right.right.left
  have base := params.right.right.right.right.left
  have equal : (c.later a q s h j).params.Y = (c.later a q s h j).params.base := by
    change 2^(c.cut j).next = 2^c.schedule.terminal
    rw [floor]
  have test := eq_apply cut base
  rw [equal, decide_eq_true rfl] at test
  have ctx := req.left
  have mark := ((Within.literal (y:=T.bit true)).mk req.right.left.left).mk ctx.right
  have initial := mark.mk req.right
  have k := ctx.right.left
  rw [ready] at k
  have setup := k.right.right.right.right
  have frame := (Within.literal (y:=T.pair .nil .nil)).mk ((initial.mk setup.left).mk setup.right)
  have completed := (RetimedMainFloorOrdinaryCm.root_call c a s h j).run Within.literal frame
  have power : (c.later a q s h j).params.base.size = (LatePrivateCutoffs.units c.floor N).size :=
    congrArg Nat.size c.floor_eq
  have ready : Within patchBody ρ (dispatchTree (issued c a s h j)) _ :=
    req.yes (req.left.left.left.yes (test.yes completed))
  exact ready.mono (by unfold overhead; rw [power]; omega)

theorem leave_stage (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ)
    (later : (c.cut j).next ≠ c.schedule.terminal) :
    Call patch (dispatchTree (c.stage a q s h j)) (dispatchTree (c.stage a q s h j)) (overhead c.floor N) := by
  apply Call.body
  let ρ := T.pair (dispatchTree (c.stage a q s h j)) patch
  have x : Within .arg ρ (dispatchTree (c.stage a q s h j)) 2 := .arg
  have req := x.left
  have params := req.right.right.right
  have cut := params.right.right.right.left
  have base := params.right.right.right.right.left
  have different : (c.later a q s h j).params.Y ≠ (c.later a q s h j).params.base := by
    change (2:ℕ)^(c.cut j).next ≠ 2^c.schedule.terminal
    exact fun e => later ((Nat.pow_right_injective (by decide : 2≤(2:ℕ))) e)
  have test := eq_apply cut base
  rw [decide_eq_false different] at test
  have power : (c.later a q s h j).params.base.size = (LatePrivateCutoffs.units c.floor N).size :=
    congrArg Nat.size c.floor_eq
  have small := min_le_right (c.later a q s h j).params.Y.size (c.later a q s h j).params.base.size
  have ready : Within patchBody ρ (dispatchTree (c.stage a q s h j)) _ :=
    req.yes (req.left.left.left.yes (test.no x))
  exact ready.mono (by
    dsimp only
    unfold overhead
    omega)

@[expose] def stage (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) : Dispatched N :=
  if (c.cut j).next = c.schedule.terminal then issued c a s h j else c.stage a q s h j

@[expose] def skip (c : Plan N) (a : Setting k N) (s : ZMod q) : ℕ → ℕ → Dispatched N
  | 0, _ => .failed
  | h+1, j =>
    let e := c.level (j+1)
    if q ≤ 2 ^ e.bits then
      if q ≤ 2 ^ e.frame.cut then skip c a s h (j+1)
      else stage c a s h (j+1)
    else .failed

@[expose] def choose (c : Plan N) (a : Setting k N) (inside : Bool) (s : ZMod q) (h j : ℕ) : Dispatched N :=
  if q ≤ 2 ^ c.schedule.terminal then (if inside then .failed else .empty)
  else if q ≤ 2 ^ c.schedule.maxLabel then skip c a s h j else .failed

private theorem patch_skip {c : Plan N} {a : Setting k N} {probes : T} (s : ZMod q) (h j : ℕ)
    (ready : MainResidentDispatchCm.Bound c a (stored c probes)) :
    Call patch (dispatchTree (c.skip a q s h j)) (dispatchTree (skip c a s h j)) (overhead c.floor N) := by
  have cost : 30 ≤ overhead c.floor N := by unfold overhead; omega
  induction h generalizing j with
  | zero => exact failed.mono cost
  | succ h ih =>
    rw [Plan.skip, skip]
    by_cases range : q ≤ 2 ^ (c.level (j+1)).bits
    · rw [ite_eq_left range, ite_eq_left range]
      by_cases earlier : q ≤ 2 ^ (c.level (j+1)).frame.cut
      · rw [ite_eq_left earlier, ite_eq_left earlier]
        exact ih _
      · rw [ite_eq_right earlier, ite_eq_right earlier]
        unfold stage
        split
        · exact apply_exact s h (j+1) ready (by assumption)
        · exact leave_stage c a s h (j+1) (by assumption)
    · rw [ite_eq_right range, ite_eq_right range]
      exact failed.mono cost

private theorem patch_choose {c : Plan N} {a : Setting k N} {probes : T} (inside : Bool)
    (s : ZMod q) (h j : ℕ) (ready : MainResidentDispatchCm.Bound c a (stored c probes)) :
    Call patch (dispatchTree (c.choose a inside q s h j)) (dispatchTree (choose c a inside s h j))
      (overhead c.floor N) := by
  have cost : 30 ≤ overhead c.floor N := by unfold overhead; omega
  unfold Plan.choose choose
  by_cases low : q ≤ 2 ^ c.schedule.terminal
  · rw [ite_eq_left low, ite_eq_left low]
    cases inside
    · exact empty.mono cost
    · exact failed.mono cost
  · rw [ite_eq_right low, ite_eq_right low]
    by_cases high : q ≤ 2 ^ c.schedule.maxLabel
    · rw [ite_eq_left high, ite_eq_left high]
      exact patch_skip s h j ready
    · rw [ite_eq_right high, ite_eq_right high]
      exact failed.mono cost

private def load : T := .app (.literal patch) (.app (.literal MainResidentDispatchCm.dispatch) .arg)

def dispatch : T :=
  let flags := T.arg.fst.fst
  .pair (.branch flags.fst load (.branch flags.snd load (.literal .nil))) .nil

theorem root_dispatch {c : Plan N} {a : Setting k N} {probes : T} {M p : ℕ}
    (ready : MainResidentDispatchCm.Bound c a (stored c probes))
    (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (windowFits : ∀ i, TenScreenNumericCm.bottom N i-1 ≤ M ∧ TenScreenNumericCm.top N i ≤ M)
    (tagged : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p)
    (prime : p.Prime) (small : p≤N) :
    Call dispatch (a.rootKey p) (dispatchTree (c.start a p))
      (MainResidentDispatchCm.rootFee N M (RetimedMainTagCm.price N M)+70) := by
  apply Call.body
  have x : Within .arg (.pair (a.rootKey p) dispatch) (a.rootKey p) 2 := .arg
  have header := x.left
  rw [ready] at header
  have loaded := (MainResidentDispatchCm.root_dispatch ready fits windowFits tagged prime small).run Within.literal x
  have done := (root_patch c a p).run Within.literal loaded
  exact (header.left.left.no done).mono (by omega)

theorem child_dispatch {c : Plan N} {a : Setting k N} {probes : T} {M h j : ℕ}
    (ready : MainResidentDispatchCm.Bound c a (stored c probes)) (degreeFits : a.s.n ≤ M)
    (tables : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) (hj : h+j ≤ N.size.size+5) (small : q.size ≤ 3*N.size+1)
    (pos : 0<q) (s : ZMod q) :
    Call dispatch (a.childKey inside h j q s) (dispatchTree (choose c a inside s h j))
      (MainResidentDispatchCm.childFee N M + overhead c.floor N + 50) := by
  apply Call.body
  have x : Within .arg (.pair (a.childKey inside h j q s) dispatch) (a.childKey inside h j q s) 2 := .arg
  have loaded := (MainResidentDispatchCm.next_dispatch ready degreeFits tables baseFits labelFits
    inside hj small pos s).run Within.literal x
  have done := (patch_choose inside s h j ready).run Within.literal loaded
  cases inside
  · exact (x.left.left.left.no done).mono (by omega)
  · exact (x.left.left.left.yes (x.left.left.right.no done)).mono (by omega)

theorem marked_stop (a : Setting k N) (s : ZMod q) (h j p : ℕ) (t : ZMod p) (positive : 0<q) :
    Call dispatch (childRequest (floorContext a s h j) p t) .nil 20 := by
  apply Call.body
  let data := childRequest (floorContext a s h j) p t
  have x : Within .arg (.pair data dispatch) data 2 := .arg
  have tag := x.left.left.right
  change Within _ _ (num q) _ at tag
  rw [num_pos positive] at tag
  exact (x.left.left.left.yes (tag.yes Within.literal)).mono (by decide)

end MainResidentFloorDispatchCm

#print axioms MainResidentFloorDispatchCm.child_dispatch
#print axioms MainResidentFloorDispatchCm.marked_stop
