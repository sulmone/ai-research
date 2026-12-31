module

public import MainActualResidentDispatchCm
public import MainResidentFloorDispatchCm
public import Batteries.Tactic.OpenPrivate
import all MainResidentFloorDispatchCm

@[expose] public section

/-! The fixed marked-floor classifier works with the paid live level
closure as well as the original selector. -/
noncomputable section
namespace MainActualFloorDispatchCm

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

variable {k N q : ℕ} {tag levels : T}

open MainResidentFloorDispatchCm (floorPacket stored patch overhead stage skip choose dispatch)
open MainResidentFloorDispatchCm (failed empty root_patch leave_stage)
open private patchBody convert load from MainResidentFloorDispatchCm

theorem apply_exact {c : Plan N} {a : Setting k N} {probes : T} (s : ZMod q) (h j : ℕ)
    (ready : MainActualResidentDispatchCm.Bound c a tag levels (stored c probes))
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

private theorem patch_skip {c : Plan N} {a : Setting k N} {probes : T} (s : ZMod q) (h j : ℕ)
    (ready : MainActualResidentDispatchCm.Bound c a tag levels (stored c probes)) :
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
        unfold MainResidentFloorDispatchCm.stage
        split
        · exact apply_exact s h (j+1) ready (by assumption)
        · exact leave_stage c a s h (j+1) (by assumption)
    · rw [ite_eq_right range, ite_eq_right range]
      exact failed.mono cost

private theorem patch_choose {c : Plan N} {a : Setting k N} {probes : T} (inside : Bool)
    (s : ZMod q) (h j : ℕ) (ready : MainActualResidentDispatchCm.Bound c a tag levels (stored c probes)) :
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

theorem root_dispatch {c : Plan N} {a : Setting k N} {probes : T} {M p P : ℕ}
    (ready : MainActualResidentDispatchCm.Bound c a tag levels (stored c probes))
    (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (prime : p.Prime) (small : p≤N)
    (lookup : Call tag (num p) (RetimedMainRootCm.selected c p) P) :
    Call dispatch (a.rootKey p) (dispatchTree (c.start a p))
      (MainResidentDispatchCm.rootFee N M P+70) := by
  apply Call.body
  have x : Within .arg (.pair (a.rootKey p) dispatch) (a.rootKey p) 2 := .arg
  have header := x.left
  rw [ready] at header
  have loaded := (MainActualResidentDispatchCm.root_dispatch ready fits prime small lookup).run Within.literal x
  have done := (root_patch c a p).run Within.literal loaded
  exact (header.left.left.no done).mono (by omega)

theorem child_dispatch {c : Plan N} {a : Setting k N} {probes : T} {M h j : ℕ}
    (ready : MainActualResidentDispatchCm.Bound c a tag levels (stored c probes)) (degreeFits : a.s.n ≤ M)
    (tables : RetimedMainWalkCm.Table c levels M)
    (baseFits : c.schedule.terminal ≤ M) (labelFits : c.schedule.maxLabel ≤ M)
    (inside : Bool) (hj : h+j ≤ N.size.size+5) (small : q.size ≤ 3*N.size+1)
    (pos : 0<q) (s : ZMod q) :
    Call dispatch (a.childKey inside h j q s) (dispatchTree (choose c a inside s h j))
      (MainResidentDispatchCm.childFee N M + overhead c.floor N + 50) := by
  apply Call.body
  have x : Within .arg (.pair (a.childKey inside h j q s) dispatch) (a.childKey inside h j q s) 2 := .arg
  have loaded := (MainActualResidentDispatchCm.next_dispatch ready degreeFits tables baseFits labelFits
    inside hj small pos s).run Within.literal x
  have done := (patch_choose inside s h j ready).run Within.literal loaded
  cases inside
  · exact (x.left.left.left.no done).mono (by omega)
  · exact (x.left.left.left.yes (x.left.left.right.no done)).mono (by omega)

end MainActualFloorDispatchCm

#print axioms MainActualFloorDispatchCm.root_dispatch
#print axioms MainActualFloorDispatchCm.child_dispatch
