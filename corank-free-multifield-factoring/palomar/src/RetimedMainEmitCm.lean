module

public import RetimedMainCallbackCm

@[expose] public section

/-! Replay Brown's physical private request encoder on the retimed root and
internal frame blobs. The encoder keeps the same resident field key. -/
noncomputable section
namespace RetimedMainEmitCm

open BitTape
open BitTape.Private.Source (dispatchTree)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (emit emitBody convert convert_run cost)
open BitYSource (RTop RFrame)
open BitYSource.Rank.Region (inner outer inner_run outer_run prep_bound)
open BitXCode (T)
open BitYCost (Call Within)
open RetimedMainCallbackCm (Plan)

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N}

theorem root {p : ℕ} {y : T} (degreeFits : a.s.n ≤ M) (rep : RTop (c.top (c.tag p)) y) :
    Call (emit false)
      (a.arg false N.size.size (RetimedMainCallbackCm.routes (c.tag p))
        p (BitPrivateTopInput.slope p a.s.Q a.s.r).val y)
      (dispatchTree (c.start a p)) (cost N M) := by
  apply Call.body
  let b := a.arg false N.size.size (RetimedMainCallbackCm.routes (c.tag p))
    p (BitPrivateTopInput.slope p a.s.Q a.s.r).val y
  let ρ := TreeIO.frame (emitBody false) b .nil
  have t : Within .arg ρ b 2 := .arg
  have x := t.right.right
  have u := a.head_run false t.right.left
  have prep := outer_run rep (BitYSource.Forms.region N a.bad false a.s) p
    (BitPrivateTopInput.slope p a.s.Q a.s.r).val
    (c.branch a false N.size.size (RetimedMainCallbackCm.routes (c.tag p))) .nil ρ
  have packed := Within.app .lam
    (u.mk (x.left.mk (x.right.left.mk (x.right.right.mk Within.literal)))) prep
  have bound := prep_bound (N:=N) (l:=0) (c:=0) (Nat.zero_le M) (Nat.zero_le M)
  exact ((convert_run _ (c.first a p) _ _ _ rfl).run Within.literal
    (t.left.mk packed)).mono (by unfold cost; omega)

theorem innerFrame {h j p : ℕ} (s : ZMod p) {y : T} (degreeFits : a.s.n ≤ M)
    (lower : (c.level j).frame.lower ≤ M) (cut : (c.level j).frame.cut ≤ M)
    (rep : RFrame (c.level j).frame y) :
    Call (emit true) (a.arg true h j p s.val y) (dispatchTree (c.stage a p s h j)) (cost N M) := by
  apply Call.body
  let b := a.arg true h j p s.val y
  let ρ := TreeIO.frame (emitBody true) b .nil
  have t : Within .arg ρ b 2 := .arg
  have x := t.right.right
  have u := a.head_run true t.right.left
  have prep := inner_run rep (BitYSource.Forms.region N a.bad true a.s) p s.val
    (c.branch a true h j) .nil ρ
  have packed := Within.app .lam
    (u.mk (x.left.mk (x.right.left.mk (x.right.right.mk Within.literal)))) prep
  have bound := prep_bound (N:=N) lower cut
  exact ((convert_run _ (c.later a p s h j) _ _ _ rfl).run Within.literal
    (t.left.mk packed)).mono (by unfold cost; omega)

theorem storedRoot (p : ℕ) (degreeFits : a.s.n ≤ M) :
    Call (emit false)
      (a.arg false N.size.size (RetimedMainCallbackCm.routes (c.tag p)) p
        (BitPrivateTopInput.slope p a.s.Q a.s.r).val (BitYNumber.TopTree (c.top (c.tag p))))
      (dispatchTree (c.start a p)) (cost N M) :=
  root degreeFits (BitYNumber.Top_repr _)

theorem storedChild {h j p : ℕ} (s : ZMod p) (degreeFits : a.s.n ≤ M)
    (lower : (c.level j).frame.lower ≤ M) (cut : (c.level j).frame.cut ≤ M) :
    Call (emit true) (a.arg true h j p s.val (BitYNumber.FrameTree (c.level j).frame))
      (dispatchTree (c.stage a p s h j)) (cost N M) :=
  innerFrame s degreeFits lower cut (BitYNumber.Frame_repr _)

end RetimedMainEmitCm

#print axioms RetimedMainEmitCm.storedRoot
#print axioms RetimedMainEmitCm.storedChild
