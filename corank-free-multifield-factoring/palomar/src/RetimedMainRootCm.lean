module

public import RetimedMainEmitCm

@[expose] public section

/-! Enter an actual rational prime from the unchanged private factor-list
port. The mounted ten-tag selector returns the corresponding root frame. -/
noncomputable section
namespace RetimedMainRootCm

open BitTape
open BitTape.Private.Source (dispatchTree)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (emit cost)
open BitTape.TreeIO (frame)
open BitXCode (T num sizeCode)
open BitYCost (Call Within)
open BitYPre (size_apply)
open BitYSource
open BitYFlagGates (slopeCost)
open RetimedMainCallbackCm (Plan routes)

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N} {D A : T}

def selected (c : Plan N) (p : ℕ) : T :=
  .pair (num (routes (c.tag p))) (BitYNumber.TopTree (c.top (c.tag p)))

def enter : T :=
  let d := T.outer.fst.fst
  let p := T.outer.fst.snd.snd
  let key := T.outer.fst.snd.fst
  let start := T.mk (.literal (.pair (.bit false) .nil))
    (.mk key (.mk (.app sizeCode (.app sizeCode d.fst)) T.arg.fst))
  let s := BitYSource.Forms.divider p d.snd.fst d.snd.snd.fst
  .app (.literal (emit false)) (.mk start (.mk d (.mk p (.mk s T.arg.snd))))

def boot (A : T) : T :=
  .app (.lam enter) (.app (.literal A) T.arg.snd.snd)

def initial (D A : T) : T :=
  .pair (.app (.lam (boot A)) (.mk (.app (.literal D) T.arg.fst) .arg)) .nil

def entryPrice (N M : ℕ) : ℕ :=
  cost N M + slopeCost N (M+M) + 2*M + 100*N.size+600

private theorem enter_call (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (p : ℕ) (prime : p.Prime) (small : p ≤ N) (ρ : T) :
    Within enter (frame enter (selected c p) (.pair (a.startArg p) ρ))
      (dispatchTree (c.start a p)) (cost N M+slopeCost N (M+M)+100*N.size+300) := by
  let e := frame enter (selected c p) (.pair (a.startArg p) ρ)
  have t : Within .outer e (.pair (a.startArg p) ρ) 3 := .outer
  have u : Within .arg e (selected c p) 2 := .arg
  have d := t.left.left
  have n := t.left.right.right
  have k := t.left.right.left
  have b := fits.bound
  obtain ⟨m, sl, price⟩ := BitYSource.Forms.slope_run (on:=True) (N:=N) (M:=M)
    n d.right.left d.right.right.left (fun _ => ⟨prime, small, b.2.2.1, b.2.2.2.1⟩)
  have fare := price trivial
  have depth := size_apply (size_apply d.left)
  have key := (Within.literal (y:=T.pair (.bit false) .nil)).mk (k.mk (depth.mk u.left))
  have issued := (RetimedMainEmitCm.storedRoot (c:=c) (a:=a) p b.2.1).run Within.literal
    (key.mk (d.mk (n.mk (sl.mk u.right))))
  have h := BitYPre.size_self N.size
  exact issued.mono (by omega)

private theorem boot_call (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (p : ℕ) (prime : p.Prime) (small : p ≤ N) (ρ : T)
    (lookup : Call A (num p) (selected c p) M) :
    Within (boot A) (frame (boot A) (a.startArg p) ρ)
      (dispatchTree (c.start a p)) (cost N M+slopeCost N (M+M)+M+100*N.size+400) := by
  let e := frame (boot A) (a.startArg p) ρ
  have t : Within .arg e (a.startArg p) 2 := .arg
  have tag := lookup.run Within.literal t.right.right
  exact (Within.app .lam tag (enter_call fits p prime small (.pair (boot A) ρ))).mono (by omega)

/-- Read the retained prime, compute its slope from the same field's
(Q,r), and issue the serialized retimed request and its quotas. -/
theorem root_call (fits : BitYSource.Forms.Fits N a.bad a.s M)
    (get : Call D a.key a.data M) (p : ℕ) (prime : p.Prime) (small : p ≤ N)
    (lookup : Call A (num p) (selected c p) M) :
    Call (initial D A) (.pair a.key (num p)) (dispatchTree (c.start a p)) (entryPrice N M) := by
  apply Call.body
  let e := T.pair (a.rootKey p) (initial D A)
  have u : Within .arg e (a.rootKey p) 2 := .arg
  have data := get.run Within.literal u.left
  exact (Within.app .lam (data.mk u) (boot_call fits p prime small e lookup)).mono
    (by unfold entryPrice; omega)

end RetimedMainRootCm

#print axioms RetimedMainRootCm.root_call
