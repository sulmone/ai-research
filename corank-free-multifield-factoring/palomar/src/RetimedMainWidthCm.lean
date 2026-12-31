module

public import RetimedMainDispatchCm

@[expose] public section

/-! The original private stack's request and coefficient proof on mounted
retimed geometry. Only the retimed table widths enter the size estimates. -/
noncomputable section
namespace RetimedMainWidthCm

open BitTape
open BitTape.TreeIO (width)
open BitTape.Private.Source (dispatchTree childRequest)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (span form payload_bound sized_mono)
open BitYSource
open BitYSource.Rank (Request)
open BitYSource.Rank.Region (capacity)
open BitYPublic.Floor.Strip (size)
open BitXCode (T num)
open BitYCost (Call Within)
open BitYPre (size_self)
open Genus (width_num)
open RetimedMainCallbackCm (Plan routes)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

variable {k N M : ℕ} {c : Plan N} {a : Setting k N} {D : T}

structure Visible (c : Plan N) (a : Setting k N) (D : T) (M : ℕ) : Prop where
  get : Call D a.key a.data M
  small : width a.key ≤ M
  fits : Forms.Fits N a.bad a.s M
  top : ∀ i, TopWidth (c.top i) M
  levels : ∀ j ≤ N.size.size+5, FrameWidth (c.level j).frame M

theorem route_bound (i : Fin 10) : routes i ≤ 5 := by decide +revert

private theorem form_call (vis : Visible c a D M) (inside : Bool) (h j : ℕ) :
    Call (form D) (a.ctx inside h j) (Forms.region N a.bad inside a.s).f (M+50) := by
  apply Call.body
  have t : Within .arg (.pair (a.ctx inside h j) (form D)) (a.ctx inside h j) 2 := .arg
  have z := (vis.get.run Within.literal t.right.left).right.right.right.right.right.left
  cases inside
  · exact ((t.left.left.no Within.literal).mk z).mono (by omega)
  · exact ((t.left.left.yes Within.literal).mk z).mono (by omega)

theorem ctx_bound (vis : Visible c a D M) (inside : Bool) {h j : ℕ} (hj : h+j≤N.size.size+5) :
    width (a.ctx inside h j) ≤ M+4*N.size+40 := by
  have b : width (.bit inside)≤3 := by cases inside <;> decide
  have w := vis.small
  have s := size_self N.size
  have i := size_self h
  have z := size_self j
  have x := width_num h
  have y := width_num j
  simp only [Setting.ctx, TreeIO.pair_width, TreeIO.nil_width]
  omega

theorem root_bound (vis : Visible c a D M) {p : ℕ} (le : p≤N) :
    width (a.rootKey p) ≤ span N M := by
  have w := vis.small
  have b := Nat.size_le_size le
  have z := width_num p
  rw [Setting.rootKey, TreeIO.pair_width]
  unfold span
  omega

theorem child_bound (vis : Visible c a D M) (inside : Bool) {h j p : ℕ}
    (hj : h+j≤N.size.size+5) (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    width (a.childKey inside h j p s) ≤ span N M := by
  have f := ctx_bound vis inside hj
  have b := width_num p
  have z := width_num s.val
  have d := BitYPre.residue_width pos s
  simp only [Setting.childKey, childRequest, TreeIO.pair_width, BitYPre.residue_pos pos, span]
  omega

theorem root_ok (vis : Visible c a D M) {p : ℕ} (prime : p.Prime) (le : p≤N) :
    width (dispatchTree (c.start a p)) ≤ span N M ∧
    Trial.Ok (form D) (a.ctx false N.size.size (routes (c.tag p))) (c.first a p) (span N M) := by
  have v := Forms.width_bound vis.fits false
  have w := vis.top (c.tag p)
  have u := ctx_bound vis false (Nat.add_le_add_left (route_bound (c.tag p)) N.size.size)
  have sz : (c.first a p).sized (capacity N (Forms.room M)) := by
    have ⟨hq,hr,hn,hW,hK,_⟩ := v
    have ⟨hM,hV,hy,hb,ht,_,_,_⟩ := w
    have pp := Nat.size_le_size le
    have ss := BitYPre.residue_width prime.pos (BitPrivateTopInput.slope p a.s.Q a.s.r)
    have m := Forms.room_ge M
    simp only [Plan.first, Request.sized, Rank.Region.top, size, capacity]
    omega
  have bx := payload_bound (r:=c.first a p) sz u v.bad le_rfl rfl w.raw w.algebraic w.candidates
  refine ⟨bx, (form_call vis false _ _).mono (by unfold span; omega), ?_,
    sized_mono sz, v.bad, le_rfl⟩
  exact (BitTape.Private.Source.width_left _).trans bx

theorem inner_ok (vis : Visible c a D M) {h j p : ℕ}
    (hj : h+j≤N.size.size+5) (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    width (dispatchTree (c.stage a p s h j)) ≤ span N M ∧
    Trial.Ok (form D) (a.ctx true h j) (c.later a p s h j) (span N M) := by
  have v := Forms.width_bound vis.fits true
  have w := vis.levels j (by omega)
  have u := ctx_bound vis true hj
  have sz : (c.later a p s h j).sized (capacity N (Forms.room M)) := by
    have ⟨hq,hr,hn,hW,hK,_⟩ := v
    have ⟨hM,hV,hy,hb,_,ht,_,_,_⟩ := w
    have ss := BitYPre.residue_width pos s
    have m := Forms.room_ge M
    simp only [Plan.later, Request.sized, Rank.Region.internal, size, capacity, Nat.size_pow]
    omega
  have bx := payload_bound (r:=c.later a p s h j) sz u v.bad le_rfl rfl w.raw w.algebraic w.candidates
  refine ⟨bx, (form_call vis true _ _).mono (by unfold span; omega), ?_,
    sized_mono sz, v.bad, le_rfl⟩
  exact (BitTape.Private.Source.width_left _).trans bx

end RetimedMainWidthCm

#print axioms RetimedMainWidthCm.root_ok
#print axioms RetimedMainWidthCm.inner_ok
