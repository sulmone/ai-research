/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitYSetupFinalize
public import BitYSetupWidths
import all BitYSetupFinalize
import all BitYSetupWidths

@[expose] public section

/-! Give the literal returned tree of the installed field finalizer.
The two empty tails and the materialized coefficient table are reached values. -/
noncomputable section
namespace WideLiteralSetupArchiveCm

open BitXCode BitYCost BitYProbeCount
open BitYSetup.Field
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 5100000

def rowTree {n : ℕ} (Q r : ℕ) (xs : List (Option ℤ)) (F : Form (n+2)) : T :=
  .pair (.tag 1) (.pair (.pair (num Q) (.pair (num r) (.pair (Guard.tree xs) (.pair (fn F) .nil)))) .nil)

def answer {N n : ℕ} (Q r : ℕ) (xs : List (Option ℤ)) : Outcome N (Form (n+2)) → T
  | .failed => Guard.failed
  | .factor d _ => Guard.factor d
  | .row F => rowTree Q r xs F

private theorem saved {N n Q r : ℕ} (out : Outcome N (Form (n+2))) {ρ : T} (xs : List (Option ℤ))
    (hn : BitYSetup.get ρ 4 = num n) (hh : BitYSetup.get ρ 1 = headValue Q r)
    (hw : BitYSetup.get ρ 0 = Guard.tree xs) :
    Within write (.pair (Guard.out out) (.pair write ρ)) (answer Q r xs out) (storeFee n) := by
  cases out with
  | failed =>
    exact (Within.no Within.arg.left Within.arg).mono (by unfold storeFee; omega)
  | factor d hd =>
    exact (Within.yes Within.arg.left (Within.yes Within.arg.left.right Within.arg)).mono (by unfold storeFee; omega)
  | row F =>
    let z := T.pair (Guard.pass (fn F)) (.pair write ρ)
    have a := exact_cost (BitYTrie.frame_counted 5 (num n) (ρ:=z) (by
      change BitYSetup.get ρ 4 = num n; exact hn))
    have b := exact_cost (BitYTrie.frame_counted 2 (headValue Q r) (ρ:=z) (by
      change BitYSetup.get ρ 1 = headValue Q r; exact hh))
    have c := exact_cost (BitYTrie.frame_counted 1 (Guard.tree xs) (ρ:=z) hw)
    have x : Within .arg z (Guard.pass (fn F)) 2 := Within.arg
    have loaded := counted a x.right.left (read F)
    have pair := b.right.left
    have entry := pair.left.mk (pair.right.mk (c.mk (loaded.mk (Within.literal (y:=.nil)))))
    have put : Within save z (rowTree Q r xs F) _ :=
      (Within.literal (y:=.tag 1)).mk (entry.mk (Within.literal (y:=.nil)))
    exact (Within.yes x.left (Within.no x.left.right put)).mono (by unfold storeFee; omega)

private theorem body_exact {N n Q r A K B : ℕ} [NeZero N] {base : ℕ → ℕ → Form (n+2)}
    {xs : List (Option ℤ)} {v ρ : T}
    (hN : BitYSetup.get ρ 5 = num N) (hn : BitYSetup.get ρ 4 = num n)
    (hh : BitYSetup.get ρ 1 = headValue Q r) (hx : BitYSetup.get ρ 0 = Guard.tree xs)
    (app : Within applyBase ρ v A)
    (cost : ∀ j, Call v (num j.val) (integer (base Q r j)) K)
    (size : ∀ j, (base Q r j).natAbs.size ≤ B) (tape : ∀ i, (Guard.read xs i).natAbs.size ≤ B) :
    Within (finishBody Guard.program) ρ (answer Q r xs (BitNumericalFieldSetup.run (N:=N) Q r (base Q r) xs))
      (finalFee N n Q r xs.length A K B) := by
  have a := exact_cost (BitYTrie.frame_counted 5 _ hN)
  have b := exact_cost (BitYTrie.frame_counted 4 _ hn)
  have c := exact_cost (BitYTrie.frame_counted 1 _ hh)
  have d : Within .arg ρ (Guard.tree xs) 2 := exact_cost (BitYTrie.frame_counted 0 _ hx)
  have pair := c.right.left
  have run := Guard.counted (N:=N) (n:=n) (Q:=Q) (r:=r) (f:=base Q r)
    a b Within.literal pair.left pair.right app d cost size tape
  have write := saved (BitNumericalFieldSetup.run (N:=N) Q r (base Q r) xs) xs hn hh hx
  exact (Within.yes c.left (Within.no c.left.right (Within.app .lam run write))).mono
    (by unfold finalFee; omega)

theorem finalize {N n Q r A D K B σ : ℕ} [NeZero N] {base : ℕ → ℕ → Form (n+2)}
    {xs : List (Option ℤ)} {u v m ρ : T} {a b c d e f : T} {i j k l p q : ℕ} {w t : List Bool}
    (hN : Within a ρ (num N) i) (hn : Within b ρ (num n) j) (hi : Within c ρ .nil k)
    (hb : Within d ρ u l) (hh : Within e ρ (headValue Q r) p) (hx : Within f ρ (Guard.tree xs) q)
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (cost : ∀ j, Call v (num j.val) (integer (base Q r j)) K)
    (size : ∀ j, (base Q r j).natAbs.size ≤ B)
    (gauss : RoughDyadicCoefficientCursor.run σ N.size (n+2) w = some (xs,t))
    (radius : (FiniteGaussianCost.radius σ N.size).size ≤ B) :
    Within (.app (.app (.app (.app (.app (.app (finish Guard.program) a) b) c) d) e) f) ρ
      (answer Q r xs (BitNumericalFieldSetup.run (N:=N) Q r (base Q r) xs))
      (i+j+k+l+p+q+charge N n Q r A D K B) := by
  let z := finalFrame N n Q r xs u ρ
  have h := exact_cost (BitYTrie.frame_counted 1 (headValue Q r) (ρ:=z) rfl)
  have fn := exact_cost (BitYTrie.frame_counted 2 u (ρ:=z) rfl)
  have arg := h.right.left
  have app : Within applyBase z v (A+D+24) :=
    (right.run (left.run fn arg.left) arg.right).mono (by omega)
  obtain ⟨_,len,lim⟩ := BitYGaussian.vector_out gauss
  have run := body_exact (N:=N) (n:=n) (Q:=Q) (r:=r) (ρ:=z)
    rfl rfl rfl rfl app cost size (fun i => (lim i).trans radius)
  rw [len] at run
  exact (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hN .lam) hn .lam) hi .lam) hb .lam) hh .lam) hx run).mono
    (by unfold charge; omega)

end WideLiteralSetupArchiveCm

#print axioms WideLiteralSetupArchiveCm.finalize
