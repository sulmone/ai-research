import Mathlib.NumberTheory.Padics.Complex
open Lean Meta

/-!
Adds, with `addDecl`, the theorem
  `reproA : ∀ (p : ℕ) (h1 h2 : Fact p.Prime), L = R`, proved by `Eq.refl L`, where
  `R := @NormedField.toMetricSpace (@PadicAlgCl p h2) (@PadicAlgCl.normedField p h2)` and
  `L` is the same term with `h1` in place of `h2`, put in weak head normal form
  (a `MetricSpace.mk ...` application).
Set `same := true` below to use `h1` on both sides (control).
-/

def addReproA (name : Name) (same : Bool) : MetaM Unit := do
  withLocalDeclD `p (mkConst ``Nat) fun p => do
  let factTy ← mkAppM ``Fact #[← mkAppM ``Nat.Prime #[p]]
  withLocalDeclD `h1 factTy fun h1 => withLocalDeclD `h2 factTy fun h2 => do
    let metric (h : Expr) : Expr :=
      mkApp2 (mkConst ``NormedField.toMetricSpace [0]) (mkApp2 (mkConst ``PadicAlgCl) p h)
        (mkApp2 (mkConst ``PadicAlgCl.normedField) p h)
    let l ← withTransparency .all <| whnf (metric h1)
    let r := metric (if same then h1 else h2)
    let ty ← inferType r
    let eqTy := mkApp3 (mkConst ``Eq [1]) ty l r
    let pf := mkApp2 (mkConst ``Eq.refl [1]) ty l
    let type ← mkForallFVars #[p, h1, h2] eqTy
    let value ← mkLambdaFVars #[p, h1, h2] pf
    addDecl (.thmDecl { name, levelParams := [], type, value })

run_meta addReproA `reproA false
run_meta addReproA `reproA_same true
