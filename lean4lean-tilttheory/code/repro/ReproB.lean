module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.OfScientific

/-- `lean` accepts this file; `leanchecker ReproB` and `lean4lean` (on a `leanexport` of
`reproB`) stop at the auxiliary theorem `_private.ReproB.0.reproB._proof_1_1` with
"(kernel) deep recursion detected". -/
public theorem reproB (x y : ℝ) (h1 : 1e6 * x ≤ y) (h2 : 1 ≤ x) : 0 < y := by grind
