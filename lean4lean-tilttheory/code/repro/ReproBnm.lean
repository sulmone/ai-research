
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.OfScientific

/-- `ReproB.lean` without `module`/`public` (same theorem). `lean` rejects this file at the
`grind` with "(kernel) deep recursion detected" (records: `results/repro/lean-ReproBnm*`). Only
this comment differs from the file that was run; the theorem is on the same line. -/
theorem reproB (x y : ℝ) (h1 : 1e6 * x ≤ y) (h2 : 1 ≤ x) : 0 < y := by grind
