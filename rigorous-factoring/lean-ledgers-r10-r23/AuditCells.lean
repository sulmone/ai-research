import Cover
open Ledger Cover
namespace AuditCells

def peak (l r z : Q) := min r (max l z)
def test (c grid price l r : Q) (w : ChainRoots) : Bool := Id.run do
  let q := peak l r (c/3)
  let a := 9*q*(c-q)^2/2
  let d := (c-r)/r
  let linear := a-d-1
  let grows := decide (1 < a/2-d)
  let u := if grows then (linear+w.discHi)/2 else 1
  let center := peak l r (c/2)
  let j := c-l
  let rad := 2*c*(1+1/u)
  let height := 2*center*(c-center)-(2/3)*w.radLo
  return decide (0 < l ∧ l < r ∧ r < c ∧ 0 < grid ∧ 0 < price ∧ price^2 ≤ 2 ∧ 2 < (price+1/grid)^2 ∧
    1 ≤ u ∧ a*(u/(1+u))-d ≤ u ∧ 0 ≤ w.radLo ∧ w.radLo^2 ≤ rad ∧ rad < (w.radLo+1/grid)^2) &&
    (!grows || decide (0 < linear ∧ 0 ≤ w.discHi-1/grid ∧ (w.discHi-1/grid)^2 ≤ linear^2-4*d ∧
      linear^2-4*d ≤ w.discHi^2)) &&
    (decide (height ≤ 0) || decide (j^3 < 4/3) ||
      decide (0 < w.widthHi ∧ 0 ≤ w.widthHi-1/grid ∧ (w.widthHi-1/grid)^2 ≤ height ∧ height ≤ w.widthHi^2 ∧
        2*price*w.widthHi^3 < 4/3 ∧ j < 2/(9*w.widthHi^2)+2*price*w.widthHi/3))

theorem square_peak (l r c b : Q) (hl : l ≤ b) (hr : b ≤ r) :
    b*(c-b) ≤ peak l r (c/2)*(c-peak l r (c/2)) := vertex_upper l r c b hl hr

-- Positive-base cubic maximum used by the independent, shorter subdivision.
theorem cubic_peak (l r c b : ℝ) (h₁ : 0 ≤ l) (h₂ : l ≤ b) (h₃ : b ≤ r) (h₄ : r ≤ c) :
    b*(c-b)^2 ≤ (min r (max l (c/3)))*(c-min r (max l (c/3)))^2 := by
  have inc (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ c/3) :
      x*(c-x)^2 ≤ y*(c-y)^2 := by
    have id : y*(c-y)^2-x*(c-x)^2 =
      (y-x)*((c-y)*(c-3*y)+(y-x)*(2*c-3*y)+(y-x)^2) := by ring
    have p : 0 ≤ c-y := by linarith
    have q : 0 ≤ c-3*y := by linarith
    have t : 0 ≤ 2*c-3*y := by linarith
    have u := sub_nonneg.mpr hxy
    rw [← sub_nonneg, id]
    positivity
  have dec (x y : ℝ) (hx : c/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ c) :
      y*(c-y)^2 ≤ x*(c-x)^2 := by
    have id : x*(c-x)^2-y*(c-y)^2 =
      (y-x)*((c-y)*(3*x-c)+(y-x)*x+(y-x)*(c-y)) := by ring
    have u : 0 ≤ y-x := by linarith
    have v : 0 ≤ c-y := by linarith
    have w : 0 ≤ 3*x-c := by linarith
    have z : 0 ≤ x := by linarith
    rw [← sub_nonneg, id]; positivity
  by_cases lo : c/3 ≤ l
  · rw [max_eq_left lo, min_eq_right (h₂.trans h₃)]
    exact dec l b lo h₂ (h₃.trans h₄)
  · rw [max_eq_right (le_of_not_ge lo)]
    by_cases hi : r ≤ c/3
    · rw [min_eq_left hi]; exact inc b r (h₁.trans h₂) h₃ hi
    · rw [min_eq_right (le_of_not_ge hi)]
      rcases le_total b (c/3) with t | t
      · exact inc b (c/3) (h₁.trans h₂) t le_rfl
      · exact dec (c/3) b le_rfl t (h₃.trans h₄)

#print axioms square_peak
#print axioms cubic_peak
end AuditCells
