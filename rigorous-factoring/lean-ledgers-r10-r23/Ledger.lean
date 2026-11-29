import Mathlib.Tactic

namespace Ledger
abbrev Q := ℚ
def squares (n : Q) := n*(n+1)*(2*n+1)/6
def down (x : Q) : Q := (x.floor : ℤ)
def up (x : Q) : Q := (x.ceil : ℤ)

theorem squares_zero : squares 0 = 0 := by decide +kernel
theorem squares_step (n : Q) : squares (n+1) = squares n + (n+1)^2 := by unfold squares; ring
theorem squares_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i:Q)+1)^2) = squares n := by
  induction n with
  | zero => simp [squares]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ, squares_step]

theorem harvest_flat (pending start i unit : Q) :
    pending - (i-start)*unit + i*unit = pending + start*unit := by ring

def peakSign (u c : Q) := (9/4:Q)*(5*u+7*u^2+3*u^3)-3/c^3
def vertexProduct (lo hi c : Q) := let v := min hi (max lo (c/2)); v*(c-v)

theorem vertex_upper (lo hi c b : Q) (hl : lo ≤ b) (hr : b ≤ hi) :
    b*(c-b) ≤ vertexProduct lo hi c := by
  unfold vertexProduct
  simp only [min_def, max_def]
  split_ifs <;> nlinarith [sq_nonneg (b-c/2)]

-- Count strict shrinking steps for the sampled integer depths.
def afterShrink : ℕ → ℕ → ℕ
  | 0, n => n
  | j+1, n => afterShrink j (8*n/25)

-- For any two consecutive grid indices the first separation is the worst.
theorem sibling_gap (m i : Q) (hm : 1 ≤ m) (hi : 1 ≤ i) (him : i ≤ m) :
    1-1/(2*m) ≤ (1-1/(2*m))*i^2-(i-1)^2 := by
  have hm' : 0 < 2*m := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 4*m-i-1 by linarith)]

#print axioms squares_zero
#print axioms squares_step
#print axioms squares_sum
#print axioms harvest_flat
#print axioms vertex_upper
#print axioms sibling_gap
end Ledger
