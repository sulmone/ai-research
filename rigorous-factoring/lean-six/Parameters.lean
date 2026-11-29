import Mathlib

noncomputable section
namespace Six

def scale (X : ℝ) := Real.sqrt (Real.log X * Real.log (Real.log X))
def y (X lam : ℝ) := Real.exp (lam * scale X)
def L (X : ℝ) := Real.log (X / 2)
def d (X : ℝ) := Real.log (Real.log X)
def k (X lam : ℝ) : ℕ := ⌈(1 + 2 / d X) * L X / Real.log (y X lam)⌉₊
def a (X lam : ℝ) := L X / (k X lam : ℝ)
def w (X lam : ℝ) := a X lam / d X
def T₀ (X lam : ℝ) := Real.exp (a X lam / 8)
def δ (X θ : ℝ) := X ^ (θ - 1) / 64

end Six
