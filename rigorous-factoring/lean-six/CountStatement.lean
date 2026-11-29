import Parameters

noncomputable section
open Filter Set
open Classical
namespace Six

/-- Count each h only once, even when several orderings yield it. For n ≥ 2
and 0 < θ < 1 the finite upper cutoff 2*n contains the entire open window. -/
def productOrders (X lam θ ε : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n + 2) (2 * n)).filter fun h =>
    (h : ℝ) < n + (n : ℝ) ^ θ / 2 ∧
    ∃ P : Finset ℕ, P.card = k X lam ∧ h = 2 * ∏ p ∈ P, p ∧
      ∀ p ∈ P, p.Prime ∧ Odd p ∧ (y X lam) ^ (1 - ε) < p ∧ (p : ℝ) ≤ y X lam

/-- Appendix A, including the simultaneous exceptional set and the stated
asymptotic for the number of factors. The same B works for every slack ε. -/
def AppendixCount : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ B : ℝ → Finset ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      (B X).card ≤ X ^ (1 - θ + ε) ∧
      ∀ lam ∈ Icc lo hi,
        |(k X lam : ℝ) / (Real.log X / Real.log (y X lam)) - 1| ≤ ε ∧
        ∀ n : ℕ, (n : ℝ) ∈ Icc X (2 * X) → n ∉ B X →
          X ^ θ * Real.exp (-(1 / (2 * lam) + ε) * scale X) ≤
            ((productOrders X lam θ ε n).card : ℝ)

end Six
