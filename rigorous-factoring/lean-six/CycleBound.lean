import Mathlib
import Cycle

noncomputable section
open scoped Classical
namespace SixCycle

theorem cycleLength_sum {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∑ c : Cycle σ, cycleLength σ c = k := by
  simpa [cycleLength, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (cycleOf σ))

/-- The quantitative finite part of (A.2). Only positive moments up to order k
are used. The k! pays exactly for the sum over permutations. -/
theorem norm_distinctSum_le {α : Type*} [Fintype α] (k : ℕ) (z : α → ℂ) {b : ℝ}
    (h : ∀ j : ℕ, 0 < j → j ≤ k → ‖∑ x, z x ^ j‖ ≤ b ^ j) :
    ‖distinctSum k z‖ ≤ (k.factorial : ℝ) * b ^ k := by
  rw [cycleExpansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), b ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
      rw [norm_mul, hsign, one_mul, norm_prod]
      calc
        _ ≤ ∏ c : Cycle σ, b ^ cycleLength σ c := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro c _
          have pos : 0 < cycleLength σ c := by
            induction c using Quotient.inductionOn with
            | _ i => exact Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩
          exact h _ pos ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, cycleLength_sum]
    _ = _ := by simp [Fintype.card_perm]

end SixCycle
