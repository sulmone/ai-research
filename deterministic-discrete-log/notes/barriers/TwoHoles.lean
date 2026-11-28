import Init

namespace TwoHoles

/-- Number the cycle from the first missing tail. Shifts from 0 and 2
    may be absent. Every index from 3 through the wrap has one value. -/
theorem components {α : Type} (f : Nat → α) (n : Nat) (hn : 3 ≤ n)
    (wrap : f n = f 0)
    (step : ∀ i, i < n → i ≠ 0 → i ≠ 2 → f (i+1) = f i) :
    f 2 = f 1 ∧ ∀ i, 3 ≤ i → i ≤ n → f i = f 0 := by
  have tail : ∀ i, 3 ≤ i → i ≤ n → f i = f 3 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro lo hi
      by_cases eq : i+1 = 3
      · rw [eq]
      · exact (step i (by omega) (by omega) (by omega)).trans
          (ih (by omega) (by omega))
  exact ⟨step 1 (by omega) (by decide) (by decide),
    fun i lo hi => (tail i lo hi).trans ((tail n hn (by omega)).symm.trans wrap)⟩

#print axioms components
end TwoHoles
