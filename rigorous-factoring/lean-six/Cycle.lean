import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The exact finite expansion in Appendix A, including singleton cycles. -/
noncomputable section
open scoped BigOperators Classical
open Equiv

namespace SixCycle

variable {α R : Type*} [Fintype α] [CommRing R]

/-- The ordered distinct-index sum. Each tuple is counted once. -/
def distinctSum (k : ℕ) (z : α → R) : R :=
  ∑ f : Fin k → α, if Function.Injective f then ∏ i, z (f i) else 0

/-- The orbits of a permutation of all positions, including its fixed points. -/
abbrev Cycle {k : ℕ} (σ : Perm (Fin k)) := Quotient (Perm.SameCycle.setoid σ)

def cycleOf {k : ℕ} (σ : Perm (Fin k)) (i : Fin k) : Cycle σ := Quotient.mk _ i

def cycleLength {k : ℕ} (σ : Perm (Fin k)) (c : Cycle σ) : ℕ :=
  Fintype.card {i // cycleOf σ i = c}

/-- Each entry tests equality of the colors at two positions. A repeated color gives repeated rows. -/
private def colorMatrix {k : ℕ} (f : Fin k → α) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if f i = f j then 1 else 0

omit [Fintype α] in
private theorem det_colorMatrix {k : ℕ} (f : Fin k → α) :
    (colorMatrix (R := R) f).det = if Function.Injective f then 1 else 0 := by
  classical
  by_cases h : Function.Injective f
  · have e : colorMatrix (R := R) f = 1 := by
      ext i j
      simp [colorMatrix, Matrix.one_apply, h.eq_iff]
    simp [h, e]
  · simp only [h, ite_false]
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, hij, hne⟩ := h
    exact Matrix.det_zero_of_row_eq hne (by ext l; simp [colorMatrix, hij])

omit [Fintype α] in
private theorem constant_on_cycle {k : ℕ} {σ : Perm (Fin k)} {f : Fin k → α}
    (hf : ∀ i, f (σ i) = f i) {i j} (h : σ.SameCycle i j) : f i = f j := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ', Perm.mul_apply, hf] using ih

/-- A coloring fixed by σ is uniquely specified by one color per orbit. -/
private def colorEquiv {k : ℕ} (σ : Perm (Fin k)) :
    {f : Fin k → α // ∀ i, f (σ i) = f i} ≃ (Cycle σ → α) where
  toFun f := Quotient.lift f.val (fun _ _ h => constant_on_cycle f.property h)
  invFun g := ⟨fun i => g (cycleOf σ i), fun i =>
    congrArg g (Quotient.sound (Perm.SameCycle.rfl.apply_left : σ.SameCycle (σ i) i))⟩
  left_inv _ := rfl
  right_inv g := by funext c; induction c using Quotient.inductionOn; rfl

/-- Independently summing the color on each orbit gives one power sum per cycle. -/
private theorem cycleSum {k : ℕ} (σ : Perm (Fin k)) (z : α → R) :
    (∑ f : Fin k → α, if ∀ i, f (σ i) = f i then ∏ i, z (f i) else 0) =
      ∏ c : Cycle σ, ∑ x : α, z x ^ cycleLength σ c := by
  classical
  rw [Fintype.prod_sum, ← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun f : Fin k → α => ∀ i, f (σ i) = f i) (by simp)]
  apply Fintype.sum_equiv (colorEquiv σ)
  intro f
  have h := Fintype.prod_fiberwise' (cycleOf σ) (fun c => z (colorEquiv σ f c))
  simp only [Finset.prod_const, Finset.card_univ] at h
  convert h.symm using 1 <;> rfl

omit [Fintype α] in
private theorem matrixTerm {k : ℕ} (σ : Perm (Fin k)) (f : Fin k → α) :
    (∏ i, colorMatrix (R := R) f (σ i) i) = if ∀ i, f (σ i) = f i then 1 else 0 := by
  classical
  by_cases h : ∀ i, f (σ i) = f i
  · simp [colorMatrix, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [colorMatrix, hi]

/-- Signed cycle expansion, valid also for zero letters or fewer than k available indices. -/
theorem cycleExpansion (k : ℕ) (z : α → R) :
    distinctSum k z =
      ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : R) *
        ∏ c : Cycle σ, ∑ x : α, z x ^ cycleLength σ c := by
  classical
  calc
    distinctSum k z = ∑ f : Fin k → α, (colorMatrix (R := R) f).det * ∏ i, z (f i) := by
      unfold distinctSum
      apply Finset.sum_congr rfl
      intro f _
      rw [det_colorMatrix]
      split <;> simp
    _ = ∑ σ : Perm (Fin k), ∑ f : Fin k → α, ((Perm.sign σ : ℤ) : R) *
        (if ∀ i, f (σ i) = f i then ∏ i, z (f i) else 0) := by
      simp_rw [Matrix.det_apply', Finset.sum_mul, matrixTerm]
      rw [Finset.sum_comm]
      congr 1
      ext σ
      apply Finset.sum_congr rfl
      intro f _
      split <;> simp
    _ = _ := by simp_rw [← Finset.mul_sum, cycleSum]

end SixCycle

#print axioms SixCycle.cycleExpansion
