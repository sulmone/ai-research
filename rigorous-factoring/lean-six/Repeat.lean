import Mathlib
import Cycle

/-! Ordered tuples with a repeated letter: their total mass is at most k² m S^(k−1). -/
noncomputable section
open scoped BigOperators Classical

namespace SixCycle

variable {α : Type*} [Fintype α]

/-- Mass of the ordered tuples that repeat a letter. -/
def repeatMass (k : ℕ) (β : α → ℝ) : ℝ :=
  ∑ f : Fin k → α, if Function.Injective f then 0 else ∏ i, β (f i)

theorem pow_sum_sub_distinctSum (k : ℕ) (z : α → ℂ) :
    (∑ x, z x) ^ k - distinctSum k z =
      ∑ f : Fin k → α, if Function.Injective f then 0 else ∏ i, z (f i) := by
  have h : (∑ x, z x) ^ k = ∑ f : Fin k → α, ∏ i, z (f i) := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) x => z x)]
    simp
  rw [h, distinctSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp

theorem norm_pow_sum_sub_distinctSum_le (k : ℕ) (z : α → ℂ) (β : α → ℝ)
    (hz : ∀ x, ‖z x‖ ≤ β x) :
    ‖(∑ x, z x) ^ k - distinctSum k z‖ ≤ repeatMass k β := by
  rw [pow_sum_sub_distinctSum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  split_ifs
  · simp
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hz _)

theorem repeatMass_succ_le (k : ℕ) (β : α → ℝ) (h0 : ∀ x, 0 ≤ β x) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ x, β x ≤ m) :
    repeatMass (k + 1) β ≤ (∑ x, β x) * repeatMass k β + k * m * (∑ x, β x) ^ k := by
  unfold repeatMass
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => α)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  let R : (Fin k → α) → ℝ := fun g => if Function.Injective g then 0 else ∏ i, β (g i)
  let P : (Fin k → α) → ℝ := fun g => ∏ i, β (g i)
  let T : α → (Fin k → α) → ℝ := fun p g => if p ∈ Finset.univ.image g then β p else 0
  have hP0 (g : Fin k → α) : 0 ≤ P g := Finset.prod_nonneg fun i _ => h0 _
  have hpt (p : α) (g : Fin k → α) :
      (if Function.Injective (Fin.cons p g : Fin (k + 1) → α) then 0
        else ∏ i, β ((Fin.cons p g : Fin (k + 1) → α) i)) ≤ β p * R g + P g * T p g := by
    have hR0 : 0 ≤ R g := by
      dsimp only [R]; split_ifs
      · exact le_rfl
      · exact hP0 g
    have hT0 : 0 ≤ T p g := by
      dsimp only [T]; split_ifs
      · exact h0 p
      · exact le_rfl
    split_ifs with hinj
    · exact add_nonneg (mul_nonneg (h0 p) hR0) (mul_nonneg (hP0 g) hT0)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.cons_injective_iff] at hinj
    by_cases hg : Function.Injective g
    · have hmem : p ∈ Finset.univ.image g := by
        by_contra hn
        apply hinj
        refine ⟨?_, hg⟩
        rintro ⟨i, rfl⟩
        exact hn (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have : T p g = β p := by simp only [T, hmem, ite_true]
      rw [this]
      have := mul_nonneg (h0 p) hR0
      change β p * P g ≤ _
      linarith only [this, mul_comm (β p) (P g)]
    · have : R g = P g := by simp only [R, P, hg, ite_false]
      rw [this]
      have := mul_nonneg (hP0 g) hT0
      change β p * P g ≤ _
      linarith only [this]
  have hT (g : Fin k → α) : ∑ p, T p g ≤ k * m := by
    have e : ∑ p, T p g = ∑ p ∈ Finset.univ.image g, β p := by
      simp only [T]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e]
    have hm1 := Finset.sum_le_card_nsmul (Finset.univ.image g) β m (fun x _ => hm x)
    have hc : ((Finset.univ.image g).card : ℝ) ≤ k := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    rw [nsmul_eq_mul] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_right hc hm0)
  have hPsum : ∑ g : Fin k → α, P g = (∑ x, β x) ^ k := by
    simp only [P]
    rw [← Fintype.prod_sum (fun (_ : Fin k) x => β x)]
    simp
  calc ∑ p, ∑ g : Fin k → α, (if Function.Injective (Fin.cons p g : Fin (k + 1) → α) then 0
        else ∏ i, β ((Fin.cons p g : Fin (k + 1) → α) i))
      ≤ ∑ p, ∑ g : Fin k → α, (β p * R g + P g * T p g) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun g _ => hpt p g
    _ = (∑ x, β x) * ∑ g, R g + ∑ g, P g * ∑ p, T p g := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun p g => P g * T p g)]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (∑ x, β x) * ∑ g, R g + ∑ g, P g * (k * m) := by
        gcongr with g
        · exact hP0 g
        · exact hT g
    _ = _ := by rw [← Finset.sum_mul, hPsum]; ring

theorem repeatMass_le (k : ℕ) (β : α → ℝ) (h0 : ∀ x, 0 ≤ β x) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ x, β x ≤ m) :
    repeatMass k β ≤ (k : ℝ) ^ 2 * m * (∑ x, β x) ^ (k - 1) := by
  have hS : 0 ≤ ∑ x, β x := Finset.sum_nonneg fun x _ => h0 x
  induction k with
  | zero =>
    unfold repeatMass
    simp [Function.injective_of_subsingleton]
  | succ k ih =>
    refine (repeatMass_succ_le k β h0 hm0 hm).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : repeatMass 0 β ≤ 0 := by simpa using ih
      simp only [Nat.cast_zero, zero_mul, pow_zero, add_zero, Nat.zero_add, Nat.cast_one,
        one_pow, one_mul, Nat.sub_self]
      nlinarith only [this, hS, hm0]
    · have e : (∑ x, β x) * (∑ x, β x) ^ (k - 1) = (∑ x, β x) ^ k := by
        rw [← pow_succ']; congr 1; omega
      have h1 := mul_le_mul_of_nonneg_left ih hS
      have hp : 0 ≤ m * (∑ x, β x) ^ k := mul_nonneg hm0 (pow_nonneg hS k)
      have hk' : (0:ℝ) ≤ k := Nat.cast_nonneg k
      simp only [Nat.add_sub_cancel]
      push_cast
      have e2 : (∑ x, β x) * ((k : ℝ) ^ 2 * m * (∑ x, β x) ^ (k - 1)) =
          (k : ℝ) ^ 2 * (m * (∑ x, β x) ^ k) := by rw [← e]; ring
      rw [e2] at h1
      nlinarith only [h1, hp, hk']

end SixCycle
