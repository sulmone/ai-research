module

public import GrhConsequences.Miller.Bach

@[expose] public section

/-!
# executable checks (kernel `decide`)

Small instances of the definitions, and an unconditional check of the conclusion of
`exists_millerWitness_le_two_log_sq` for all odd composite `n < 1000` (witness `a = 2`).
-/

namespace Miller

/-- Liars and witnesses for small moduli. -/
example : ¬ IsStrongLiar 9 3 1 (2 : ZMod 9) := by decide
example : (Finset.univ.filter fun a : ZMod 9 => IsStrongLiar 9 3 1 a) = {1, 8} := by decide
example : (Finset.univ.filter fun a : ZMod 25 => IsStrongLiar 25 3 3 a) = {1, 7, 18, 24} := by
  decide +kernel
/-- 561 = 3·11·17 (a Carmichael number): 2 is a Fermat liar but a Miller witness. -/
example : (2 : ZMod 561) ^ 560 = 1 ∧ ¬ IsStrongLiar 561 4 35 (2 : ZMod 561) := by decide +kernel
/-- 2047 = 23·89 is a strong pseudoprime to base 2; 3 is a witness. -/
example : IsStrongLiar 2047 1 1023 (2 : ZMod 2047) ∧ ¬ IsStrongLiar 2047 1 1023 (3 : ZMod 2047) := by
  decide +kernel
/-- 91 = 7·13 has 18 strong liars. -/
example : (Finset.univ.filter fun a : ZMod 91 => IsStrongLiar 91 1 45 a).card = 18 := by
  decide +kernel

/-- A computable 2-adic valuation with fuel. -/
def twoVal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % 2 = 0 ∧ m ≠ 0 then twoVal f (m / 2) + 1 else 0

/-- `sv n`, `dv n`: candidate `s`, `d` with `n - 1 = 2^s d`; correctness is checked below. -/
def sv (n : ℕ) : ℕ := twoVal n (n - 1)
def dv (n : ℕ) : ℕ := (n - 1) / 2 ^ sv n

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1000 in
/-- Kernel-checked table: for every odd composite `9 ≤ n < 1000`, the decomposition
`n - 1 = 2^(sv n) (dv n)` is correct and `2` is not a strong liar. -/
theorem two_not_strongLiar_lt_1000 : ∀ n < 1000, 9 ≤ n → n % 2 = 1 → ¬ n.Prime →
    (n - 1 = 2 ^ sv n * dv n ∧ dv n % 2 = 1 ∧ ¬ IsStrongLiar n (sv n) (dv n) 2) := by
  decide +kernel

/-- The conclusion of Bach's bound, proved unconditionally for `n < 1000`. -/
theorem millerWitness_le_two_log_sq_lt_1000 (n : ℕ) (hn1 : 1 < n) (hn : n < 1000)
    (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn9 : 9 ≤ n := by
    by_contra h
    interval_cases n <;> simp_all <;> norm_num at hnp
  obtain ⟨hsd, hd, hw⟩ := two_not_strongLiar_lt_1000 n hn hn9 hn2 hnp
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hlog : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      have h9 : (9 : ℝ) ≤ n := by exact_mod_cast hn9
      linarith
    push_cast
    nlinarith
  · intro s d hsd' hd' hl
    obtain ⟨rfl, rfl⟩ := twoPow_mul_odd_unique (Nat.odd_iff.mpr hd) hd' (hsd.symm.trans hsd')
    exact hw (by simpa using hl)

end Miller
