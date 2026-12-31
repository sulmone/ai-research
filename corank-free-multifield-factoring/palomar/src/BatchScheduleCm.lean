module

public import BitYCutoffCm
public import PeelingAggregateMargin

@[expose] public section

noncomputable section
namespace BatchScheduleCm

open Coppersmith CoppersmithUnaryPeeling TenScreenSchedule RelaxedAuxiliaryTree
open IntegerInputScales Filter Real

def precision (k : ℕ) : ℝ := 1 / 2 ^ (k + 7)

structure Schedule (k : ℕ) where
  base : ℝ
  aux : ℝ
  margin : ℝ
  steps : List PeelingStepR
  lower : b_copp < base
  rate : 2 * base < C_m + precision k
  bases : base < aux
  marginPositive : 0 < margin
  nonempty : steps ≠ []
  ten : A_10 < base
  screens : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
    base + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 1897 / 1000
  terminal : auxTerminalLoss base aux ((3 / 2) * base) + margin ≤ base
  split : (((3 / 2) * base) / 2) / auxDenom base aux ((3 / 2) * base) < 2 / 5
  chain : PeelingChainValidAt base kappa_u eta_copp margin steps base aux
  aggregate : ∀ step ∈ steps,
    let t := 1 / (3 * kappa_u * step.pLo)
    2 * step.a1 - 3 * base + 2 * t ≤ -(2 / 5) ∧ step.a1 - 2 * base + t ≤ -(4 / 5)
  fits : ∀ᶠ N : ℕ in atTop, exp ((2 * base + precision k) * H N) ≤ BitYCutoffCm.f k N

private theorem precision_le (k : ℕ) : precision k ≤ 1 / 128 := by
  unfold precision
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (128:ℝ) = 2 ^ (7:ℕ) by norm_num) ▸
      pow_le_pow_right₀ (by norm_num) (by omega))

private theorem precision_twice (k : ℕ) : 2 * precision k = 16 / (2 : ℝ) ^ (k + 10) := by
  unfold precision
  rw [show k + 10 = (k + 7) + 3 by omega, pow_add]
  norm_num
  ring

/-- The physical cutoff has positive slack above a certified schedule
at every index, including schedules arbitrarily close to Coppersmith's rate. -/
theorem exists_fitting_schedule (k : ℕ) : Nonempty (Schedule k) := by
  have positive : 0 < precision k := by unfold precision; positivity
  obtain ⟨base, aux, margin, steps, lower, _, rate, bases, marginPositive, nonempty,
    ten, screens, terminal, split, chain⟩ :=
    exists_corank_free_peeling_schedule_lt_C_m_add_eps (precision k) positive
  have baseCap : base ≤ 24 / 25 := by
    linarith [precision_le k, C_m_bounds.2]
  have aggregate := PeelingAggregateMargin.near_optimal_chain lower baseCap marginPositive.le chain
  have bound := (BitYCutoffCm.coefficient_bounds k).1
  rw [← precision_twice k] at bound
  have gap : 2 * base + precision k < (BitYCutoffCm.coefficient k : ℝ) := by linarith
  have fits := BitYCutoff.lower (BitYCutoffCm.f_pos k) (BitYCutoffCm.f_limit k) gap
  exact ⟨⟨base, aux, margin, steps, lower, rate, bases, marginPositive, nonempty, ten, screens,
    terminal, split, chain, aggregate, fits⟩⟩

end BatchScheduleCm
#print axioms BatchScheduleCm.exists_fitting_schedule
