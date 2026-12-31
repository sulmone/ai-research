module

public import CoppersmithUnaryPeeling

@[expose] public section

namespace PeelingAggregateMargin

open Coppersmith CoppersmithUnaryPeeling

/-- The bulk inequality gives the extra room needed by the square-root
occupancy estimate on the near-optimal schedules. -/
theorem near_optimal_step {B margin : ℝ} {step : PeelingStepR}
    (lower : b_copp < B) (upper : B ≤ 24 / 25) (nonnegative : 0 ≤ margin)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin step) :
    let t := 1 / (3 * kappa_u * step.pLo)
    2 * step.a1 - 3 * B + 2 * t ≤ -(2 / 5) ∧ step.a1 - 2 * B + t ≤ -(4 / 5) := by
  obtain ⟨_, _, capPos, _, _, _, _, _, bulk, _, _, direct⟩ := valid
  have baseLower : 19 / 20 ≤ B := by linarith [b_copp_bounds.1]
  have kappaLower : 7 / 5 ≤ kappa_u := by linarith [kappa_u_bounds.1]
  have etaLower : 3 / 25 ≤ eta_copp := by
    linarith [eta_add_a, a_copp_bounds.2, b_copp_bounds.1]
  have inverse : 7 / 10 ≤ 1 / kappa_u :=
    (le_div_iff₀ kappa_u_pos).2 (by linarith [kappa_u_bounds.2])
  have product : (7 / 5 : ℝ) * (19 / 20) ≤ kappa_u * B :=
    mul_le_mul kappaLower baseLower (by norm_num) kappa_u_pos.le
  have ratio : 4 / 5 ≤ (1 / kappa_u + kappa_u * B) / (3 * (B - eta_copp)) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  dsimp only
  constructor <;> linarith

theorem near_optimal_chain {B margin start target : ℝ} {steps : List PeelingStepR}
    (lower : b_copp < B) (upper : B ≤ 24 / 25) (nonnegative : 0 ≤ margin)
    (chain : PeelingChainValidAt B kappa_u eta_copp margin steps start target) :
    ∀ step ∈ steps,
      let t := 1 / (3 * kappa_u * step.pLo)
      2 * step.a1 - 3 * B + 2 * t ≤ -(2 / 5) ∧ step.a1 - 2 * B + t ≤ -(4 / 5) := by
  induction steps generalizing start with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨_, valid, tail⟩ := chain
    intro step member
    rcases List.mem_cons.mp member with rfl | rest
    · exact near_optimal_step lower upper nonnegative valid
    · exact ih tail step rest

end PeelingAggregateMargin

#print axioms PeelingAggregateMargin.near_optimal_step
#print axioms PeelingAggregateMargin.near_optimal_chain
