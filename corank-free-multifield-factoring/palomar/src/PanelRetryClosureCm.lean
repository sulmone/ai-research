module

public import NodeCm
public import BitYCutoffCm
public import ChallengeShapeAudit

@[expose] public section

noncomputable section
namespace PanelRetryClosureCm

open BitTape Filter Real IntegerInputScales
open scoped Topology

private theorem twice_ge_bit_power {n : ℕ} (positive : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have sizePos := Nat.size_pos.mpr positive
  have smallBits := Nat.lt_size.mp (show n.size - 1 < n.size by omega)
  calc
    2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n.size)]
    _ ≤ 2 * n := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 smallBits

theorem gate_at_least_inverse {n : ℕ} (positive : 0 < n) :
    1 / (2 * (n : ℝ)) ≤ (1 / 2 : ℝ) ^ n.size := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast twice_ge_bit_power positive)

def gatedChanceCm (P : EngineCm BitYCutoffCm.f) (N k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ Panel.digits N * ((1 / 2 : ℝ) ^ (BitYCutoffCm.f k N).size * P.chance N k)

/-- An eventually reached full batch contributes the cutoff exponent
once. The schedule index costs only polynomial mass in the input length. -/
theorem eventual_gate_floor (P : EngineCm BitYCutoffCm.f) (k : ℕ) {base slack batchWeight : ℝ}
    (positive : 0 < slack) (weightPositive : 0 < batchWeight)
    (budget : (BitYCutoffCm.coefficient k : ℝ) < 2 * base + slack / 4)
    (batch : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      batchWeight * Real.exp (-(slack / 2) * H N) ≤ P.chance N k) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (batchWeight / 2) * Real.exp (-(2 * base + slack) * H N) ≤ gatedChanceCm P N k := by
  have fuel := BitYCutoff.upper (BitYCutoffCm.f_pos k) (BitYCutoffCm.f_limit k) budget
  have index := LateInternalOverhead.polynomial (slack / 4) 2 (by linarith) (by norm_num) 1
  filter_upwards [fuel, index, batch, eventually_gt_atTop (0 : ℕ)] with N time count hits pos composite
  have budgetInv : (1 / 2 : ℝ) * Real.exp (-(2 * base + slack / 4) * H N) ≤
      (1 / 2 : ℝ) ^ (BitYCutoffCm.f k N).size := by
    have h := one_div_le_one_div_of_le (by exact_mod_cast BitYCutoffCm.f_pos k N) time
    rw [one_div, ← Real.exp_neg, one_div] at h
    have scale := mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← neg_mul] at scale
    have half : (1 / 2 : ℝ) * (↑(BitYCutoffCm.f k N) : ℝ)⁻¹ = 1 / (2 * ↑(BitYCutoffCm.f k N)) := by
      simp [div_eq_mul_inv, mul_comm]
    rw [half] at scale
    exact scale.trans (gate_at_least_inverse (BitYCutoffCm.f_pos _ _))
  have indexInv : Real.exp (-(slack / 4) * H N) ≤ (1 / 2 : ℝ) ^ Panel.digits N := by
    have power : (2:ℝ)^Panel.digits N ≤ 2 * ((N.size:ℝ)+1)^1 := by
      have h := Panel.count_le pos
      have cast : (2:ℝ)^Panel.digits N ≤ 2 * (N.size:ℝ) := by
        exact_mod_cast h
      rw [pow_one]
      linarith
    have le := one_div_le_one_div_of_le (by positivity) (power.trans count)
    rw [one_div_pow]; simpa only [one_div, Real.exp_neg, neg_mul] using le
  have prob := mul_le_mul budgetInv (hits composite) (by positivity)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _)
  have withIndex := mul_le_mul indexInv prob (by positivity) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) _)
  unfold gatedChanceCm
  convert withIndex using 1
  calc
    (batchWeight / 2) * exp (-(2 * base + slack) * H N) =
      (batchWeight / 2) * exp (-(slack / 4) * H N +
        (-(2 * base + slack / 4) * H N + -(slack / 2) * H N)) := by
        congr 2
        ring
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- Success of a complete batch, measured before the independent gate.
The exponent loss can be made arbitrarily small along late schedules. -/
def BatchSuccess (P : EngineCm BitYCutoffCm.f) : Prop :=
  ∃ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∃ weight : ℝ, 0 < weight ∧ ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      weight * Real.exp (-η * H N) ≤ P.chance N k

theorem challenge_of_batches (P : EngineCm BitYCutoffCm.f)
    (primality : ∀ N, NativeLiteralPrimeTest.test N = true ↔ N.Prime)
    (batches : BatchSuccess P) : ChallengeShapeAudit.CoppersmithGoal := by
  apply OneNorm.coppersmith_statement_matches_challenge_shape.mp
  obtain ⟨d, clock⟩ := NodeCm.cost P primality
  apply OneNorm.coppersmith_of_scheduled_success (NodeCm.block P) (PanelCm.probability P)
    (fun N large => PanelCm.positive P large (primality N)) d clock
  intro slack positive
  obtain ⟨k, ⟨wins, small⟩, kpos⟩ := ((batches.and_eventually
    (BitYCutoffCm.coefficient_eventually (slack / 4) (by linarith))).and_eventually
    (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨weight, weightPositive, batch⟩ := wins (slack / 2) (half_pos positive)
  have rate := eventual_gate_floor P k positive weightPositive
    (base := Coppersmith.b_copp) (by unfold Coppersmith.b_copp; linarith) batch
  refine ⟨min 1 (weight / 2), lt_min zero_lt_one (half_pos weightPositive), ?_⟩
  filter_upwards [rate, eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (2^k : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h pos bound scale
  have mass : Real.exp (-(Coppersmith.C_m + slack) * H N) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Coppersmith.C_m_pos]) scale)
  cases primal : NativeLiteralPrimeTest.test N with
  | true =>
    rw [PanelCm.prob_prime P pos primal]
    have le := mul_le_mul_of_nonneg_right (min_le_left 1 (weight / 2))
      (Real.exp_pos (-(Coppersmith.C_m + slack) * H N)).le
    rw [one_mul] at le
    exact le.trans mass
  | false =>
    have inside : k < Panel.count N := (Nat.lt_size.mpr bound).trans (Nat.lt_size_self _)
    have floor := h primal
    have same : 2 * Coppersmith.b_copp = Coppersmith.C_m := by unfold Coppersmith.b_copp; ring
    rw [same] at floor
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 (weight / 2)) (Real.exp_pos _).le).trans floor).trans
      (PanelCm.selected P pos primal kpos inside)

end PanelRetryClosureCm

#print axioms PanelRetryClosureCm.gate_at_least_inverse
#print axioms PanelRetryClosureCm.eventual_gate_floor
#print axioms PanelRetryClosureCm.challenge_of_batches
