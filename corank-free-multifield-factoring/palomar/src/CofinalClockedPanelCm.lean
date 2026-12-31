/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedBatchCm
public import Batteries.Tactic.OpenPrivate
import all CompiledBatchCm

@[expose] public section

/-! Pay the retry gate at the coefficient selected by the certified clock. -/
noncomputable section
namespace CofinalClockedPanelCm

open BitTape Filter Real IntegerInputScales Coppersmith
open private primeTest from CompiledBatchCm
open scoped Topology

variable {f : ℕ→ℕ→ℕ}

def gatedChance (P : EngineCm f) (N k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ Panel.digits N * ((1 / 2 : ℝ) ^ (f k N).size * P.chance N k)

/-- An eventually reached full batch contributes the cutoff exponent
once. The schedule index costs only polynomial mass in the input length. -/
theorem eventual_gate_floor (P : EngineCm f) (k : ℕ) {base slack batchWeight cutoff : ℝ}
    (positive : 0 < slack) (weightPositive : 0 < batchWeight)
    (limit : Tendsto (fun N => Real.log (f k N : ℝ) / H N) atTop (𝓝 cutoff))
    (budget : cutoff < 2 * base + slack / 4)
    (batch : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      batchWeight * Real.exp (-(slack / 2) * H N) ≤ P.chance N k) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (batchWeight / 2) * Real.exp (-(2 * base + slack) * H N) ≤ gatedChance P N k := by
  have fuel := BitYCutoff.upper ((P.clock.positive k)) limit budget
  have index := LateInternalOverhead.polynomial (slack / 4) 2 (by linarith) (by norm_num) 1
  filter_upwards [fuel, index, batch, eventually_gt_atTop (0 : ℕ)] with N time count hits pos composite
  have budgetInv : (1 / 2 : ℝ) * Real.exp (-(2 * base + slack / 4) * H N) ≤
      (1 / 2 : ℝ) ^ (f k N).size := by
    have h := one_div_le_one_div_of_le (by exact_mod_cast (P.clock.positive k) N) time
    rw [one_div, ← Real.exp_neg, one_div] at h
    have scale := mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← neg_mul] at scale
    have half : (1 / 2 : ℝ) * (↑(f k N) : ℝ)⁻¹ = 1 / (2 * ↑(f k N)) := by
      simp [div_eq_mul_inv, mul_comm]
    rw [half] at scale
    exact scale.trans (PanelRetryClosureCm.gate_at_least_inverse (P.clock.positive _ _))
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
  unfold gatedChance
  convert withIndex using 1
  calc
    (batchWeight / 2) * exp (-(2 * base + slack) * H N) =
      (batchWeight / 2) * exp (-(slack / 4) * H N +
        (-(2 * base + slack / 4) * H N + -(slack / 2) * H N)) := by
        congr 2
        ring
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

def Wins {clock : ClockCm f} (B : CofinalClockedBatchCm.Batch f clock) (slack : ℝ) (k : ℕ) : Prop :=
  ∃ weight : ℝ,0<weight ∧ ∀ᶠ N : ℕ in atTop,
    NativeLiteralPrimeTest.test N=false →
      weight*exp (-(slack/2)*H N)≤B.engine.chance N k

theorem challenge {clock : ClockCm f} (B : CofinalClockedBatchCm.Batch f clock) (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    (coefficient : ℕ→ℝ)
    (limit : ∀ k, Tendsto (fun N=>Real.log (f k N : ℝ)/H N) atTop (𝓝 (coefficient k)))
    (paid : ∀ slack : ℝ,0<slack → ∃ k : ℕ,0<k ∧
      coefficient k<C_m+slack/4 ∧ Wins B slack k) : ChallengeShapeAudit.CoppersmithGoal := by
  let P := B.engine
  have primality := primeTest rh grh
  apply OneNorm.coppersmith_statement_matches_challenge_shape.mp
  obtain ⟨d,clock⟩ := NodeCm.cost P primality
  apply OneNorm.coppersmith_of_scheduled_success (NodeCm.block P) (PanelCm.probability P)
    (fun N large=>PanelCm.positive P large (primality N)) d clock
  intro slack positive
  obtain ⟨k,kpos,budget,weight,wt,trials⟩ := paid slack positive
  have same : 2*b_copp=C_m := by unfold b_copp;ring
  rw [←same] at budget
  have rate := eventual_gate_floor P k positive wt (limit k) budget trials
  refine ⟨min 1 (weight/2),lt_min zero_lt_one (by positivity),?_⟩
  filter_upwards [rate,eventually_gt_atTop (0:ℕ),eventually_ge_atTop (2^k : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h pos enough scale
  have mass : exp (-(C_m+slack)*H N)≤1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg Coppersmith.C_m_pos.le positive.le)) scale)
  cases primal : NativeLiteralPrimeTest.test N with
  | true =>
    rw [PanelCm.prob_prime P pos primal]
    have bound := mul_le_mul_of_nonneg_right (min_le_left 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le
    rw [one_mul] at bound
    exact bound.trans mass
  | false =>
    have inside : k<Panel.count N := (Nat.lt_size.mpr enough).trans (Nat.lt_size_self _)
    have floor := h primal
    rw [same] at floor
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le).trans floor).trans
      (PanelCm.selected P pos primal kpos inside)

end CofinalClockedPanelCm

#print axioms CofinalClockedPanelCm.eventual_gate_floor
#print axioms CofinalClockedPanelCm.challenge
